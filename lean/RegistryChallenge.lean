-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Dynamics.Ergodic.AddCircleAdd
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Kernel.CompProdEqIff
public import Mathlib.Probability.Kernel.Disintegration.Integral
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Tactic

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace RigidProducts

section

/-- An invertible measure-preserving transformation on a standard probability space. -/
structure System where
  Ω : Type
  [meas : MeasurableSpace Ω]
  [standard : StandardBorelSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  T : Ω ≃ᵐ Ω
  preserves : MeasurePreserving T μ μ

attribute [instance] System.meas System.standard System.prob

abbrev System.H (X : System) := Lp ℂ 2 X.μ

def System.U (X : System) : X.H ≃ₗᵢ[ℂ] X.H :=
  LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℂ X.T X.preserves) (by
    intro f
    have hi := X.preserves.symm X.T
    refine ⟨Lp.compMeasurePreserving X.T.symm hi f, ?_⟩
    change Lp.compMeasurePreserving X.T X.preserves
      (Lp.compMeasurePreserving X.T.symm hi f) = f
    rw [← Lp.compMeasurePreserving_comp_apply]
    simp)

def System.consts (X : System) : Submodule ℂ X.H :=
  LinearMap.range (Lp.constₗ 2 X.μ ℂ)

/-- All times are nonnegative integers. Convergence to infinity permits only finitely many zero terms. -/
abbrev Times := ℕ → ℕ

def Rigid (X : System) (n : Times) (f : X.H) : Prop :=
  Tendsto (fun j => (X.U ^ n j) f) atTop (𝓝 f)

def TrivialAt (X : System) (n : Times) : Prop :=
  ∀ f : X.H, Rigid X n f → f ∈ X.consts

def Mild (X : System) : Prop := ∀ n : Times, Tendsto n atTop atTop → TrivialAt X n

def ErgodicL2 (X : System) : Prop := ∀ f : X.H, X.U f = f → f ∈ X.consts

def Eigenvectors (X : System) : Set X.H := {f | ∃ z : ℂ, X.U f = z • f}

/-- Weak mixing expressed by the eigenfunction criterion. -/
def Weak (X : System) : Prop := ∀ f ∈ Eigenvectors X, f ∈ X.consts

def Pure (X : System) : Submodule ℂ X.H :=
  (Submodule.span ℂ (Eigenvectors X)).topologicalClosure

/-- A measurable map from X to B that pushes the measure forward to the base
and intertwines the dynamics almost everywhere. -/
structure Factor (X B : System) where
  π : X.Ω → B.Ω
  law : MeasurePreserving π X.μ B.μ
  intertwines : π ∘ X.T =ᵐ[X.μ] B.T ∘ π

def Factor.pull {X B : System} (p : Factor X B) : B.H →ₗᵢ[ℂ] X.H :=
  Lp.compMeasurePreservingₗᵢ ℂ p.π p.law

/-- Conditional probabilities over the factor, specified by the rectangle identity. -/
structure Extension (B : System) where
  X : System
  base : Factor X B
  law : B.Ω → Measure X.Ω
  [prob : ∀ b, IsProbabilityMeasure (law b)]
  measurable : ∀ A, MeasurableSet A → Measurable (fun b => law b A)
  disintegration : ∀ A D, MeasurableSet A → MeasurableSet D →
    X.μ (A ∩ base.π ⁻¹' D) = ∫⁻ b in D, law b A ∂B.μ

attribute [instance] Extension.prob

/-- Coordinate maps with relatively independent conditional laws and no extra variables. -/
structure Product {B : System} {ι : Type} (X : ι → Extension B) where
  total : Extension B
  coord : ∀ i, Factor total.X (X i).X
  common : ∀ i, (X i).base.π ∘ (coord i).π =ᵐ[total.X.μ] total.base.π
  joint : ∀ᵐ b ∂B.μ, (total.law b).map (fun x i => (coord i).π x) =
    Measure.infinitePi (fun i => (X i).law b)
  generates : ∃ r : (∀ i, (X i).X.Ω) → total.X.Ω, Measurable r ∧
    ∀ᵐ x ∂total.X.μ, r (fun i => (coord i).π x) = x

structure Pair {B : System} (X Y : Extension B) where
  total : Extension B
  left : Factor total.X X.X
  right : Factor total.X Y.X
  left_base : X.base.π ∘ left.π =ᵐ[total.X.μ] total.base.π
  right_base : Y.base.π ∘ right.π =ᵐ[total.X.μ] total.base.π
  joint : ∀ᵐ b ∂B.μ, (total.law b).map (fun x => (left.π x, right.π x)) =
    (X.law b).prod (Y.law b)
  generates : ∃ r : X.X.Ω × Y.X.Ω → total.X.Ω, Measurable r ∧
    ∀ᵐ x ∂total.X.μ, r (left.π x, right.π x) = x

def NoNew {B : System} (X : Extension B) : Prop :=
  ∀ (Y : Extension B) (p : Pair X Y) (n : Times), Tendsto n atTop atTop →
    ∀ f, Rigid p.total.X n f ↔ ∃ g, Rigid Y.X n g ∧ p.right.pull g = f

end

section

/-- Return to the same vector along a common sequence defines a scalar subspace. -/
def returning (Y : System) (n : Times) : Submodule ℂ Y.H where
  carrier := {f | Rigid Y n f}
  zero_mem' := by simp [Rigid]
  add_mem' := by
    intro x y hx hy
    change Rigid Y n x at hx
    change Rigid Y n y at hy
    simpa only [Set.mem_ofPred_eq, Rigid, map_add] using Tendsto.add hx hy
  smul_mem' := by
    intro z x hx
    change Rigid Y n x at hx
    simpa only [Set.mem_ofPred_eq, Rigid, map_smul] using Tendsto.const_smul hx z

/-- Abstract L² section and norm data. For an extension we also identify the
measures with its disintegration. Section identities hold almost everywhere for each input. -/
structure View (X Y : System) where
  ν : X.Ω → Measure Y.Ω
  size : Y.H → X.H
  norm_size : ∀ f, ‖size f‖ = ‖f‖
  dist_size : ∀ f g, dist (size f) (size g) ≤ dist f g
  equiv_size : ∀ f, size (Y.U f) = X.U (size f)
  part : ∀ x, Y.H → Lp ℂ 2 (ν x)
  represent : ∀ f : Y.H, ∀ᵐ x ∂X.μ, part x f =ᵐ[ν x] f
  part_size : ∀ f, ∀ᵐ x ∂X.μ, ‖part x f‖ = ‖size f x‖
  part_add : ∀ f g, ∀ᵐ x ∂X.μ, part x (f + g) = part x f + part x g
  part_smul : ∀ (z : ℂ) f, ∀ᵐ x ∂X.μ, part x (z • f) = z • part x f

def Stable (Y : System) (M : Submodule ℂ Y.H) : Prop :=
  M.map Y.U.toLinearEquiv.toLinearMap = M

def ScalarBlock (Y : System) (n : Times) (v : Y.H) : Prop :=
  ∃ S : Submodule ℂ Y.H, FiniteDimensional ℂ S ∧
    (∀ w ∈ S, Y.U w ∈ S) ∧ S ≤ returning Y n ∧ v ∈ S

end

section

variable {B : System} {ι : Type} {X : ι → Extension B}

/-- Closed span of elementary tensors over a common base. Only integrable
squares enter this definition, even for unbounded sections. -/
def tensor [Fintype ι] (p : Product X) (M : ∀ i, Submodule ℂ (X i).X.H) :
    Submodule ℂ p.total.X.H :=
  (Submodule.span ℂ {v : p.total.X.H | ∃ f : ∀ i, (X i).X.H, (∀ i, f i ∈ M i) ∧
    ∀ᵐ x ∂p.total.X.μ, v x = ∏ i, f i ((p.coord i).π x)}).topologicalClosure

/-- A finite subproduct including the base. -/
structure Window (p : Product X) where
  m : ℕ
  pos : 0 < m
  idx : Fin m ↪ ι
  small : Product (fun i => X (idx i))
  project : Factor p.total.X small.total.X
  base : small.total.base.π ∘ project.π =ᵐ[p.total.X.μ] p.total.base.π
  coordinates : ∀ i, (small.coord i).π ∘ project.π =ᵐ[p.total.X.μ] (p.coord (idx i)).π

end

abbrev Image {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (L : E →L[ℂ] E) := LinearMap.range L.toLinearMap

end RigidProducts

namespace RigidProducts.System
variable (B : System)

def idFactor : Factor B B where
  π := id
  law := MeasurePreserving.id B.μ
  intertwines := .rfl

/-- Over the identity factor the conditional law at each point is its Dirac mass. -/
def idExtension : Extension B where
  X := B
  base := B.idFactor
  law := Measure.dirac
  measurable A hA := by
    simp only [Measure.dirac_apply' _ hA]
    exact measurable_const.indicator hA
  disintegration A D hA _ := by
    change B.μ (A ∩ D) = ∫⁻ b in D, Measure.dirac b A ∂B.μ
    simp only [Measure.dirac_apply' _ hA, lintegral_indicator_one hA, Measure.restrict_apply hA]

end RigidProducts.System

namespace RigidProducts.Skew

abbrev haar : Measure UnitAddCircle := AddCircle.haarAddCircle

end RigidProducts.Skew

namespace RigidProducts.Joining

/-- The alphabet has Haar probability measure, since the circle has period one. -/
def haar : Measure UnitAddCircle := volume

instance haar_isAddHaarMeasure : Measure.IsAddHaarMeasure haar := by
  unfold haar
  infer_instance

instance haar_isProbabilityMeasure : IsProbabilityMeasure haar :=
  ⟨UnitAddCircle.measure_univ⟩

abbrev Path := ℤ → UnitAddCircle

/-- The law of the entire two-sided i.i.d. sequence. -/
def bernoulli : Measure Path := Measure.infinitePi (fun _ : ℤ => haar)

instance bernoulli_isProbabilityMeasure : IsProbabilityMeasure bernoulli := by
  unfold bernoulli
  infer_instance

/-- The invertible left shift on the two-sided path space. -/
def shift : Path ≃ᵐ Path :=
  (MeasurableEquiv.piCongrLeft (fun _ : ℤ => UnitAddCircle) (Equiv.addRight 1)).symm

/-- The sole observation used by the factor map. -/
def difference (p : Path × Path) : UnitAddCircle := p.2 0 - p.1 0

end RigidProducts.Joining


open scoped ComplexConjugate
namespace RigidProducts

variable {B : System} {X : Extension B}

/-- Sections in the range take values in subspaces of dimension at most d on almost every fibre. -/
def Extension.RankBound (X : Extension B) (M : Submodule ℂ X.X.H) (d : ℕ) : Prop :=
  ∃ S : ∀ b, Submodule ℂ (Lp ℂ 2 (X.law b)),
    (∀ᵐ b ∂B.μ, FiniteDimensional ℂ (S b) ∧ Module.finrank ℂ (S b) ≤ d) ∧
      ∀ f ∈ M, ∀ᵐ b ∂B.μ, ∃ v ∈ S b, v =ᵐ[X.law b] f

/-- The full space of sections of a countably generated field of uniformly
bounded finite dimension, invariant under pullback in both directions. -/
def Extension.FiniteModule (X : Extension B) (M : Submodule ℂ X.X.H) : Prop :=
  Stable X.X M ∧ ∃ d : ℕ, ∃ S : ∀ b, Submodule ℂ (Lp ℂ 2 (X.law b)),
    (∀ᵐ b ∂B.μ, FiniteDimensional ℂ (S b) ∧ Module.finrank ℂ (S b) ≤ d) ∧
    (∀ f, f ∈ M ↔ ∀ᵐ b ∂B.μ, ∃ v ∈ S b, v =ᵐ[X.law b] f) ∧
    ∃ A : Set X.X.H, A.Countable ∧ A ⊆ (M : Set X.X.H) ∧
      ∀ᵐ b ∂B.μ, S b = Submodule.span ℂ {v : Lp ℂ 2 (X.law b) | ∃ f ∈ A, v =ᵐ[X.law b] f}

/-- Matrix coefficients of an integral operator on the relative square. -/
def Pair.Represents (s : Pair X X) (k : s.total.X.H) (T : X.X.H →L[ℂ] X.X.H) : Prop :=
  ∀ h f : X.X.H, ⟪h, T f⟫_ℂ =
    ∫ z, conj (s.left.pull h z) * k z * s.right.pull f z ∂s.total.X.μ

/-- The complex span of returning kernels whose operators satisfy LT = L. -/
def Pair.domain (s : Pair X X) (n : Times) (T : X.X.H →L[ℂ] X.X.H) :=
  Submodule.span ℂ {k : s.total.X.H | Rigid s.total.X n k ∧
    ∃ L : X.X.H →L[ℂ] X.X.H, s.Represents k L ∧ L.comp T = L}

section
variable {ι : Type} {Y : ι → Extension B}

/-- A rigid scalar block with finite tensor support in invariant finite-rank modules. -/
def Product.Approximant (p : Product Y) (n : Times) (v : p.total.X.H) : Prop :=
  ScalarBlock p.total.X n v ∧ ∃ w : Window p, ∃ u, w.project.pull u = v ∧
    ScalarBlock w.small.total.X n u ∧
    ∃ M : ∀ i, Submodule ℂ (Y (w.idx i)).X.H,
      (∀ i, (Y (w.idx i)).FiniteModule (M i)) ∧ u ∈ tensor w.small M
end

end RigidProducts

/- The comparison statements have their proofs in the separate solution library. -/
namespace RigidProducts
open scoped ENNReal

section
variable {B : System} {ι : Type} {X : ι → Extension B}

/-- Proposition 5. In the relatively independent product of a nonempty finite or
countable family over a common factor, fix a sequence tending to infinity along
which only constant vectors return in each system.
Every returning product vector has pure point spectrum and admits returning
approximants in finite scalar blocks and finite tensor products of invariant
finite-rank modules over the base. -/
theorem proposition5 [Countable ι] [Nonempty ι] (p : Product X)
    (n : Times) (hn : Tendsto n atTop atTop) (ht : ∀ i, TrivialAt (X i).X n)
    (f : p.total.X.H) (hf : Rigid p.total.X n f) :
    f ∈ closure {v | p.Approximant n v} ∧ f ∈ Pure p.total.X ∧
    f ∈ (Submodule.span ℂ {v : p.total.X.H | ∃ S : Submodule ℂ p.total.X.H,
      FiniteDimensional ℂ S ∧ (∀ w ∈ S, p.total.X.U w ∈ S) ∧ v ∈ S}).topologicalClosure := by sorry

/-- Theorem 1. In a nonempty finite or countable relatively independent product
of mildly mixing systems, each L² vector returning along times tending to infinity
has pure point spectrum. Mild mixing of the product is equivalent both to absence
of nonconstant eigenfunctions and to ergodicity of its Cartesian square. -/
theorem theorem1 [Countable ι] [Nonempty ι] (p : Product X)
    (hm : ∀ i, Mild (X i).X) :
    (∀ n : Times, Tendsto n atTop atTop → ∀ f, Rigid p.total.X n f → f ∈ Pure p.total.X) ∧
    (Mild p.total.X ↔ Weak p.total.X) ∧
    (Mild p.total.X ↔ Ergodic (Prod.map p.total.X.T p.total.X.T)
      (p.total.X.μ.prod p.total.X.μ)) := by sorry

/-- Corollary 6. For a nonempty finite or countable family of mildly mixing
systems over a common factor, the relatively independent product is mildly mixing
exactly when ergodic with only constant eigenfunctions. Ergodicity of the
individual relative squares suffices. -/
theorem corollary6 [Countable ι] [Nonempty ι] (p : Product X)
    (hm : ∀ i, Mild (X i).X) :
    (Mild p.total.X ↔ Ergodic p.total.X.T p.total.X.μ ∧ Weak p.total.X) ∧
    ((∀ i, ∃ s : Pair (X i) (X i), Ergodic s.total.X.T s.total.X.μ) → Mild p.total.X) := by sorry

variable {A : Extension B}

/-- Theorem 2. For a mildly mixing first system, its relative square is ergodic
exactly when, for every second extension and every sequence tending to infinity,
the returning vectors on the relative product are precisely the pullbacks of
the returning vectors of the second extension. This is also equivalent to mild
mixing of the relative square. -/
theorem theorem2 (s : Pair A A) (hm : Mild A.X) :
    (Ergodic s.total.X.T s.total.X.μ ↔ NoNew A) ∧
    (NoNew A ↔ Mild s.total.X) := by sorry

end

section
variable {B : System} {X : Extension B} {s : Pair X X} {n : Times} {P : s.total.X.H}
  {T : X.X.H →L[ℂ] X.X.H}

/-- Lemma 3. Fix a sequence of nonnegative integer times along which only
constants return on the original system. Let P be a returning L² kernel
representing an orthogonal projection of fibre rank at most d. The span of
returning kernels K with KP = K has complex dimension at most d. -/
theorem domain_dimension {d : ℕ}
    (ht : TrivialAt X.X n) (hr : Rigid s.total.X n P) (hp : s.Represents P T)
    (ha : IsStarProjection T) (hd : X.RankBound (Image T) d) :
    FiniteDimensional ℂ (s.domain n T) ∧ Module.finrank ℂ (s.domain n T) ≤ d := by sorry

/-- Lemma 4. Suppose only constants return on the original system along a
sequence tending to infinity. The range of any orthogonal projection represented
by a returning L² kernel lies in an invariant finite-rank module. -/
theorem ProjectionFrame.returning_projection
    (ht : TrivialAt X.X n) (hn : Tendsto n atTop atTop)
    (hr : Rigid s.total.X n P) (hp : s.Represents P T) (ha : IsStarProjection T) :
    ∃ M, X.FiniteModule M ∧ Image T ≤ M := by sorry

end

/-- There are two mildly mixing extensions of one base whose relatively
independent product is ergodic but fails to be mildly mixing. -/
theorem ergodic_not_mild :
    ∃ (B : System) (X Y : Extension B) (p : Pair X Y),
      Mild X.X ∧ Mild Y.X ∧ Ergodic p.total.X.T p.total.X.μ ∧ ¬ Mild p.total.X := by sorry

/-- Every factor between standard Borel probability systems admits a disintegration. -/
theorem Factor.exists_disintegration {X B : System} (p : Factor X B) :
    ∃ K : B.Ω → Measure X.Ω, (∀ b, IsProbabilityMeasure (K b)) ∧
      (∀ A, MeasurableSet A → Measurable (fun b => K b A)) ∧
      ∀ A D, MeasurableSet A → MeasurableSet D →
        X.μ (A ∩ p.π ⁻¹' D) = ∫⁻ b in D, K b A ∂B.μ := by sorry

/-- A relatively independent product exists for any two extensions of a common base. -/
theorem Extension.exists_pair {B : System} (X Y : Extension B) : Nonempty (Pair X Y) := by sorry

/-- The relatively independent product exists for every nonempty finite or
countable family of extensions of one base. -/
theorem Product.exists_product {B : System} {ι : Type} [Countable ι] [Nonempty ι]
    (X : ι → Extension B) : Nonempty (Product X) := by sorry

/-- For an invertible standard Borel probability system, ergodicity is equivalent to constancy of fixed L² vectors. -/
theorem ergodicL2_iff (X : System) : ErgodicL2 X ↔ Ergodic X.T X.μ := by sorry

/-- In a complex normed space, two continuous linear idempotents at operator distance less than one with finite-dimensional ranges of equal dimension have the following property. The second maps the range of the first onto its own range. -/
theorem onto_close {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P Q : E →L[ℂ] E) (hP : ∀ x, P (P x) = P x) (_hQ : ∀ x, Q (Q x) = Q x)
    (hclose : ‖Q - P‖ < 1)
    (_hfinP : FiniteDimensional ℂ (LinearMap.range P.toLinearMap))
    (hfin : FiniteDimensional ℂ (LinearMap.range Q.toLinearMap))
    (heq : Module.finrank ℂ (LinearMap.range Q.toLinearMap) =
      Module.finrank ℂ (LinearMap.range P.toLinearMap)) :
    ∀ y, ∃ x, Q (P x) = Q y := by sorry

/-- On an invertible standard Borel probability system, if only constant L² functions return along a fixed sequence of nonnegative integer times, every L¹ function returning along them is constant. -/
theorem TrivialAt.l1_eq_const {X : System} {n : Times} (ht : TrivialAt X n)
    (f : Lp ℂ 1 X.μ)
    (hf : Tendsto (fun j => Lp.compMeasurePreserving (X.T^[n j])
      (X.preserves.iterate (n j)) f) atTop (𝓝 f)) :
    ∃ c : ℂ, f = Lp.const 1 X.μ c := by sorry

/-- An invertible standard Borel probability system is mildly mixing exactly when it has no nontrivial factor on which every L² vector returns along one common sequence tending to infinity. -/
theorem mild_iff_no_rigid_factor (X : System) :
    Mild X ↔ ¬ ∃ (B : System) (_p : Factor X B),
      (∃ g : B.H, g ∉ B.consts) ∧
      ∃ n : Times, Tendsto n atTop atTop ∧ ∀ v : B.H, Rigid B n v := by sorry

/-- Given a disintegration of an extension of standard Borel probability systems with invertible measure-preserving maps, there is a norm-preserving, nonexpansive and equivariant map on L² to the base. The modulus of each image agrees almost everywhere with the norms of the fibre sections. -/
theorem exists_view {B : System} (X : Extension B) : ∃ V : View B X.X, V.ν = X.law := by sorry


section
variable {B : System}

/-- For the identity extension of a mildly mixing base, ergodicity of the relative square in L² and mild mixing of that square are each equivalent to the following condition. For any second extension and any sequence tending to infinity, the returning product vectors are exactly the pullbacks of the vectors returning in the second extension. -/
theorem theorem2_idExtension (hm : Mild B) (s : Pair B.idExtension B.idExtension) :
    (ErgodicL2 s.total.X ↔ NoNew B.idExtension) ∧
    (NoNew B.idExtension ↔ Mild s.total.X) := by sorry

variable {ι : Type} [Countable ι]

/-- A countable relatively independent product of copies of the identity extension of a mildly mixing base is mildly mixing. -/
theorem Product.mild_idExtension (p : Product (fun _ : ι => B.idExtension)) (hm : Mild B) :
    Mild p.total.X := by sorry
end

end RigidProducts

namespace RigidProducts.Joining
open Function

variable {Z : Type*} [MeasurableSpace Z] (R : Z ≃ᵐ Z) (ρ : Measure Z)

/-- Every invertible measure-preserving transformation of a standard Borel probability space is a factor of a joining of two Haar shifts. -/
theorem exists_joining [StandardBorelSpace Z] [IsProbabilityMeasure ρ]
    (hR : MeasurePreserving R ρ ρ) :
    ∃ (ν : Measure (Path × Path)) (d : UnitAddCircle → Z),
      IsProbabilityMeasure ν ∧
      MeasurePreserving (Prod.map shift shift) ν ν ∧
      ν.map Prod.fst = bernoulli ∧ ν.map Prod.snd = bernoulli ∧
      Measurable d ∧ MeasurePreserving (d ∘ difference) ν ρ ∧
      ∀ᵐ p ∂ν, d (difference (Prod.map shift shift p)) = R (d (difference p)) := by sorry
end RigidProducts.Joining

namespace RigidProducts.Skew
open Function
open scoped ENNReal
abbrev Base := ℤ → UnitAddCircle
abbrev Extension := Base × UnitAddCircle
abbrev Relative := Extension × UnitAddCircle

abbrev baseLaw : Measure Base := Measure.infinitePi (fun _ : ℤ => haar)
abbrev extensionLaw : Measure Extension := baseLaw.prod haar
abbrev relativeLaw : Measure Relative := extensionLaw.prod haar

def shift (b : Base) : Base := fun n => b (n + 1)

def skew (c : UnitAddCircle) (x : Extension) : Extension :=
  (shift x.1, x.2 + x.1 0 + c)

def relative (a : UnitAddCircle) (x : Relative) : Relative :=
  (skew 0 x.1, x.2 + x.1.1 0 + a)

def second (x : Relative) : Extension := (x.1.1, x.2)

def rotation (a : UnitAddCircle) (u : UnitAddCircle) : UnitAddCircle := u + a

def shiftRotation (a : UnitAddCircle) : Extension → Extension := Prod.map shift (rotation a)

def character (u : UnitAddCircle) : ℂ := AddCircle.toCircle u

/-- Each skew transformation is Bernoulli as a probability system. For a drift
difference of an irrational number of turns on ℝ/ℤ, the relatively independent
product over the path coordinate is ergodic with a nonconstant rigid eigenfunction.
The product identity holds for nonnegative measurable tests. -/
theorem counterexample {a : ℝ} (ha : Irrational a) :
    (∀ c, ∃ e : Extension ≃ᵐ Base, MeasurePreserving e extensionLaw baseLaw ∧
      Semiconj e (skew c) shift) ∧
    (∀ f g : Extension → ℝ≥0∞, Measurable f → Measurable g →
      (∫⁻ x, f x.1 * g (second x) ∂relativeLaw) =
        ∫⁻ b, (∫⁻ u, f (b, u) ∂haar) * (∫⁻ v, g (b, v) ∂haar) ∂baseLaw) ∧
    (∃ e : Relative ≃ᵐ Extension, MeasurePreserving e relativeLaw extensionLaw ∧
      Semiconj e (relative a) (shiftRotation a)) ∧
    Ergodic (relative a) relativeLaw ∧
    ∃ (T : Module.End ℂ (Lp ℂ 2 relativeLaw)) (v : Lp ℂ 2 relativeLaw),
      (∀ w, T w =ᵐ[relativeLaw] w ∘ relative a) ∧
      T.HasEigenvector (character a) v ∧
      (∀ z : ℂ, ¬ (⇑v =ᵐ[relativeLaw] fun _ => z)) ∧
      ∃ r : ℕ → ℕ, StrictMono r ∧ Tendsto (fun k => (T ^ r k) v) atTop (𝓝 v) := by sorry
end RigidProducts.Skew
