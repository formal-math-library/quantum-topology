import Canon.LinearAlgebra.TateVectorSpace.TateLagrangian
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Fold
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Topology.Instances.Int
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous

open Module TensorProduct CliffordAlgebra CategoryTheory

namespace TateLagrangianSanity

universe u v

/-- A function on `V × V`, `V` discrete, is continuous into any discrete target. -/
theorem continuous_pair_of_discrete {V K : Type u} [TopologicalSpace V] [DiscreteTopology V]
    (f : V × V → K) : @Continuous (V × V) K _ ⊥ f :=
  continuous_def.2 fun _ _ => isOpen_discrete _

section Lattices
variable (k : Type u) [Field k]

/-- The line `k` with the indiscrete topology. -/
def ILine : Type u := k

instance : AddCommGroup (ILine k) := inferInstanceAs (AddCommGroup k)
instance : Module k (ILine k) := inferInstanceAs (Module k k)
instance : TopologicalSpace (ILine k) := ⊤

theorem eq_univ_of_isOpen_iline {U : Set (ILine k)} (h : IsOpen U) (h0 : (0 : ILine k) ∈ U) :
    U = Set.univ :=
  ((TopologicalSpace.isOpen_top_iff U).1 h).resolve_left fun he => by rw [he] at h0; exact h0

theorem isTateLattice_top_iline : (⊤ : Submodule k (ILine k)).IsTateLattice := by
  refine ⟨by rw [Submodule.top_coe]; exact isOpen_univ, fun U hU => ⟨∅, fun x _ => ?_⟩⟩
  refine Submodule.mem_sup_left ?_
  show x ∈ (U : Set (ILine k))
  rw [eq_univ_of_isOpen_iline k hU U.zero_mem]
  trivial

/-- In the indiscrete line the zero subspace is a d-lattice (`0 + k = k`). -/
theorem isDLattice_bot_iline : (⊥ : Submodule k (ILine k)).IsDLattice :=
  ⟨inferInstance, ⊤, isTateLattice_top_iline k, bot_sup_eq ⊤⟩

/-- In the indiscrete line the whole space is not a d-lattice: it is a c-lattice with `k + k = k`,
but it is not discrete. -/
theorem not_isDLattice_top_iline : ¬ (⊤ : Submodule k (ILine k)).IsDLattice := by
  rintro ⟨hd, -⟩
  obtain ⟨t, ht, hpre⟩ :=
    isOpen_induced_iff.1 (isOpen_discrete ({0} : Set (⊤ : Submodule k (ILine k))))
  rcases (TopologicalSpace.isOpen_top_iff t).1 ht with rfl | rfl
  · have h0 : (0 : (⊤ : Submodule k (ILine k))) ∈ ({0} : Set (⊤ : Submodule k (ILine k))) := rfl
    rw [← hpre] at h0
    simp at h0
  · have h1 : (⟨(1 : k), Submodule.mem_top⟩ : (⊤ : Submodule k (ILine k))) ∈
        Subtype.val ⁻¹' (Set.univ : Set (ILine k)) := trivial
    rw [hpre, Set.mem_singleton_iff] at h1
    exact (one_ne_zero : (1 : k) ≠ 0) (congrArg Subtype.val h1)

/-- The discrete space `k^(ℕ)`. -/
abbrev DSeq : Type u := ℕ →₀ k

instance : TopologicalSpace (DSeq k) := ⊥
instance : DiscreteTopology (DSeq k) := ⟨rfl⟩

theorem not_finite_dSeq : ¬ Module.Finite k (DSeq k) := fun _ =>
  @not_finite ℕ _ (Module.Finite.finite_basis (Finsupp.basisSingleOne : Basis ℕ k (ℕ →₀ k)))

/-- In discrete `k^(ℕ)` the zero subspace is not a d-lattice: a c-lattice is finite-dimensional,
so none fills `k^(ℕ)`. -/
theorem not_isDLattice_bot_dSeq : ¬ (⊥ : Submodule k (DSeq k)).IsDLattice := by
  rintro ⟨-, P, hP, hsup⟩
  rw [bot_sup_eq] at hsup
  obtain ⟨S, hS⟩ := hP.2 ⊥ (isOpen_discrete _)
  rw [hsup, bot_sup_eq] at hS
  exact not_finite_dSeq k ⟨⟨S, top_le_iff.1 hS⟩⟩

/-- In discrete `k^(ℕ)` the whole space is a d-lattice (with `P = 0`). -/
theorem isDLattice_top_dSeq : (⊤ : Submodule k (DSeq k)).IsDLattice :=
  ⟨inferInstance, ⊥, ⟨isOpen_discrete _, fun _ _ => ⟨∅, bot_le⟩⟩, sup_bot_eq ⊤⟩

end Lattices

section RelLattices

theorem not_projective_quot_two : ¬ Module.Projective ℤ (ℤ ⧸ Submodule.span ℤ {(2 : ℤ)}) := by
  intro _
  have h := Module.Flat.isSMulRegular_of_isRegular (M := ℤ ⧸ Submodule.span ℤ {(2 : ℤ)})
    (IsRegular.of_ne_zero (two_ne_zero : (2 : ℤ) ≠ 0))
  have h1 : (2 : ℤ) • Submodule.Quotient.mk (p := Submodule.span ℤ {(2 : ℤ)}) (1 : ℤ) =
      (2 : ℤ) • 0 := by
    rw [smul_zero, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul,
      mul_one]
    exact Submodule.mem_span_singleton_self 2
  have h2 := h h1
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at h2
  obtain ⟨a, ha⟩ := h2
  rw [smul_eq_mul] at ha
  omega

/-- The zero submodule of discrete `ℤ` is a c-lattice (`ℤ/0 = ℤ` projective). -/
theorem isRelCLattice_bot_int : (⊥ : Submodule ℤ ℤ).IsRelCLattice ℤ :=
  ⟨isOpen_discrete _, fun _ _ => ⟨∅, bot_le⟩,
    Module.Projective.of_equiv (Submodule.quotEquivOfEqBot ⊥ rfl).symm⟩

/-- `2ℤ ⊆ ℤ` (discrete) is open and bounded but not a c-lattice: `ℤ/2ℤ` is not projective. -/
theorem not_isRelCLattice_two_int : ¬ (Submodule.span ℤ {(2 : ℤ)}).IsRelCLattice ℤ :=
  fun h => not_projective_quot_two h.2.2

/-- `2ℤ ⊆ ℤ` is not a d-lattice: `2ℤ ∩ P = 0` forces `P = 0`, and `ℤ/2ℤ` is not projective. -/
theorem not_isRelDLattice_two_int : ¬ (Submodule.span ℤ {(2 : ℤ)}).IsRelDLattice ℤ := by
  rintro ⟨P, -, hinf, hproj, -⟩
  have hP : P = ⊥ := by
    rw [eq_bot_iff]
    intro p hp
    have h2 : 2 * p ∈ Submodule.span ℤ {(2 : ℤ)} ⊓ P :=
      Submodule.mem_inf.2 ⟨Submodule.mem_span_singleton.2 ⟨p, by rw [smul_eq_mul, mul_comm]⟩,
        by rw [two_mul]; exact P.add_mem hp hp⟩
    rw [hinf, Submodule.mem_bot] at h2
    rw [Submodule.mem_bot]
    omega
  subst hP
  rw [sup_bot_eq] at hproj
  exact not_projective_quot_two hproj

end RelLattices

section Plane
variable (k : Type u) [Field k]

/-- The plane `k²` with the discrete topology. -/
abbrev DPlane : Type u := k × k

instance : TopologicalSpace (DPlane k) := ⊥
instance : DiscreteTopology (DPlane k) := ⟨rfl⟩

/-- The split form `B((a, b), (c, d)) = a d + b c`. -/
def hypB : LinearMap.BilinForm k (DPlane k) :=
  LinearMap.mk₂ k (fun x y => x.1 * y.2 + x.2 * y.1)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

@[simp]
theorem hypB_apply (x y : DPlane k) : hypB k x y = x.1 * y.2 + x.2 * y.1 := rfl

theorem isTateLattice_of_finite {V : Type u} [AddCommGroup V] [Module k V] [TopologicalSpace V]
    [DiscreteTopology V] [Module.Finite k V] (L : Submodule k V) : L.IsTateLattice := by
  refine ⟨isOpen_discrete _, fun U _ => ?_⟩
  obtain ⟨S, hS⟩ := (Module.Finite.fg_top : (⊤ : Submodule k V).FG)
  exact ⟨S, by rw [hS]; exact le_sup_of_le_right le_top⟩

theorem isDLattice_of_finite {V : Type u} [AddCommGroup V] [Module k V] [TopologicalSpace V]
    [DiscreteTopology V] [Module.Finite k V] (L : Submodule k V) : L.IsDLattice :=
  ⟨inferInstance, ⊤, isTateLattice_of_finite k ⊤, sup_top_eq L⟩

theorem isRelCLattice_of_finite {V : Type u} [AddCommGroup V] [Module k V] [TopologicalSpace V]
    [DiscreteTopology V] [Module.Finite k V] (L : Submodule k V) : L.IsRelCLattice k :=
  ⟨isOpen_discrete _, (isTateLattice_of_finite k L).2, inferInstance⟩

instance discreteTopology_tateDual {V : Type u} [AddCommGroup V] [Module k V]
    [TopologicalSpace V] [DiscreteTopology V] [Module.Finite k V] :
    DiscreteTopology (Module.TateDual k V) := by
  refine discreteTopology_of_isOpen_singleton_zero ?_
  refine TopologicalSpace.isOpen_generateFrom_of_mem
    ⟨⊥, ⟨⊤, (isTateLattice_of_finite k ⊤).2, fun f hf => ?_⟩, 0, ?_⟩
  · show f = 0
    exact Subtype.ext (LinearMap.ext fun v => hf v Submodule.mem_top)
  · ext x
    simp only [Set.mem_singleton_iff, sub_zero, Submodule.mem_bot, Set.ofPred_eq_eq_singleton]

/-- `v ↦ B(v, ·)` into the Tate dual of the plane. -/
def hypToDual : DPlane k →ₗ[k] Module.TateDual k (DPlane k) :=
  (hypB k).codRestrict (Module.topDual k (DPlane k)) fun v =>
    show IsOpen (LinearMap.ker (hypB k v) : Set (DPlane k)) from isOpen_discrete _

/-- `φ ↦ (φ f, φ e)`. -/
def hypOfDual : Module.TateDual k (DPlane k) →ₗ[k] DPlane k :=
  LinearMap.prod
    ((LinearMap.applyₗ ((0, 1) : DPlane k)).comp (Module.topDual k (DPlane k)).subtype)
    ((LinearMap.applyₗ ((1, 0) : DPlane k)).comp (Module.topDual k (DPlane k)).subtype)

/-- The isomorphism `k² ≃ (k²)*` induced by the split form. -/
def hypDualEquiv : DPlane k ≃L[k] Module.TateDual k (DPlane k) :=
  ⟨LinearEquiv.ofLinearMap (hypToDual k) (hypOfDual k)
    (LinearMap.ext fun φ => DFunLike.ext _ _ fun w => by
      obtain ⟨a, b⟩ := w
      show φ (0, 1) * b + φ (1, 0) * a = φ (a, b)
      have h : ((a, b) : DPlane k) = a • (1, 0) + b • (0, 1) := by
        ext <;> simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero,
          zero_add]
      rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring)
    (LinearMap.ext fun x => by
      show ((hypB k x) (0, 1), (hypB k x) (1, 0)) = x
      ext <;> simp only [hypB_apply, mul_one, mul_zero, add_zero, zero_add]),
    continuous_of_discreteTopology, continuous_of_discreteTopology⟩

theorem hypB_isTateNondegenerate : (hypB k).IsTateNondegenerate :=
  ⟨continuous_pair_of_discrete _,
    hypDualEquiv k, fun _ _ => rfl⟩

/-- The axis `k e`. -/
abbrev Le : Submodule k (DPlane k) := Submodule.span k {((1 : k), (0 : k))}

/-- The axis `k f`. -/
abbrev Lf : Submodule k (DPlane k) := Submodule.span k {((0 : k), (1 : k))}

theorem mem_Le {x : DPlane k} : x ∈ Le k ↔ x.2 = 0 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; simp
  · intro h; exact ⟨x.1, by ext <;> simp [h]⟩

theorem mem_Lf {x : DPlane k} : x ∈ Lf k ↔ x.1 = 0 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; simp
  · intro h; exact ⟨x.2, by ext <;> simp [h]⟩

theorem orthogonal_Le : (hypB k).orthogonal (Le k) = Le k := by
  ext x
  rw [LinearMap.BilinForm.mem_orthogonal_iff, mem_Le]
  constructor
  · intro h
    have h' : hypB k ((1 : k), (0 : k)) x = 0 := h _ (Submodule.mem_span_singleton_self _)
    simpa using h'
  · intro hx n hn
    show hypB k n x = 0
    rw [hypB_apply, hx, (mem_Le k).1 hn]; ring

theorem orthogonal_Lf : (hypB k).orthogonal (Lf k) = Lf k := by
  ext x
  rw [LinearMap.BilinForm.mem_orthogonal_iff, mem_Lf]
  constructor
  · intro h
    have h' : hypB k ((0 : k), (1 : k)) x = 0 := h _ (Submodule.mem_span_singleton_self _)
    simpa using h'
  · intro hx n hn
    show hypB k n x = 0
    rw [hypB_apply, hx, (mem_Lf k).1 hn]; ring

theorem Le_inf_Lf : Le k ⊓ Lf k = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  exact Prod.ext ((mem_Lf k).1 hx.2) ((mem_Le k).1 hx.1)

/-- The split form is non-degenerate: `(k²)^⊥ = 0`. -/
theorem orthogonal_top_hyp : (hypB k).orthogonal ⊤ = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  have h1 : hypB k ((1 : k), (0 : k)) x = 0 :=
    LinearMap.BilinForm.mem_orthogonal_iff.1 hx _ Submodule.mem_top
  have h2 : hypB k ((0 : k), (1 : k)) x = 0 :=
    LinearMap.BilinForm.mem_orthogonal_iff.1 hx _ Submodule.mem_top
  simp only [hypB_apply, one_mul, zero_mul, add_zero, zero_add] at h1 h2
  exact (Submodule.mem_bot k).2 (Prod.ext h2 h1)

theorem mem_orthogonal_bot {V : Type u} [AddCommGroup V] [Module k V]
    (B : LinearMap.BilinForm k V) (x : V) : x ∈ B.orthogonal ⊥ :=
  LinearMap.BilinForm.mem_orthogonal_iff.2 fun n hn => by
    rw [(Submodule.mem_bot k).1 hn]; show B 0 x = 0; simp

/-- The line `k` with the discrete topology. -/
def DLine : Type u := k

instance : AddCommGroup (DLine k) := inferInstanceAs (AddCommGroup k)
instance : Module k (DLine k) := inferInstanceAs (Module k k)
instance : TopologicalSpace (DLine k) := ⊥
instance : DiscreteTopology (DLine k) := ⟨rfl⟩
instance : Module.Finite k (DLine k) := inferInstanceAs (Module.Finite k k)

/-- The form `B(x, y) = x y` on the line. -/
def lineB : LinearMap.BilinForm k (DLine k) := LinearMap.mul k k

theorem lineB_apply (x y : DLine k) :
    lineB k x y = (show k from x) * (show k from y) := LinearMap.mul_apply' _ _

/-- The isomorphism `k ≃ k*` induced by `B(x, y) = x y`. -/
def lineDualEquiv : DLine k ≃L[k] Module.TateDual k (DLine k) :=
  ⟨LinearEquiv.ofLinearMap
    ((lineB k).codRestrict (Module.topDual k (DLine k)) fun v =>
      show IsOpen (LinearMap.ker (lineB k v) : Set (DLine k)) from isOpen_discrete _)
    ((LinearMap.applyₗ (show DLine k from (1 : k))).comp (Module.topDual k (DLine k)).subtype)
    (LinearMap.ext fun φ => DFunLike.ext _ _ fun w => by
      show φ (show DLine k from (1 : k)) * (show k from w) = φ w
      have h : φ w = (show k from w) • φ (show DLine k from (1 : k)) := by
        rw [← map_smul]; congr 1; exact (mul_one (show k from w)).symm
      rw [h, smul_eq_mul, mul_comm])
    (LinearMap.ext fun x => mul_one (show k from x)),
    continuous_of_discreteTopology, continuous_of_discreteTopology⟩

variable [Invertible (2 : k)]

/-- The split form as a Tate orthogonal form on the discrete plane. -/
abbrev hypQ : TateOrthogonalForm k (DPlane k) :=
  ⟨hypB k, ⟨fun x y => by simp only [hypB_apply]; ring⟩, hypB_isTateNondegenerate k⟩

/-- `B(x, y) = x y` as a Tate orthogonal form on the discrete line. -/
abbrev lineQ : TateOrthogonalForm k (DLine k) :=
  ⟨lineB k, ⟨fun x y => mul_comm (show k from x) (show k from y)⟩,
    ⟨continuous_pair_of_discrete _,
      lineDualEquiv k, fun _ _ => rfl⟩⟩

/-- The transversal triple `(k²; k e, k f)`. -/
abbrev Ttr : Module.TateLagrangianTriple k (DPlane k) where
  form := hypQ k
  plus := Le k
  minus := Lf k
  isLagrangianLattice_plus := ⟨isTateLattice_of_finite k _, orthogonal_Le k⟩
  isLagrangian_minus := orthogonal_Lf k
  isDLattice_minus := isDLattice_of_finite k _

/-- The coincident triple `(k²; k e, k e)`. -/
abbrev Tco : Module.TateLagrangianTriple k (DPlane k) where
  form := hypQ k
  plus := Le k
  minus := Le k
  isLagrangianLattice_plus := ⟨isTateLattice_of_finite k _, orthogonal_Le k⟩
  isLagrangian_minus := orthogonal_Le k
  isDLattice_minus := isDLattice_of_finite k _

/-- `2` is invertible in `ℚ`. -/
instance invertibleTwoRat : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero

/-- The split hyperbolic plane `(ℚ²; ℚ e, ℚ f)`, `B((a, b), (c, d)) = a d + b c`, discrete, with its
two transversal axes: a Tate Lagrangian triple over `ℚ` (BD 4.2.13 with `V` finite-dimensional).
-/
def TtrRat : Module.TateLagrangianTriple ℚ (DPlane ℚ) := Ttr ℚ

/-- `L₊ = 0` never occurs: `0` is an isotropic c-lattice but `0^⊥ = k² ≠ 0`. -/
theorem not_exists_plus_bot : ¬ ∃ T : Module.TateLagrangianTriple k (DPlane k), T.plus = ⊥ := by
  rintro ⟨T, hT⟩
  have h : T.form.form.orthogonal T.plus = T.plus := T.isLagrangianLattice_plus.2
  rw [hT] at h
  have h1 := mem_orthogonal_bot k T.form.form ((1 : k), (0 : k))
  rw [h, Submodule.mem_bot] at h1
  simp at h1

/-- `L₋ = 0` never occurs: `0` is an isotropic d-lattice but not Lagrangian. -/
theorem not_exists_minus_bot : ¬ ∃ T : Module.TateLagrangianTriple k (DPlane k), T.minus = ⊥ := by
  rintro ⟨T, hT⟩
  have h : T.form.form.orthogonal T.minus = T.minus := T.isLagrangian_minus
  rw [hT] at h
  have h1 := mem_orthogonal_bot k T.form.form ((1 : k), (0 : k))
  rw [h, Submodule.mem_bot] at h1
  simp at h1

/-- The transversal triple over `R = k`. -/
abbrev TOtr (Lm : Submodule k (DPlane k)) (hm : (hypB k).orthogonal Lm = Lm)
    (hd : Lm.IsRelDLattice k) : Module.TateLagrangianTripleOver k (DPlane k) where
  form := hypB k
  isSymm := ⟨fun x y => by simp only [hypB_apply]; ring⟩
  continuous := continuous_pair_of_discrete _
  existsUnique φ _ := by
    refine ⟨(φ (0, 1), φ (1, 0)), fun w => ?_, fun v hv => ?_⟩
    · obtain ⟨a, b⟩ := w
      show φ (0, 1) * b + φ (1, 0) * a = φ (a, b)
      have h : ((a, b) : DPlane k) = a • (1, 0) + b • (0, 1) := by
        ext <;> simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero,
          zero_add]
      rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    · have h1 := hv ((0 : k), (1 : k))
      have h2 := hv ((1 : k), (0 : k))
      simp only [hypB_apply, mul_one, mul_zero, add_zero, zero_add] at h1 h2
      exact Prod.ext h1 h2
  exists_orthogonal_le U _ := ⟨⊤, isRelCLattice_of_finite k ⊤, by
    rw [orthogonal_top_hyp]; exact bot_le⟩
  plus := Le k
  minus := Lm
  isRelCLattice_plus := isRelCLattice_of_finite k _
  orthogonal_plus := orthogonal_Le k
  isRelDLattice_minus := hd
  orthogonal_minus := hm

omit [Invertible (2 : k)] in
theorem isRelDLattice_Lf : (Lf k).IsRelDLattice k :=
  ⟨Le k, isRelCLattice_of_finite k _, by rw [inf_comm]; exact Le_inf_Lf k, inferInstance,
    inferInstance⟩

omit [Invertible (2 : k)] in
theorem isRelDLattice_Le : (Le k).IsRelDLattice k :=
  ⟨Lf k, isRelCLattice_of_finite k _, Le_inf_Lf k, inferInstance, inferInstance⟩

/-- The split hyperbolic plane `(ℚ²; ℚ e, ℚ f)` as a Tate Lagrangian triple over `R = ℚ` (BD 4.2.14
with `V` discrete and finite free): `L₊ = ℚ e` a c-lattice, `L₋ = ℚ f` a d-lattice. -/
def TOtrRat : Module.TateLagrangianTripleOver ℚ (DPlane ℚ) :=
  TOtr ℚ (Lf ℚ) (orthogonal_Lf ℚ) (isRelDLattice_Lf ℚ)

/-- `Λ = 0` is admissible for the transversal triple over `k`. -/
theorem isAdmissible_bot :
    (TOtr k (Lf k) (orthogonal_Lf k) (isRelDLattice_Lf k)).IsAdmissible ⊥ :=
  ⟨bot_le, isRelCLattice_of_finite k ⊥, bot_inf_eq _, inferInstance⟩

/-- `Λ = L₊` is not admissible for the coincident triple (`Λ ∩ L₋ = k e ≠ 0`). -/
theorem not_isAdmissible_plus_coincident :
    ¬ (TOtr k (Le k) (orthogonal_Le k) (isRelDLattice_Le k)).IsAdmissible (Le k) := by
  rintro ⟨-, -, h, -⟩
  have h' : Le k ⊓ Le k = ⊥ := h
  rw [inf_idem] at h'
  have h1 : ((1 : k), (0 : k)) ∈ Le k := Submodule.mem_span_singleton_self _
  rw [h', Submodule.mem_bot] at h1
  simp at h1

/-- Over `R = k`, `L₋ = 0` never occurs on the discrete plane: `0^⊥ = k² ≠ 0`, so `0` is not
Lagrangian. -/
theorem not_exists_over_minus_bot :
    ¬ ∃ T : Module.TateLagrangianTripleOver k (DPlane k), T.minus = ⊥ := by
  rintro ⟨T, hT⟩
  have h := T.orthogonal_minus
  rw [hT] at h
  have h1 := mem_orthogonal_bot k T.form ((1 : k), (0 : k))
  rw [h, Submodule.mem_bot] at h1
  simp at h1

/-- Over `R = k`, the zero form never occurs on the discrete plane: the functional `(a, b) ↦ a`
has open kernel but is not `(v, ·)` for any `v`. -/
theorem not_exists_over_form_zero :
    ¬ ∃ T : Module.TateLagrangianTripleOver k (DPlane k), T.form = 0 := by
  rintro ⟨T, hT⟩
  obtain ⟨v, hv, -⟩ := T.existsUnique (LinearMap.fst k k k) (isOpen_discrete _)
  have h := hv ((1 : k), (0 : k))
  rw [hT] at h
  simp at h

/-- `ρ(x, y) = !![0, 2x; y, 0]`. -/
def rhoLin : DPlane k →ₗ[k] Matrix (Fin 2) (Fin 2) k where
  toFun v := !![0, 2 * v.1; v.2, 0]
  map_add' v w := by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_add]
  map_smul' c v := by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_left_comm]

theorem rhoLin_sq (v : DPlane k) :
    rhoLin k v * rhoLin k v = algebraMap k _ ((Ttr k).quadraticForm v) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rhoLin, Matrix.mul_apply, Fin.sum_univ_two, Matrix.algebraMap_matrix_apply,
      LinearMap.BilinMap.toQuadraticMap_apply] <;> ring

/-- The representation `ρ : Cl(k², B) → M₂(k)`. -/
def rho : CliffordAlgebra (Ttr k).quadraticForm →ₐ[k] Matrix (Fin 2) (Fin 2) k :=
  CliffordAlgebra.lift _ ⟨rhoLin k, rhoLin_sq k⟩

theorem rho_ι (v : DPlane k) : rho k (ι _ v) = !![0, 2 * v.1; v.2, 0] :=
  CliffordAlgebra.lift_ι_apply _ _ _

/-- For the transversal triple `1 ∉ L₋ Cl + Cl L₊`: `Pf^* ≠ 0`, with even vacuum. -/
theorem one_not_mem_pfaffianRelations_transversal :
    (1 : CliffordAlgebra (Ttr k).quadraticForm) ∉ (Ttr k).pfaffianRelations := by
  intro h1
  have key : (Ttr k).pfaffianRelations ≤ LinearMap.ker
      ((Matrix.entryLinearMap k k (0 : Fin 2) (0 : Fin 2)).comp (rho k).toLinearMap) := by
    refine sup_le (Submodule.mul_le.2 ?_) (Submodule.mul_le.2 ?_)
    · rintro _ ⟨v, hv, rfl⟩ n -
      have hv' := (mem_Lf k).1 hv
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul,
        rho_ι, Matrix.entryLinearMap_apply, Matrix.mul_apply, Fin.sum_univ_two]
      simp [hv']
    · rintro m - _ ⟨v, hv, rfl⟩
      have hv' := (mem_Le k).1 hv
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul,
        rho_ι, Matrix.entryLinearMap_apply, Matrix.mul_apply, Fin.sum_univ_two]
      simp [hv']
  have := key h1
  simp at this

/-- For the coincident triple `1 = ½(e f + f e) ∈ L₋ Cl + Cl L₊`: the vacuum dies, `Pf^*` is odd. -/
theorem one_mem_pfaffianRelations_coincident :
    (1 : CliffordAlgebra (Tco k).quadraticForm) ∈ (Tco k).pfaffianRelations := by
  have hpol : QuadraticMap.polar (Tco k).quadraticForm ((1 : k), (0 : k)) ((0 : k), (1 : k)) =
      2 := by
    simp [QuadraticMap.polar, LinearMap.BilinMap.toQuadraticMap_apply]; norm_num
  have h1 : (1 : CliffordAlgebra (Tco k).quadraticForm) =
      ⅟(2 : k) • (ι _ ((1 : k), (0 : k)) * ι _ ((0 : k), (1 : k)) +
        ι _ ((0 : k), (1 : k)) * ι _ ((1 : k), (0 : k))) := by
    rw [ι_mul_ι_add_swap, hpol, Algebra.smul_def, ← map_mul, invOf_mul_self, map_one]
  rw [h1]
  exact Submodule.smul_mem _ _ (add_mem
    (Submodule.mem_sup_left (Submodule.mul_mem_mul
      (Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self _)) Submodule.mem_top))
    (Submodule.mem_sup_right (Submodule.mul_mem_mul Submodule.mem_top
      (Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self _)))))

/-- `det(V; L₊, L₋)` of any Tate triple on the discrete plane is a line. -/
theorem finrank_det (T : Module.TateLagrangianTriple k (DPlane k)) : finrank k T.Det = 1 := by
  rw [Module.finrank_tensorProduct, Subspace.dual_finrank_eq, exteriorPower.finrank_eq,
    exteriorPower.finrank_eq, Nat.choose_self, Nat.choose_self]

/-- The map (179) at `Λ = 0` sends the vacuum to the non-zero vacuum of `Pf^*`. -/
theorem subquotientPfaffianDualMap_one_ne_zero :
    (Ttr k).subquotientPfaffianDualMap ⊥ (Submodule.Quotient.mk 1) ≠ 0 := by
  change Submodule.Quotient.mk (CliffordAlgebra.map
    ⟨((Ttr k).form.form.orthogonal ⊥).subtype, fun _ => rfl⟩ 1) ≠ (0 : (Ttr k).PfaffianDual)
  rw [map_one, ne_eq, Submodule.Quotient.mk_eq_zero]
  exact one_not_mem_pfaffianRelations_transversal k

/-- In `Pf(Ṽ)^*` at `Λ = 0`, the generator `f ∈ L₋ ∩ Λ^⊥` acts by zero on the vacuum. -/
theorem subquotientPfaffianRelations_minus :
    Submodule.mkQ ((Ttr k).subquotientPfaffianRelations ⊥)
      (ι _ ⟨((0 : k), (1 : k)), mem_orthogonal_bot k _ _⟩) = 0 := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have h := Submodule.mul_mem_mul
    (Submodule.mem_map_of_mem (f := ι ((Ttr k).subquotientQuadraticForm ⊥))
    (Submodule.mem_comap.2 (Submodule.mem_span_singleton_self ((0 : k), (1 : k)) :
      ((0 : k), (1 : k)) ∈ Lf k) : (⟨((0 : k), (1 : k)), mem_orthogonal_bot k _ _⟩ :
        (Ttr k).form.form.orthogonal ⊥) ∈ (Ttr k).minus.comap
          ((Ttr k).form.form.orthogonal ⊥).subtype))
    (Submodule.mem_top : (1 : CliffordAlgebra ((Ttr k).subquotientQuadraticForm ⊥)) ∈ ⊤)
  rw [mul_one] at h
  exact Submodule.mem_sup_left h

/-- The vacuum `[1]` of `Pf^*` of the transversal triple is even and non-zero. -/
theorem mk_one_mem_pfaffianDualGrading_zero_transversal :
    Submodule.Quotient.mk (1 : CliffordAlgebra (Ttr k).quadraticForm) ∈
      (Ttr k).pfaffianDualGrading 0 ∧
    (Submodule.Quotient.mk 1 : (Ttr k).PfaffianDual) ≠ 0 := by
  refine ⟨Submodule.mem_map_of_mem (Submodule.one_le.1 (one_le_evenOdd_zero _)), ?_⟩
  rw [ne_eq, Submodule.Quotient.mk_eq_zero]
  exact one_not_mem_pfaffianRelations_transversal k

/-- For the coincident triple `f ∉ L₋ Cl + Cl L₊`: the `(1, 0)`-entry of `ρ` kills the relations,
and `ρ(f)₁₀ = 1`. -/
theorem ι_f_not_mem_pfaffianRelations_coincident :
    ι _ ((0 : k), (1 : k)) ∉ (Tco k).pfaffianRelations := by
  intro h1
  let ρ : CliffordAlgebra (Tco k).quadraticForm →ₐ[k] Matrix (Fin 2) (Fin 2) k := rho k
  have hρ : ∀ v : DPlane k, ρ (ι _ v) = !![0, 2 * v.1; v.2, 0] := rho_ι k
  have key : (Tco k).pfaffianRelations ≤ LinearMap.ker
      ((Matrix.entryLinearMap k k (1 : Fin 2) (0 : Fin 2)).comp ρ.toLinearMap) := by
    refine sup_le (Submodule.mul_le.2 ?_) (Submodule.mul_le.2 ?_)
    · rintro _ ⟨v, hv, rfl⟩ n -
      have hv' := (mem_Le k).1 hv
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul,
        hρ, Matrix.entryLinearMap_apply, Matrix.mul_apply, Fin.sum_univ_two]
      simp [hv']
    · rintro m - _ ⟨v, hv, rfl⟩
      have hv' := (mem_Le k).1 hv
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul,
        hρ, Matrix.entryLinearMap_apply, Matrix.mul_apply, Fin.sum_univ_two]
      simp [hv']
  have := key h1
  simp [hρ] at this

/-- The class of `f` is odd and non-zero in `Pf^*` of the coincident triple. -/
theorem mk_ι_f_mem_pfaffianDualGrading_one_coincident :
    Submodule.Quotient.mk (ι _ ((0 : k), (1 : k))) ∈ (Tco k).pfaffianDualGrading 1 ∧
    (Submodule.Quotient.mk (ι _ ((0 : k), (1 : k))) : (Tco k).PfaffianDual) ≠ 0 := by
  refine ⟨Submodule.mem_map_of_mem (ι_mem_evenOdd_one _ _), ?_⟩
  rw [ne_eq, Submodule.Quotient.mk_eq_zero]
  exact ι_f_not_mem_pfaffianRelations_coincident k

/-- `Pf^*` of the coincident triple `(k²; k e, k e)` is odd: its even piece is `0` (`1` and
`e f` both lie in the relations, and `ι m₁ ι m₂ ∈ k + e Cl`). -/
theorem pfaffianDualGrading_zero_coincident : (Tco k).pfaffianDualGrading 0 = ⊥ := by
  rw [eq_bot_iff, Module.TateLagrangianTriple.pfaffianDualGrading, Submodule.map_le_iff_le_comap,
    Submodule.comap_bot, Submodule.ker_mkQ]
  set Q := (Tco k).quadraticForm
  set e : DPlane k := ((1 : k), (0 : k))
  set f : DPlane k := ((0 : k), (1 : k))
  have he : ∀ y, ι Q e * y ∈ (Tco k).pfaffianRelations := fun y =>
    Submodule.mem_sup_left (Submodule.mul_mem_mul
      (Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self _)) Submodule.mem_top)
  have hff : ι Q f * ι Q f = 0 := by
    rw [ι_sq_scalar]
    simp [Q, f, LinearMap.BilinMap.toQuadraticMap_apply]
  have hfe : ι Q f * ι Q e = algebraMap k _ 2 - ι Q e * ι Q f := by
    refine eq_sub_of_add_eq ?_
    rw [ι_mul_ι_add_swap]
    congr 1
    simp [Q, e, f, QuadraticMap.polar, LinearMap.BilinMap.toQuadraticMap_apply]; norm_num
  have hv : ∀ m : DPlane k, ι Q m = m.1 • ι Q e + m.2 • ι Q f := fun m => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp [e, f]
  intro x hx
  induction x, hx using evenOdd_induction with
  | range_ι_pow v h =>
    obtain ⟨r, rfl⟩ := Submodule.mem_one.1 (by simpa using h)
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (one_mem_pfaffianRelations_coincident k)
  | add x y _ _ hx hy => exact add_mem hx hy
  | ι_mul_ι_mul m₁ m₂ x _ hx =>
    have e1 : ι Q m₁ * ι Q m₂ * x =
        m₁.1 • (ι Q e * (ι Q m₂ * x)) + m₁.2 • (ι Q f * ι Q m₂ * x) := by
      rw [hv m₁, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
        smul_mul_assoc, mul_assoc]
    have e2 : ι Q f * ι Q m₂ * x =
        (m₂.1 * 2) • x - m₂.1 • (ι Q e * (ι Q f * x)) := by
      rw [hv m₂, mul_add, mul_smul_comm, mul_smul_comm, hff, smul_zero, add_zero, hfe,
        smul_mul_assoc, sub_mul, ← Algebra.smul_def, mul_assoc, smul_sub, mul_smul]
    rw [e1, e2]
    exact add_mem (Submodule.smul_mem _ _ (he _)) (Submodule.smul_mem _ _
      (sub_mem (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ (he _))))

end Plane

section Det
variable {k : Type u} [Field k] [Invertible (2 : k)] {V : Type u} [AddCommGroup V] [Module k V]
  [TopologicalSpace V] [IsTopologicalAddGroup V]

/-- At `Λ = 0` the inclusion of complexes (164) is a quasi-isomorphism: `H¹(Ṽ) → H¹(V)` is
bijective, for every Tate triple. -/
theorem subquotientH1Map_bijective_bot (T : Module.TateLagrangianTriple k V) :
    Function.Bijective (T.subquotientH1Map ⊥) := by
  refine ⟨fun x y h => ?_, fun y => ?_⟩
  · obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [Module.TateLagrangianTriple.subquotientH1Map, Submodule.mapQ_apply, Submodule.mapQ_apply,
      Submodule.Quotient.eq] at h
    rw [Submodule.Quotient.eq]
    exact h
  · obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨Submodule.Quotient.mk ⟨v, mem_orthogonal_bot k _ v⟩, by
      rw [Module.TateLagrangianTriple.subquotientH1Map, Submodule.mapQ_apply]; rfl⟩

end Det

theorem finrank_top_exterior_self {k : Type u} [Field k] (M : Type u) [AddCommGroup M]
    [Module k M] [FiniteDimensional k M] : finrank k (⋀[k]^(finrank k M) M) = 1 := by
  simp [exteriorPower.finrank_eq]

theorem topExteriorPower_surjective' {k : Type u} [Field k] {M N : Type u} [AddCommGroup M]
    [Module k M] [FiniteDimensional k M] [AddCommGroup N] [Module k N] [FiniteDimensional k N]
    (e : M ≃ₗ[k] N) : Function.Surjective e.topExteriorPower := by
  have := Module.finite_of_finrank_eq_succ (finrank_top_exterior_self (k := k) M)
  have := Module.finite_of_finrank_eq_succ (finrank_top_exterior_self (k := k) N)
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_top_exterior_self, finrank_top_exterior_self])).1 ?_
  unfold LinearEquiv.topExteriorPower
  rw [LinearMap.coe_comp]
  exact (LinearEquiv.injective _).comp (exteriorPower.map_injective_field e.injective)

/-- On the coincident triple `(k²; k e, k e)`, where `H⁰ = k e` and `H¹ = k²/k e` are both lines,
the isomorphism `det(Ṽ) → det(V)` of `det : 𝒯 → 1I` at `Λ = 0` is injective (so non-zero). -/
theorem subquotientDetMap_injective_coincident (k : Type u) [Field k] [Invertible (2 : k)] :
    Function.Injective
      ((Tco k).subquotientDetMap ⊥ (subquotientH1Map_bijective_bot (Tco k))) := by
  unfold Module.TateLagrangianTriple.subquotientDetMap
  exact TensorProduct.map_injective_of_flat_flat _ _ (fun _ _ h => h)
    (LinearMap.dualMap_injective_of_surjective (topExteriorPower_surjective' _))

/-- `det` of multiplication by `2` on the line `ℚ` is multiplication by `2`. -/
theorem topExteriorPower_two :
    (LinearEquiv.smulOfNeZero ℚ ℚ 2 two_ne_zero).topExteriorPower
      (exteriorPower.ιMulti ℚ (finrank ℚ ℚ) fun _ => 1) =
      (2 : ℚ) • exteriorPower.ιMulti ℚ (finrank ℚ ℚ) fun _ => 1 := by
  apply Subtype.ext
  rw [LinearEquiv.topExteriorPower, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_ofEq_apply, exteriorPower.map_apply_ιMulti]
  have h : (⇑(LinearEquiv.smulOfNeZero ℚ ℚ 2 two_ne_zero).toLinearMap ∘ fun _ : Fin (finrank ℚ ℚ) =>
      (1 : ℚ)) = fun i => (fun _ => (2 : ℚ)) i • (fun _ => (1 : ℚ)) i := by
    funext i; simp
  rw [h, AlternatingMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Module.finrank_self, pow_one]

section OrthogonalGroup
variable (k : Type u) [Field k] [Invertible (2 : k)]

/-- The split plane is of even type (it has the Lagrangian c-lattice `k e`). -/
theorem isEvenType_hyp : (hypQ k).IsEvenType :=
  ⟨Le k, isTateLattice_of_finite k _, orthogonal_Le k⟩

/-- The line with `B(x, y) = x y` is not of even type (odd dimension), although `0` is an
isotropic c-lattice. -/
theorem not_isEvenType_line : ¬ (lineQ k).IsEvenType := by
  rintro ⟨L, -, hL⟩
  have hL' : (lineB k).orthogonal L = L := hL
  by_cases hb : L = ⊥
  · have h1 := mem_orthogonal_bot k (lineB k) (show DLine k from (1 : k))
    rw [← hb, hL', hb, Submodule.mem_bot] at h1
    exact (one_ne_zero : (1 : k) ≠ 0) h1
  · obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff L).1 hb
    have hx' : x ∈ (lineB k).orthogonal L := by rw [hL']; exact hx
    have hxx : (show k from x) * (show k from x) = 0 :=
      LinearMap.BilinForm.mem_orthogonal_iff.1 hx' x hx
    exact hx0 (mul_self_eq_zero.1 hxx)

/-- The swap `(a, b) ↦ (b, a)` of the discrete plane. -/
def swapCLE : DPlane k ≃L[k] DPlane k :=
  ⟨LinearEquiv.prodComm k k k, continuous_of_discreteTopology, continuous_of_discreteTopology⟩

omit [Invertible (2 : k)] in
@[simp]
theorem swapCLE_apply (x : DPlane k) : swapCLE k x = (x.2, x.1) := rfl

/-- The rescaling `(a, b) ↦ (2a, b)` of the discrete plane. -/
def scaleCLE : DPlane k ≃L[k] DPlane k :=
  ⟨LinearEquiv.prodCongr (LinearEquiv.smulOfNeZero k k 2 (Invertible.ne_zero 2))
    (LinearEquiv.refl k k), continuous_of_discreteTopology, continuous_of_discreteTopology⟩

/-- The swap preserves the split form: it lies in `O(V)`. -/
theorem swapCLE_mem : swapCLE k ∈ (hypQ k).orthogonalGroup := fun v w => by
  show hypB k (v.2, v.1) (w.2, w.1) = hypB k v w
  simp only [hypB_apply]; ring

/-- `(a, b) ↦ (2a, b)` is a topological automorphism not preserving the form: not in `O(V)`. -/
theorem scaleCLE_not_mem : scaleCLE k ∉ (hypQ k).orthogonalGroup := fun h => by
  have h1 := h ((1 : k), (0 : k)) ((0 : k), (1 : k))
  change hypB k ((2 : k) • (1 : k), (0 : k)) ((2 : k) • (0 : k), (1 : k)) =
      hypB k ((1 : k), (0 : k)) ((0 : k), (1 : k)) at h1
  simp only [hypB_apply, smul_eq_mul, mul_one, mul_zero, add_zero] at h1
  exact one_ne_zero (by linear_combination h1 : (1 : k) = 0)

theorem eq_Le_or_Lf (L : Submodule k (DPlane k)) (hL : (hypB k).orthogonal L = L) :
    L = Le k ∨ L = Lf k := by
  have hmem : ∀ x ∈ L, ∀ y ∈ L, hypB k x y = 0 := fun x hx y hy =>
    LinearMap.BilinForm.mem_orthogonal_iff.1 (by rw [hL]; exact hy) x hx
  by_cases hb : L = ⊥
  · exfalso
    have h1 := mem_orthogonal_bot k (hypB k) ((1 : k), (0 : k))
    rw [← hb, hL, hb, Submodule.mem_bot] at h1
    simp at h1
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff L).1 hb
  have hvv := hmem v hv v hv
  rw [hypB_apply] at hvv
  have h2 : v.1 * v.2 = 0 := by
    have h : (2 : k) * (v.1 * v.2) = 0 := by linear_combination hvv
    exact (mul_eq_zero.1 h).resolve_left (Invertible.ne_zero 2)
  rcases mul_eq_zero.1 h2 with h1 | h1
  · have hv2 : v.2 ≠ 0 := fun h => hv0 (Prod.ext h1 h)
    have hle : L ≤ Lf k := fun x hx => (mem_Lf k).2 (by
      have h := hmem v hv x hx
      rw [hypB_apply, h1, zero_mul, zero_add] at h
      exact (mul_eq_zero.1 h).resolve_left hv2)
    right
    refine le_antisymm hle ?_
    calc Lf k = (hypB k).orthogonal (Lf k) := (orthogonal_Lf k).symm
      _ ≤ (hypB k).orthogonal L := LinearMap.BilinForm.orthogonal_le hle
      _ = L := hL
  · have hv1 : v.1 ≠ 0 := fun h => hv0 (Prod.ext h h1)
    have hle : L ≤ Le k := fun x hx => (mem_Le k).2 (by
      have h := hmem v hv x hx
      rw [hypB_apply, h1, zero_mul, add_zero] at h
      exact (mul_eq_zero.1 h).resolve_left hv1)
    left
    refine le_antisymm hle ?_
    calc Le k = (hypB k).orthogonal (Le k) := (orthogonal_Le k).symm
      _ ≤ (hypB k).orthogonal L := LinearMap.BilinForm.orthogonal_le hle
      _ = L := hL

/-- `Lagr(k²)` for the split form has exactly two points, the axes (the Lagrangian Grassmannian
of a split quadratic plane). -/
theorem lagrangianLattices_hyp : (hypQ k).lagrangianLattices = {Le k, Lf k} := by
  ext L
  constructor
  · rintro ⟨-, hL⟩
    exact eq_Le_or_Lf k L hL
  · rintro (rfl | rfl)
    exacts [⟨isTateLattice_of_finite k _, orthogonal_Le k⟩,
      ⟨isTateLattice_of_finite k _, orthogonal_Lf k⟩]

/-- The piece of the colimit at `Λ = 0` is all of `Lagr(V)`. -/
theorem lagrangianLatticesAt_bot :
    (hypQ k).lagrangianLatticesAt ⊥ = (hypQ k).lagrangianLattices :=
  Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, bot_le⟩⟩

/-- The piece of the colimit at the non-zero isotropic `Λ = k e` is the single point `k e`: the
other axis `k f` of `Lagr(k²)` does not contain `Λ`. -/
theorem lagrangianLatticesAt_Le : (hypQ k).lagrangianLatticesAt (Le k) = {Le k} := by
  have hLe : Le k ∈ (hypQ k).lagrangianLattices := by
    rw [lagrangianLattices_hyp]; exact Or.inl rfl
  ext L
  constructor
  · rintro ⟨hL, hle⟩
    have hL' : L ∈ (hypQ k).lagrangianLattices := hL
    rw [lagrangianLattices_hyp] at hL'
    rcases hL' with rfl | rfl
    · rfl
    · exfalso
      have he : ((1 : k), (0 : k)) ∈ Le k := (mem_Le k).2 rfl
      have h : ((1 : k), (0 : k)) ∈ Le k ⊓ Lf k := ⟨he, hle he⟩
      rw [Le_inf_Lf] at h
      exact one_ne_zero (congrArg Prod.fst ((Submodule.mem_bot k).1 h))
  · rintro rfl
    exact ⟨hLe, le_rfl⟩

/-- `ē = (1, 0)` in `Λ^⊥/Λ` at `Λ = 0`. -/
abbrev eBar : (hypQ k).SubquotientSpace ⊥ :=
  Submodule.Quotient.mk ⟨((1 : k), (0 : k)), mem_orthogonal_bot k _ _⟩

/-- `f̄ = (0, 1)` in `Λ^⊥/Λ` at `Λ = 0`. -/
abbrev fBar : (hypQ k).SubquotientSpace ⊥ :=
  Submodule.Quotient.mk ⟨((0 : k), (1 : k)), mem_orthogonal_bot k _ _⟩

/-- At `Λ = 0` the form induced on `Λ^⊥/Λ = k²` is the split form: `(ē, f̄) = 1`. -/
theorem subquotientForm_bot_hyp : (hypQ k).subquotientForm ⊥ (eBar k) (fBar k) = 1 := by
  show hypB k ((1 : k), (0 : k)) ((0 : k), (1 : k)) = 1
  simp

/-- `k ⊗ (Λ^⊥/Λ)` itself (at `Λ = 0`) is a direct summand but not a `k`-point of
`Lagr(Λ^⊥/Λ)`: it is not isotropic, `(1 ⊗ f̄, 1 ⊗ ē) = 1`. -/
theorem top_not_mem_subquotientLagrangianPoints :
    ⊤ ∉ (hypQ k).subquotientLagrangianPoints ⊥ (CommAlgCat.of k k) := by
  rintro ⟨h, -⟩
  have hx : (1 : CommAlgCat.of k k) ⊗ₜ[k] eBar k ∈
      (((hypQ k).subquotientForm ⊥).baseChange (CommAlgCat.of k k)).orthogonal ⊤ := by
    rw [h]; exact Submodule.mem_top
  have h0 : ((hypQ k).subquotientForm ⊥).baseChange (CommAlgCat.of k k)
      ((1 : CommAlgCat.of k k) ⊗ₜ[k] fBar k) ((1 : CommAlgCat.of k k) ⊗ₜ[k] eBar k) = 0 :=
    LinearMap.BilinForm.mem_orthogonal_iff.1 hx _ Submodule.mem_top
  rw [LinearMap.BilinForm.baseChange_tmul] at h0
  have h1 : (hypQ k).subquotientForm ⊥ (fBar k) (eBar k) = 1 := by
    show hypB k ((0 : k), (1 : k)) ((1 : k), (0 : k)) = 1
    simp
  rw [h1, one_smul, mul_one] at h0
  exact one_ne_zero h0

/-- `k ⊗ (Λ^⊥/Λ)` (at `Λ = 0`) is spanned by `1 ⊗ ē` and `1 ⊗ f̄`. -/
theorem exists_eq_tmul_eBar_fBar (x : CommAlgCat.of k k ⊗[k] (hypQ k).SubquotientSpace ⊥) :
    ∃ a b : CommAlgCat.of k k, x = a • ((1 : CommAlgCat.of k k) ⊗ₜ[k] eBar k) +
      b • ((1 : CommAlgCat.of k k) ⊗ₜ[k] fBar k) := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | tmul r m =>
    obtain ⟨⟨⟨p, q⟩, hm⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    refine ⟨p • r, q • r, ?_⟩
    have hm' : (Submodule.Quotient.mk ⟨(p, q), hm⟩ : (hypQ k).SubquotientSpace ⊥) =
        p • eBar k + q • fBar k := by
      rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
        ← Submodule.Quotient.mk_add]
      congr 1
      ext <;> simp
    rw [hm', tmul_add, tmul_smul, tmul_smul]
    simp only [smul_tmul', smul_eq_mul, mul_one]
  | add x y hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    exact ⟨a + c, b + d, by rw [add_smul, add_smul]; abel⟩

/-- A `k`-point of `Lagr(Λ^⊥/Λ)` (at `Λ = 0`): the line `k (1 ⊗ ē)`, equal to its orthogonal, with
complement `k (1 ⊗ f̄)`. -/
theorem span_eBar_mem_subquotientLagrangianPoints :
    Submodule.span (CommAlgCat.of k k) {(1 : CommAlgCat.of k k) ⊗ₜ[k] eBar k} ∈
      (hypQ k).subquotientLagrangianPoints ⊥ (CommAlgCat.of k k) := by
  set B := ((hypQ k).subquotientForm ⊥).baseChange (CommAlgCat.of k k)
  set u := (1 : CommAlgCat.of k k) ⊗ₜ[k] eBar k
  set w := (1 : CommAlgCat.of k k) ⊗ₜ[k] fBar k
  have huu : B u u = 0 := by
    rw [LinearMap.BilinForm.baseChange_tmul]
    have : (hypQ k).subquotientForm ⊥ (eBar k) (eBar k) = 0 := by
      show hypB k ((1 : k), (0 : k)) ((1 : k), (0 : k)) = 0
      simp
    rw [this, zero_smul]
  have huw : B u w = 1 := by
    rw [LinearMap.BilinForm.baseChange_tmul]
    rw [subquotientForm_bot_hyp, one_smul, mul_one]
  have hwu : B w u = 1 := by
    rw [LinearMap.BilinForm.baseChange_tmul]
    have : (hypQ k).subquotientForm ⊥ (fBar k) (eBar k) = 1 := by
      show hypB k ((0 : k), (1 : k)) ((1 : k), (0 : k)) = 1
      simp
    rw [this, one_smul, mul_one]
  have hww : B w w = 0 := by
    rw [LinearMap.BilinForm.baseChange_tmul]
    have : (hypQ k).subquotientForm ⊥ (fBar k) (fBar k) = 0 := by
      show hypB k ((0 : k), (1 : k)) ((0 : k), (1 : k)) = 0
      simp
    rw [this, zero_smul]
  refine ⟨le_antisymm (fun x hx => ?_) (fun x hx => ?_),
    Submodule.span (CommAlgCat.of k k) {w}, ?_⟩
  · obtain ⟨a, b, rfl⟩ := exists_eq_tmul_eBar_fBar k x
    have h0 : B u (a • u + b • w) = 0 :=
      LinearMap.BilinForm.mem_orthogonal_iff.1 hx u (Submodule.mem_span_singleton_self u)
    rw [map_add, map_smul, map_smul, huu, huw, smul_zero, zero_add, smul_eq_mul, mul_one] at h0
    rw [h0, zero_smul, add_zero]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
  · refine LinearMap.BilinForm.mem_orthogonal_iff.2 fun y hy => ?_
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hx
    show B (a • u) (b • u) = 0
    rw [map_smul, map_smul, LinearMap.smul_apply, huu, smul_zero, smul_zero]
  · refine ⟨Submodule.disjoint_def.2 fun x hx hx' => ?_, codisjoint_iff.2 (eq_top_iff.2
      fun x _ => ?_)⟩
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hx'
      have h := congrArg (B w) hb
      rw [map_smul, map_smul, hww, hwu, smul_zero, smul_eq_mul, mul_one] at h
      rw [← h, zero_smul]
    · obtain ⟨a, b, rfl⟩ := exists_eq_tmul_eBar_fBar k x
      exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u))
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w))

/-- `Cl(k², B)`. -/
abbrev Clh : Type u := CliffordAlgebra (LinearMap.BilinMap.toQuadraticMap (hypQ k).form)

/-- The scalars `(1, c)`, `c ∈ k^×`, lie in `Õ(V)` (the central `k^×`). -/
theorem one_smul_mem_centralExtension :
    ((1 : (hypQ k).orthogonalGroup),
      LinearEquiv.smulOfNeZero k (Clh k) 2 (Invertible.ne_zero (2 : k)))
      ∈ (hypQ k).centralExtension (Clh k) := fun v m => by
  show (2 : k) • (ι (LinearMap.BilinMap.toQuadraticMap (hypQ k).form) v • m) =
    ι (LinearMap.BilinMap.toQuadraticMap (hypQ k).form) v • ((2 : k) • m)
  rw [smul_comm]

/-- `(swap, id) ∉ Õ(V)`: `id(e · 1) = e ≠ f = swap(e) · id(1)`. -/
theorem swap_one_not_mem_centralExtension :
    ((⟨swapCLE k, swapCLE_mem k⟩ : (hypQ k).orthogonalGroup), (1 : Clh k ≃ₗ[k] Clh k)) ∉
      (hypQ k).centralExtension (Clh k) := fun h => by
  have h1 : ι _ ((1 : k), (0 : k)) * (1 : Clh k) = ι _ ((0 : k), (1 : k)) * 1 :=
    h ((1 : k), (0 : k)) 1
  rw [mul_one, mul_one] at h1
  have hr : ∀ v : DPlane k, rho k (ι (LinearMap.BilinMap.toQuadraticMap (hypB k)) v) =
      !![0, 2 * v.1; v.2, 0] := rho_ι k
  have h2 : (2 : k) = 0 := by
    simpa [hr] using congrArg (fun x => rho k x 0 1) h1
  exact Invertible.ne_zero (2 : k) h2

end OrthogonalGroup

namespace CharTwo

noncomputable section

section Pfaffian
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
  {Q : QuadraticForm k V}

/-- The relations `L₋ · Cl(V) + Cl(V) · L₊`. -/
def rel (Q : QuadraticForm k V) (Lp Lm : Submodule k V) : Submodule k (CliffordAlgebra Q) :=
  Lm.map (ι Q) * ⊤ ⊔ ⊤ * Lp.map (ι Q)

theorem ι_mul_mem_rel {Lp Lm : Submodule k V} {l : V} (hl : l ∈ Lm) (x : CliffordAlgebra Q) :
    ι Q l * x ∈ rel Q Lp Lm :=
  Submodule.mem_sup_left (Submodule.mul_mem_mul (Submodule.mem_map_of_mem hl) Submodule.mem_top)

theorem mul_ι_mem_rel {Lp Lm : Submodule k V} {l : V} (hl : l ∈ Lp) (x : CliffordAlgebra Q) :
    x * ι Q l ∈ rel Q Lp Lm :=
  Submodule.mem_sup_right (Submodule.mul_mem_mul Submodule.mem_top (Submodule.mem_map_of_mem hl))

theorem rel_le {Lp Lm : Submodule k V} (S : Submodule k (CliffordAlgebra Q))
    (hm : ∀ l ∈ Lm, ∀ x, ι Q l * x ∈ S) (hp : ∀ l ∈ Lp, ∀ x, x * ι Q l ∈ S) :
    rel Q Lp Lm ≤ S := by
  refine sup_le (Submodule.mul_le.2 ?_) (Submodule.mul_le.2 ?_)
  · rintro _ ⟨l, hl, rfl⟩ x -
    exact hm l hl x
  · rintro x - _ ⟨l, hl, rfl⟩
    exact hp l hl x

theorem mul_mem_top_mul {A : Type*} [Ring A] [Algebra k A] {N : Submodule k A} (x : A) {c : A}
    (hc : c ∈ ⊤ * N) : x * c ∈ ⊤ * N := by
  have h := Submodule.mul_mem_mul (Submodule.mem_top (x := x)) hc
  rw [← mul_assoc] at h
  exact (mul_le_mul' (le_top : (⊤ * ⊤ : Submodule k A) ≤ ⊤) le_rfl : ⊤ * ⊤ * N ≤ ⊤ * N) h

theorem mul_mem_mul_top {A : Type*} [Ring A] [Algebra k A] {N : Submodule k A} (x : A) {c : A}
    (hc : c ∈ N * ⊤) : c * x ∈ N * ⊤ := by
  have h := Submodule.mul_mem_mul hc (Submodule.mem_top (x := x))
  rw [mul_assoc] at h
  exact (mul_le_mul' le_rfl (le_top : (⊤ * ⊤ : Submodule k A) ≤ ⊤) : N * (⊤ * ⊤) ≤ N * ⊤) h

theorem polar_eq_zero_of_isotropic {W : Submodule k V} (hW : ∀ x ∈ W, Q x = 0) {x y : V}
    (hx : x ∈ W) (hy : y ∈ W) : QuadraticMap.polar Q x y = 0 := by
  rw [QuadraticMap.polar, hW _ (W.add_mem hx hy), hW x hx, hW y hy, sub_zero, sub_zero]

theorem mem_of_polar {L : Submodule k V} (hL : Q.IsLagrangian L) {x : V}
    (h : ∀ y ∈ L, QuadraticMap.polar Q y x = 0) : x ∈ L := by
  rw [← hL.2]
  exact LinearMap.BilinForm.mem_orthogonal_iff.2 fun y hy => h y hy

/-- The subalgebra of `Cl(V)` generated by `ι(L)`. -/
abbrev gen (Q : QuadraticForm k V) (L : Submodule k V) : Subalgebra k (CliffordAlgebra Q) :=
  Algebra.adjoin k (ι Q '' L)

theorem gen_commutator {L Lp : Submodule k V} {p : CliffordAlgebra Q} (hp : p ∈ gen Q L) :
    involute p ∈ gen Q L ∧ ∀ l ∈ Lp, ι Q l * p - involute p * ι Q l ∈ gen Q L := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    refine ⟨?_, fun l _ => ?_⟩
    · rw [involute_ι]
      exact neg_mem (Algebra.subset_adjoin ⟨a, ha, rfl⟩)
    · rw [involute_ι, neg_mul, sub_neg_eq_add, ι_mul_ι_add_swap]
      exact Subalgebra.algebraMap_mem _ _
  | algebraMap r =>
    refine ⟨by rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ _, fun l _ => ?_⟩
    rw [AlgHom.commutes, Algebra.commutes, sub_self]
    exact zero_mem _
  | add x y _ _ hx hy =>
    refine ⟨by rw [map_add]; exact add_mem hx.1 hy.1, fun l hl => ?_⟩
    rw [map_add, mul_add, add_mul, add_sub_add_comm]
    exact add_mem (hx.2 l hl) (hy.2 l hl)
  | mul x y _ hy' hx hy =>
    refine ⟨by rw [map_mul]; exact mul_mem hx.1 hy.1, fun l hl => ?_⟩
    have e : ι Q l * (x * y) - involute (x * y) * ι Q l =
        (ι Q l * x - involute x * ι Q l) * y + involute x * (ι Q l * y - involute y * ι Q l) := by
      rw [map_mul]; noncomm_ring
    rw [e]
    exact add_mem (mul_mem (hx.2 l hl) hy') (mul_mem hx.1 (hy.2 l hl))

theorem gen_sub_algebraMap {Lm : Submodule k V} {x : CliffordAlgebra Q} (hx : x ∈ gen Q Lm) :
    ∃ r : k, x - algebraMap k _ r ∈ Lm.map (ι Q) * ⊤ := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    refine ⟨0, ?_⟩
    rw [map_zero, sub_zero, ← mul_one (ι Q a)]
    exact Submodule.mul_mem_mul (Submodule.mem_map_of_mem ha) Submodule.mem_top
  | algebraMap r => exact ⟨r, by rw [sub_self]; exact zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨r, hr⟩ := hx
    obtain ⟨s, hs⟩ := hy
    exact ⟨r + s, by rw [map_add, add_sub_add_comm]; exact add_mem hr hs⟩
  | mul x y _ _ hx hy =>
    obtain ⟨r, hr⟩ := hx
    obtain ⟨s, hs⟩ := hy
    refine ⟨r * s, ?_⟩
    have e : x * y - algebraMap k _ (r * s) =
        (x - algebraMap k _ r) * y + r • (y - algebraMap k _ s) := by
      rw [map_mul, Algebra.smul_def]; noncomm_ring
    rw [e]
    exact add_mem (mul_mem_mul_top _ hr) (Submodule.smul_mem _ _ hs)

section Transversal
variable {Lp Lm : Submodule k V} (hc : IsCompl Lm Lp)
include hc

theorem mem_gen_sup (x : CliffordAlgebra Q) :
    x ∈ Subalgebra.toSubmodule (gen Q Lm) ⊔ ⊤ * Lp.map (ι Q) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => exact Submodule.mem_sup_left (Subalgebra.algebraMap_mem _ r)
  | add x y hx hy => exact add_mem hx hy
  | ι_mul x m hx =>
    obtain ⟨p, hp, c, hc', rfl⟩ := Submodule.mem_sup.1 hx
    have hm : m ∈ Lm ⊔ Lp := hc.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨a, ha, l, hl, rfl⟩ := Submodule.mem_sup.1 hm
    have hp' : p ∈ gen Q Lm := (Subalgebra.mem_toSubmodule _).1 hp
    have hι : ι Q a ∈ gen Q Lm := Algebra.subset_adjoin ⟨a, ha, rfl⟩
    have hl' : ι Q l ∈ Lp.map (ι Q) := Submodule.mem_map_of_mem hl
    have e : ι Q (a + l) * (p + c) = ι Q a * p +
        (involute p * ι Q l + ι Q a * c + ι Q l * c) + (ι Q l * p - involute p * ι Q l) := by
      rw [map_add]; noncomm_ring
    rw [e]
    refine add_mem (add_mem (Submodule.mem_sup_left ((Subalgebra.mem_toSubmodule _).2
      (mul_mem hι hp'))) (Submodule.mem_sup_right ?_)) (Submodule.mem_sup_left
      ((Subalgebra.mem_toSubmodule _).2 ((gen_commutator (Lp := Lp) hp').2 l hl)))
    exact add_mem (add_mem (Submodule.mul_mem_mul Submodule.mem_top hl')
      (mul_mem_top_mul _ hc')) (mul_mem_top_mul _ hc')

theorem exists_sub_mem_rel (x : CliffordAlgebra Q) :
    ∃ r : k, x - algebraMap k _ r ∈ rel Q Lp Lm := by
  obtain ⟨p, hp, c, hc', rfl⟩ := Submodule.mem_sup.1 (mem_gen_sup hc x)
  obtain ⟨r, hr⟩ := gen_sub_algebraMap ((Subalgebra.mem_toSubmodule _).1 hp)
  refine ⟨r, ?_⟩
  rw [add_sub_right_comm]
  exact add_mem (Submodule.mem_sup_left hr) (Submodule.mem_sup_right hc')

omit hc in
/-- The dual functional of the Fock operator of `v`. -/
def fockDual (hc : IsCompl Lm Lp) : V →ₗ[k] Dual k Lm :=
  Q.polarBilin.compl₁₂ (Lp.projection Lm hc.symm) Lm.subtype

omit hc in
/-- The Fock operator `v ↦ π₋(v) ∧ · + ι_{(π₊ v, ·)}` on `⋀ L₋`. -/
def fock0 (hc : IsCompl Lm Lp) : V →ₗ[k] Module.End k (CliffordAlgebra (0 : QuadraticForm k Lm)) :=
  LinearMap.mul k _ ∘ₗ ι (0 : QuadraticForm k Lm) ∘ₗ Lm.projectionOnto Lp hc +
    contractLeft ∘ₗ fockDual (Q := Q) hc

omit hc in
theorem fock0_apply (hc : IsCompl Lm Lp) (v : V) (y : CliffordAlgebra (0 : QuadraticForm k Lm)) :
    fock0 (Q := Q) hc v y =
      ι _ (Lm.projectionOnto Lp hc v) * y + contractLeft (fockDual (Q := Q) hc v) y :=
  rfl

theorem fock0_sq (hp : ∀ x ∈ Lp, Q x = 0) (hm : ∀ x ∈ Lm, Q x = 0) (v : V) :
    fock0 (Q := Q) hc v * fock0 (Q := Q) hc v = algebraMap k _ (Q v) := by
  refine LinearMap.ext fun y => ?_
  have hd : fockDual (Q := Q) hc v (Lm.projectionOnto Lp hc v) = Q v := by
    have hv := Submodule.projection_add_projection_eq_self hc v
    have e1 : Q v = Q (Lp.projection Lm hc.symm v) + Q (Lm.projection Lp hc v) +
        QuadraticMap.polar Q (Lp.projection Lm hc.symm v) (Lm.projection Lp hc v) := by
      conv_lhs => rw [← hv, add_comm]
      rw [QuadraticMap.map_add Q]
    rw [e1, hp _ (Submodule.projection_apply_mem _ _), hm _ (Submodule.projection_apply_mem _ _),
      zero_add, zero_add]
    rfl
  rw [Module.End.mul_apply, fock0_apply, fock0_apply, mul_add, ← mul_assoc, ι_sq_scalar,
    QuadraticMap.zero_apply, map_zero, zero_mul, zero_add, map_add, contractLeft_ι_mul,
    contractLeft_contractLeft, add_zero, hd, Module.algebraMap_end_apply]
  abel

/-- The scalar part `⋀ L₋ → k`. -/
def scalarPart (L : Submodule k V) : CliffordAlgebra (0 : QuadraticForm k L) →ₐ[k] k :=
  CliffordAlgebra.lift _ ⟨0, fun _ => by simp⟩

theorem one_not_mem_rel (hp : ∀ x ∈ Lp, Q x = 0) (hm : ∀ x ∈ Lm, Q x = 0) :
    (1 : CliffordAlgebra Q) ∉ rel Q Lp Lm := by
  intro h1
  let ρ := CliffordAlgebra.lift Q ⟨fock0 hc, fock0_sq hc hp hm⟩
  let φ : CliffordAlgebra Q →ₗ[k] k := (scalarPart Lm).toLinearMap ∘ₗ
    LinearMap.applyₗ (1 : CliffordAlgebra (0 : QuadraticForm k Lm)) ∘ₗ ρ.toLinearMap
  have hle : rel Q Lp Lm ≤ LinearMap.ker φ := by
    refine rel_le _ (fun l hl x => ?_) (fun l hl x => ?_)
    · have h0 : Lp.projection Lm hc.symm l = 0 := Submodule.projection_apply_of_mem_right _ hl
      have hd : fockDual (Q := Q) hc l = 0 := LinearMap.ext fun y => by simp [fockDual, h0]
      rw [LinearMap.mem_ker]
      simp only [φ, ρ, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul,
        LinearMap.applyₗ_apply_apply, Module.End.mul_apply, lift_ι_apply, fock0_apply, hd,
        map_zero, LinearMap.zero_apply, add_zero, scalarPart, zero_mul]
    · have h0 : Lm.projectionOnto Lp hc l = 0 := Submodule.projectionOnto_apply_of_mem_right _ hl
      rw [LinearMap.mem_ker]
      simp only [φ, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul,
        LinearMap.applyₗ_apply_apply, Module.End.mul_apply, ρ, lift_ι_apply, fock0_apply, h0,
        map_zero, zero_mul, zero_add, contractLeft_one, map_zero]
  have := hle h1
  simp [φ] at this

theorem finrank_quot_transversal (hp : ∀ x ∈ Lp, Q x = 0) (hm : ∀ x ∈ Lm, Q x = 0) :
    finrank k (CliffordAlgebra Q ⧸ rel Q Lp Lm) = 1 := by
  have hspan : Submodule.span k {Submodule.Quotient.mk (p := rel Q Lp Lm) 1} = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨r, hr⟩ := exists_sub_mem_rel hc x
    refine Submodule.mem_span_singleton.2 ⟨r, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, ← Algebra.algebraMap_eq_smul_one,
      ← neg_sub]
    exact neg_mem hr
  have hne : Submodule.Quotient.mk (p := rel Q Lp Lm) (1 : CliffordAlgebra Q) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero]
    exact one_not_mem_rel hc hp hm
  rw [← finrank_top, ← hspan, finrank_span_singleton hne]

end Transversal

section Reduction
variable {Lp Lm : Submodule k V}

theorem isCompl_of_inf_eq_bot [FiniteDimensional k V] (hQ : Q.polarBilin.Nondegenerate)
    (hLp : Q.IsLagrangian Lp) (hLm : Q.IsLagrangian Lm) (h0 : Lp ⊓ Lm = ⊥) : IsCompl Lm Lp := by
  have hrefl : Q.polarBilin.IsRefl := fun x y h => by
    change QuadraticMap.polar Q x y = 0 at h
    change QuadraticMap.polar Q y x = 0
    rwa [QuadraticMap.polar_comm]
  have hW : LinearMap.BilinForm.orthogonal Q.polarBilin (Lp ⊔ Lm) = ⊥ := by
    refine eq_bot_iff.2 fun x hx => ?_
    have h := LinearMap.BilinForm.mem_orthogonal_iff.1 hx
    have hxp : x ∈ Lp := mem_of_polar hLp fun y hy => h y (Submodule.mem_sup_left hy)
    have hxm : x ∈ Lm := mem_of_polar hLm fun y hy => h y (Submodule.mem_sup_right hy)
    rw [← h0]
    exact Submodule.mem_inf.2 ⟨hxp, hxm⟩
  have htop : Lp ⊔ Lm = ⊤ := by
    rw [← LinearMap.BilinForm.orthogonal_orthogonal hQ hrefl (Lp ⊔ Lm), hW,
      LinearMap.BilinForm.orthogonal_bot]
  exact ⟨disjoint_iff.2 (by rw [inf_comm, h0]), codisjoint_iff.2 (by rw [sup_comm, htop])⟩

theorem exists_partner (hQ : Q.polarBilin.Nondegenerate) {i : V} (hi : i ≠ 0) (hQi : Q i = 0) :
    ∃ j, Q j = 0 ∧ QuadraticMap.polar Q i j = 1 := by
  obtain ⟨y, hy⟩ : ∃ y, QuadraticMap.polar Q i y ≠ 0 := by
    by_contra h
    push_neg at h
    exact hi (hQ.1 i fun y => h y)
  obtain ⟨y', h1⟩ : ∃ y', QuadraticMap.polar Q i y' = 1 :=
    ⟨_, by rw [QuadraticMap.polar_smul_right, smul_eq_mul, inv_mul_cancel₀ hy]⟩
  refine ⟨y' - Q y' • i, ?_, ?_⟩
  · rw [sub_eq_add_neg, QuadraticMap.map_add Q, ← neg_smul, QuadraticMap.map_smul, hQi,
      QuadraticMap.polar_smul_right, QuadraticMap.polar_comm, h1]
    simp
  · rw [QuadraticMap.polar_sub_right, QuadraticMap.polar_smul_right, QuadraticMap.polar_self, hQi,
      h1]
    simp

/-- `L₋' = (L₋ ∩ j^⊥) + k j`. -/
abbrev swapLag (Q : QuadraticForm k V) (Lm : Submodule k V) (j : V) : Submodule k V :=
  (Lm ⊓ LinearMap.ker (Q.polarBilin.flip j)) ⊔ Submodule.span k {j}

theorem mem_swapLag_left {j h : V} (hh : h ∈ Lm) (hj : QuadraticMap.polar Q h j = 0) :
    h ∈ swapLag Q Lm j :=
  Submodule.mem_sup_left (Submodule.mem_inf.2 ⟨hh, LinearMap.mem_ker.2 hj⟩)

theorem mem_swapLag_right (j : V) : j ∈ swapLag Q Lm j :=
  Submodule.mem_sup_right (Submodule.mem_span_singleton_self j)

theorem exists_of_mem_swapLag {j x : V} (hx : x ∈ swapLag Q Lm j) :
    ∃ (h : V) (c : k), h ∈ Lm ∧ QuadraticMap.polar Q h j = 0 ∧ x = h + c • j := by
  obtain ⟨h, hh, y, hy, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  exact ⟨h, c, (Submodule.mem_inf.1 hh).1, LinearMap.mem_ker.1 (Submodule.mem_inf.1 hh).2, rfl⟩

theorem isLagrangian_swapLag (hLm : Q.IsLagrangian Lm) {i j : V} (hi : i ∈ Lm) (hj : Q j = 0)
    (hij : QuadraticMap.polar Q i j = 1) : Q.IsLagrangian (swapLag Q Lm j) := by
  have hiso : ∀ x ∈ swapLag Q Lm j, Q x = 0 := by
    intro x hx
    obtain ⟨h, c, hh, hhj, rfl⟩ := exists_of_mem_swapLag hx
    rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, hj, hLm.1 h hh,
      QuadraticMap.polar_smul_right, hhj]
    simp
  refine ⟨hiso, le_antisymm (fun x hx => ?_) (fun x hx => ?_)⟩
  · have hx' : ∀ y ∈ swapLag Q Lm j, QuadraticMap.polar Q y x = 0 :=
      fun y hy => LinearMap.BilinForm.mem_orthogonal_iff.1 hx y hy
    have hxj : QuadraticMap.polar Q j x = 0 := hx' j (mem_swapLag_right j)
    have hx'm : x - QuadraticMap.polar Q i x • j ∈ Lm := mem_of_polar hLm fun l hl => by
      have hl' := hx' _ (mem_swapLag_left (Lm.sub_mem hl (Lm.smul_mem
        (QuadraticMap.polar Q l j) hi)) (by
          rw [QuadraticMap.polar_sub_left, QuadraticMap.polar_smul_left, hij, smul_eq_mul,
            mul_one, sub_self]))
      rw [QuadraticMap.polar_sub_left, QuadraticMap.polar_smul_left, smul_eq_mul,
        sub_eq_zero] at hl'
      rw [QuadraticMap.polar_sub_right, QuadraticMap.polar_smul_right, hl', smul_eq_mul]
      ring
    have hx'j : QuadraticMap.polar Q (x - QuadraticMap.polar Q i x • j) j = 0 := by
      rw [QuadraticMap.polar_sub_left, QuadraticMap.polar_smul_left, QuadraticMap.polar_self, hj,
        QuadraticMap.polar_comm, hxj]
      simp
    have e : x = (x - QuadraticMap.polar Q i x • j) + QuadraticMap.polar Q i x • j := by abel
    rw [e]
    exact add_mem (mem_swapLag_left hx'm hx'j) (Submodule.smul_mem _ _ (mem_swapLag_right j))
  · exact LinearMap.BilinForm.mem_orthogonal_iff.2 fun y hy => polar_eq_zero_of_isotropic hiso hy hx

theorem inf_swapLag_lt (hLp : Q.IsLagrangian Lp) (hLm : Q.IsLagrangian Lm) {i j : V}
    (hip : i ∈ Lp) (him : i ∈ Lm) (hj : Q j = 0) (hij : QuadraticMap.polar Q i j = 1) :
    Lp ⊓ swapLag Q Lm j < Lp ⊓ Lm := by
  refine lt_of_le_of_ne (fun x hx => ?_) (fun h => ?_)
  · obtain ⟨hxp, hxm⟩ := Submodule.mem_inf.1 hx
    obtain ⟨h, c, hh, -, rfl⟩ := exists_of_mem_swapLag hxm
    have h0 : QuadraticMap.polar Q i (h + c • j) = 0 := polar_eq_zero_of_isotropic hLp.1 hip hxp
    rw [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right,
      polar_eq_zero_of_isotropic hLm.1 him hh, hij] at h0
    have hc0 : c = 0 := by simpa using h0
    rw [hc0, zero_smul, add_zero] at hxp ⊢
    exact Submodule.mem_inf.2 ⟨hxp, hh⟩
  · have hi' : i ∈ Lp ⊓ swapLag Q Lm j := h ▸ Submodule.mem_inf.2 ⟨hip, him⟩
    have := polar_eq_zero_of_isotropic (isLagrangian_swapLag hLm him hj hij).1
      (Submodule.mem_inf.1 hi').2 (mem_swapLag_right j)
    rw [hij] at this
    exact one_ne_zero this

theorem finrank_quot_swap (hLm : Q.IsLagrangian Lm) {i j : V}
    (him : i ∈ Lm) (hj : Q j = 0) (hij : QuadraticMap.polar Q i j = 1) :
    finrank k (CliffordAlgebra Q ⧸ rel Q Lp Lm) =
      finrank k (CliffordAlgebra Q ⧸ rel Q Lp (swapLag Q Lm j)) := by
  have hQi : Q i = 0 := hLm.1 i him
  have hLm' := isLagrangian_swapLag hLm him hj hij
  have hμ : rel Q Lp Lm ≤ (rel Q Lp (swapLag Q Lm j)).comap (LinearMap.mulLeft k (ι Q i)) := by
    refine rel_le _ (fun l hl x => ?_) (fun l hl x => ?_)
    · rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
      have e1 : ι Q i * ι Q l = -(ι Q l * ι Q i) := eq_neg_of_add_eq_zero_left (by
        rw [ι_mul_ι_add_swap, polar_eq_zero_of_isotropic hLm.1 him hl, map_zero])
      have e2 : ι Q l * ι Q i = ι Q (l - QuadraticMap.polar Q l j • i) * ι Q i := by
        rw [map_sub, map_smul, sub_mul, smul_mul_assoc, ι_sq_scalar, hQi, map_zero, smul_zero,
          sub_zero]
      rw [← mul_assoc, e1, e2, neg_mul, mul_assoc]
      refine neg_mem (ι_mul_mem_rel (mem_swapLag_left (Lm.sub_mem hl (Lm.smul_mem _ him)) ?_) _)
      rw [QuadraticMap.polar_sub_left, QuadraticMap.polar_smul_left, hij, smul_eq_mul, mul_one,
        sub_self]
    · rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
      rw [← mul_assoc]
      exact mul_ι_mem_rel hl _
  have hν : rel Q Lp (swapLag Q Lm j) ≤ (rel Q Lp Lm).comap (LinearMap.mulLeft k (ι Q j)) := by
    refine rel_le _ (fun l hl x => ?_) (fun l hl x => ?_)
    · rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
      obtain ⟨h, c, hh, -, rfl⟩ := exists_of_mem_swapLag hl
      have e1 : ι Q j * ι Q (h + c • j) = -(ι Q (h + c • j) * ι Q j) :=
        eq_neg_of_add_eq_zero_left (by
          rw [ι_mul_ι_add_swap, polar_eq_zero_of_isotropic hLm'.1 (mem_swapLag_right j) hl,
            map_zero])
      have e2 : ι Q (h + c • j) * ι Q j = ι Q h * ι Q j := by
        rw [map_add, map_smul, add_mul, smul_mul_assoc, ι_sq_scalar, hj, map_zero, smul_zero,
          add_zero]
      rw [← mul_assoc, e1, e2, neg_mul, mul_assoc]
      exact neg_mem (ι_mul_mem_rel hh _)
    · rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
      rw [← mul_assoc]
      exact mul_ι_mem_rel hl _
  have hone : ι Q i * ι Q j + ι Q j * ι Q i = 1 := by rw [ι_mul_ι_add_swap, hij, map_one]
  refine LinearEquiv.finrank_eq (LinearEquiv.ofLinearMap ((rel Q Lp Lm).mapQ _ _ hμ)
    ((rel Q Lp (swapLag Q Lm j)).mapQ _ _ hν) ?_ ?_)
  · refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
      LinearMap.mulLeft_apply, LinearMap.id_apply]
    refine (Submodule.Quotient.eq _).2 ?_
    rw [show ι Q i * (ι Q j * x) - x = -(ι Q j * (ι Q i * x)) by
      rw [← mul_assoc, eq_sub_of_add_eq hone, sub_mul, one_mul, mul_assoc, sub_sub_cancel_left]]
    exact neg_mem (ι_mul_mem_rel (mem_swapLag_right j) _)
  · refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
      LinearMap.mulLeft_apply, LinearMap.id_apply]
    refine (Submodule.Quotient.eq _).2 ?_
    rw [show ι Q j * (ι Q i * x) - x = -(ι Q i * (ι Q j * x)) by
      rw [← mul_assoc, eq_sub_of_add_eq' hone, sub_mul, one_mul, mul_assoc, sub_sub_cancel_left]]
    exact neg_mem (ι_mul_mem_rel him _)

/-- `Cl(V)/(L₋ Cl(V) + Cl(V) L₊)` is a line for all Lagrangians `L₊`, `L₋`. -/
theorem finrank_quot_rel [FiniteDimensional k V] (hQ : Q.polarBilin.Nondegenerate)
    (hLp : Q.IsLagrangian Lp) (n : ℕ) :
    ∀ Lm : Submodule k V, Q.IsLagrangian Lm → finrank k ↥(Lp ⊓ Lm) = n →
      finrank k (CliffordAlgebra Q ⧸ rel Q Lp Lm) = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Lm hLm hn
  by_cases h0 : Lp ⊓ Lm = ⊥
  · exact finrank_quot_transversal (isCompl_of_inf_eq_bot hQ hLp hLm h0) hLp.1 hLm.1
  · obtain ⟨i, hi, hi0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    obtain ⟨hip, him⟩ := Submodule.mem_inf.1 hi
    obtain ⟨j, hj, hij⟩ := exists_partner hQ hi0 (hLp.1 i hip)
    rw [finrank_quot_swap hLm him hj hij]
    exact ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt (inf_swapLag_lt hLp hLm hip him hj hij))
      _ (isLagrangian_swapLag hLm him hj hij) rfl

end Reduction

section Lines
variable {V : Type v} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- `Pf^*(V; L₊, L₋)` is a line. -/
theorem finrank_pfaffianDual (T : QuadraticForm.LagrangianTriple k V) :
    finrank k T.PfaffianDual = 1 :=
  finrank_quot_rel T.nondegenerate T.isLagrangian_plus _ T.minus T.isLagrangian_minus rfl

/-- `Pf(V; L₊, L₋)` is a line. -/
theorem finrank_pfaffian (T : QuadraticForm.LagrangianTriple k V) :
    finrank k T.Pfaffian = 1 := by
  have : FiniteDimensional k T.PfaffianDual :=
    Module.finite_of_finrank_eq_succ (finrank_pfaffianDual T)
  show finrank k (Module.Dual k T.PfaffianDual) = 1
  rw [Subspace.dual_finrank_eq, finrank_pfaffianDual]

theorem finrank_pfaffian_tensor (T : QuadraticForm.LagrangianTriple k V) :
    finrank k (T.Pfaffian ⊗[k] T.Pfaffian) = 1 := by
  rw [Module.finrank_tensorProduct, finrank_pfaffian, one_mul]

/-- `det(V; L₊, L₋)` is a line. -/
theorem finrank_det' (T : QuadraticForm.LagrangianTriple k V) : finrank k T.Det = 1 := by
  simp [Module.finrank_tensorProduct, exteriorPower.finrank_eq]

end Lines

section Maps
variable {V V' : Type v} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup V'] [Module k V'] [FiniteDimensional k V']

/-- The map of `Pf` induced by an isomorphism of triples is injective. -/
theorem pfaffianMap_injective (T : QuadraticForm.LagrangianTriple k V)
    (T' : QuadraticForm.LagrangianTriple k V') (g : T.form.IsometryEquiv T'.form)
    (hp : T.plus.map (g.toLinearEquiv : V →ₗ[k] V') = T'.plus)
    (hm : T.minus.map (g.toLinearEquiv : V →ₗ[k] V') = T'.minus) :
    Function.Injective (T.pfaffianMap T' g hp hm) := by
  apply LinearMap.dualMap_injective_of_surjective
  intro z
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨x, rfl⟩ := (CliffordAlgebra.equivOfIsometry g.symm).surjective y
  exact ⟨Submodule.Quotient.mk x, rfl⟩

theorem finrank_top_exterior (M : Type v) [AddCommGroup M] [Module k M] [FiniteDimensional k M] :
    finrank k (⋀[k]^(finrank k M) M) = 1 := by
  simp [exteriorPower.finrank_eq]

theorem topExteriorPower_injective {M N : Type v} [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] (e : M ≃ₗ[k] N) : Function.Injective e.topExteriorPower := by
  unfold LinearEquiv.topExteriorPower
  rw [LinearMap.coe_comp]
  exact (LinearEquiv.injective _).comp (exteriorPower.map_injective_field e.injective)

theorem topExteriorPower_surjective {M N : Type v} [AddCommGroup M] [Module k M]
    [FiniteDimensional k M] [AddCommGroup N] [Module k N] [FiniteDimensional k N]
    (e : M ≃ₗ[k] N) : Function.Surjective e.topExteriorPower := by
  have := Module.finite_of_finrank_eq_succ (finrank_top_exterior (k := k) M)
  have := Module.finite_of_finrank_eq_succ (finrank_top_exterior (k := k) N)
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_top_exterior, finrank_top_exterior])).1 (topExteriorPower_injective e)

end Maps

end Pfaffian

section F2

/-- Over `𝔽₂` a line has exactly one non-zero vector. -/
theorem eq_of_ne_zero_zmod2 {B : Type*} [AddCommMonoid B] [Module (ZMod 2) B]
    (hB : finrank (ZMod 2) B = 1) {x y : B} (hx : x ≠ 0) (hy : y ≠ 0) : x = y := by
  letI : AddCommGroup B := Module.addCommMonoidToAddCommGroup (ZMod 2)
  obtain ⟨b, -, hb⟩ := finrank_eq_one_iff'.1 hB
  have key : ∀ z : B, z ≠ 0 → z = b := by
    intro z hz
    obtain ⟨c, rfl⟩ := hb z
    rcases (show ∀ c : ZMod 2, c = 0 ∨ c = 1 by decide) c with h | h
    · rw [h, zero_smul] at hz
      exact absurd rfl hz
    · rw [h, one_smul]
  rw [key x hx, key y hy]

/-- Over `𝔽₂` two injective maps of lines agree. -/
theorem linearMap_eq_zmod2 {A B : Type*} [AddCommMonoid A] [Module (ZMod 2) A] [AddCommMonoid B]
    [Module (ZMod 2) B] (hA : finrank (ZMod 2) A = 1) (hB : finrank (ZMod 2) B = 1)
    {f g : A →ₗ[ZMod 2] B} (hf : Function.Injective f) (hg : Function.Injective g) : f = g := by
  letI : AddCommGroup A := Module.addCommMonoidToAddCommGroup (ZMod 2)
  obtain ⟨a, ha, hspan⟩ := finrank_eq_one_iff'.1 hA
  refine LinearMap.ext fun w => ?_
  obtain ⟨c, rfl⟩ := hspan w
  rw [map_smul, map_smul, eq_of_ne_zero_zmod2 hB ((map_ne_zero_iff f hf).2 ha)
    ((map_ne_zero_iff g hg).2 ha)]

end F2

section Split
variable (k : Type u) [Field k]

/-- The split form `Q(a, b) = a b` on `k²`, in any characteristic. -/
def splitQF : QuadraticForm k (k × k) :=
  LinearMap.BilinMap.toQuadraticMap (LinearMap.mk₂ k (fun x y => x.1 * y.2)
    (fun _ _ _ => by simp only [Prod.fst_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_snd, smul_eq_mul]; ring))

theorem splitQF_apply (x : k × k) : splitQF k x = x.1 * x.2 := rfl

theorem polarBilin_splitQF : (splitQF k).polarBilin = hypB k := by
  refine LinearMap.ext₂ fun x y => ?_
  simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, splitQF_apply, hypB_apply,
    Prod.fst_add, Prod.snd_add]
  ring

theorem hypB_nondegenerate : (hypB k).Nondegenerate := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have h1 := hx ((1 : k), (0 : k))
    have h2 := hx ((0 : k), (1 : k))
    simp only [hypB_apply, mul_one, mul_zero, add_zero, zero_add] at h1 h2
    exact Prod.ext h2 h1
  · have h1 := hx ((1 : k), (0 : k))
    have h2 := hx ((0 : k), (1 : k))
    simp only [hypB_apply, one_mul, zero_mul, add_zero, zero_add] at h1 h2
    exact Prod.ext h2 h1

/-- The split plane `(k²; k e, k f)`, `Q(a, b) = a b`, as a Lagrangian triple (any
characteristic). -/
def splitTriple : QuadraticForm.LagrangianTriple k (k × k) where
  form := splitQF k
  nondegenerate := by rw [polarBilin_splitQF]; exact hypB_nondegenerate k
  plus := Le k
  minus := Lf k
  isLagrangian_plus := ⟨fun x hx => by rw [splitQF_apply, (mem_Le k).1 hx, mul_zero], by
    rw [polarBilin_splitQF]; exact orthogonal_Le k⟩
  isLagrangian_minus := ⟨fun x hx => by rw [splitQF_apply, (mem_Lf k).1 hx, zero_mul], by
    rw [polarBilin_splitQF]; exact orthogonal_Lf k⟩

/-- `det` of the identity isometry of the split plane is injective (`det` is a line, so the map
is non-zero). -/
theorem detMap_refl_injective_split :
    Function.Injective ((splitTriple k).detMap (splitTriple k) (LinearEquiv.refl k (k × k))
      (Submodule.map_id _) (Submodule.map_id _)) := by
  unfold QuadraticForm.LagrangianTriple.detMap
  exact TensorProduct.map_injective_of_flat_flat _ _
    (TensorProduct.map_injective_of_flat_flat _ _ (topExteriorPower_injective _)
      (topExteriorPower_injective _))
    (LinearMap.dualMap_injective_of_surjective (topExteriorPower_surjective _))

end Split

/-- An isomorphism `Pf ⊗ Pf ≅ det`, natural in isomorphisms of triples, exists over `𝔽₂` for
every Lagrangian triple (BD 4.2.16): both sides are lines, and the unique isomorphism of
`𝔽₂`-lines is natural because the maps of `Pf` and `det` induced by an isomorphism are
injective. -/
theorem nonempty_pfaffianSquareIso_zmod2 :
    Nonempty (QuadraticForm.LagrangianTriple.PfaffianSquareIso.{0, 0} (ZMod 2)) :=
  ⟨{ iso := fun V _ _ _ T =>
       have := Module.finite_of_finrank_eq_succ (finrank_pfaffian_tensor T)
       have := Module.finite_of_finrank_eq_succ (finrank_det' T)
       LinearEquiv.ofFinrankEq _ _ (by rw [finrank_pfaffian_tensor, finrank_det'])
     natural := fun V V' _ _ _ _ _ _ T T' g hp hm => by
       refine linearMap_eq_zmod2 (finrank_pfaffian_tensor T) (finrank_det' T') ?_ ?_
       · rw [LinearMap.coe_comp]
         exact (LinearEquiv.injective _).comp (TensorProduct.map_injective_of_flat_flat _ _
           (pfaffianMap_injective T T' g hp hm) (pfaffianMap_injective T T' g hp hm))
       · rw [LinearMap.coe_comp]
         refine Function.Injective.comp ?_ (LinearEquiv.injective _)
         unfold QuadraticForm.LagrangianTriple.detMap
         exact TensorProduct.map_injective_of_flat_flat _ _
           (TensorProduct.map_injective_of_flat_flat _ _ (topExteriorPower_injective _)
             (topExteriorPower_injective _))
           (LinearMap.dualMap_injective_of_surjective (topExteriorPower_surjective _)) }⟩

end

end CharTwo

section Ind
variable (A : Type u) [CommRing A]

open AlgebraicGeometry

/-- The functor of points `R ↦ Hom_{Spec A}(Spec R, X)` of a quasi-compact `A`-scheme `X` is an
ind-scheme in the broad sense (one-object diagram). -/
theorem isBroadIndScheme_of_compactSpace (X : Over (Spec (.of A))) [CompactSpace X.left] :
    ((algSpec (.of A)).rightOp ⋙ yoneda.obj X).IsBroadIndScheme := by
  have tX : Limits.IsTerminal (⟨PUnit.unit⟩ : Discrete PUnit.{u + 1}) :=
    Limits.IsTerminal.ofUniqueHom (fun _ => Discrete.eqToHom (Subsingleton.elim _ _))
      (fun _ _ => rfl)
  exact ⟨Discrete PUnit.{u + 1}, inferInstance, inferInstance, (Functor.const _).obj X,
    fun _ => inferInstanceAs (CompactSpace X.left), Limits.coconeOfDiagramTerminal tX _,
    ⟨Limits.colimitOfDiagramTerminal tX _⟩, ⟨Iso.refl _⟩⟩

/-- `Hom_A(B, -) ≅ Hom_{Spec A}(Spec -, Spec B)`, by full faithfulness of `algSpec`. -/
noncomputable def coyonedaIsoAlgSpecPoints (B : CommAlgCat.{u} A) :
    coyoneda.obj (Opposite.op B) ≅
      (algSpec (.of A)).rightOp ⋙ yoneda.obj ((algSpec (.of A)).obj (Opposite.op B)) :=
  NatIso.ofComponents (fun R => Equiv.toIso
    ((Quiver.Hom.opEquiv).trans (algSpec.fullyFaithful (R := .of A)).homEquiv))
    (fun f => by
      ext g
      simp only [Quiver.Hom.opEquiv]
      simp [← Functor.map_comp]; rfl)

/-- An affine scheme `Spec B = Hom_A(B, -)` is an ind-scheme in the broad sense. -/
theorem isBroadIndScheme_coyoneda (B : CommAlgCat.{u} A) :
    (coyoneda.obj (Opposite.op B)).IsBroadIndScheme := by
  have : CompactSpace ((algSpec (.of A)).obj (Opposite.op B)).left :=
    inferInstanceAs (CompactSpace (Spec (.of B)))
  obtain ⟨J, i1, i2, D, h, c, hc, ⟨e⟩⟩ :=
    isBroadIndScheme_of_compactSpace A ((algSpec (.of A)).obj (Opposite.op B))
  exact ⟨J, i1, i2, D, h, c, hc, ⟨e ≪≫ (coyonedaIsoAlgSpecPoints A B).symm⟩⟩

/-- The empty functor is not an ind-scheme in the broad sense (every `A`-scheme has a point over
the zero algebra, `Spec 0 = ∅`), although it is the colimit of the empty diagram. -/
theorem not_isBroadIndScheme_empty :
    ¬ ((Functor.const (CommAlgCat.{u} A)).obj PEmpty.{u + 1}).IsBroadIndScheme := by
  rintro ⟨J, _, _, D, -, c, -, ⟨e⟩⟩
  obtain ⟨j⟩ := IsFiltered.nonempty (C := J)
  exact PEmpty.elim (e.hom.app (CommAlgCat.of A PUnit.{u + 1})
    ((c.ι.app j).app (CommAlgCat.of A PUnit.{u + 1})
      (Over.homMk (specPUnitIsInitial.to _) (specPUnitIsInitial.hom_ext _ _))))

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The grading of `A[X, Y]` by total degree, whose `Proj` is `ℙ¹_A`. -/
abbrev projectiveLineGrading : ℕ → Submodule A (MvPolynomial (Fin 2) A) :=
  MvPolynomial.homogeneousSubmodule (Fin 2) A

instance : IsScalarTower A (projectiveLineGrading A 0) (MvPolynomial (Fin 2) A) :=
  ⟨fun a b c => smul_mul_assoc a (b : MvPolynomial (Fin 2) A) c⟩

instance : Algebra.FiniteType (projectiveLineGrading A 0) (MvPolynomial (Fin 2) A) :=
  Algebra.FiniteType.of_restrictScalars_finiteType A _ _

/-- The projective line `ℙ¹_A = Proj A[X, Y]` over `Spec A` (a quasi-compact, non-affine
`A`-scheme). -/
noncomputable def projectiveLine : Over (Spec (.of A)) :=
  Over.mk (Proj.toSpecZero (projectiveLineGrading A) ≫
    Spec.map (CommRingCat.ofHom (algebraMap A (projectiveLineGrading A 0))))

theorem compactSpace_projectiveLine : CompactSpace (projectiveLine A).left := by
  have h : QuasiCompact (Proj.toSpecZero (projectiveLineGrading A)) :=
    Proj.instQuasiCompactToSpecZeroOfFiniteTypeSubtypeMemOfNatNat _
  exact @QuasiCompact.compactSpace_of_compactSpace _ _
    (Proj.toSpecZero (projectiveLineGrading A)) h _

/-- The projective line `ℙ¹_A`, a quasi-compact scheme that is not affine, is an ind-scheme in the
broad sense (BD 7.11.1: a quasi-compact scheme, one-term family). -/
theorem isBroadIndScheme_projectiveLine :
    ((algSpec (.of A)).rightOp ⋙ yoneda.obj (projectiveLine A)).IsBroadIndScheme :=
  have := compactSpace_projectiveLine A
  isBroadIndScheme_of_compactSpace A (projectiveLine A)

end Ind

end TateLagrangianSanity
