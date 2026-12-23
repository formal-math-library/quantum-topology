import Canon.Lemmas.VonNeumann.RadonNikodym
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Functionals given by finitely many vectors on a von Neumann algebra

For a von Neumann algebra `M` on a complex Hilbert space `H` and vectors `ξ i`, `i ∈ s`, of `H`
the linear functional `x ↦ ∑ i ∈ s, ⟪ξ i, x (ξ i)⟫` on `M` is
`VonNeumannAlgebra.vectorFunctional M s ξ`. This file proves the properties of these functionals
that the tests of the notions of tracial state and of factor of type II₁ rely on.

## Main statements

* `VonNeumannAlgebra.continuous_vectorFunctional`: the functional is continuous for the topology
  that the weak operator topology induces on `M`.
* `VonNeumannAlgebra.vectorFunctional_pos`: it is strictly positive on the nonzero positive
  operators of `M` when no nonzero operator of `M` kills all the vectors.
* `VonNeumannAlgebra.vectorFunctional_one`, `vectorFunctional_commutator`: its value at the
  identity, and its vanishing on commutators when the vectors are tracial.
* `VonNeumannAlgebra.exists_vectorFamily_of_orthonormalBasis`: the vectors of an orthonormal
  basis of a finite-dimensional space, rescaled, give the normalised trace.
-/

open scoped InnerProductSpace ComplexOrder Topology

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The functional `x ↦ ∑ i ∈ s, ⟪ξ i, x (ξ i)⟫` on the von Neumann algebra `M`. -/
noncomputable def vectorFunctional (M : VonNeumannAlgebra H) {ι : Type*} (s : Finset ι)
    (ξ : ι → H) : M.toStarSubalgebra →ₗ[ℂ] ℂ where
  toFun x := ∑ i ∈ s, ⟪ξ i, (x : H →L[ℂ] H) (ξ i)⟫_ℂ
  map_add' x y := by
    change ∑ i ∈ s, ⟪ξ i, ((x : H →L[ℂ] H) + (y : H →L[ℂ] H)) (ξ i)⟫_ℂ = _
    simp only [add_apply, inner_add_right, Finset.sum_add_distrib]
  map_smul' c x := by
    change ∑ i ∈ s, ⟪ξ i, (c • (x : H →L[ℂ] H)) (ξ i)⟫_ℂ = _
    simp only [smul_apply, inner_smul_right, Finset.mul_sum, RingHom.id_apply, smul_eq_mul]

/-- The functional `vectorFunctional M s ξ` sends `x` to `∑ i ∈ s, ⟪ξ i, x (ξ i)⟫`. -/
theorem vectorFunctional_apply (M : VonNeumannAlgebra H) {ι : Type*} (s : Finset ι) (ξ : ι → H)
    (x : M.toStarSubalgebra) :
    vectorFunctional M s ξ x = ∑ i ∈ s, ⟪ξ i, (x : H →L[ℂ] H) (ξ i)⟫_ℂ := rfl

/-- A coefficient `x ↦ ⟪η, x ξ⟫` is continuous on a von Neumann algebra `M` for the topology
induced by the weak operator topology. -/
theorem continuous_inner_apply (M : VonNeumannAlgebra H) (ξ η : H) :
    Continuous[TopologicalSpace.induced
      (fun x : M.toStarSubalgebra => ContinuousLinearMapWOT.ofCLM (x : H →L[ℂ] H)) inferInstance,
      inferInstance] fun x : M.toStarSubalgebra => ⟪η, (x : H →L[ℂ] H) ξ⟫_ℂ := by
  let _ : TopologicalSpace M.toStarSubalgebra := TopologicalSpace.induced
    (fun x : M.toStarSubalgebra => ContinuousLinearMapWOT.ofCLM (x : H →L[ℂ] H)) inferInstance
  have h1 : Continuous fun x : M.toStarSubalgebra =>
      ContinuousLinearMapWOT.ofCLM (x : H →L[ℂ] H) := continuous_induced_dom
  have h2 : Continuous fun A : H →WOT[ℂ] H => ⟪η, A ξ⟫_ℂ :=
    ContinuousLinearMapWOT.continuous_inner_apply continuous_id ξ η
  exact h2.comp h1

/-- A functional given by finitely many vectors is continuous on `M` for the topology induced by
the weak operator topology. -/
theorem continuous_vectorFunctional (M : VonNeumannAlgebra H) {ι : Type*} (s : Finset ι)
    (ξ : ι → H) :
    Continuous[TopologicalSpace.induced
      (fun x : M.toStarSubalgebra => ContinuousLinearMapWOT.ofCLM (x : H →L[ℂ] H)) inferInstance,
      inferInstance] (vectorFunctional M s ξ) := by
  let _ : TopologicalSpace M.toStarSubalgebra := TopologicalSpace.induced
    (fun x : M.toStarSubalgebra => ContinuousLinearMapWOT.ofCLM (x : H →L[ℂ] H)) inferInstance
  have h : Continuous fun x : M.toStarSubalgebra =>
      ∑ i ∈ s, ⟪ξ i, (x : H →L[ℂ] H) (ξ i)⟫_ℂ :=
    continuous_finsetSum s fun i _ => continuous_inner_apply M (ξ i) (ξ i)
  exact h

/-- On a product `star b * b` a functional given by finitely many vectors is the sum of the
squared norms of the vectors `b (ξ i)`. -/
theorem vectorFunctional_star_mul_self (M : VonNeumannAlgebra H) {ι : Type*} (s : Finset ι)
    (ξ : ι → H) (b : M.toStarSubalgebra) :
    vectorFunctional M s ξ (star b * b) =
      ((∑ i ∈ s, ‖(b : H →L[ℂ] H) (ξ i)‖ ^ 2 : ℝ) : ℂ) := by
  rw [vectorFunctional_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ⟪ξ i, (star (b : H →L[ℂ] H) * (b : H →L[ℂ] H)) (ξ i)⟫_ℂ = _
  rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- A nonzero positive operator of a von Neumann algebra `M` is of the form `star b * b` with a
nonzero `b` in `M`: its square root. -/
theorem exists_eq_star_mul_self_of_pos (M : VonNeumannAlgebra H) {a : H →L[ℂ] H} (haM : a ∈ M)
    (ha : 0 < a) : ∃ b ∈ M, b ≠ 0 ∧ a = star b * b := by
  have hbs : star (CFC.sqrt a) = CFC.sqrt a := (CFC.sqrt_nonneg a).isSelfAdjoint.star_eq
  refine ⟨CFC.sqrt a, sqrt_mem M haM, fun h => ha.ne' ((CFC.sqrt_eq_zero_iff _ ha.le).mp h), ?_⟩
  rw [hbs, CFC.sqrt_mul_sqrt_self _ ha.le]

/-- A functional given by finitely many vectors is strictly positive on the nonzero positive
operators of `M`, as soon as no nonzero operator of `M` kills all the vectors. -/
theorem vectorFunctional_pos (M : VonNeumannAlgebra H) {ι : Type*} (s : Finset ι) (ξ : ι → H)
    (hsep : ∀ x ∈ M, (∀ i ∈ s, x (ξ i) = 0) → x = 0) (a : M.toStarSubalgebra)
    (ha : 0 < (a : H →L[ℂ] H)) : 0 < vectorFunctional M s ξ a := by
  have hb : CFC.sqrt (a : H →L[ℂ] H) ∈ M := sqrt_mem M a.2
  have hbb : CFC.sqrt (a : H →L[ℂ] H) * CFC.sqrt (a : H →L[ℂ] H) = a :=
    CFC.sqrt_mul_sqrt_self _ ha.le
  have hbs : star (CFC.sqrt (a : H →L[ℂ] H)) = CFC.sqrt (a : H →L[ℂ] H) :=
    (CFC.sqrt_nonneg (a : H →L[ℂ] H)).isSelfAdjoint.star_eq
  have hb0 : CFC.sqrt (a : H →L[ℂ] H) ≠ 0 := fun h =>
    ha.ne' (((CFC.sqrt_eq_zero_iff _ ha.le).mp h))
  have hab : a = star (⟨_, hb⟩ : M.toStarSubalgebra) * ⟨_, hb⟩ := by
    apply Subtype.ext
    change (a : H →L[ℂ] H) = star (CFC.sqrt (a : H →L[ℂ] H)) * CFC.sqrt (a : H →L[ℂ] H)
    rw [hbs, hbb]
  rw [hab, vectorFunctional_star_mul_self, Complex.zero_lt_real]
  have hex : ∃ i ∈ s, CFC.sqrt (a : H →L[ℂ] H) (ξ i) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hb0 (hsep _ hb hcon)
  obtain ⟨i, hi, hne⟩ := hex
  exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, hi, by positivity⟩

/-- A functional given by finitely many vectors is nonnegative on the positive operators of
`M`. -/
theorem vectorFunctional_nonneg (M : VonNeumannAlgebra H) {ι : Type*} (s : Finset ι) (ξ : ι → H)
    (a : M.toStarSubalgebra) (ha : 0 ≤ (a : H →L[ℂ] H)) : 0 ≤ vectorFunctional M s ξ a := by
  have hb : CFC.sqrt (a : H →L[ℂ] H) ∈ M := sqrt_mem M a.2
  have hbb : CFC.sqrt (a : H →L[ℂ] H) * CFC.sqrt (a : H →L[ℂ] H) = a :=
    CFC.sqrt_mul_sqrt_self _ ha
  have hbs : star (CFC.sqrt (a : H →L[ℂ] H)) = CFC.sqrt (a : H →L[ℂ] H) :=
    (CFC.sqrt_nonneg (a : H →L[ℂ] H)).isSelfAdjoint.star_eq
  have hab : a = star (⟨_, hb⟩ : M.toStarSubalgebra) * ⟨_, hb⟩ := by
    apply Subtype.ext
    change (a : H →L[ℂ] H) = star (CFC.sqrt (a : H →L[ℂ] H)) * CFC.sqrt (a : H →L[ℂ] H)
    rw [hbs, hbb]
  rw [hab, vectorFunctional_star_mul_self, Complex.zero_le_real]
  exact Finset.sum_nonneg fun j _ => sq_nonneg _

/-- A functional given by finitely many vectors whose squared norms add up to `1` takes the
value `1` at the identity. -/
theorem vectorFunctional_one (M : VonNeumannAlgebra H) {ι : Type*} (s : Finset ι) (ξ : ι → H)
    (hone : ∑ i ∈ s, ‖ξ i‖ ^ 2 = 1) : vectorFunctional M s ξ 1 = 1 := by
  have h := vectorFunctional_star_mul_self M s ξ 1
  rw [star_one, one_mul] at h
  rw [h]
  simp only [OneMemClass.coe_one, one_apply_eq_self]
  exact_mod_cast hone

/-- A functional given by finitely many vectors that takes the same value on `x * y` and on
`y * x` vanishes on the commutators of `M`. -/
theorem vectorFunctional_commutator (M : VonNeumannAlgebra H) {ι : Type*} (s : Finset ι)
    (ξ : ι → H)
    (htr : ∀ x ∈ M, ∀ y ∈ M, ∑ i ∈ s, ⟪ξ i, (x * y) (ξ i)⟫_ℂ = ∑ i ∈ s, ⟪ξ i, (y * x) (ξ i)⟫_ℂ)
    (a b : M.toStarSubalgebra) : vectorFunctional M s ξ (a * b - b * a) = 0 := by
  rw [map_sub, sub_eq_zero]
  exact htr a a.2 b b.2

omit [CompleteSpace H] in
/-- The sum of the diagonal coefficients of a commutator in an orthonormal basis of a
finite-dimensional space is zero. -/
theorem sum_inner_commutator {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H)
    (x y : H →L[ℂ] H) : ∑ i, ⟪b i, (x * y - y * x) (b i)⟫_ℂ = 0 := by
  have h1 := LinearMap.trace_eq_sum_inner ((x * y - y * x : H →L[ℂ] H) : H →ₗ[ℂ] H) b
  have h2 : LinearMap.trace ℂ H ((x * y - y * x : H →L[ℂ] H) : H →ₗ[ℂ] H) = 0 := by
    have : ((x * y - y * x : H →L[ℂ] H) : H →ₗ[ℂ] H) =
        (x : H →ₗ[ℂ] H) * (y : H →ₗ[ℂ] H) - (y : H →ₗ[ℂ] H) * (x : H →ₗ[ℂ] H) := rfl
    rw [this, map_sub, LinearMap.trace_mul_comm, sub_self]
  rw [← h2, h1]
  rfl

omit [CompleteSpace H] in
/-- The vectors of an orthonormal basis of a finite-dimensional Hilbert space, divided by the
square root of the dimension: their squared norms add up to `1`, the sum of their vector
functionals takes the same value on `x * y` and on `y * x`, no nonzero operator kills them all,
and the sum of their vector functionals is the average of the diagonal coefficients. -/
theorem exists_vectorFamily_of_orthonormalBasis {ι : Type*} [Fintype ι] [Nonempty ι]
    (b : OrthonormalBasis ι ℂ H) :
    ∃ ξ : ι → H, ∑ i, ‖ξ i‖ ^ 2 = 1 ∧
      (∀ x y : H →L[ℂ] H, ∑ i, ⟪ξ i, (x * y) (ξ i)⟫_ℂ = ∑ i, ⟪ξ i, (y * x) (ξ i)⟫_ℂ) ∧
      (∀ x : H →L[ℂ] H, (∀ i, x (ξ i) = 0) → x = 0) ∧
      ∀ x : H →L[ℂ] H, ∑ i, ⟪ξ i, x (ξ i)⟫_ℂ = (∑ i, ⟪b i, x (b i)⟫_ℂ) / (Fintype.card ι : ℂ) := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  set c : ℝ := (Real.sqrt (Fintype.card ι))⁻¹ with hc
  have hc0 : c ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr hn)
  have hcc : c * c = (Fintype.card ι : ℝ)⁻¹ := by
    rw [hc, ← mul_inv, Real.mul_self_sqrt hn.le]
  have hval : ∀ x : H →L[ℂ] H, ∑ i, ⟪(c : ℂ) • b i, x ((c : ℂ) • b i)⟫_ℂ =
      (∑ i, ⟪b i, x (b i)⟫_ℂ) / (Fintype.card ι : ℂ) := by
    intro x
    rw [div_eq_inv_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
      ← Complex.ofReal_mul, hcc]
    push_cast
    rfl
  refine ⟨fun i => (c : ℂ) • b i, ?_, ?_, ?_, hval⟩
  · have h1 : ∀ i, ‖(c : ℂ) • b i‖ ^ 2 = (Fintype.card ι : ℝ)⁻¹ := fun i => by
      rw [norm_smul, b.orthonormal.norm_eq_one, mul_one, Complex.norm_real, Real.norm_eq_abs,
        sq_abs, sq, hcc]
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ hn.ne']
  · intro x y
    rw [hval, hval]
    have h2 := sum_inner_commutator b x y
    simp only [sub_apply, inner_sub_right, Finset.sum_sub_distrib] at h2
    rw [sub_eq_zero.mp h2]
  · intro x hx
    apply ContinuousLinearMap.coe_injective
    refine b.toBasis.ext fun i => ?_
    have h3 := hx i
    rw [map_smul] at h3
    have h4 : x (b i) = 0 := by
      rcases smul_eq_zero.mp h3 with h | h
      · exact absurd (Complex.ofReal_eq_zero.mp h) hc0
      · exact h
    simpa using h4

end VonNeumannAlgebra
