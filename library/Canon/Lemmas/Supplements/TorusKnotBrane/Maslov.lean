/-
The brane of a torus knot is a Lagrangian with vanishing Maslov class.
-/
import Canon.Lemmas.Supplements.TorusKnotBrane.Frame
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The Maslov class of the brane of a torus knot

The tangent spaces of the brane have dimension three, so that the brane is Lagrangian.  On a basis
of a tangent space the holomorphic volume form `dx ∧ dy ∧ dζ` of the resolved conifold has a value
whose real part is not zero.  So the square of this value is never a negative number, its phase is a
map from the brane to the circle without a point, and the Maslov class is zero.

## Main results

* `Supplements.TorusKnotBrane.finrank_braneTangent`: the brane is Lagrangian.
* `Supplements.TorusKnotBrane.re_det_ne_zero`: its Maslov class is zero.
* `Supplements.TorusKnotBrane.phase_eq_of_loop`: the Maslov index of every loop is zero.
-/

noncomputable section

namespace Supplements.TorusKnotBrane

open Complex ComplexConjugate GromovWitten.TorusKnotBrane FurtherNotions.TorusKnotBrane
open scoped Real

/-- The circle does not change the radial factor. -/
theorem stretch_rotation (P Q : ℕ) (ε : ℝ) (c : Circle) (p : Fin 3 → ℂ) :
    stretch ε (GromovWitten.TorusKnotBrane.rotation P Q c p) = stretch ε p := by
  simp [stretch, GromovWitten.TorusKnotBrane.rotation, Circle.smul_def, Circle.norm_coe]

/-- The circle turns the base point along the knot. -/
theorem base_rotation (P Q : ℕ) (ε : ℝ) (c : Circle) (p : Fin 3 → ℂ) :
    baseFst ε (GromovWitten.TorusKnotBrane.rotation P Q c p) = (c ^ Q : Circle) * baseFst ε p ∧
    baseSnd ε (GromovWitten.TorusKnotBrane.rotation P Q c p) = (c ^ P : Circle) * baseSnd ε p := by
  have h (c : Circle) (x : ℂ) : conj ((c : ℂ)⁻¹ * x) = c * conj x := by
    rw [map_mul, ← Circle.coe_inv, Circle.coe_inv_eq_conj, conj_conj]
  have h1 : c ^ P * c ^ (-((P : ℤ) + Q)) = (c ^ Q)⁻¹ := by
    rw [← zpow_natCast, ← zpow_add, neg_add, add_neg_cancel_left, zpow_neg, zpow_natCast]
  have h2 : c ^ Q * c ^ (-((P : ℤ) + Q)) = (c ^ P)⁻¹ := by
    rw [← zpow_natCast, ← zpow_add, add_comm (P : ℤ), neg_add, add_neg_cancel_left, zpow_neg,
      zpow_natCast]
  have e0 : GromovWitten.TorusKnotBrane.rotation P Q c p 0 = (c ^ Q : Circle) * p 0 := by
    simp [GromovWitten.TorusKnotBrane.rotation, Circle.smul_def]
  have e1 : GromovWitten.TorusKnotBrane.rotation P Q c p 1 = (c ^ P : Circle) * p 1 := by
    simp [GromovWitten.TorusKnotBrane.rotation, Circle.smul_def]
  have e2 : GromovWitten.TorusKnotBrane.rotation P Q c p 2 =
      (c ^ (-((P : ℤ) + Q)) : Circle) * p 2 := rfl
  constructor
  · rw [baseFst, stretch_rotation, e0, e1, e2, mul_mul_mul_comm, ← Circle.coe_mul, h1,
      Circle.coe_inv, mul_left_comm, h, ← mul_add, baseFst]
  · rw [baseSnd, stretch_rotation, e0, e1, e2, mul_mul_mul_comm, ← Circle.coe_mul, h2,
      Circle.coe_inv, mul_left_comm, h, ← mul_sub, baseSnd]

/-- The circle preserves the volume form. -/
theorem det_rotation (P Q : ℕ) (c : Circle) (v : Fin 3 → Fin 3 → ℂ) :
    (Matrix.of fun i => GromovWitten.TorusKnotBrane.rotation P Q c (v i)).det =
      (Matrix.of v).det := by
  have h := Matrix.det_mul_row (fun j => ((c ^ ((![Q, P, -(P + Q)] : Fin 3 → ℤ) j) : Circle) : ℂ))
    (Matrix.of v)
  have h1 : ∏ j, ((c ^ ((![Q, P, -(P + Q)] : Fin 3 → ℤ) j) : Circle) : ℂ) = 1 := by
    have h2 : (![Q, P, -(P + Q)] : Fin 3 → ℤ) 0 + (![Q, P, -(P + Q)] : Fin 3 → ℤ) 1 +
        (![Q, P, -(P + Q)] : Fin 3 → ℤ) 2 = 0 := by
      simp
      ring
    rw [Fin.prod_univ_three, ← Circle.coe_mul, ← Circle.coe_mul, ← zpow_add, ← zpow_add, h2,
      zpow_zero, Circle.coe_one]
  rw [h1, one_mul] at h
  exact h

/-- The circle turns every point of the brane into the slice. -/
theorem exists_rotation_eq {P Q : ℕ} {ε : ℝ} {p : Fin 3 → ℂ} (hp : p ∈ brane P Q ε) :
    ∃ (c : Circle) (q : Fin 3 → ℂ) (R : ℝ), q ∈ brane P Q ε ∧ 0 < R ∧ baseFst ε q = R ∧
      baseSnd ε q = R * √(1 + ε ^ 2) ∧ GromovWitten.TorusKnotBrane.rotation P Q c q = p := by
  obtain ⟨-, R, θ, hR, hA, hB, -⟩ := mem_brane_iff.1 hp
  have h (k : ℕ) : ((Circle.exp θ)⁻¹ ^ k : Circle) * exp (k * θ * I) = 1 := by
    rw [inv_pow, Circle.coe_inv, Circle.coe_pow, Circle.coe_exp, ← exp_nat_mul, mul_assoc]
    exact inv_mul_cancel₀ (exp_ne_zero _)
  refine ⟨Circle.exp θ, GromovWitten.TorusKnotBrane.rotation P Q (Circle.exp θ)⁻¹ p, R,
    rotation_mem_brane _ hp, hR, ?_, ?_, ?_⟩
  · rw [(base_rotation P Q ε _ p).1, hA]
    linear_combination R * h Q
  · rw [(base_rotation P Q ε _ p).2, hB]
    linear_combination R * √(1 + ε ^ 2) * h P
  · ext i
    simp only [GromovWitten.TorusKnotBrane.rotation]
    rw [smul_smul, inv_zpow, mul_inv_cancel, one_smul]

/-- Every tangent space of the brane contains three vectors on which the volume form has a value
with negative real part. -/
theorem exists_frame {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) {ε : ℝ} {p : Fin 3 → ℂ}
    (hp : p ∈ brane P Q ε) :
    ∃ v : Fin 3 → Fin 3 → ℂ, (∀ i, v i ∈ braneTangent P Q ε p) ∧ (Matrix.of v).det.re < 0 := by
  obtain ⟨c, q, R, hq, hR, hA, hB, rfl⟩ := exists_rotation_eq hp
  obtain ⟨v, hv, hd⟩ := exists_re_det_neg hP hQ hq hR hA hB
  exact ⟨fun i => GromovWitten.TorusKnotBrane.rotation P Q c (v i),
    fun i => rotation_mem_tangent c (hv i), by rwa [det_rotation]⟩

/-- The Kähler form is positive on complex lines. -/
theorem kahlerForm_pos (ε : ℝ) {p v : Fin 3 → ℂ} (hp : p 1 ≠ 0) (hv : v ≠ 0) :
    0 < kahlerForm ε p v (I • v) := by
  have h : kahlerForm ε p v (I • v) = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 1 * p 2 + p 1 * v 2‖ ^ 2 +
      ‖v 0 * p 2 + p 0 * v 2‖ ^ 2 + ε ^ 2 * ‖v 2‖ ^ 2 / (1 + ‖p 2‖ ^ 2) ^ 2 := by
    rw [kahlerForm]
    simp only [← normSq_eq_norm_sq]
    simp [normSq_apply]
    ring
  rw [h]
  by_cases h0 : v 0 = 0
  · by_cases h1 : v 1 = 0
    · have h2 : v 2 ≠ 0 := by
        intro h2
        refine hv (funext fun i => ?_)
        fin_cases i
        exacts [h0, h1, h2]
      have h3 : v 1 * p 2 + p 1 * v 2 ≠ 0 := by simp [h1, hp, h2]
      positivity
    · positivity
  · positivity

/-- **The brane is Lagrangian**: its tangent spaces, on which the Kähler form vanishes, have
dimension three. -/
theorem finrank_braneTangent {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) {ε : ℝ} {p : Fin 3 → ℂ}
    (hp : p ∈ brane P Q ε) : Module.finrank ℝ (braneTangent P Q ε p) = 3 := by
  obtain ⟨v, hv, hd⟩ := exists_frame hP hQ hp
  refine le_antisymm ?_ ?_
  · let J : (Fin 3 → ℂ) ≃ₗ[ℝ] (Fin 3 → ℂ) :=
      (LinearEquiv.smulOfNeZero ℂ (Fin 3 → ℂ) I I_ne_zero).restrictScalars ℝ
    have h1 : Disjoint (braneTangent P Q ε p) ((braneTangent P Q ε p).map J.toLinearMap) := by
      rw [Submodule.disjoint_def]
      rintro _ hw ⟨w, hw', rfl⟩
      by_contra h0
      exact (kahlerForm_pos ε hp.1 (v := w) fun h => h0 (by rw [h, map_zero])).ne'
        (kahlerForm_eq_zero hP hQ hp hw' hw)
    have h2 := Submodule.finrank_add_finrank_le_of_disjoint h1
    rw [LinearEquiv.finrank_map_eq, finrank_real_of_complex, Module.finrank_fin_fun] at h2
    lia
  · have h1 : LinearIndependent ℝ v :=
      .restrict_scalars' ℝ (Matrix.linearIndependent_rows_of_det_ne_zero (A := Matrix.of v)
        fun h0 => hd.ne (by rw [h0, zero_re]))
    have h2 : LinearIndependent ℝ fun i => (⟨v i, hv i⟩ : braneTangent P Q ε p) :=
      .of_comp (braneTangent P Q ε p).subtype h1
    simpa using h2.fintype_card_le_finrank

/-- The volume form has values with the same phase, up to the sign, on all bases of a tangent
space. -/
theorem exists_det_eq_mul {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) {ε : ℝ} {p : Fin 3 → ℂ}
    (hp : p ∈ brane P Q ε) {v w : Fin 3 → Fin 3 → ℂ} (hv : ∀ i, v i ∈ braneTangent P Q ε p)
    (hi : LinearIndependent ℝ v) (hw : ∀ i, w i ∈ braneTangent P Q ε p) :
    ∃ d : ℝ, (Matrix.of w).det = d * (Matrix.of v).det := by
  have h1 : Submodule.span ℝ (Set.range v) = braneTangent P Q ε p := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (Set.range_subset_iff.2 hv)) ?_
    rw [finrank_span_eq_card hi, finrank_braneTangent hP hQ hp, Fintype.card_fin]
  have h2 (i : Fin 3) : ∃ c : Fin 3 → ℝ, ∑ j, c j • v j = w i :=
    (Submodule.mem_span_range_iff_exists_fun ℝ).1 (h1 ▸ hw i)
  choose c hc using h2
  have h3 : Matrix.of w = (Matrix.of c).map ofRealHom * Matrix.of v := by
    ext i j
    rw [Matrix.mul_apply, Matrix.of_apply, ← hc i]
    simp
  refine ⟨(Matrix.of c).det, ?_⟩
  rw [h3, Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ofRealHom_eq_coe]

/-- **The Maslov class of the brane is zero**: on a basis of a tangent space the holomorphic volume
form has a value whose real part is not zero.  So the phase of its square, which does not depend on
the basis, is a map from the brane to the circle that omits the point `-1`. -/
theorem re_det_ne_zero {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) {ε : ℝ} {p : Fin 3 → ℂ}
    (hp : p ∈ brane P Q ε) {v : Fin 3 → Fin 3 → ℂ} (hv : ∀ i, v i ∈ braneTangent P Q ε p)
    (hi : LinearIndependent ℝ v) : (Matrix.of v).det.re ≠ 0 := by
  obtain ⟨w, hw, hd⟩ := exists_frame hP hQ hp
  obtain ⟨d, h⟩ := exists_det_eq_mul hP hQ hp hv hi hw
  intro h0
  rw [h, re_ofReal_mul, h0, mul_zero] at hd
  exact hd.false

/-- **The Maslov index of every loop in the brane is zero**: along a loop a continuous phase `φ` of
the square of the volume form on the tangent spaces returns to its first value. -/
theorem phase_eq_of_loop {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) {ε : ℝ} {p : ℝ → Fin 3 → ℂ}
    (hp : ∀ t, p t ∈ brane P Q ε) (h01 : p 1 = p 0) {v : ℝ → Fin 3 → Fin 3 → ℂ}
    (hv : ∀ t i, v t i ∈ braneTangent P Q ε (p t)) (hi : ∀ t, LinearIndependent ℝ (v t))
    {φ : ℝ → ℝ} (hφ : Continuous φ)
    (h : ∀ t, (Matrix.of (v t)).det ^ 2 = ‖(Matrix.of (v t)).det‖ ^ 2 * exp (φ t * I)) :
    φ 1 = φ 0 := by
  have hne (t : ℝ) (k : ℤ) : φ t ≠ π + 2 * π * k := by
    intro h1
    have h2 : exp (φ t * I) = -1 := by
      rw [h1, ← exp_pi_mul_I, exp_eq_exp_iff_exists_int]
      exact ⟨k, by push_cast; ring⟩
    have h3 := congrArg re (h t)
    rw [h2, ← ofReal_pow, re_ofReal_mul, ← normSq_eq_norm_sq, normSq_apply, sq, mul_re] at h3
    simp only [neg_re, one_re] at h3
    exact re_det_ne_zero hP hQ (hp t) (hv t) (hi t) (mul_self_eq_zero.1 (by linarith))
  have hexp : exp (φ 1 * I) = exp (φ 0 * I) := by
    obtain ⟨d, hd⟩ := exists_det_eq_mul hP hQ (hp 0) (hv 0) (hi 0) (h01 ▸ hv 1)
    have h1 : (‖(Matrix.of (v 1)).det‖ ^ 2 : ℂ) ≠ 0 := by
      refine pow_ne_zero 2 (ofReal_ne_zero.2 (norm_ne_zero_iff.2 fun h0 => ?_))
      exact re_det_ne_zero hP hQ (hp 1) (hv 1) (hi 1) (by rw [h0, zero_re])
    refine mul_left_cancel₀ h1 ?_
    rw [← h 1, hd, norm_mul, norm_real, Real.norm_eq_abs, mul_pow, h 0]
    push_cast
    rw [mul_pow, ← ofReal_pow |d|, sq_abs]
    push_cast
    ring
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 hexp
  have hn' : φ 1 = φ 0 + 2 * π * n := by
    have h1 := congrArg im hn
    simp at h1
    linarith
  set k := ⌊(φ 0 - π) / (2 * π)⌋
  have h1 : φ 0 < π + 2 * π * (k + 1) := by
    have h2 := (div_lt_iff₀ Real.two_pi_pos).1 (Int.lt_floor_add_one ((φ 0 - π) / (2 * π)))
    linarith
  have h2 : π + 2 * π * k ≤ φ 0 := by
    have h3 := (le_div_iff₀ Real.two_pi_pos).1 (Int.floor_le ((φ 0 - π) / (2 * π)))
    linarith
  have hmem (c : ℝ) (hc : c ∈ Set.uIcc (φ 0) (φ 1)) : ∃ t, φ t = c :=
    let ⟨t, _, ht⟩ := intermediate_value_uIcc hφ.continuousOn hc
    ⟨t, ht⟩
  rcases lt_trichotomy n 0 with hn0 | rfl | hn0
  · have h3 : 2 * π * n ≤ 2 * π * (-1) := by
      refine mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le
      exact_mod_cast Int.le_sub_one_of_lt hn0
    obtain ⟨t, ht⟩ := hmem _ (Set.mem_uIcc.2 (.inr ⟨by linarith, h2⟩))
    exact absurd ht (hne t k)
  · simpa using hn'
  · have h3 : 2 * π * 1 ≤ 2 * π * n := by
      refine mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le
      exact_mod_cast hn0
    obtain ⟨t, ht⟩ := hmem _ (Set.mem_uIcc.2 (.inl ⟨h1.le, by linarith⟩))
    exact absurd ht (by exact_mod_cast hne t (k + 1))

end Supplements.TorusKnotBrane

end
