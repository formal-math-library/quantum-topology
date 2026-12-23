import Canon.Other.Proofs.Knot.Sphere.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# A ball of `ℝ³` in the radial projection of a plane

On a ball as large as wished a homeomorphism of the three-sphere is the radial projection of the
hyperplane at height `-1`: it carries the point `p` to the point `(p, -1)` scaled to length one.
-/

noncomputable section

open Real

namespace Canon.SphereThree

/-- A homeomorphism of `ℝ³` extends to one of the sphere which keeps the pole. -/
theorem exists_homeomorph_extend (e : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) :
    ∃ Ω : SphereThree ≃ₜ SphereThree, ∀ p, Ω (toSphereThree p) = toSphereThree (e p) := by
  let B := OnePoint.equivOfIsEmbeddingOfRangeEq northPole toSphereThree
    isOpenEmbedding_toSphereThree.isEmbedding range_toSphereThree
  refine ⟨B.symm.trans (e.onePointCongr.trans B), fun p => ?_⟩
  have h : B.symm (toSphereThree p) = (p : OnePoint _) := by
    rw [Homeomorph.symm_apply_eq]
    rfl
  simp only [Homeomorph.trans_apply, h]
  rfl

/-- The factor which turns the radial projection of the plane into inverse stereographic
projection, kept constant from the radius `M` on. -/
def shrinkFactor (M r : ℝ) : ℝ := (1 + √(1 + (min r M) ^ 2))⁻¹

/-- The inverse factor. -/
def stretchFactor (M t : ℝ) : ℝ := 2 / (1 - (min t (shrinkFactor M M * M)) ^ 2)

/-- Within the radius `M` the stretching undoes the shrinking, and the shrunk radii grow. -/
theorem shrinkFactor_spec {M r : ℝ} (hr : 0 ≤ r) (hrM : r ≤ M) :
    shrinkFactor M r * r < 1 ∧ 2 / (1 - (shrinkFactor M r * r) ^ 2) * shrinkFactor M r = 1 ∧
      shrinkFactor M r * r ≤ shrinkFactor M M * M := by
  have hR := sq_sqrt (show 0 ≤ 1 + r ^ 2 by positivity)
  have hR' := sq_sqrt (show 0 ≤ 1 + M ^ 2 by positivity)
  have h0 := sqrt_nonneg (1 + r ^ 2)
  have h0' := sqrt_nonneg (1 + M ^ 2)
  have hlt : r < 1 + √(1 + r ^ 2) := by nlinarith
  simp only [shrinkFactor, min_eq_left hrM, min_self, inv_mul_eq_div]
  refine ⟨(div_lt_one (by positivity)).2 hlt, ?_, ?_⟩
  · have hd : (1 : ℝ) - (r / (1 + √(1 + r ^ 2))) ^ 2 = 2 / (1 + √(1 + r ^ 2)) := by
      field_simp
      linear_combination hR
    rw [hd, div_div_eq_mul_div]
    field_simp
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : (r * √(1 + M ^ 2)) ^ 2 ≤ (M * √(1 + r ^ 2)) ^ 2 := by
      simp only [mul_pow, hR, hR']
      nlinarith [pow_le_pow_left₀ hr hrM 2]
    nlinarith [abs_le_of_sq_le_sq' hsq (mul_nonneg (hr.trans hrM) h0)]

variable (M : ℝ)

/-- **Radial projection of a plane.** Up to the radius `M` a homeomorphism of the sphere is the
radial projection of the hyperplane at height `-1`. -/
theorem exists_homeomorph_radialProjection (hM : 0 ≤ M) :
    ∃ Ω : SphereThree ≃ₜ SphereThree, ∀ p : EuclideanSpace ℝ (Fin 3), ‖p‖ ≤ M →
      (Ω (toSphereThree p) : EuclideanSpace ℝ (Fin 4)) =
        (√(1 + ‖p‖ ^ 2))⁻¹ • !₂[p 0, p 1, p 2, -1] := by
  set tM := shrinkFactor M M * M
  have hc : ∀ r, 0 < shrinkFactor M r := fun r => inv_pos.2 (by positivity)
  obtain ⟨htM, hMM, -⟩ := shrinkFactor_spec hM le_rfl
  have ht0 : 0 ≤ tM := mul_nonneg (hc M).le hM
  have hd : ∀ t, 0 ≤ t → 0 < stretchFactor M t := fun t ht => by
    have : min t tM < 1 := (min_le_right _ _).trans_lt htM
    have : 0 ≤ min t tM := le_min ht ht0
    exact div_pos two_pos (by nlinarith)
  have hbeyond : ∀ t, tM ≤ t → stretchFactor M t = (shrinkFactor M M)⁻¹ := fun t ht => by
    rw [stretchFactor, min_eq_right ht]
    exact eq_inv_of_mul_eq_one_left hMM
  have hcM : ∀ r, M ≤ r → shrinkFactor M r = shrinkFactor M M := fun r hr => by
    simp only [shrinkFactor, min_eq_right hr, min_self]
  have hinv : ∀ r, 0 ≤ r →
      stretchFactor M (shrinkFactor M r * r) * shrinkFactor M r = 1 := by
    intro r hr
    rcases le_total r M with h | h
    · obtain ⟨-, h2, h3⟩ := shrinkFactor_spec hr h
      rw [stretchFactor, min_eq_left h3]
      exact h2
    · rw [hcM r h, hbeyond _ (mul_le_mul_of_nonneg_left h (hc M).le),
        inv_mul_cancel₀ (hc M).ne']
  have hinv' : ∀ t, 0 ≤ t →
      shrinkFactor M (stretchFactor M t * t) * stretchFactor M t = 1 := by
    intro t ht
    rcases le_total t tM with h | h
    · have hlt : t < 1 := h.trans_lt htM
      have ht1 : 0 < 1 - t ^ 2 := by nlinarith
      have htM1 : 0 < 1 - tM ^ 2 := by nlinarith
      rw [stretchFactor, min_eq_left h, shrinkFactor, min_eq_left]
      · rw [show 1 + (2 / (1 - t ^ 2) * t) ^ 2 = ((1 + t ^ 2) / (1 - t ^ 2)) ^ 2 by
          field_simp; ring, sqrt_sq (by positivity)]
        field_simp
        ring
      · have hmono : 2 / (1 - t ^ 2) * t ≤ 2 / (1 - tM ^ 2) * tM := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ ht1 htM1]
          nlinarith [mul_nonneg (sub_nonneg.2 h) (mul_nonneg ht ht0)]
        refine hmono.trans (le_of_eq ?_)
        simp only [tM, ← mul_assoc, hMM, one_mul]
    · have h' : M ≤ stretchFactor M t * t := by
        rw [hbeyond t h, inv_mul_eq_div, le_div_iff₀ (hc M), mul_comm]
        exact h
      rw [hcM _ h', hbeyond t h, mul_inv_cancel₀ (hc M).ne']
  have hcc : Continuous (shrinkFactor M) := by
    unfold shrinkFactor
    exact Continuous.inv₀ (by fun_prop) fun r => by positivity
  have hdc : Continuous fun q : EuclideanSpace ℝ (Fin 3) => stretchFactor M ‖q‖ := by
    unfold stretchFactor
    refine Continuous.div continuous_const (by fun_prop) fun q => ?_
    have h1 : min ‖q‖ tM < 1 := (min_le_right _ _).trans_lt htM
    have h2 : 0 ≤ min ‖q‖ tM := le_min (norm_nonneg q) ht0
    nlinarith
  let h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun p => shrinkFactor M ‖p‖ • p
      invFun := fun q => stretchFactor M ‖q‖ • q
      left_inv := fun p => by
        simp only []
        rw [norm_smul, Real.norm_of_nonneg (hc _).le, smul_smul, hinv _ (norm_nonneg p), one_smul]
      right_inv := fun q => by
        simp only []
        rw [norm_smul, Real.norm_of_nonneg (hd _ (norm_nonneg q)).le, smul_smul,
          hinv' _ (norm_nonneg q), one_smul]
      continuous_toFun := (hcc.comp continuous_norm).smul continuous_id
      continuous_invFun := hdc.smul continuous_id }
  obtain ⟨Ω, hΩ⟩ := exists_homeomorph_extend h
  refine ⟨Ω, fun p hp => ?_⟩
  rw [hΩ]
  have hR := sq_sqrt (show 0 ≤ 1 + ‖p‖ ^ 2 by positivity)
  have hpos : 0 < √(1 + ‖p‖ ^ 2) := sqrt_pos.2 (by positivity)
  set R := √(1 + ‖p‖ ^ 2) with hRdef
  have hp3 : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = R ^ 2 - 1 := by
    rw [hR, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    ring
  have hh : h p = (1 + R)⁻¹ • p := by
    show shrinkFactor M ‖p‖ • p = _
    rw [shrinkFactor, min_eq_left hp]
  have hs : sqLength (h p) + 1 = 2 * R / (1 + R) := by
    simp only [hh, sqLength, PiLp.smul_apply, smul_eq_mul, mul_pow]
    rw [show ((1 + R)⁻¹) ^ 2 * p 0 ^ 2 + ((1 + R)⁻¹) ^ 2 * p 1 ^ 2 + ((1 + R)⁻¹) ^ 2 * p 2 ^ 2 =
      ((1 + R)⁻¹) ^ 2 * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) by ring, hp3]
    field_simp
    ring
  have hs' : sqLength (h p) - 1 = -(2 / (1 + R)) := by
    rw [show sqLength (h p) - 1 = sqLength (h p) + 1 - 2 by ring, hs]
    field_simp
    ring
  ext k
  fin_cases k <;> simp [toSphereThree, mk', hs, hs'] <;>
    (try rw [hh]) <;> (try simp) <;> field_simp

end Canon.SphereThree

end
