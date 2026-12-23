/-
Orientation-preserving diffeomorphisms of a finite-dimensional real normed space that rescale a
ball and fix everything outside a larger ball.
-/
import Canon.Lemmas.PlanarDomain.Diffeo.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Rescaling a ball by a diffeomorphism with small support

The affine maps `z ↦ b + c • (z - a)`, `c > 0`, are orientation-preserving diffeomorphisms
(`PlaneDiffeo.isOrientedDiffeo_affineHomeomorph`).

The main result, `PlaneDiffeo.exists_isOrientedDiffeo_dilation`, produces an
orientation-preserving diffeomorphism which is the dilation `z ↦ a + c • (z - a)` on a closed ball
of radius `ρ` about `a` and the identity outside the ball of radius `R`, whenever `ρ < R` and
`c * ρ < R`.  It is a composite of finitely many cut-off dilations of ratio close to `1`, each a
Lipschitz-small perturbation of the identity.  Together with
`PlaneDiffeo.exists_isOrientedDiffeo_translate` this moves and resizes round holes of planar
domains.
-/

open scoped NNReal ContDiff Topology
open Set Function Metric

noncomputable section

namespace PlaneDiffeo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The map `z ↦ b + c • (z - a)`, for `c ≠ 0`, as a homeomorphism. -/
def affineHomeomorph (a b : E) (c : ℝ) (hc : c ≠ 0) : E ≃ₜ E where
  toFun z := b + c • (z - a)
  invFun z := a + c⁻¹ • (z - b)
  left_inv z := by simp [smul_smul, inv_mul_cancel₀ hc]
  right_inv z := by simp [smul_smul, mul_inv_cancel₀ hc]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

omit [FiniteDimensional ℝ E] in
/-- The value of the affine homeomorphism `z ↦ b + c • (z - a)`. -/
theorem affineHomeomorph_apply (a b : E) (c : ℝ) (hc : c ≠ 0) (z : E) :
    affineHomeomorph a b c hc z = b + c • (z - a) := rfl

omit [FiniteDimensional ℝ E] in
/-- The map `z ↦ b + c • (z - a)` with `c > 0` is an orientation-preserving diffeomorphism. -/
theorem isOrientedDiffeo_affineHomeomorph (a b : E) {c : ℝ} (hc : 0 < c) :
    IsOrientedDiffeo (affineHomeomorph a b c hc.ne') where
  contDiff := by
    change ContDiff ℝ ∞ fun z : E => b + c • (z - a)
    fun_prop
  contDiff_symm := by
    change ContDiff ℝ ∞ fun z : E => a + c⁻¹ • (z - b)
    fun_prop
  det_pos z := by
    have h1 : HasFDerivAt (fun z : E => b + c • (z - a)) (c • ContinuousLinearMap.id ℝ E) z :=
      (((hasFDerivAt_id z).sub_const a).const_smul c).const_add b
    have h2 : fderiv ℝ (affineHomeomorph a b c hc.ne') z = c • ContinuousLinearMap.id ℝ E :=
      h1.fderiv
    rw [h2]
    have h3 : (c • ContinuousLinearMap.id ℝ E : E →L[ℝ] E).det =
        c ^ Module.finrank ℝ E * (ContinuousLinearMap.id ℝ E : E →L[ℝ] E).det := by
      change LinearMap.det (c • (LinearMap.id : E →ₗ[ℝ] E)) = _
      rw [LinearMap.det_smul]
      rfl
    have h4 : (ContinuousLinearMap.id ℝ E : E →L[ℝ] E).det = 1 := LinearMap.det_id
    rw [h3, h4, mul_one]
    exact pow_pos hc _

omit [FiniteDimensional ℝ E] in
/-- The cut-off dilation field `z ↦ χ(z) z` is Lipschitz, for a Lipschitz cut-off `χ` with values
in `[0, 1]` which vanishes outside the ball of radius `R`. -/
theorem lipschitzWith_cutoff_smul_self {χ : E → ℝ} {K : ℝ≥0} {R : ℝ} (hR : 0 ≤ R)
    (hK : LipschitzWith K χ) (h0 : ∀ z, R ≤ ‖z‖ → χ z = 0) (hb : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1) :
    LipschitzWith (1 + K * ⟨R, hR⟩) fun z => χ z • z := by
  refine LipschitzWith.of_dist_le_mul fun z z' => ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hKd := hK.dist_le_mul z z'
  rw [Real.dist_eq, dist_eq_norm] at hKd
  have key : ∀ u v : E, ‖v‖ ≤ R → ‖χ u • u - χ v • v‖ ≤ (1 + K * R) * ‖u - v‖ := by
    intro u v hv
    have hKuv := hK.dist_le_mul u v
    rw [Real.dist_eq, dist_eq_norm] at hKuv
    have e : χ u • u - χ v • v = χ u • (u - v) + (χ u - χ v) • v := by
      rw [smul_sub, sub_smul]
      abel
    rw [e]
    calc ‖χ u • (u - v) + (χ u - χ v) • v‖ ≤ ‖χ u • (u - v)‖ + ‖(χ u - χ v) • v‖ :=
          norm_add_le _ _
      _ = |χ u| * ‖u - v‖ + |χ u - χ v| * ‖v‖ := by rw [norm_smul, norm_smul]; rfl
      _ ≤ 1 * ‖u - v‖ + (K * ‖u - v‖) * R := by
          gcongr
          · rw [abs_of_nonneg (hb u).1]
            exact (hb u).2
      _ = (1 + K * R) * ‖u - v‖ := by ring
  push_cast
  rcases le_or_gt ‖z'‖ R with h | h
  · exact key z z' h
  · rcases le_or_gt ‖z‖ R with h' | h'
    · have := key z' z h'
      rwa [norm_sub_rev, norm_sub_rev z' z] at this
    · rw [h0 z h'.le, h0 z' h.le]
      simp only [zero_smul, sub_self, norm_zero]
      positivity

/-- One small dilation step: for a cut-off `χ` and a small real `t`, the map
`z ↦ z + t χ(z - a) (z - a)` is an orientation-preserving diffeomorphism. -/
theorem exists_isOrientedDiffeo_dilationStep {χ : E → ℝ} {K : ℝ≥0} {R : ℝ} (hR : 0 ≤ R)
    (hχ : ContDiff ℝ ∞ χ) (hK : LipschitzWith K χ) (h0 : ∀ z, R ≤ ‖z‖ → χ z = 0)
    (hb : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1) (a : E) {t : ℝ} (ht : |t| * (1 + K * R) < 1) :
    ∃ F : E ≃ₜ E, IsOrientedDiffeo F ∧ ∀ z, F z = z + t • χ (z - a) • (z - a) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hL0 := lipschitzWith_cutoff_smul_self hR hK h0 hb
  have hL1 : LipschitzWith (1 + K * ⟨R, hR⟩) fun z : E => χ (z - a) • (z - a) :=
    LipschitzWith.of_dist_le_mul fun z z' => by
      have := hL0.dist_le_mul (z - a) (z' - a)
      rwa [dist_sub_right] at this
  have hL2 : LipschitzWith (‖t‖₊ * (1 + K * ⟨R, hR⟩)) fun z : E => t • χ (z - a) • (z - a) :=
    LipschitzWith.of_dist_le_mul fun z z' => by
      have := hL1.dist_le_mul z z'
      rw [dist_eq_norm, ← smul_sub, norm_smul, NNReal.coe_mul, coe_nnnorm, mul_assoc]
      rw [dist_eq_norm] at this
      exact mul_le_mul_of_nonneg_left this (norm_nonneg t)
  have hc : ‖t‖₊ * (1 + K * ⟨R, hR⟩) < 1 := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    exact ht
  have hg : ContDiff ℝ ∞ fun z : E => t • χ (z - a) • (z - a) :=
    ((hχ.comp (contDiff_id.sub contDiff_const)).smul (contDiff_id.sub contDiff_const)).const_smul t
  exact ⟨_, isOrientedDiffeo_perturbation hL2 hc hg, fun z => rfl⟩

/-- Finitely many small dilation steps: the dilation of ratio `(1 + t) ^ n` about `a` on the
ball of radius `ρ`, as long as the successive images of that ball stay in the ball of radius `r`
where the cut-off is `1`; the identity outside the ball of radius `R`. -/
theorem exists_isOrientedDiffeo_dilationSteps {χ : E → ℝ} {K : ℝ≥0} {r R : ℝ} (hR : 0 ≤ R)
    (hχ : ContDiff ℝ ∞ χ) (hK : LipschitzWith K χ) (h1 : ∀ z, ‖z‖ ≤ r → χ z = 1)
    (h0 : ∀ z, R ≤ ‖z‖ → χ z = 0) (hb : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1) (a : E) {t : ℝ}
    (ht : |t| * (1 + K * R) < 1) (ht' : 0 ≤ 1 + t) (n : ℕ) :
    ∃ F : E ≃ₜ E, IsOrientedDiffeo F ∧
      (∀ (ρ : ℝ) (z : E), (∀ k : ℕ, k < n → (1 + t) ^ k * ρ ≤ r) → dist z a ≤ ρ →
        F z = a + (1 + t) ^ n • (z - a)) ∧
      ∀ z, R ≤ dist z a → F z = z := by
  induction n with
  | zero =>
    exact ⟨Homeomorph.refl E, IsOrientedDiffeo.refl, fun ρ z _ _ => by simp, fun z _ => rfl⟩
  | succ n ih =>
    obtain ⟨S, hS, hSz⟩ := exists_isOrientedDiffeo_dilationStep hR hχ hK h0 hb a ht
    obtain ⟨F, hF, hF1, hF0⟩ := ih
    refine ⟨F.trans S, hF.trans hS, fun ρ z hρ hz => ?_, fun z hz => ?_⟩
    · have e1 : F z = a + (1 + t) ^ n • (z - a) :=
        hF1 ρ z (fun k hk => hρ k (Nat.lt_succ_of_lt hk)) hz
      have e2 : ‖(1 + t) ^ n • (z - a)‖ ≤ r := by
        rw [norm_smul, Real.norm_of_nonneg (pow_nonneg ht' n)]
        refine le_trans ?_ (hρ n (Nat.lt_succ_self n))
        exact mul_le_mul_of_nonneg_left (by rwa [← dist_eq_norm]) (pow_nonneg ht' n)
      rw [Homeomorph.trans_apply, e1, hSz, add_sub_cancel_left, h1 _ e2, one_smul, pow_succ,
        add_assoc, smul_smul, ← add_smul]
      congr 2
      ring
    · rw [Homeomorph.trans_apply, hF0 z hz, hSz, h0 (z - a) (by rwa [← dist_eq_norm]), zero_smul,
        smul_zero, add_zero]

/-- **Rescaling a ball.** For `c > 0` and `0 < ρ < R` with `c * ρ < R` there is an
orientation-preserving diffeomorphism of `E` which is the dilation `z ↦ a + c • (z - a)` on the
closed ball of radius `ρ` about `a` and the identity outside the ball of radius `R` about
`a`. -/
theorem exists_isOrientedDiffeo_dilation (a : E) {c ρ R : ℝ} (hc : 0 < c) (hρ : 0 < ρ)
    (hρR : ρ < R) (hcρ : c * ρ < R) :
    ∃ F : E ≃ₜ E, IsOrientedDiffeo F ∧ (∀ z, dist z a ≤ ρ → F z = a + c • (z - a)) ∧
      ∀ z, R ≤ dist z a → F z = z := by
  have hr0 : 0 < max ρ (c * ρ) := lt_max_of_lt_left hρ
  have hrR : max ρ (c * ρ) < R := max_lt hρR hcρ
  have hR : 0 ≤ R := (hρ.trans hρR).le
  obtain ⟨χ, K, hχ, hK, h1, h0, hb⟩ := exists_lipschitz_cutoff (E := E) hr0 hrR
  have hL : 0 < 1 + (K : ℝ) * R := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * |Real.log c| * (1 + K * R) + |Real.log c|)
  have hlog : 0 ≤ |Real.log c| := abs_nonneg _
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hn1 : |Real.log c| < n := by nlinarith
  set x : ℝ := Real.log c / n with hx
  have hxabs : |x| = |Real.log c| / n := by rw [hx, abs_div, abs_of_pos hn0]
  have hx1 : |x| ≤ 1 := by
    rw [hxabs, div_le_one hn0]
    exact hn1.le
  have ht : |Real.exp x - 1| ≤ 2 * |x| := Real.abs_exp_sub_one_le hx1
  have htL : |Real.exp x - 1| * (1 + K * R) < 1 := by
    have h2 : 2 * |x| * (1 + K * R) < 1 := by
      rw [hxabs]
      have : 2 * (|Real.log c| / n) * (1 + K * R) = (2 * |Real.log c| * (1 + K * R)) / n := by ring
      rw [this, div_lt_one hn0]
      linarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht hL.le) h2
  have ht' : 0 ≤ 1 + (Real.exp x - 1) := by
    have := Real.exp_pos x
    linarith
  have hpowk : ∀ k : ℕ, (1 + (Real.exp x - 1)) ^ k = Real.exp (k * x) := by
    intro k
    rw [add_sub_cancel, ← Real.exp_nat_mul]
  have hpow : (1 + (Real.exp x - 1)) ^ n = c := by
    rw [hpowk, hx, mul_div_cancel₀ _ hn0.ne', Real.exp_log hc]
  obtain ⟨F, hF, hF1, hF0⟩ := exists_isOrientedDiffeo_dilationSteps hR hχ hK h1 h0 hb a htL ht' n
  refine ⟨F, hF, fun z hz => ?_, hF0⟩
  rw [hF1 ρ z ?_ hz, hpow]
  intro k hk
  rw [hpowk]
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk.le
  rcases le_total 0 (Real.log c) with h | h
  · have hx0 : 0 ≤ x := div_nonneg h hn0.le
    have h1' : Real.exp (k * x) ≤ c := by
      have : Real.exp (k * x) ≤ Real.exp (n * x) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hkn hx0)
      rwa [hx, mul_div_cancel₀ _ hn0.ne', Real.exp_log hc] at this
    exact le_trans (mul_le_mul_of_nonneg_right h1' hρ.le) (le_max_right _ _)
  · have hx0 : x ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hn0.le
    have h1' : Real.exp (k * x) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.2 (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) hx0)
    exact le_trans (by nlinarith) (le_max_left _ _)

end PlaneDiffeo
