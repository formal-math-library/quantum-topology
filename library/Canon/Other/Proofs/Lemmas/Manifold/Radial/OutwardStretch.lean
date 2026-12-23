import Canon.Other.Proofs.Lemmas.Manifold.Radial.Scale
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Outward stretches

A diffeomorphism of space that fixes a ball about the origin and moves each vector outwards along
its ray, as far as we like from a given larger radius on.

## Main results

* `Canon.exists_outwardStretch`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- For `0 ≤ a < b` and every `c` some diffeomorphism fixes the vectors up to length `a`, scales
each vector by a factor of at least one and makes those from length `b` on at least `c` long. -/
theorem exists_outwardStretch {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (c : ℝ) :
    ∃ Φ : E ≃ₘ[ℝ] E, (∀ v, ‖v‖ ≤ a → Φ v = v) ∧ (∀ v, ∃ r : ℝ, 1 ≤ r ∧ Φ v = r • v) ∧
      ∀ v, b ≤ ‖v‖ → c ≤ ‖Φ v‖ := by
  have hb : 0 < b := ha.trans_lt hab
  have he : 0 < expNegInvGlue (b ^ 2 - a ^ 2) := expNegInvGlue.pos_of_pos (by nlinarith)
  set k : ℝ := max c 0 / b / expNegInvGlue (b ^ 2 - a ^ 2)
  have hk : 0 ≤ k := div_nonneg (div_nonneg (le_max_right _ _) hb.le) he.le
  set f : ℝ → ℝ := fun u => 1 + k * expNegInvGlue (u - a ^ 2)
  have hf : ContDiff ℝ ∞ f := contDiff_const.add
    (contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)))
  have hf1 : ∀ u, 1 ≤ f u := fun u =>
    le_add_of_nonneg_right (mul_nonneg hk (expNegInvGlue.nonneg _))
  have hpos : ∀ u, 0 < f u := fun u => zero_lt_one.trans_le (hf1 u)
  have hmono : Monotone f := fun u w huw =>
    by
      have := mul_le_mul_of_nonneg_left
        (expNegInvGlue.monotone (sub_le_sub_right huw (a ^ 2))) hk
      simp only [f]
      linarith
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_of_bijective
    (contDiff_radialScaleAbout (c := (0 : E)) hf)
    (radialScaleAbout_bijective hf.continuous hpos hmono) fun v => by
      have hd := det_fderiv_radialScaleAbout_pos (c := (0 : E)) hf hpos hmono v
      exact ((LinearMap.isUnit_iff_range_eq_top _).1 ((LinearMap.isUnit_iff_isUnit_det _).2
        (isUnit_iff_ne_zero.2 hd.ne')) |> LinearMap.range_eq_top.1 |>
          LinearMap.injective_iff_surjective.2)
  have hap : ∀ v, Φ v = f (‖v‖ ^ 2) • v := fun v => by
    rw [hΦ]
    simp [radialScaleAbout]
  refine ⟨Φ, fun v hv => ?_, fun v => ⟨_, hf1 _, hap v⟩, fun v hv => ?_⟩
  · rw [hap]
    simp [f, expNegInvGlue.zero_of_nonpos
      (sub_nonpos.2 (pow_le_pow_left₀ (norm_nonneg v) hv 2))]
  · rw [hap, norm_smul, Real.norm_of_nonneg (hpos _).le]
    refine le_trans ?_ (mul_le_mul (hmono (pow_le_pow_left₀ hb.le hv 2)) hv hb.le (hpos _).le)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (show k * expNegInvGlue (b ^ 2 - a ^ 2) ≤
      f (b ^ 2) from le_add_of_nonneg_left zero_le_one) hb.le)
    rw [div_mul_cancel₀ _ he.ne', div_mul_cancel₀ _ hb.ne']
    exact le_max_left _ _

end Canon

end
