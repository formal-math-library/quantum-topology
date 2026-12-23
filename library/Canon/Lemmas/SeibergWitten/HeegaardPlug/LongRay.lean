/-
The direction of the field near the long ray of a handle.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscSetting
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HolomorphicBoxes

/-!
# The direction of the field near a long ray

Near the long ray of a handle the field has the direction of the ray on the ray only, also if there
is a barrier.

## Main result

* `SeibergWitten.HeegaardPlug.Handle.HasLongRay.eq_zero_of_field`
-/

open Set Topology

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **Near a long ray** the field has the direction of the ray on the ray only. -/
theorem Handle.HasLongRay.eq_zero_of_field {w d l a₀ a₁ b₁ : ℝ} {H H' : Handle w d}
    (h : H.HasLongRay l a₀ a₁ b₁) (hH : H.IsRaised H' a₁ b₁) (hw : 1 / 4 < H.tubeWidth) {p : ℂ × ℝ}
    (hp : p.1.re ∈ Icc (-1 / 2) (b₁ + l)) (hp' : p.1.im ^ 2 + p.2 ^ 2 ≤ 1 / 16)
    (h₀ : 0 < H'.field (spacePoint p) 0) (h₁ : H'.field (spacePoint p) 1 = 0)
    (h₂ : H'.field (spacePoint p) 2 = 0) : 0 ≤ p.1.re ∧ p.1.im = 0 ∧ p.2 = 0 := by
  have h3 : p ∈ rayDomain H.tubeLength H.tubeWidth := by
    obtain h3 | h3 := le_or_gt p.1.re 0
    · refine .inl ?_
      change ‖p.1‖ ^ 2 + p.2 ^ 2 < 1
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      nlinarith [hp.1]
    · exact .inr ⟨⟨h3, by linarith [hp.2, h.add_le_tubeLength]⟩,
        (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.2]) (by norm_num)).trans_lt hw,
        (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.1.im]) (by norm_num)).trans_lt hw⟩
  refine ⟨le_of_not_gt fun h4 => ?_,
    hH.eq_zero_of_field p h3 (by rw [h.rate_eq_of_le _ hp.2]; exact one_pos) h₁ h₂⟩
  have h5 : H'.field (spacePoint p) = H.field (spacePoint p) := by
    refine ExactField.field_eq_of_eventually (E := H'.toExactField) (G := H.toExactField) ?_
      fun k => by rw [hH.frame_eq]
    have h5 : ContinuousAt (fun x : EuclideanSpace ℝ (Fin 3) => x 0) (spacePoint p) := by fun_prop
    filter_upwards [h5.eventually_lt_const h4] with x hx
    exact hH.form_eq x fun h6 => by linarith [h6.1, h.one_le, h.nine_le, h.add_le]
  rw [h5, H.isFlatRay.field_apply p h3] at h₀
  have h6 : 0 < H.speed p.1.re := by simpa using h₀
  have h7 := H.isRayProfile.pos (-p.1.re) (by linarith)
  rw [H.isRayProfile.odd] at h7
  linarith

end SeibergWitten.HeegaardPlug
