/-
Solutions with the weights of decaying sections.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.OrientationDecay

/-!
# Solutions with the weights of decaying sections

If the operator converges exponentially to two ends whose gaps reach to the decaying weights, a
solution with some weights in them and a decaying right hand side decays.  This includes ends
with a kernel, by centres of the gaps beside zero.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_sections_decay`: the decay.
-/

open Set Real
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {i A : S →ₗ[ℝ] H} {B : ℝ → H →L[ℝ] H} {f x : ℝ → H}

variable {κ K r : ℝ} (hκ : 0 < κ) (hB : Continuous B) (hx : IsWeak i A B f x)

include hκ hB hx in
/-- **Decay of sections.**  When the gaps around `gp` and `gm` reach to the decaying weights, a
solution with weights in them and a decaying right hand side decays. -/
theorem exists_sections_decay {Bp Bm : H →L[ℝ] H} {gp gm μp μm a b : ℝ}
    (hKp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ K * exp (-κ * t))
    (hKm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ K * exp (κ * t))
    (hp : IsEndGap i A (Bp - gp • ContinuousLinearMap.id ℝ H) μp)
    (hm : IsEndGap i A (Bm - gm • ContinuousLinearMap.id ℝ H) μm)
    (hgp : gp ≤ μp ∧ -μp < gp) (hgm : -μm ≤ gm ∧ gm < μm)
    (ha : |a - gm| < μm) (hb : |b - gp| < μp) (hxw : x ∈ weightedBounded (weightExponent a b))
    (hr : 0 < r) (hf : f ∈ weightedBounded (weightExponent (-r) r)) :
    ∃ r₂ > 0, x ∈ weightedBounded (weightExponent (-r₂) r₂) := by
  obtain ⟨hxc, ⟨Cm, hCm⟩, ⟨Cp, hCp⟩⟩ := mem_weightedBounded_weightExponent_iff.1 hxw
  obtain ⟨hfc, ⟨Dm, hDm⟩, ⟨Dp, hDp⟩⟩ := mem_weightedBounded_weightExponent_iff.1 hf
  set q := min r (min ((μp + gp) / 2) ((μm - gm) / 2)) with hq
  have hq0 : 0 < q := lt_min hr (lt_min (by linarith [hgp.2]) (by linarith [hgm.2]))
  have hqr : q ≤ r := min_le_left _ _
  have hqp : q ≤ (μp + gp) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hqm : q ≤ (μm - gm) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨Cp', hCp'⟩ := exists_norm_le_exp_of_gap_atTop hp hκ hB hx hfc hxc hb
    (abs_lt.2 ⟨by linarith [hgp.1], by linarith [hgp.2]⟩) hKp hCp (D := |Dp|)
    (fun t ht => (hDp t ht).trans (mul_le_mul (le_abs_self Dp)
      (exp_le_exp.2 (by nlinarith : -r * t ≤ -q * t)) (exp_pos _).le (abs_nonneg Dp)))
  obtain ⟨Cm', hCm'⟩ := exists_norm_le_exp_of_gap_atBot hm hκ hB hx hfc hxc ha
    (r := -q) (abs_lt.2 ⟨by linarith [hgm.2], by linarith [hgm.1]⟩) hKm hCm (D := |Dm|)
    (fun t ht => (hDm t ht).trans (mul_le_mul (le_abs_self Dm)
      (exp_le_exp.2 (by nlinarith : - -r * t ≤ - -q * t)) (exp_pos _).le (abs_nonneg Dm)))
  exact ⟨q, hq0, mem_weightedBounded_weightExponent_iff.2 ⟨hxc, ⟨Cm', hCm'⟩, ⟨Cp', hCp'⟩⟩⟩

end FarTopology.InstantonClosed.Cylinder
