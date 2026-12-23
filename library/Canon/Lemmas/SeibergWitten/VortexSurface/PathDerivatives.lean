/-
The derivatives of small perturbations near a path of pairs.
-/
import Canon.Lemmas.MonopoleFloer.Levels.FlowLimits
import Canon.Lemmas.MonopoleFloer.Stable.NearDerivatives
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.PathFamilies
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.FieldLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Basic
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Derivatives of small perturbations near a path

The derivatives of the small members of a tame family of perturbations are small at the pairs near a
given one.  They are so uniformly along a path with limits at both ends.

## Main result

* `FurtherProofs.MonopoleKnot.TameFamily.exists_forall_fieldNorm_fieldDerivative_le`
-/

open Filter Manifold MonopoleFloer Set
open scoped Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- **Small perturbations have small derivatives** near a path of pairs with limits at both ends, up
to gauge transformations. -/
theorem TameFamily.exists_forall_fieldNorm_fieldDerivative_le {D : SliceDatum} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (Q : TameFamily D.isLocalFrameOn D.field E) {x y : MonopoleFloer.Field D.Slice}
    {z : ℝ → MonopoleFloer.Field D.Slice} (hz : IsSmoothFamily z)
    (hx : TendsToField D.frame atBot z x) (hy : TendsToField D.frame atTop z y) {η : ℝ}
    (hη : 0 < η) : ∃ r > 0, ∀ ε : E, ‖ε‖ ≤ r → ∀ t x', IsSmoothField x' → (∃ g ∈ gaugeGroup D.Slice,
      fieldNorm D.frame 2 (gaugeField D.isLocalFrameOn D.field g x' - z t) ≤ r) →
        ∀ v, IsSmoothField v → fieldNorm D.frame 0 (fieldDerivative (Q.map ε) ![v] x') ≤
          η * fieldNorm D.frame 0 v := by
  have he := D.isLocalFrameOn
  have hn := SeibergWitten.contMDiff_direction he D.field D.contMDiff_field D.field_ne_zero
  have hs := isSmoothField_slice hz
  have hx0 := hx.isSmoothField he hs
  have hy0 := hy.isSmoothField he hs
  by_contra! H
  choose ε hε t x' hx' hg v hv hlt using fun n : ℕ => H (1 / ((n : ℝ) + 1)) (by positivity)
  choose g hg hgx using hg
  obtain ⟨τ, φ, hφ, hτ⟩ := CompactSpace.tendsto_subseq fun n => (t n : EReal)
  obtain ⟨w, hw, hzw⟩ : ∃ w, IsSmoothField w ∧
      Tendsto (fun n => fieldNorm D.frame 2 (z (t (φ n)) - w)) atTop (𝓝 0) := by
    induction τ with
    | bot => exact ⟨x, hx0, ((tendsToField_iff he hs hx0).1 hx 2).comp
        (EReal.tendsto_coe_nhds_bot_iff.1 hτ)⟩
    | top => exact ⟨y, hy0, ((tendsToField_iff he hs hy0).1 hy 2).comp
        (EReal.tendsto_coe_nhds_top_iff.1 hτ)⟩
    | coe τ =>
      have h := (continuous_fieldNorm_family he (z := fun t => z t - z τ) ⟨hz.1.sub
        ((hs τ).1.comp contMDiff_snd), hz.2.sub ((hs τ).2.comp contMDiff_snd)⟩ 2).tendsto τ
      rw [sub_self, fieldNorm_zero_field he] at h
      exact ⟨z τ, hs τ, h.comp (EReal.tendsto_coe.1 hτ)⟩
  have h0 : Tendsto (fun n : ℕ => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have h1 (n : ℕ) := isSmoothField_gaugeField (he := he) hn (hg n) (hx' n)
  have h2 := Q.eventually_fieldNorm_fieldDerivative_le (fun n => h1 (φ n)) hw (squeeze_zero
    (fun n => Real.sqrt_nonneg _) (fun n => ?_) (add_zero (0 : ℝ) ▸ h0.add hzw))
      (squeeze_zero_norm (fun n => hε (φ n)) h0) hη
  · obtain ⟨n, hn⟩ := h2.exists
    exact (hlt (φ n)).not_ge (fieldNorm_fieldDerivative_le_of_gaugeField (Q.isTame _)
      D.contMDiff_field D.field_ne_zero (hg _) (hx' _) hn (hv _))
  · have h3 := fieldNorm_add_le he 2 (isSmoothField_sub (h1 (φ n)) (hs (t (φ n))))
      (isSmoothField_sub (hs (t (φ n))) hw)
    rw [sub_add_sub_cancel] at h3
    exact h3.trans (add_le_add_left (hgx _) _)

end FurtherProofs.MonopoleKnot
