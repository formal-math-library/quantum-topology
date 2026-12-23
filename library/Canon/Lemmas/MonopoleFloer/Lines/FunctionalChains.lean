/-
The functional and the degrees along chains of trajectories.
-/
import Canon.Lemmas.MonopoleFloer.Lines.FallingLabels

/-!
# The functional along chains of trajectories

The functional falls along a trajectory, and the degree changes by its flow.  Neither is invariant
under gauge transformations, but a trajectory can be moved to any representative of one of its ends.
So both facts hold along chains of trajectories, for representatives of the ends that fit together.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_functional_le_of_isLower`: chains seen from their
  start.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_le_functional_of_isLower`: chains seen from their
  end.
-/

open MonopoleFloer Relation

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum}

/-- The ends of a trajectory, and its gauge transforms. -/
private theorem exists_gaugeField_of_isLower {p q : D.CriticalClass × ℤ} (h : D.IsLower p q) :
    ∃ x y, p.1.IsRepresentedBy x ∧ q.1.IsRepresentedBy y ∧ ∀ γ ∈ gaugeGroup D.Slice,
      D.functional (gaugeField D.isLocalFrameOn D.field γ y) ≤
        D.functional (gaugeField D.isLocalFrameOn D.field γ x) ∧
      ∃ k, D.HasDegree (gaugeField D.isLocalFrameOn D.field γ x) k ∧
        D.HasDegree (gaugeField D.isLocalFrameOn D.field γ y) (k - (p.2 - q.2)) := by
  obtain ⟨x, y, w, hx, hy, hw, h1⟩ := h
  refine ⟨x, y, hx, hy, fun γ hγ => ?_⟩
  have hxs := hx.isMonopole.smooth
  have hys := hy.isMonopole.smooth
  have hxs' := (hx.gaugeField hγ).isMonopole.smooth
  have hys' := (hy.gaugeField hγ).isMonopole.smooth
  have h2 := integral_gradient_le hxs' hys' (hw.gaugeField D.contMDiff_field D.field_ne_zero
    D.isTame hxs hys hγ) (le_refl 0)
  rw [intervalIntegral.integral_same] at h2
  obtain ⟨k, hk⟩ := exists_hasFlow (zeroPart_mem_symmOps hxs')
  obtain ⟨l, hl⟩ := exists_hasFlow (zeroPart_mem_symmOps hys')
  have h3 := HasDegree.sub_eq_flow hk hl hxs' hys'
  rw [flow_gaugeField_gaugeField hγ hxs hys, h1] at h3
  exact ⟨by linarith, k, hk, by rwa [← h3, sub_sub_cancel]⟩

/-- **The functional falls along chains of trajectories**, for representatives that fit together. -/
theorem exists_functional_le_of_isLower {g g' : D.CriticalClass} {k k' : ℤ}
    (h : ReflTransGen D.IsLower (g, k) (g', k')) {x : MonopoleFloer.Field D.Slice}
    (hx : g.IsRepresentedBy x) : ∃ y, g'.IsRepresentedBy y ∧ D.functional y ≤ D.functional x ∧
      ∀ d, D.HasDegree x d → D.HasDegree y (d - (k - k')) := by
  suffices H : ∀ p, ReflTransGen D.IsLower (g, k) p → ∃ y, p.1.IsRepresentedBy y ∧
      D.functional y ≤ D.functional x ∧ ∀ d, D.HasDegree x d → D.HasDegree y (d - (k - p.2)) from
    H _ h
  intro p hp
  induction hp with
  | refl => exact ⟨x, hx, le_rfl, by simp⟩
  | tail _ hq ih =>
    obtain ⟨y, hy, h1, h2⟩ := ih
    obtain ⟨y', z, hy', hz, h3⟩ := exists_gaugeField_of_isLower hq
    obtain ⟨γ, hγ, rfl⟩ := hy'.iff.1 hy
    obtain ⟨h3, l, hl, h4⟩ := h3 γ hγ
    refine ⟨_, hz.gaugeField hγ, h3.trans h1, fun d hd => ?_⟩
    convert h4 using 1
    have := (h2 d hd).eq hl
    omega

/-- The same chains, seen from their end. -/
theorem exists_le_functional_of_isLower {g g' : D.CriticalClass} {k k' : ℤ}
    (h : ReflTransGen D.IsLower (g, k) (g', k')) {y : MonopoleFloer.Field D.Slice}
    (hy : g'.IsRepresentedBy y) : ∃ x, g.IsRepresentedBy x ∧ D.functional y ≤ D.functional x ∧
      ∀ d, D.HasDegree y d → D.HasDegree x (d + (k - k')) := by
  suffices H : ∀ p, ReflTransGen D.IsLower p (g', k') → ∃ x, p.1.IsRepresentedBy x ∧
      D.functional y ≤ D.functional x ∧ ∀ d, D.HasDegree y d → D.HasDegree x (d + (p.2 - k')) from
    H _ h
  intro p hp
  induction hp using ReflTransGen.head_induction_on with
  | refl => exact ⟨y, hy, le_rfl, by simp⟩
  | head hq _ ih =>
    obtain ⟨x, hx, h1, h2⟩ := ih
    obtain ⟨z, x', hz, hx', h3⟩ := exists_gaugeField_of_isLower hq
    obtain ⟨γ, hγ, rfl⟩ := hx'.iff.1 hx
    obtain ⟨h3, l, hl, h4⟩ := h3 γ hγ
    refine ⟨_, hz.gaugeField hγ, h1.trans h3, fun d hd => ?_⟩
    convert hl using 1
    have := (h2 d hd).eq h4
    omega

end FurtherProofs.MonopoleKnot.SliceDatum
