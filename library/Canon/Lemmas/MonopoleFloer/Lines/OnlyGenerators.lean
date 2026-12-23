/-
One generator with a label, in the complexes of all data with labels.
-/
import Canon.Lemmas.MonopoleFloer.Lines.LabelledData
import Canon.Lemmas.MonopoleFloer.Lines.OneMonopole

/-!
# The only generator with a label

Let the monopoles for a one-form lie in clusters, and let one cluster consist of one nondegenerate
monopole, up to gauge transformations.  Then the complexes of near perturbations have one generator
with the label of this cluster, for all allowed pairs and all labels of the generators.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsClusterLabelling.eventually_exists_label_eq_iff`
-/

open Filter Manifold MonopoleFloer Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- **One monopole with a label** gives one generator with it, for near perturbations. -/
theorem SliceDatum.IsClusterLabelling.eventually_exists_label_eq_iff {D : SliceDatum} {Λ : Type*}
    {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)}
    {w : ℝ → D.Slice → Fin 3 → ℝ} {κ a η E t : ℝ} {b : ℝ → ℝ} {m : GradedLabel A}
    {x : MonopoleFloer.Field D.Slice} (h : D.IsClusterLabelling lab w κ b a η E) (ht : t ∈ Icc 0 1)
    {q : ℕ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    (hq : D.TendsToForm q (w t)) (hx : (D.perturb (h.isTame t)).IsNondegenerate x) (hxm : x ∈ lab m)
    (hu : ∀ y, IsStationary D.isLocalFrameOn D.field (fun _ => (w t, 0)) y → ∀ l, y ∈ lab l →
      l.label = m.label → ∃ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g x = y)
    (ha : A m.label ≤ a) : ∀ᶠ k in atTop, ∀ X : D.LabelledDatum lab a, X.perturbation = q k →
      ∃ g, ∀ i, X.label i = m.label ↔ i = g := by
  obtain ⟨x', -, h1⟩ := h.exists_tendsto ht hq hx hxm hu
  filter_upwards [h1] with k ⟨h2, h3, _, h4⟩ X hX
  rw [← hX] at h3 h4
  have h5 : X.toChange.datum.IsGenerator (x' k) := ⟨h3, X.mem_allowed h3.toIsStationary h2 ha⟩
  obtain ⟨g, -, h6, h7⟩ := X.hasClusters.exists_forall_eq h5 h2 ha h4
  exact ⟨g, fun i => ⟨h7 i, fun hi => hi ▸ h6⟩⟩

end FurtherProofs.MonopoleKnot
