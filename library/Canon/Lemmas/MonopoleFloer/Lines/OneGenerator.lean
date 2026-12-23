/-
A single generator with a label for perturbations near a one-form.
-/
import Canon.Lemmas.MonopoleFloer.Lines.LabelledData
import Canon.Lemmas.MonopoleFloer.Lines.OneMonopole

/-!
# One generator with a label

Let the monopoles for a one-form lie in clusters.  If a cluster consists of one nondegenerate
monopole, up to gauge transformations, then the complexes for near perturbations have one generator
with this label, near the monopole.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsClusterLabelling.eventually_exists_isRepresentedBy`
-/

open Filter Manifold MonopoleFloer Set

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

/-- **One generator has the label** of a nondegenerate monopole that is alone with it, for data near
the one-form. It is near this monopole. -/
theorem IsClusterLabelling.eventually_exists_isRepresentedBy {D : SliceDatum} {Λ : Type*}
    {A : Λ → ℝ} {w : ℝ → D.Slice → Fin 3 → ℝ}
    {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {h a ε E t : ℝ} {b : ℝ → ℝ}
    (hw : D.IsClusterLabelling lab w h b a ε E) (ht : t ∈ Icc 0 1)
    {q : ℕ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice} (hq : D.TendsToForm q (w t))
    {x : MonopoleFloer.Field D.Slice} (hx : (D.perturb (hw.isTame t)).IsNondegenerate x)
    {m : GradedLabel A} (hm : x ∈ lab m) (hma : A m.label ≤ a)
    (hu : ∀ {y l}, IsStationary D.isLocalFrameOn D.field (fun _ => (w t, 0)) y → y ∈ lab l →
      l.label = m.label → ∃ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g y = x)
    {r : ℝ} (hr : 0 < r) : ∀ᶠ n in atTop, ∀ X : D.LabelledDatum lab a, X.perturbation = q n →
      ∃ σ, X.label σ = m.label ∧ (∀ g, X.label g = m.label → g = σ) ∧
        (∀ k, (D.perturb (hw.isTame t)).HasDegree x k → X.degree σ = k - m.degree) ∧
        ∃ x', σ.IsRepresentedBy x' ∧ IsNearPair D.isLocalFrameOn D.field 0 r x' x := by
  obtain ⟨x', hx'x, h1⟩ := hw.exists_tendsto ht hq hx hm fun y hy l hl hlm => by
    obtain ⟨g, hg, rfl⟩ := hu hy hl hlm
    exact ⟨_, inv_mem_gaugeGroup hg, gaugeField_inv_gaugeField D.field_ne_zero hg y⟩
  filter_upwards [h1, hx'x.eventually_le_const hr] with n ⟨h2, h3, h4, h5⟩ h6 X hX
  rw [← hX] at h3 h4 h5
  obtain ⟨σ, hσ, h7, h8⟩ := HasClusters.exists_forall_eq (D := X.datum) X.hasClusters
    ⟨h3, X.mem_allowed h3.toIsStationary h2 hma⟩ h2 hma h5
  exact ⟨σ, h7, h8, fun k hk => (X.hasClusters.eq_of_mem hσ (h4 X.isTame k hk) h2).2, x' n, hσ, _,
    const_mem_gaugeGroup norm_one, by rwa [gaugeField_one]⟩

end FurtherProofs.MonopoleKnot.SliceDatum
