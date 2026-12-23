/-
The labels of near perturbations of a one-form fall along chains of trajectories.
-/
import Canon.Lemmas.MonopoleFloer.Lines.ClusterActions
import Canon.Lemmas.MonopoleFloer.Lines.FallingLabels
import Canon.Lemmas.MonopoleFloer.Lines.RegionMaps

/-!
# Labelled data near a one-form

The stationary pairs of a one-form may lie in clusters with labels that do not rise along
trajectories.  Then the labels fall along chains of trajectories of near labelled data.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsClusterLabelling.eventually_hasFallingLabels`.
-/

open Filter MonopoleFloer Set
open scoped ContDiff Manifold

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y} {s : ℝ}
  {Λ : Type*} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)}
  {w : ℝ → Y → Fin 3 → ℝ} {κ : ℝ} {b : ℝ → ℝ} {a η E : ℝ}

/-- **The labels fall** along chains of trajectories of labelled data near a one-form. -/
theorem IsClusterLabelling.eventually_hasFallingLabels
    (h : (P.datum s).IsClusterLabelling lab w κ b a η E) (hκ : 0 < κ) (hη : 2 * η ≤ 1)
    (hE : 5 * ((a + 4) / κ) + 2 ≤ E) {t : ℝ} (ht : t ∈ Icc 0 1)
    {X : ℕ → (P.datum s).LabelledDatum lab a}
    (hX : (P.datum s).TendsToForm (fun n => (X n).perturbation) (w t)) {l : GradedLabel A}
    (hl : A l.label ≤ a) : ∀ᶠ n in atTop, (X n).HasFallingLabels l := by
  obtain ⟨ρ, hρ, h1⟩ := hX.exists_keepsLabels h.isLabelling (h.isTame t)
    (h.keepsLabels ht (fun _ => 1) 0)
  filter_upwards [h1, h.eventually_isLevelled rfl ht hX (ε := 1) (by linarith) one_pos]
    with n h1 h2 m g g' k k' hm hg hgg'
  have h3 : (X n).toChange.datum.IsLevelled lab κ (b t) a 1 := by
    have h3 := h2 (X n).isTame
    exact ⟨h3.neg_two_le, h3.exists_mem, h3.abs_sub_le⟩
  have h4 : 4 * ((a + 4) / κ) ≤ E := by
    obtain ⟨y, hym, hy⟩ := hg
    obtain ⟨j, hj⟩ := exists_hasFlow
      (zeroPart_mem_symmOps (D := (X n).toChange.datum) hy.isMonopole.smooth)
    have h4 := (abs_le.1 (h3.abs_sub_le hy.isMonopole.toIsStationary hj hym)).2
    have h5 := h3.neg_two_le hy.isMonopole.toIsStationary hj
    have h6 : A m.label ≤ A l.label := by
      obtain rfl | h := hm
      exacts [le_rfl, h.1.le]
    have : 0 ≤ (a + 4) / κ := div_nonneg (by linarith) hκ.le
    linarith
  refine LabelledDatum.exists_le_of_isLower h.isLabelling hl hκ h3 le_rfl h4 h1 (fun hz hE _ => ?_)
    hm hg hgg'
  exact h1.exists_le (isBlend_apply le_rfl (fun _ => zero_le_one) hρ.le ()) hz hE

end FurtherProofs.MonopoleKnot.SliceDatum
