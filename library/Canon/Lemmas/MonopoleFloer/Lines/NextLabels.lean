/-
Labels of classes of two data whose values hardly differ.
-/
import Canon.Lemmas.MonopoleFloer.Lines.ClusterLabels

/-!
# Labels of next classes

Take two data whose stationary pairs have labels and levels.  If degrees and values hardly rise from
a class of one datum to a class of the other one, then the action of the label does not rise.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsLevelled.label_le_of_isNext`
-/

open MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {Λ : Type*} {A : Λ → ℝ} {D D' : SliceDatum}
  {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)}
  {lab' : GradedLabel A → Set (MonopoleFloer.Field D'.Slice)} {c : D.Change} {c' : D'.Change}
  {κ b b' a ε : ℝ} {l : c.datum.CriticalClass → Λ} {deg : c.datum.CriticalClass → ℤ}
  {l' : c'.datum.CriticalClass → Λ} {deg' : c'.datum.CriticalClass → ℤ}

/-- **The action does not rise** from a class of one datum to the next class of another one, if the
actions have gaps. -/
theorem IsLevelled.label_le_of_isNext (hlab : IsLabelling D.isLocalFrameOn D.field lab) {γ : ℝ}
    (hA : ∀ l, A l ≤ a → A l + γ ≤ a ∧ ∀ l', A l' < A l + γ → A l' ≤ A l) (hκ : 0 ≤ κ) (hε : 0 < ε)
    (h : c.datum.IsLevelled lab κ b a ε) (h' : c'.datum.IsLevelled lab' κ b' a ε)
    (hc : c.datum.HasClusters lab a l deg) (hc' : c'.datum.HasClusters lab' a l' deg') {j : ℤ}
    {η : ℝ} (hγ : κ * (η + 2 * Real.pi ^ 2 * j) + |b - b'| + 3 * ε ≤ γ) {g g'}
    (hn : c.datum.IsNext c'.datum j η g g') (hg : A (l g) ≤ a) : A (l' g') ≤ A (l g) := by
  obtain ⟨x, y, k, rfl, rfl, hxk, hyk, hv⟩ := hn
  obtain ⟨m, hm⟩ := hc.exists_mem_of_isRepresentedBy hlab hg x.isRepresentedBy
  obtain ⟨h1, -⟩ := hc.eq_of_mem x.isRepresentedBy hxk hm
  have h2 := (abs_le.1 (h.abs_sub_le x.isRepresentedBy.isMonopole.toIsStationary hxk hm)).2
  have h3 : κ * c'.datum.value y (k + j) + b' ≤ A (l x.toClass) + γ - 2 * ε := by
    have h4 := mul_le_mul_of_nonneg_left hv hκ
    simp only [value] at h2 h4 ⊢
    push_cast at h2 h4 ⊢
    rw [h1]
    linarith [neg_le_abs (b - b')]
  have hy := y.isRepresentedBy.isMonopole.toIsStationary
  obtain ⟨m', hm'⟩ := h'.exists_mem hy hyk (by linarith [(hA _ hg).1])
  have h5 := (abs_le.1 (h'.abs_sub_le hy hyk hm')).1
  obtain ⟨h6, -⟩ := hc'.eq_of_mem y.isRepresentedBy hyk hm'
  exact (hA _ hg).2 _ (by rw [h6]; linarith)

end FurtherProofs.MonopoleKnot.SliceDatum
