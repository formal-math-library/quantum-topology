/-
The differential between two clusters of monopole Floer theory is zero if no labels are one degree
apart.
-/
import Canon.Lemmas.MonopoleFloer.Lines.ClusterLabels
import Canon.Lemmas.MonopoleFloer.Lines.CurveClocks

/-!
# Clusters without a differential between them

The entries of the differential come from trajectories of index one. If there are none for the
labels of two clusters, then these entries are zero.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.LabelledDatum.differential_apply_eq_zero`
-/

open MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum.LabelledDatum

/-- **The differential between two labels** is zero if no pairs with these labels are one degree
apart. -/
theorem differential_apply_eq_zero {D : SliceDatum} {Λ : Type*} {A : Λ → ℝ}
    {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {a : ℝ} (X : D.LabelledDatum lab a)
    (hlab : IsLabelling D.isLocalFrameOn D.field lab) {l m : Λ} (hl : A l ≤ a) (hm : A m ≤ a)
    (h : ∀ l' : Fin 2 → GradedLabel A, (l' 0).label = l → (l' 1).label = m →
      (l' 0).degree = (l' 1).degree + 1 → ∃ i, ∀ x ∈ lab (l' i), ¬ IsSmoothField x)
    {g t : X.toChange.datum.CriticalClass} (hg : X.label g = l) (hg0 : X.degree g = 0)
    (ht : X.label t = m) (ht0 : X.degree t = 0) :
    X.counted.differential (Finsupp.single g 1) t = 0 := by
  by_contra h1
  obtain ⟨y, z, w, hy, hz, -, h2⟩ := exists_isFlowLine_of_differential h1
  obtain ⟨m₀, hm₀⟩ := X.hasClusters.exists_mem_of_isRepresentedBy hlab (hg ▸ hl) hy
  obtain ⟨m₁, hm₁⟩ := X.hasClusters.exists_mem_of_isRepresentedBy hlab (ht ▸ hm) hz
  obtain ⟨j, hj⟩ := exists_hasFlow (zeroPart_mem_symmOps (D := X.toChange.datum)
    hy.isMonopole.smooth)
  obtain ⟨k, hk⟩ := exists_hasFlow (zeroPart_mem_symmOps (D := X.toChange.datum)
    hz.isMonopole.smooth)
  obtain ⟨h3, h4⟩ := X.hasClusters.eq_of_mem hy hj hm₀
  obtain ⟨h5, h6⟩ := X.hasClusters.eq_of_mem hz hk hm₁
  have h7 := HasDegree.sub_eq_flow (D := X.toChange.datum) hj hk hy.isMonopole.smooth
    hz.isMonopole.smooth
  obtain ⟨i, hi⟩ := h ![m₀, m₁] (h3.symm.trans hg) (h5.symm.trans ht) (by
    change m₀.degree = m₁.degree + 1
    omega)
  fin_cases i
  exacts [hi y hm₀ hy.isMonopole.smooth, hi z hm₁ hz.isMonopole.smooth]

end FurtherProofs.MonopoleKnot.SliceDatum.LabelledDatum
