/-
Lemmas on charts with cut-offs and readings in them.
-/
import Canon.Published5.Mollification

/-!
# Charts with cut-offs

The supports of the cut-offs of `Published5.Friedrichs.CutOffCharts`, and the places where the
readings and the mollified readings of a section live.
-/

open Bundle Filter MeasureTheory Metric Set
open scoped ContDiff Convolution Manifold Topology

namespace Published5.Friedrichs.CutOffCharts

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] {ι : Type*}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  {V : X → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V]

section

variable (A : CutOffCharts n F V ι) (i : ι)

/-- The second cut-off of a chart is `1` where the first one lives. -/
theorem plateau_apply_of_mem {x : X} (hx : x ∈ tsupport (A.cutOff i)) : A.plateau i x = 1 :=
  (A.plateau_eq_one i).self_of_nhdsSet x hx

/-- The functions of the partition of unity live where the second cut-offs live. -/
theorem tsupport_cutOff_subset : tsupport (A.cutOff i) ⊆ tsupport (A.plateau i) := fun _ hx =>
  subset_tsupport _ (by simp [A.plateau_apply_of_mem i hx])

/-- The functions of the partition of unity have compact support. -/
theorem hasCompactSupport_cutOff : HasCompactSupport (A.cutOff i) :=
  (A.hasCompactSupport_plateau i).of_isClosed_subset (isClosed_tsupport _)
    (A.tsupport_cutOff_subset i)

/-- The image of the support of a cut-off in its chart is compact. -/
theorem isCompact_image_tsupport : IsCompact (A.chart i '' tsupport (A.cutOff i)) :=
  (A.hasCompactSupport_cutOff i).isCompact.image_of_continuousOn ((A.chart i).continuousOn.mono
    fun _ hx => (A.tsupport_plateau i (A.tsupport_cutOff_subset i hx)).1)

end

variable [NormedSpace ℝ F] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
  (A : CutOffCharts n F V ι)

/-- The value of a reading at the place of a point of the chart. -/
theorem reading_apply (s : ∀ x, V x) (i : ι) {x : X} (hx : x ∈ (A.chart i).source) :
    A.reading s i (A.chart i x) =
      A.cutOff i x • (A.triv i).continuousLinearMapAt ℝ x (s x) := by
  rw [reading, indicator_of_mem ((A.chart i).map_source hx), Function.comp_apply,
    (A.chart i).left_inv hx]

/-- A reading lives on the image of the support of the cut-off. -/
theorem support_reading_subset (s : ∀ x, V x) (i : ι) :
    Function.support (A.reading s i) ⊆ A.chart i '' tsupport (A.cutOff i) := by
  intro y hy
  have hy' : y ∈ (A.chart i).target := mem_of_indicator_ne_zero hy
  refine ⟨(A.chart i).symm y, subset_tsupport _ fun h => hy ?_, (A.chart i).right_inv hy'⟩
  rw [reading, indicator_of_mem hy', Function.comp_apply, h, zero_smul]

/-- When the radius is small, the second cut-offs are `1` wherever a mollified piece, carried back
to the manifold, is not `0`. -/
theorem exists_plateau_eq_one [Finite ι] :
    ∃ δ > (0 : ℝ), ∀ φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)), φ.rOut < δ →
      ∀ (s : ∀ x, V x) (i : ι), ∀ y,
        (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] A.reading s i) y ≠ 0 →
          y ∈ (A.chart i).target ∧ A.plateau i ((A.chart i).symm y) = 1 := by
  have h (i : ι) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), thickening δ (A.chart i '' tsupport (A.cutOff i)) ⊆
      (A.chart i).target ∩ (A.chart i).symm ⁻¹' {x | A.plateau i x = 1} := by
    obtain ⟨U, hU, hKU, hU₁⟩ := mem_nhdsSet_iff_exists.1 (A.plateau_eq_one i)
    obtain ⟨δ, hδ, h⟩ := (A.isCompact_image_tsupport i).exists_thickening_subset_open
      ((A.chart i).isOpen_inter_preimage_symm hU) (image_subset_iff.2 fun x hx => by
        have hx' := hKU hx
        have h₁ := (A.tsupport_plateau i (A.tsupport_cutOff_subset i hx)).1
        exact ⟨(A.chart i).map_source h₁, by rwa [mem_preimage, (A.chart i).left_inv h₁]⟩)
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε using
      (thickening_mono hε.2.le _).trans (h.trans (inter_subset_inter_right _ (preimage_mono hU₁)))
  obtain ⟨δ, hδ, hδ₀⟩ := ((eventually_all.2 h).and self_mem_nhdsWithin).exists
  refine ⟨δ, hδ₀, fun φ hφ s i y hy => hδ i ?_⟩
  obtain ⟨u, hu, v, hv, rfl⟩ := support_convolution_subset _ hy
  refine thickening_mono hφ.le _ (mem_thickening_iff.2 ⟨v, A.support_reading_subset s i hv, ?_⟩)
  simpa [φ.support_normed_eq] using hu

end Published5.Friedrichs.CutOffCharts
