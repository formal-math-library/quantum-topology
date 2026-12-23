/-
The lower sides and side flows of two aligned diagrams.
-/
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Surface.Annulus
import Canon.Lemmas.Sutured.DiagramCircles
import Canon.Lemmas.Sutured.GeneratorSpinc.FieldIndependence.Basic
import Canon.Lemmas.Sutured.Slides.LowerKilled

/-!
# The lower sides of aligned diagrams

Aligned diagrams have the same lower side.  Their lower circles agree one by one, so the height
flow of the second is a side flow over the surface and the circles of the first.

## Main results

* `Sutured.BalancedDiagram.SameCurves.exists_lowerEquiv`: the circles one by one.
* `Sutured.BalancedDiagram.IsAligned.height_nonpos_iff`: one lower side.
* `Sutured.BalancedDiagram.IsAligned.exists_sideFlows`: the two side flows.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Topology

noncomputable section

namespace Sutured.BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

variable {D D' : BalancedDiagram γ} {c : ℝ}

/-- The lower circles of diagrams with the same curves agree one by one. -/
theorem SameCurves.exists_lowerEquiv (h : SameCurves D D') : ∃ e : Fin D.size ≃ Fin D'.size,
    ∀ i, D'.inclusion '' range (D'.lower (e i)) = D.inclusion '' range (D.lower i) := by
  have hu : ∀ E : BalancedDiagram γ,
      E.inclusion '' Manifold3.circleSet E.lower = ⋃ i, E.inclusion '' range (E.lower i) :=
    fun E => by rw [Manifold3.circleSet, image_iUnion]
  have hcl : ∀ (E : BalancedDiagram γ) i, IsClosed (E.inclusion '' range (E.lower i)) :=
    fun E i => ((isCompact_range (E.lower_isSmoothEmbedding i).isEmbedding.continuous).image
      E.isEmbedding.continuous).isClosed
  have hd : ∀ E : BalancedDiagram γ,
      Pairwise (Function.onFun Disjoint fun i => E.inclusion '' range (E.lower i)) :=
    fun E i j hij => (disjoint_image_iff E.isEmbedding.injective).2 (E.lower_pairwise_disjoint hij)
  have hs : ∀ (E : BalancedDiagram γ) i, Surface.IsSimpleClosedCurve (E.inclusion '' range (E.lower i)) :=
    fun E i => ⟨E.inclusion ∘ E.lower i,
      E.isEmbedding.comp (E.lower_isSmoothEmbedding i).isEmbedding, range_comp _ _⟩
  have key : ∀ (E E' : BalancedDiagram γ),
      E'.inclusion '' Manifold3.circleSet E'.lower = E.inclusion '' Manifold3.circleSet E.lower →
      ∀ i, ∃ j, E.inclusion '' range (E.lower i) ⊆ E'.inclusion '' range (E'.lower j) :=
    fun E E' he i => Surface.Annulus.subset_of_subset_iUnion (hcl E') (hd E') (hs E i)
      (hu E' ▸ he ▸ image_mono (subset_iUnion (fun j => range (E.lower j)) i))
  choose f hf using key D D' h.lower
  choose g hg using key D' D h.lower.symm
  have heq : ∀ i, g (f i) = i := fun i => by
    by_contra hne
    obtain ⟨x, hx⟩ : (D.inclusion '' range (D.lower i)).Nonempty := (range_nonempty _).image _
    exact disjoint_left.1 (hd D (Ne.symm hne)) hx (hg _ (hf i hx))
  have heq' : ∀ j, f (g j) = j := fun j => by
    by_contra hne
    obtain ⟨x, hx⟩ : (D'.inclusion '' range (D'.lower j)).Nonempty := (range_nonempty _).image _
    exact disjoint_left.1 (hd D' (Ne.symm hne)) hx (hf _ (hg j hx))
  exact ⟨⟨f, g, heq, heq'⟩, fun i => ((hf i).antisymm (by simpa [heq i] using hg (f i))).symm⟩

/-- Being aligned is symmetric. -/
theorem IsAligned.symm (h : IsAligned D D' c) : IsAligned D' D c := by
  obtain ⟨W, hW, hbW, hWe⟩ := h.boundary
  refine ⟨h.sameCurves.symm, h.neg_one_lt, h.neg, h.lt_lowerZero.symm, h.upperZero_lt.symm,
    fun q hq => (h.bottom q hq.symm).symm, fun q hq => (h.top q hq.symm).symm, W, hW,
    fun q ⟨hqb, h1, h2⟩ => hbW ⟨hqb, ?_⟩, fun q hq => (hWe q hq).symm⟩
  constructor
  · by_contra hlt
    rw [not_le] at hlt
    linarith [h.bottom q (Or.inl hlt.le)]
  · by_contra hlt
    rw [not_le] at hlt
    linarith [h.top q (Or.inl hlt.le)]

/-- The second diagram is not above the middle where the first is not. -/
theorem IsAligned.height_nonpos (h : IsAligned D D' c) {q : M} (hq : D.height q ≤ 0) :
    D'.height q ≤ 0 := by
  obtain ⟨v, Θ, s, -, -, -, -, H, -⟩ := D.exists_isSideFlow
  have hf := H.flow
  have hgc := D'.isGradientLike.2.1.continuous
  have hzero : ∀ y ∈ (𝓡∂ 3).interior M, D'.height y = 0 ↔ D.height y = 0 := fun y hy =>
    ⟨fun h0 => ((Set.ext_iff.1 D.range_inclusion y).1 (h.sameCurves.range_inclusion.subset
      ((Set.ext_iff.1 D'.range_inclusion y).2 ⟨hy, h0⟩))).2,
    fun h0 => ((Set.ext_iff.1 D'.range_inclusion y).1 (h.sameCurves.range_inclusion.symm.subset
      ((Set.ext_iff.1 D.range_inclusion y).2 ⟨hy, h0⟩))).2⟩
  have hbot : ∀ y, D.height y ≤ -1 → D'.height y < 0 := fun y hy => by
    rw [h.bottom y (Or.inl (hy.trans h.neg_one_lt.le))]
    linarith
  have hint : ∀ y ∈ (𝓡∂ 3).interior M, D.height y ≤ 0 → D'.height y ≤ 0 := fun y hy hy0 =>
    hf.height_nonpos_of_le hgc hzero hbot (fun z hz h1 h2 => by
      obtain ⟨i, rfl⟩ := H.mem_range z hz h1 h2.le
      exact ⟨H.mem_interior i, H.frequently_lt i⟩) hy hy0
  -- a point below the middle is a limit of such interior points
  have hlt : ∀ y, D.height y < 0 → D'.height y ≤ 0 := fun y hy =>
    closure_minimal (fun z hz => hint z hz.2 (le_of_lt hz.1)) (isClosed_le hgc continuous_const)
      (((𝓡∂ 3).dense_interior (M := M)).open_subset_closure_inter
        (isOpen_lt hf.contMDiff_height.continuous continuous_const) hy)
  rcases hq.lt_or_eq with h1 | h1
  · exact hlt q h1
  have hv : v q ≠ 0 := fun h0 => by
    obtain ⟨i, rfl⟩ := H.mem_range q h0 (by linarith) hq
    exact (H.height_neg i).ne h1
  have hlim : Tendsto (fun t => D'.height (Θ t q)) (𝓝[<] 0) (𝓝 (D'.height q)) := by
    have hc := ((hgc.comp (hf.continuous_orbit q)).tendsto 0)
    simp only [comp_def, hf.map_zero] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun t ht => hlt _ ?_)
  have hm := hf.strictMono_height hv (show t < 0 from ht)
  simp only [hf.map_zero, h1] at hm
  exact hm

/-- Aligned diagrams have one lower side. -/
theorem IsAligned.height_nonpos_iff (h : IsAligned D D' c) (q : M) :
    D'.height q ≤ 0 ↔ D.height q ≤ 0 :=
  ⟨h.symm.height_nonpos, h.height_nonpos⟩

/-- **The side flows.**  The height flow of the second diagram is a side flow over the surface
and the circles of the first. -/
theorem IsAligned.exists_sideFlow (h : IsAligned D D' c)
    {v' : ∀ q : M, TangentSpace (𝓡∂ 3) q} {Θ' : ℝ → M → M}
    (H' : Slides.IsSideFlow D'.inclusion D'.lower D'.lowerZero v' D'.height Θ') :
    ∃ e : Fin D.size ≃ Fin D'.size,
      Slides.IsSideFlow D.inclusion D.lower (fun i => D'.lowerZero (e i)) v' D'.height Θ' := by
  obtain ⟨e, he⟩ := h.sameCurves.exists_lowerEquiv
  refine ⟨e, H'.flow, D.isEmbedding, h.sameCurves.range_inclusion ▸ D'.range_inclusion,
    fun q h0 h1 h2 => ?_, fun i => H'.mem_interior _, fun i => H'.height_neg _,
    fun i => H'.frequently_lt _, fun i => (D.lower_isSmoothEmbedding i).isEmbedding,
    D.lower_pairwise_disjoint, fun i => (he i).symm.trans (H'.image_range (e i))⟩
  obtain ⟨j, rfl⟩ := H'.mem_range q h0 h1 h2
  exact ⟨e.symm j, by simp⟩

end Sutured.BalancedDiagram
