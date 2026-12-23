/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Homfly.GraphBasis.Proofs.Manifold.GraphMaps
import Canon.Lemmas.DGGPR.LawsHold.GluingCongr

/-!
# Graphs carried into the pieces of a cut

A graph off the removed part of a bordism comes from a graph in the piece that is left, whose
incoming surface has no marks, and the points of a graph are told by its figure and the marks.

## Main results

* `ShortProofs.SurgeryHQFT.exists_graph_pullback_right`: the graph in the piece.
* `ShortProofs.SurgeryHQFT.map_congr_of_mem`: the image of a figure depends on germs at its points.
* `ShortProofs.SurgeryHQFT.support_eq_image_support`: the points of a carried graph.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory DGGPR RibbonGraphB Set Function Filter
open SkeinStructure.GraphBasis

noncomputable section

universe v u

namespace ShortProofs.SurgeryHQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S₀ S₁ S : DecoratedSurface C}

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The image of a figure depends on the map near the points and on the coupons only. -/
theorem map_congr_of_mem {X Y : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] {f g : X → Y} (T : BordismFigure C X)
    (h₁ : ∀ z ∈ T.1, f =ᶠ[𝓝 z.1] g) (h₂ : ∀ w ∈ T.2, ∀ q, f (w.1 q) = g (w.1 q)) :
    T.map f = T.map g := by
  refine Prod.ext (Set.image_congr fun z hz => ?_) (Set.image_congr fun w hw => ?_)
  · exact figurePoint_ext (h₁ z hz).self_of_nhds (by rw [(h₁ z hz).mfderiv_eq]; rfl)
      (by rw [(h₁ z hz).mfderiv_eq]; rfl) _
  · exact Prod.ext (funext fun q => h₂ w hw q) rfl

/-- **The points of a carried graph.**  If the figure of a graph is the image of that of a graph
in another bordism with unmarked incoming surface, by a map which keeps the outgoing end, its
points are the images of the points of that graph. -/
theorem support_eq_image_support {V : BordismB S₁.surface S.surface}
    {W : BordismB S₀.surface S.surface} (hS₀ : S₀.marks = ∅) (hS₁ : S₁.marks = ∅)
    {j : V.carrier → W.carrier} (hout : ∀ y, j (V.outEnd y) = W.outEnd y)
    (T₁ : CobordismGraph (S := S₁) (S' := S) V) (T : CobordismGraph (S := S₀) (S' := S) W)
    (h : T.figure = T₁.figure.map j) : T.support = j '' T₁.support := by
  have hV : T₁.support = (Sigma.fst '' T₁.figure.1 ∪ ⋃ w ∈ T₁.figure.2, range w.1) ∪
      V.outEnd '' (MarkedPoint.pt '' S.marks) := by
    rw [CobordismGraph.support, CobordismGraph.iUnion_chart_image_support_eq, hS₁]
    simp [image_empty]
  have hW : T.support = (Sigma.fst '' T.figure.1 ∪ ⋃ w ∈ T.figure.2, range w.1) ∪
      W.outEnd '' (MarkedPoint.pt '' S.marks) := by
    rw [CobordismGraph.support, CobordismGraph.iUnion_chart_image_support_eq, hS₀]
    simp [image_empty]
  rw [hV, hW, h, image_union, image_union, image_iUnion₂]
  congr 1
  · congr 1
    · show Sigma.fst '' ((fun z => _) '' T₁.figure.1) = _
      rw [image_image, image_image]
    · simp only [BordismFigure.map, biUnion_image, range_comp]
  · simp only [image_image, hout]

/-- **A graph in the piece that is left.**  Let `ψ` carry the open set `O` diffeomorphically and
keeping orientations onto the complement of `A`, and the outgoing collar onto the outgoing collar
near the boundary.  A graph with a chart off `A` comes from a graph with a chart in `O`, both
incoming surfaces having no marks. -/
theorem exists_graph_pullback_right {V : BordismB S₁.surface S.surface}
    {W : BordismB S₀.surface S.surface} [Nonempty V.carrier] (hS₀ : S₀.marks = ∅)
    (hS₁ : S₁.marks = ∅) {ψ : V.carrier → W.carrier} {O : Set V.carrier}
    {A : Set W.carrier}
    (hO : IsOpen O) (hl : ∀ x ∈ O, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ ψ x)
    (hinj : InjOn ψ O) (hor : ∀ x ∈ O, V.orientation.PreservesAt W.orientation ψ x)
    (himg : ψ '' O = Aᶜ) (hOout : ∀ y, V.outEnd y ∈ O)
    (hout : ∀ y, ψ ∘ V.outCollar =ᶠ[𝓝 (Manifold.halfLineMk 0, y)] W.outCollar)
    (T : CobordismGraph (S := S₀) (S' := S) W) (hT : ∀ h, ∀ p ∈ T.nhd, T.chart h p ∉ A) :
    ∃ T₁ : CobordismGraph (S := S₁) (S' := S) V, T₁.figure.map ψ = T.figure ∧
      ∀ h, ∀ p ∈ T₁.nhd, T₁.chart h p ∈ O := by
  set g := invFunOn ψ O
  have hgO : ∀ x ∉ A, g x ∈ O ∧ ψ (g x) = x := fun x hx =>
    have hx' : ∃ y ∈ O, ψ y = x := himg.ge hx
    ⟨invFunOn_mem hx', invFunOn_eq hx'⟩
  have hgl : ∀ x ∉ A, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ g x := fun x hx =>
    (invFunOn_spec hO hl hinj hor (himg.ge hx)).1
  obtain ⟨ε, hε, hg⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × S.surface.carrier,
      q.1.1 0 < ε → g (W.outCollar q) = V.outCollar q := exists_band_eq fun y => by
    filter_upwards [hout y, V.isLocalDiffeomorph_outCollar.contMDiff.continuous.continuousAt
      |>.preimage_mem_nhds (hO.mem_nhds (hOout y))] with q hq hqO
    show g (W.outCollar q) = V.outCollar q
    rw [← hq]
    exact hinj.leftInvOn_invFunOn hqO
  let T₁ : CobordismGraph (S := S₁) (S' := S) V :=
    { bottom := T.bottom
      top := T.top
      diagram := T.diagram
      nhd := T.nhd
      chart := fun h => g ∘ T.chart h
      isOpen_nhd := T.isOpen_nhd
      support_subset_nhd := T.support_subset_nhd
      contMDiffOn_chart := fun h p hp => ((hgl _ (hT h p hp)).contMDiffAt.comp p
        ((T.contMDiffOn_chart h).contMDiffAt (T.isOpen_nhd.mem_nhds hp))).contMDiffWithinAt
      injOn_chart := fun h p hp q hq e => T.injOn_chart h hp hq (by
        rw [← (hgO _ (hT h p hp)).2, ← (hgO _ (hT h q hq)).2]
        exact congrArg ψ e)
      preservesAt_chart := fun h p hp =>
        (invFunOn_spec hO hl hinj hor (himg.ge (hT h p hp))).2.comp (T.preservesAt_chart h p hp)
          ((hgl _ (hT h p hp)).mdifferentiableAt (by simp)) (T.mdifferentiableAt_chart h hp)
      bottom_end := fun a ha => by
        obtain ⟨p, hp, -⟩ := T.bottom_end a ha
        simp [hS₀] at hp
      marks_bottom := fun p hp => by simp [hS₁] at hp
      top_end := fun a ha => by
        obtain ⟨p, hp, h, hpr⟩ := T.top_end a ha
        exact ⟨p, hp, h, hpr.comp g hε hg⟩
      marks_top := fun p hp => by
        obtain ⟨a, ha, h, hpr⟩ := T.marks_top p hp
        exact ⟨a, ha, h, hpr.comp g hε hg⟩ }
  refine ⟨T₁, ?_, fun h p hp => (hgO _ (hT h p hp)).1⟩
  rw [figure_map_eq_part T₁ T (U := univ) (K := univ) (fun _ _ _ => iff_of_true trivial trivial)
    (by simp [T₁]) (fun h p hp => (hl _ (hgO _ (hT h p hp)).1).mdifferentiableAt (by simp))
    fun _ h p hp => eventually_of_mem (T.isOpen_nhd.mem_nhds hp)
      fun q hq => (hgO _ (hT h q hq)).2, BordismFigure.part_univ]

end ShortProofs.SurgeryHQFT

end
