/-
Graphs that agree near a point after a map that is injective on them.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.ClosePart
import Canon.Lemmas.Published5.StringNet.Near

/-!
# Images of graphs near a point

## Main results

* `Links5.StringNet.agreeOutside_congr`, `Links5.StringNet.agreeOutside_mapData_congr`: a graph is
  drawn by its points.
* `Links5.StringNet.agreeNear_image`: graphs that agree near a point have images that do so under a
  map that is injective on a compact set with the graphs.
* `Links5.StringNet.closeData_mapMove`: moved topological graphs.
* `Links5.StringNet.agreeNear_close_of_notMem`: topological graphs agree near the points that are on
  neither of them.
-/

open CategoryTheory MonoidalCategory Set Topology

noncomputable section

namespace Links5.StringNet

open BordismPresentation.StringNet
open BordismPresentation.StringNets (mapData)
open Published5.StringNet (AgreeNear)

universe s t v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}
  {T : Type t}

/-- **A graph is drawn by its points**: paths that are equal in the unit interval give the same
graph. -/
theorem agreeOutside_congr (D : GraphData C S) {v v' : Fin D.numVertices → T}
    {e e' : Fin D.numEdges → ℝ → T} (hv : v = v') (he : ∀ i, EqOn (e i) (e' i) (Icc 0 1))
    (K : Set T) : GraphData.AgreeOutside (C := C) (S := T) { D with vertex := v, edge := e }
      { D with vertex := v', edge := e' } K := by
  have key : ∀ {v v' : Fin D.numVertices → T} {e e' : Fin D.numEdges → ℝ → T}, v = v' →
      (∀ i, EqOn (e i) (e' i) (Icc 0 1)) → GraphData.OccursOutside (C := C) (S := T)
        { D with vertex := v, edge := e } { D with vertex := v', edge := e' } K := by
    rintro v _ e e' rfl he
    refine ⟨fun i a ha b hb _ _ => ⟨i, id, rfl, strictMonoOn_id, continuousOn_id,
      fun t ht => ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩, fun t ht =>
        (he i ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩).symm⟩, fun w _ => ⟨w, rfl, rfl, by simp,
          fun i a ha => ⟨a, ha, 1, ⟨one_pos, le_rfl⟩, id, rfl, strictMonoOn_id, continuousOn_id,
            fun t ht => ht, fun t ht => (he a.1 ?_).symm⟩⟩⟩
    cases a.2
    · exact ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
    · exact ht
  exact ⟨key hv he, key hv.symm fun i => (he i).symm⟩

/-- Maps that are equal on a graph give the same image. -/
theorem agreeOutside_mapData_congr (D : GraphData C S) {φ ψ : S → T} (h : EqOn φ ψ D.support)
    (K : Set T) : (mapData φ D).AgreeOutside (mapData ψ D) K :=
  agreeOutside_congr D (funext fun v => h (.inl ⟨v, rfl⟩))
    (fun e t ht => h (.inr (mem_iUnion.2 ⟨e, t, ht, rfl⟩))) K

/-- The points of a graph are points of every graph in which it occurs. -/
theorem support_subset_of_occurs {D D' : GraphData C S} (h : D.OccursOutside D' ∅) :
    D.support ⊆ D'.support := by
  rintro x (⟨v, rfl⟩ | hx)
  · obtain ⟨v', hv', -⟩ := h.2 v (notMem_empty _)
    exact .inl ⟨v', hv'⟩
  · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨e', ψ, -, -, -, hψ, he⟩ := h.1 e 0 (by simp) 1 (by simp) one_pos
      fun _ _ => notMem_empty _
    exact .inr (mem_iUnion.2 ⟨e', ψ t, hψ ht, he t ht⟩)

variable [TopologicalSpace S]

/-- **Graphs that agree near a point** have images that do so under a map that is injective on a
compact set with the graphs. -/
theorem agreeNear_image [TopologicalSpace T] [T2Space T] {A : Set S} (hA : IsCompact A) {φ : S → T}
    (hφ : ContinuousOn φ A) (hi : InjOn φ A) {G G' : GraphData C S} (hG : G.support ⊆ A)
    (hG' : G'.support ⊆ A) {x : S} (hx : x ∈ A) (h : AgreeNear x G G') :
    AgreeNear (φ x) (mapData φ G) (mapData φ G') := by
  obtain ⟨N, hN, h⟩ := h
  obtain ⟨O, hON, hO, hxO⟩ := mem_nhds_iff.1 hN
  have hc : IsClosed (φ '' (A \ O)) :=
    ((hA.diff hO).image_of_continuousOn (hφ.mono sdiff_subset)).isClosed
  have key : ∀ {G G' : GraphData C S}, G.support ⊆ A → G.OccursOutside G' Nᶜ →
      (mapData φ G).OccursOutside (mapData φ G') (φ '' (A \ O)) := by
    intro G G' hG h
    have hmem : ∀ {y}, y ∈ G.support → φ y ∉ φ '' (A \ O) → y ∉ Nᶜ := fun {y} hy hn =>
      not_not_intro (hON (by_contra fun h => hn ⟨y, ⟨hG hy, h⟩, rfl⟩))
    refine ⟨fun e a ha b hb hab hn => ?_, fun v hv => ?_⟩
    · obtain ⟨e', ψ, hc, h1, h2, h3, h4⟩ := h.1 e a ha b hb hab fun t ht =>
        hmem (.inr (mem_iUnion.2 ⟨e, t, ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩, rfl⟩)) (hn t ht)
      exact ⟨e', ψ, hc, h1, h2, h3, fun t ht => congrArg φ (h4 t ht)⟩
    · obtain ⟨v', hv', he, hc, hg⟩ := h.2 v (hmem (.inl ⟨v, rfl⟩) hv)
      refine ⟨v', congrArg φ hv', he, hc, fun i a ha => ?_⟩
      obtain ⟨a', ha', ε, hε, ψ, h0, h1, h2, h3, h4⟩ := hg i a ha
      exact ⟨a', ha', ε, hε, ψ, h0, h1, h2, h3, fun t ht => congrArg φ (h4 t ht)⟩
  refine .of_agreeOutside hc ⟨key hG h.1, key hG' h.2⟩ ?_
  rintro ⟨y, hy, hyx⟩
  exact hy.2 (hi hy.1 hx hyx ▸ hxO)

/-- Graphs that agree near a point have images that do so under a map that is continuous and
injective on a set with the graphs. -/
theorem agreeNear_image_of_isCompact [TopologicalSpace T] [T2Space T] {A : Set S} {φ : S → T}
    (hφ : ContinuousOn φ A) (hi : InjOn φ A) {G G' : GraphData C S} (hc : IsCompact G.support)
    (hc' : IsCompact G'.support) (hG : G.support ⊆ A) (hG' : G'.support ⊆ A) {x : S} (hx : x ∈ A)
    (h : AgreeNear x G G') : AgreeNear (φ x) (mapData φ G) (mapData φ G') :=
  have hA : insert x (G.support ∪ G'.support) ⊆ A := insert_subset hx (union_subset hG hG')
  agreeNear_image ((hc.union hc').insert x) (hφ.mono hA) (hi.mono hA) (fun _ h => .inr (.inl h))
    (fun _ h => .inr (.inr h)) (mem_insert _ _) h

variable [Preadditive C] {o o' : Canon.SurfaceOrientation S} {R R' : Set S}
  {B B' : Canon.StringNet.BoundaryValue S C}

/-- The points of a topological graph and its ends form a compact set. -/
theorem isCompact_support_close (G : Canon.StringNet.ColouredGraph o R B) :
    IsCompact (closeData G.toGraphData).support :=
  (finite_range _).isCompact.union (isCompact_iUnion fun e =>
    isCompact_Icc.image_of_continuousOn (G.continuousOn_edge e))

variable [T2Space S]

/-- A moved graph with vertices at the ends of its legs is the image of the graph with these
vertices. -/
theorem closeData_mapMove (G : Canon.StringNet.ColouredGraph o R B) {Φ : S → S}
    (hΦ : Canon.StringNet.IsMove o R (range B.point) Φ) :
    closeData (G.mapMove hΦ).toGraphData = mapData Φ (closeData G.toGraphData) := by
  have h : Fin.append (Φ ∘ G.vertex) B.point = Φ ∘ Fin.append G.vertex B.point := by
    funext i
    induction i using Fin.addCases with
    | left v => simp only [Fin.append_left, Function.comp_apply]
    | right b =>
      simp only [Fin.append_right, Function.comp_apply]
      exact (hΦ.fixes _ (mem_range_self b)).symm
  exact congrArg (fun v => { closeData G.toGraphData with
    vertex := v
    edge := fun e t => Φ (G.edge e t) }) h

/-- Topological graphs agree near the points that are on neither of them. -/
theorem agreeNear_close_of_notMem {G : Canon.StringNet.ColouredGraph o R B}
    {G' : Canon.StringNet.ColouredGraph o' R' B'} {x : S}
    (h : x ∉ (closeData G.toGraphData).support) (h' : x ∉ (closeData G'.toGraphData).support) :
    AgreeNear x (closeData G.toGraphData) (closeData G'.toGraphData) :=
  .of_agreeOutside
    ((isCompact_support_close G).isClosed.union (isCompact_support_close G').isClosed)
    (FurtherTheorems.AnnularNets.agreeOutside_of_support_subset subset_union_left subset_union_right)
    fun hx => hx.elim h h'

end Links5.StringNet

end
