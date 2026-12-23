import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.FrameCells
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.LayoutMeet
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.LayoutSectorParity
import Canon.Other.Proofs.Lemmas.Manifold.PL.CycleParity

/-!
# The cells of a layout

The surfaces over a layout of a spherical reduced alternating code draw its frame by cells. The
faces are the triangles over the regions, the vertical arcs are the segments at the crossings, the
edges of the link are the routes from the upper ends, and the sectors at a white corner are those
round the two arms beside it.

## Main definitions

* `Canon.UnorientedDiagram.Layout.spaceTriangles`: the triangles of the surfaces in space.
* `Canon.UnorientedDiagram.Layout.IsValid.layoutCells`: the cells.

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.parity_layoutCells_eq_zero`: the parity vanishes below
  rays that miss the surfaces.
* `Canon.UnorientedDiagram.Layout.IsValid.linkSet_layoutCells`: the link is the union of the
  routes.
-/

noncomputable section

namespace Canon.UnorientedDiagram.Layout

open Finset TriangleSurface PLDisc Canon Canon.Flyping Filter
open scoped Topology

variable {D : UnorientedDiagram} (P : D.Layout)

/-- The triangles of the surfaces in space. -/
def spaceTriangles : Finset (Finset (EuclideanSpace ℝ (Fin 3))) :=
  P.triangles.image (Finset.image P.spotPoint)

variable {P}

/-- The square of a slot at an upper end is that of the other white corner there. -/
theorem sectorSquare_overSlot (k : Fin D.numCrossings × Bool) :
    P.sectorSquare (Frame.overSlot k) = P.whiteSquare (Frame.flip k) ∧
      P.sectorSquare ((Frame.overSlot k).1, (Frame.overSlot k).2 - 1) = P.blackSquare k := by
  obtain ⟨c, b⟩ := k
  cases b <;> exact ⟨rfl, rfl⟩

namespace IsValid

variable (hP : P.IsValid)
include hP

/-- As many triangles lie at an edge in space as over it. -/
theorem card_filter_spotPoint (T : Finset (Finset (Spot D))) (g : Finset (Spot D)) :
    ((T.image (Finset.image P.spotPoint)).filter (g.image P.spotPoint ⊆ ·)).card =
      (T.filter (g ⊆ ·)).card := by
  rw [filter_image, card_image_of_injective _ (Finset.image_injective hP.spotPoint_injective)]
  exact congrArg card
    (filter_congr fun t _ => image_subset_image_iff hP.spotPoint_injective)

/-- The triangles in space are embedded. -/
theorem isEmbedded_spaceTriangles : PLDisc.IsEmbedded P.spaceTriangles id := by
  have hi := hP.spotPoint_injective
  refine .of_weight_eq (fun t ht => ?_) fun s hs t ht w w' hw hw' e => ?_
  · obtain ⟨a, ha, rfl⟩ := mem_image.1 ht
    rw [card_image_of_injective _ hi, card_triangles ha]
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hs
  obtain ⟨b, hb, rfl⟩ := mem_image.1 ht
  have pull : ∀ {a : Finset (Spot D)} {w : EuclideanSpace ℝ (Fin 3) → ℝ},
      IsWeight (a.image P.spotPoint) w →
      IsWeight a (w ∘ P.spotPoint) := fun {a w} hw => by
    refine ⟨fun _ => hw.nonneg _, fun y hy => hw.eq_zero _ fun g => hy ?_, ?_⟩
    · obtain ⟨z, hz, hzy⟩ := mem_image.1 g
      exact hi hzy ▸ hz
    · rw [← hw.sum_eq, sum_image hi.injOn]
      rfl
  rw [sum_image hi.injOn, sum_image hi.injOn] at e
  have key := hP.isEmbedded_triangles.weight_eq ha hb (pull hw) (pull hw') e
  funext y
  by_cases hy : ∃ z, P.spotPoint z = y
  · obtain ⟨z, rfl⟩ := hy
    exact congrFun key z
  · have : ∀ a : Finset (Spot D), y ∉ a.image P.spotPoint := fun a g =>
      hy ((mem_image.1 g).imp fun _ g => g.2)
    rw [hw.eq_zero y (this a), hw'.eq_zero y (this b)]

/-- A disc over the layout is one in space. -/
theorem isDisc_image_spotPoint {T : Finset (Finset (Spot D))} (hT : IsDisc T) :
    IsDisc (T.image (Finset.image P.spotPoint)) := by
  have hr : Set.InjOn P.spotPoint ↑(vertices T) := hP.spotPoint_injective.injOn
  exact ⟨hT.toIsSurface.image hr, hT.connected.image hr,
    by rw [boundary_image hr]; exact hT.boundary_nonempty.image _,
    by rw [eulerChar_image hr]; exact hT.eulerChar_eq⟩

variable (h : D.IsAlternating) (hsph : (Frame.ofDiagram h).IsSpherical)
include hsph

/-- The faces beside a step of a route from an upper end. -/
theorem faces_routeStep (k : Fin D.numCrossings × Bool) {i : ℕ}
    (hi : i < P.routeLength (Frame.overSlot k)) :
    P.whiteFace ((Frame.ofDiagram h).under k) =
        P.regionTriangles (squareAt (P.routePoint (Frame.overSlot k) i)
          (P.routeStep (Frame.overSlot k) i)) ∧
      P.blackFace k = P.regionTriangles (squareAt (P.routePoint (Frame.overSlot k) i)
          (P.routeStep (Frame.overSlot k) i - 1)) := by
  obtain ⟨h1, h2⟩ := hP.sameRegion_routeStep _ i hi
  rw [(sectorSquare_overSlot k).1] at h1
  rw [(sectorSquare_overSlot k).2] at h2
  refine ⟨?_, (regionTriangles_congr h2).symm⟩
  rw [(hP.whiteFace_eq_iff h hsph (l := Frame.flip k)).2 (.rel _ _ (by
    simp [Frame.whiteNext]))]
  exact (regionTriangles_congr h1).symm

variable (hred : (Frame.ofDiagram h).IsReduced)
include hred

/-- Every edge in space lies in an even number of triangles. -/
theorem even_degree_spaceTriangles (e : Finset (EuclideanSpace ℝ (Fin 3))) (he : e.card = 2) :
    Even (P.spaceTriangles.filter (e ⊆ ·)).card := by
  rcases (P.spaceTriangles.filter (e ⊆ ·)).eq_empty_or_nonempty with h0 | ⟨t, ht⟩
  · simp [h0]
  obtain ⟨ht, het⟩ := mem_filter.1 ht
  obtain ⟨a, ha, rfl⟩ := mem_image.1 ht
  obtain ⟨g, hg, rfl⟩ := subset_image_iff.1 het
  rw [card_image_of_injective _ hP.spotPoint_injective] at he
  rw [spaceTriangles, hP.card_filter_spotPoint]
  rcases hP.edge_trichotomy h hsph hred (mem_edges.2 ⟨he, a, ha, hg⟩) with
    ⟨c, rfl⟩ | ⟨v, d, hs, rfl⟩ | ⟨u, hu, -⟩
  · exact ⟨2, hP.card_filter_axisEdge c⟩
  · have hc := mem_cells (a := (squareAt v d, d)).2 (.inl (hP.squareAt_mem_box hs d))
    rw [filter_sideEdge hc, card_pair (sideTriangle_ne_back hc)]
    exact ⟨1, rfl⟩
  · exact ⟨1, hu⟩

/-- The triangles in space have a parity. -/
theorem exists_parity_spaceTriangles : ∃ σ : EuclideanSpace ℝ (Fin 3) → ZMod 2,
    (∀ B : Set (EuclideanSpace ℝ (Fin 3)), IsPreconnected B →
      (∀ t ∈ P.spaceTriangles, Disjoint B (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 3))))) →
      ∀ x ∈ B, ∀ y ∈ B, σ x = σ y) ∧
    (∀ t ∈ P.spaceTriangles, ∀ p ∈ openFace t,
      (∀ t' ∈ P.spaceTriangles, t' ≠ t → p ∉ convexHull ℝ (t' : Set (EuclideanSpace ℝ (Fin 3)))) →
      ∀ w ∉ vectorSpan ℝ (t : Set (EuclideanSpace ℝ (Fin 3))),
        ∀ᶠ ε : ℝ in 𝓝[>] 0, σ (p + ε • w) + σ (p - ε • w) = 1) ∧
    ∀ x u : EuclideanSpace ℝ (Fin 3), u ≠ 0 → (∀ t ∈ P.spaceTriangles, ∀ ε : ℝ, 0 ≤ ε →
      x + ε • u ∉ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 3)))) → σ x = 0 := by
  have hE := hP.isEmbedded_spaceTriangles
  refine exists_parity_of_even_degree finrank_euclideanSpace_fin hE.card_eq
    hE.affineIndependent ?_ (hP.even_degree_spaceTriangles h hsph hred)
  rintro t ht t' ht' e he e' he' hc hc' ⟨z, hz, hz'⟩
  have hz1 := convexHull_mono (coe_subset.2 he) (openFace_subset_convexHull e hz)
  have hz2 := convexHull_mono (coe_subset.2 he') (openFace_subset_convexHull e' hz')
  have hin := hE.convexHull_inter t ht t' ht'
    ⟨by simpa using hz1, by simpa using hz2⟩
  rw [Set.image_id] at hin
  have hsub := (subset_of_mem_openFace (hE.affineIndependent t ht) he inter_subset_left hz
    hin).trans inter_subset_right
  exact eq_of_subset_of_card_le (subset_of_mem_openFace (hE.affineIndependent t' ht') hsub he' hz
    (openFace_subset_convexHull e' hz')) (by omega)

/-- The parity of the triangles in space. -/
def spaceParity : EuclideanSpace ℝ (Fin 3) → ZMod 2 :=
  (hP.exists_parity_spaceTriangles h hsph hred).choose

/-- The parity in the sector round the arm at a slot: one for an upper end. -/
theorem spaceParity_sector (x : Fin D.numCrossings × Fin 4) {X : EuclideanSpace ℝ (Fin 3)}
    (hX : X ∈ P.sector x.1 (P.armDirection x)) :
    hP.spaceParity h hsph hred X = if (x.2 : ℕ) % 2 = 1 then 1 else 0 := by
  obtain ⟨h1, h2, h3⟩ := (hP.exists_parity_spaceTriangles h hsph hred).choose_spec
  rw [spaceParity, hP.parity_sector (fun B hB hd => h1 B hB (forall_mem_image.2 hd))
    (fun t ht m hm hu => h2 _ (mem_image_of_mem _ ht) m hm
      (forall_mem_image.2 fun t' ht' hne => hu t' ht' fun e => hne (congrArg _ e)))
    (fun y hy => h3 y _ (fun e => by
        simpa [spacePoint] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e)
      (forall_mem_image.2 hy)) x.1 _ hX, hP.spotAt_armDirection, endSpot]
  split_ifs with g g' <;> simp_all

omit hP hsph hred in
/-- The edge of a vertical arc. -/
private theorem mem_axisEdges {c : Fin D.numCrossings} {e : Finset (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ chainEdges (fun i => if i = 0 then P.spotPoint (.over c)
      else P.spotPoint (.under c)) 1) :
    e = ({.over c, .under c} : Finset (Spot D)).image P.spotPoint := by
  simpa [chainEdges, image_insert] using he

omit hsph hred in
/-- The edges along a route. -/
private theorem mem_routeEdges {x : Fin D.numCrossings × Fin 4}
    {e : Finset (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ chainEdges (fun i => P.spotPoint (P.routeSpot x i)) (P.routeLength x)) :
    ∃ i < P.routeLength x,
      e = (P.sideEdge (P.routePoint x i) (P.routeStep x i)).image P.spotPoint := by
  simp only [chainEdges, mem_image, mem_range] at he
  obtain ⟨i, hi, rfl⟩ := he
  exact ⟨i, hi, by rw [← hP.routeEdge_eq hi, image_insert, image_singleton]⟩

/-- An edge of the triangles which is no cell edge is one inside a face. -/
private theorem inner_edge {e : Finset (EuclideanSpace ℝ (Fin 3))} (he : e ∈ edges P.spaceTriangles)
    (ha : ∀ c, e ∉ chainEdges (fun i => if i = 0 then P.spotPoint (.over c)
      else P.spotPoint (.under c)) 1)
    (hl : ∀ k, e ∉ chainEdges (fun i => P.spotPoint (P.routeSpot (Frame.overSlot k) i))
      (P.routeLength (Frame.overSlot k))) :
    (P.spaceTriangles.filter (e ⊆ ·)).card = 2 ∧ ∃ u, ∀ t ∈ P.spaceTriangles, e ⊆ t →
      t ∈ (P.regionTriangles u).image (Finset.image P.spotPoint) := by
  rw [spaceTriangles, edges_image hP.spotPoint_injective.injOn] at he
  obtain ⟨g, hg, rfl⟩ := mem_image.1 he
  rcases hP.edge_trichotomy h hsph hred hg with ⟨c, rfl⟩ | ⟨v, d, hs, rfl⟩ | ⟨u, hu, hall⟩
  · exact absurd (by simp [chainEdges, image_insert]) (ha c)
  · obtain ⟨k, i, hi, hk⟩ := hP.exists_overSlot_routeEdge h hs
    refine absurd ?_ (hl k)
    rw [← hk, image_insert, image_singleton]
    exact mem_image_of_mem (fun i => ({P.spotPoint (P.routeSpot (Frame.overSlot k) i),
      P.spotPoint (P.routeSpot (Frame.overSlot k) (i + 1))} : Finset (EuclideanSpace ℝ (Fin 3))))
          (mem_range.2 hi)
  · refine ⟨(hP.card_filter_spotPoint _ g).trans hu, u, ?_⟩
    simp only [spaceTriangles, forall_mem_image]
    intro t ht hgt
    exact mem_image_of_mem _ (hall t ht ((image_subset_image_iff hP.spotPoint_injective).1 hgt))

/-- **The cells of a layout.** -/
def layoutCells : FrameCells (Frame.ofDiagram h) (EuclideanSpace ℝ (Fin 3)) where
  triangles := P.spaceTriangles
  white k := (P.whiteFace k).image (Finset.image P.spotPoint)
  black k := (P.blackFace k).image (Finset.image P.spotPoint)
  axis c i := if i = 0 then P.spotPoint (.over c) else P.spotPoint (.under c)
  axisLength _ := 1
  link k i := P.spotPoint (P.routeSpot (Frame.overSlot k) i)
  linkLength k := P.routeLength (Frame.overSlot k)
  parity := hP.spaceParity h hsph hred
  upper k := P.sector k.1 (P.armDirection (Frame.underSlot k))
  lower k := P.sector k.1 (P.armDirection (Frame.overSlot (Frame.flip k)))
  mem_triangles t := by
    have hn := numCrossings_pos_of_isSpherical h hsph
    simp only [spaceTriangles, mem_image, hP.mem_triangles_iff hn]
    constructor
    · rintro ⟨a, ⟨k, g | g⟩, rfl⟩
      exacts [.inl ⟨k, a, g, rfl⟩, .inr ⟨k, a, g, rfl⟩]
    · rintro (⟨k, a, g, rfl⟩ | ⟨k, a, g, rfl⟩)
      exacts [⟨a, ⟨k, .inl g⟩, rfl⟩, ⟨a, ⟨k, .inr g⟩, rfl⟩]
  isEmbedded := hP.isEmbedded_spaceTriangles
  isDisc_white k := hP.isDisc_image_spotPoint (hP.isDisc_whiteFace h hsph hred k)
  isDisc_black k := hP.isDisc_image_spotPoint (hP.isDisc_blackFace h hsph hred k)
  white_next k := congrArg _ ((hP.whiteFace_eq_iff h hsph).2 (.symm _ _ (.rel _ _ rfl)))
  black_next k := congrArg _ ((hP.blackFace_eq_iff h hsph).2 (.symm _ _ (.rel _ _ rfl)))
  white_apart k l t hk hl := by
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hk
    obtain ⟨b, hb, e⟩ := mem_image.1 hl
    rw [image_injective hP.spotPoint_injective e] at hb
    exact (hP.sameRegion_whiteSquare_iff h hsph).1 (hP.sameRegion_of_mem_mem ha hb)
  black_apart k l t hk hl := by
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hk
    obtain ⟨b, hb, e⟩ := mem_image.1 hl
    rw [image_injective hP.spotPoint_injective e] at hb
    exact (hP.sameRegion_blackSquare_iff h hsph).1 (hP.sameRegion_of_mem_mem ha hb)
  disjoint_white_black k l := (disjoint_image (image_injective hP.spotPoint_injective)).2 <|
    disjoint_left.2 fun t ha hb =>
      hP.not_sameRegion_white_black h hsph k l (hP.sameRegion_of_mem_mem ha hb)
  white_meet k l v hk hl := by
    rw [vertices_image] at hk hl
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hk
    obtain ⟨y, hy, e⟩ := mem_image.1 hl
    rw [hP.spotPoint_injective e] at hy
    refine (hP.whiteFace_meet h hsph hx hy).imp id fun ⟨c, hc, h'⟩ => ⟨c, ?_, h'⟩
    rcases hc with rfl | rfl
    exacts [⟨0, zero_le_one, rfl⟩, ⟨1, le_rfl, rfl⟩]
  black_meet k l v hk hl := by
    rw [vertices_image] at hk hl
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hk
    obtain ⟨y, hy, e⟩ := mem_image.1 hl
    rw [hP.spotPoint_injective e] at hy
    refine (hP.blackFace_meet h hsph hx hy).imp id fun ⟨c, hc, h'⟩ => ⟨c, ?_, h'⟩
    rcases hc with rfl | rfl
    exacts [⟨0, zero_le_one, rfl⟩, ⟨1, le_rfl, rfl⟩]
  axisLength_pos _ := one_pos
  linkLength_pos k := (hP.two_lt_routeLength _).trans' two_pos
  axis_injOn c := by
    intro i hi j hj e
    simp only [Set.mem_Iic] at hi hj
    dsimp only at e
    split_ifs at e <;> first | omega | simpa using hP.spotPoint_injective e
  link_injOn k i hi j hj e := hP.routeSpot_injOn h k hi hj (hP.spotPoint_injective e)
  link_zero k := by
    simp only [routeSpot, endSpot, if_true]
    cases k with | mk c b => cases b <;> simp [Frame.overSlot]
  link_last k := by
    have := hP.two_lt_routeLength (Frame.overSlot k)
    simp only [routeSpot, if_neg (show P.routeLength (Frame.overSlot k) ≠ 0 by omega),
      lt_irrefl, if_false, Frame.edge_ofDiagram h, endSpot, one_ne_zero]
    cases ((Frame.ofDiagram h).under k) with | mk c b => cases b <;> simp [Frame.underSlot]
  eq_of_mem_axis c c' e he he' := by
    have g : Spot.over c ∈ ({.over c', .under c'} : Finset (Spot D)) := by
      rw [← image_injective hP.spotPoint_injective ((mem_axisEdges he).symm.trans
        (mem_axisEdges he'))]
      simp
    simpa using g
  eq_of_mem_link k k' e he he' := by
    obtain ⟨i, hi, rfl⟩ := mem_routeEdges hP he
    obtain ⟨j, hj, g⟩ := mem_routeEdges hP he'
    exact hP.eq_of_routeEdge_eq h hi hj (image_injective hP.spotPoint_injective g)
  card_white_axis k e he := by
    rw [mem_axisEdges he, hP.card_filter_spotPoint, whiteFace, whiteSquare,
      hP.filter_axisEdge h hsph hred, card_singleton]
  card_black_axis k e he := by
    rw [mem_axisEdges he, hP.card_filter_spotPoint, blackFace, blackSquare,
      hP.filter_axisEdge h hsph hred, card_singleton]
  exists_of_mem_axis c e he t ht het := by
    obtain ⟨a, ha, rfl⟩ := mem_image.1 ht
    rw [mem_axisEdges he, image_subset_image_iff hP.spotPoint_injective] at het
    obtain ⟨q, rfl⟩ := eq_wallTriangle ha het
    have hq : q = P.armDirection (c, q + P.first c + 2) := by
      simp only [armDirection]
      omega
    have hm : P.wallTriangle (c, q) ∈ P.regionTriangles (P.sectorSquare (c, q + P.first c + 2)) :=
      by rw [sectorSquare, ← hq]; exact wallTriangle_mem (c, q)
    revert hm
    generalize q + P.first c + 2 = s
    intro hm
    fin_cases s
    exacts [⟨false, .inr (mem_image_of_mem _ hm)⟩, ⟨true, .inl (mem_image_of_mem _ hm)⟩,
      ⟨true, .inr (mem_image_of_mem _ hm)⟩, ⟨false, .inl (mem_image_of_mem _ hm)⟩]
  card_white_link k e he := by
    obtain ⟨i, hi, rfl⟩ := mem_routeEdges hP he
    rw [hP.card_filter_spotPoint, (hP.faces_routeStep h hsph k hi).1,
      hP.filter_sideEdge_region h hsph (hP.isSide_routeStep hi), card_singleton]
  card_black_link k e he := by
    obtain ⟨i, hi, rfl⟩ := mem_routeEdges hP he
    rw [hP.card_filter_spotPoint, (hP.faces_routeStep h hsph k hi).2, ← (squareAt_add _ _).2,
      ← sideEdge_add, hP.filter_sideEdge_region h hsph ((isSide_add _ _).2
        (hP.isSide_routeStep hi)), card_singleton]
  mem_of_mem_link k e he t ht het := by
    obtain ⟨i, hi, rfl⟩ := mem_routeEdges hP he
    obtain ⟨a, ha, rfl⟩ := mem_image.1 ht
    rw [image_subset_image_iff hP.spotPoint_injective] at het
    have hc := mem_cells (a := (squareAt (P.routePoint (Frame.overSlot k) i)
      (P.routeStep (Frame.overSlot k) i), P.routeStep (Frame.overSlot k) i)).2
      (.inl (hP.squareAt_mem_box (hP.isSide_routeStep hi) _))
    rcases eq_or_eq_sideTriangle ha het with rfl | rfl
    · refine .inl (mem_image_of_mem _ ?_)
      rw [(hP.faces_routeStep h hsph k hi).1]
      have hm := sideTriangle_mem (P := P) hc
      exact hm
    · refine .inr (mem_image_of_mem _ ?_)
      rw [(hP.faces_routeStep h hsph k hi).2]
      have hm := sideTriangle_mem (P := P) (mem_cells_back hc)
      exact hm
  card_inner e he ha hl := (hP.inner_edge h hsph hred he ha hl).1
  same_face e he ha hl s hs t ht hes het k := by
    obtain ⟨-, u, hu⟩ := hP.inner_edge h hsph hred he ha hl
    obtain ⟨b, hb, rfl⟩ := mem_image.1 (hu t ht het)
    obtain ⟨a, ha', rfl⟩ := mem_image.1 (hu s hs hes)
    have key : ∀ v, a.image P.spotPoint ∈ (P.regionTriangles v).image (image P.spotPoint) →
        b.image P.spotPoint ∈ (P.regionTriangles v).image (image P.spotPoint) := fun v g => by
      obtain ⟨a', hav, e⟩ := mem_image.1 g
      rw [image_injective hP.spotPoint_injective e] at hav
      rw [← regionTriangles_congr (hP.sameRegion_of_mem_mem ha' hav)]
      exact mem_image_of_mem _ hb
    exact ⟨key _, key _⟩
  parity_eq := (hP.exists_parity_spaceTriangles h hsph hred).choose_spec.1
  parity_flip := (hP.exists_parity_spaceTriangles h hsph hred).choose_spec.2.1
  isOpen_upper k := isOpen_sector _ _
  isOpen_lower k := isOpen_sector _ _
  parity_upper k x hx := by
    rw [hP.spaceParity_sector h hsph hred (Frame.underSlot k) hx, if_neg]
    obtain ⟨c, b⟩ := k
    cases b <;> simp [Frame.underSlot]
  parity_lower k x hx := by
    rw [hP.spaceParity_sector h hsph hred (Frame.overSlot (Frame.flip k)) hx, if_pos]
    obtain ⟨c, b⟩ := k
    cases b <;> simp [Frame.overSlot]
  disjoint_upper k := disjoint_sector k.1 fun e => by
    have := armDirection_injective (P := P) k.1 _ _ e
    obtain ⟨c, b⟩ := k
    cases b <;> simp at this
  disjoint_lower k := disjoint_sector k.1 fun e => by
    have := armDirection_injective (P := P) k.1 _ _ e
    obtain ⟨c, b⟩ := k
    cases b <;> simp at this
  near_axis c e he x hx := by
    rw [mem_axisEdges he] at hx
    refine (hP.eventually_near_axis hx).mono fun y hy => ?_
    rcases hy with ⟨d, hd⟩ | ⟨q, hq⟩
    · have hd' : d = P.armDirection (c, d + P.first c + 2) := by
        simp only [armDirection]
        omega
      rw [hd'] at hd
      revert hd
      generalize d + P.first c + 2 = s
      intro hd
      refine .inr ?_
      fin_cases s
      exacts [⟨false, .inl hd⟩, ⟨true, .inr hd⟩, ⟨true, .inl hd⟩, ⟨false, .inr hd⟩]
    · exact .inl ⟨_, mem_image_of_mem _ (regionTriangles_subset _ (wallTriangle_mem _)), hq⟩
  near_white k e he t ht het x hx := by
    obtain ⟨a, ha, rfl⟩ := mem_image.1 ht
    rw [mem_axisEdges he, image_subset_image_iff hP.spotPoint_injective] at het
    obtain ⟨c, b⟩ := k
    have hmem : a ∈ (P.whiteFace (c, b)).filter ({.over c, .under c} ⊆ ·) :=
      mem_filter.2 ⟨ha, het⟩
    rw [whiteFace, whiteSquare, hP.filter_axisEdge h hsph hred, mem_singleton] at hmem
    subst hmem
    refine (hP.eventually_near_wall hx).mono fun y hy => hy.imp id ?_
    have hs : ∀ r : Fin 4, P.armDirection (c, r) + 1 = P.armDirection (c, r + 1) := fun r => by
      simp only [armDirection]
      omega
    rw [hs]
    cases b <;> exact Or.symm
  near_black k e he t ht het x hx := by
    obtain ⟨a, ha, rfl⟩ := mem_image.1 ht
    rw [mem_axisEdges he, image_subset_image_iff hP.spotPoint_injective] at het
    obtain ⟨c, b⟩ := k
    have hmem : a ∈ (P.blackFace (c, b)).filter ({.over c, .under c} ⊆ ·) :=
      mem_filter.2 ⟨ha, het⟩
    rw [blackFace, blackSquare, hP.filter_axisEdge h hsph hred, mem_singleton] at hmem
    subst hmem
    refine (hP.eventually_near_wall hx).mono fun y hy => hy.imp id ?_
    have hs : ∀ r : Fin 4, P.armDirection (c, r) + 1 = P.armDirection (c, r + 1) := fun r => by
      simp only [armDirection]
      omega
    rw [hs]
    cases b <;> exact id

/-- **The parity vanishes below rays that miss the surfaces.** -/
theorem parity_layoutCells_eq_zero {x u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0)
    (hray : ∀ t ∈ (hP.layoutCells h hsph hred).triangles, ∀ ε : ℝ, 0 ≤ ε →
      x + ε • u ∉ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 3)))) :
    (hP.layoutCells h hsph hred).parity x = 0 :=
  (hP.exists_parity_spaceTriangles h hsph hred).choose_spec.2.2 x u hu hray

/-- **The link of the cells is the union of the routes of all slots.** -/
theorem linkSet_layoutCells :
    (hP.layoutCells h hsph hred).linkSet =
      ⋃ x, ⋃ a ∈ Set.Iio (P.routeLength x),
        segment ℝ (P.spotPoint (P.routeSpot x a)) (P.spotPoint (P.routeSpot x (a + 1))) := by
  have hseg : ∀ x a, segment ℝ (P.spotPoint (P.routeSpot x a))
      (P.spotPoint (P.routeSpot x (a + 1))) = convexHull ℝ
        ((({P.routeSpot x a, P.routeSpot x (a + 1)} : Finset (Spot D)).image P.spotPoint :
            Finset (EuclideanSpace ℝ (Fin 3))) :
          Set (EuclideanSpace ℝ (Fin 3))) := fun x a => by simp [convexHull_pair, image_insert]
  ext z
  simp only [FrameCells.linkSet, Set.mem_iUnion, Set.mem_Iio, hseg]
  constructor
  · rintro ⟨k, e, he, hz⟩
    obtain ⟨i, hi, rfl⟩ := mem_routeEdges hP he
    exact ⟨_, i, hi, by rwa [hP.routeEdge_eq hi]⟩
  · rintro ⟨x, a, ha, hz⟩
    obtain ⟨k, i, hi, hk⟩ := hP.exists_overSlot_routeEdge h (hP.isSide_routeStep ha)
    refine ⟨k, _, mem_image_of_mem _ (mem_range.2 hi), ?_⟩
    rw [hP.routeEdge_eq ha, ← hk, image_insert, image_singleton] at hz
    exact hz

end IsValid

end Canon.UnorientedDiagram.Layout
