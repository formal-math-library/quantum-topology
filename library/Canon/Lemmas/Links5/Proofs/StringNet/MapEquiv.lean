/-
String nets carried from one surface to another.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.Reorder
import Canon.Other.Proofs.Lemmas.Manifold.Surface.OrientationChart
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold

/-!
# String nets carried from one surface to another

An embedding of the open part of a surface in which a graph lies, together with its boundary points,
carries the graph to another surface. If the image is an open part of that surface and the
orientations agree, then the string-net spaces of the two parts are isomorphic. Nothing depends on
the map elsewhere, or on the order in which the boundary points are listed.

## Main definitions

* `Links5.StringNet.IsNetMap`: the maps that carry string nets.

## Main results

* `Links5.StringNet.IsNetMap.exists_graph`: they carry graphs to graphs.
* `Links5.StringNet.IsNetMap.exists_equiv`: they give isomorphisms of string-net spaces.
-/

open CategoryTheory MonoidalCategory Set Function Topology

noncomputable section

namespace Links5.StringNet

open BordismPresentation.StringNets (AgreeOutside.trans mapData occursOutside_of_reparam
  openUnitSquare_subset squareCentre_mem)
open Canon.StringNet (BoundaryValue ColouredGraph GraphData IsEmbeddedSquare SlicedNet Space toSpace
  openUnitSquare relationSubspace unitSquare)

universe w s t v u

section Data

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}
  {T : Type t}

/-- Graphs that agree are carried to graphs that agree. -/
theorem mapData_agree (f : S → T) {D D' : BordismPresentation.StringNet.GraphData C S}
    (h : D.AgreeOutside D' ∅) : (mapData f D).AgreeOutside (mapData f D') ∅ := by
  have key : ∀ {D D' : BordismPresentation.StringNet.GraphData C S}, D.OccursOutside D' ∅ →
      (mapData f D).OccursOutside (mapData f D') ∅ := fun h => by
    refine ⟨fun e a ha b hb hab _ => ?_, fun v _ => ?_⟩
    · obtain ⟨e', ψ, hc, h1, h2, h3, h4⟩ := h.1 e a ha b hb hab fun t _ => notMem_empty _
      exact ⟨e', ψ, hc, h1, h2, h3, fun t ht => congrArg f (h4 t ht)⟩
    · obtain ⟨v', hv', he, hc, hg⟩ := h.2 v (notMem_empty _)
      refine ⟨v', congrArg f hv', he, hc, fun i a ha => ?_⟩
      obtain ⟨a', ha', ε, hε, ψ, h0, h1, h2, h3, h4⟩ := hg i a ha
      exact ⟨a', ha', ε, hε, ψ, h0, h1, h2, h3, fun t ht => congrArg f (h4 t ht)⟩
  exact ⟨key h.1, key h.2⟩

/-- Maps that agree on a graph move it alike. -/
theorem occursOutside_of_eqOn {φ ψ : S → T} {D : BordismPresentation.StringNet.GraphData C S}
    (h : EqOn φ ψ D.support) : (mapData φ D).OccursOutside (mapData ψ D) ∅ :=
  occursOutside_of_reparam _ _ _ id id (fun _ => id) (fun _ => rfl)
    (fun e => ⟨strictMonoOn_id, continuousOn_id, rfl, rfl, fun _ ht =>
      (h (.inr (mem_iUnion.2 ⟨e, mem_image_of_mem _ ht⟩))).symm⟩)
    fun v => ⟨(h (.inl (mem_range_self v))).symm, (List.map_id _).symm, rfl, Category.comp_id _⟩

/-- Graphs without vertices are empty. -/
theorem agreeOutside_of_isEmpty {D D' : BordismPresentation.StringNet.GraphData C S}
    (h : IsEmpty (Fin D.numVertices)) (h' : IsEmpty (Fin D'.numVertices)) : D.AgreeOutside D' ∅ :=
  ⟨⟨fun e => h.elim (D.source e), h.elim⟩, ⟨fun e => h'.elim (D'.source e), h'.elim⟩⟩

end Data

variable {C : Type u} {S : Type s} [TopologicalSpace S] {T : Type t} [TopologicalSpace T]

/-- The map `f` carries the open part `U` of an oriented surface, with the coloured points `B`, onto
the open part `U'` of another one, with the coloured points `B'` in any order. Nothing is asked
elsewhere. -/
structure IsNetMap (o : Canon.SurfaceOrientation S) (U : Set S) (B : BoundaryValue S C)
    (o' : Canon.SurfaceOrientation T) (U' : Set T) (B' : BoundaryValue T C) (f : S → T) : Prop where
  /-- The part is open. -/
  isOpen : IsOpen U
  /-- Its image is open. -/
  isOpen' : IsOpen U'
  /-- The map is an embedding of the part with the points. -/
  isEmbedding : IsEmbedding ((U ∪ range B.point).domRestrict f)
  /-- It carries the part onto the other. -/
  image_eq : f '' U = U'
  /-- It keeps positive maps positive. -/
  positive : ∀ g z, g z ∈ U → o.IsPositiveAt g z → o'.IsPositiveAt (f ∘ g) z
  /-- It carries coloured points to coloured points. -/
  exists_point : ∀ i, ∃ j, B'.point j = f (B.point i) ∧ B'.colour j = B.colour i
  /-- All coloured points come from such. -/
  exists_preimage : ∀ j, ∃ i, f (B.point i) = B'.point j

variable {o : Canon.SurfaceOrientation S} {U : Set S} {B : BoundaryValue S C}
  {o' : Canon.SurfaceOrientation T} {U' : Set T} {B' : BoundaryValue T C} {f : S → T}

namespace IsNetMap

variable (h : IsNetMap o U B o' U' B' f)
include h

theorem injOn : InjOn f (U ∪ range B.point) :=
  injOn_iff_injective.2 h.isEmbedding.injective

theorem continuousOn : ContinuousOn f (U ∪ range B.point) :=
  continuousOn_iff_continuous_domRestrict.2 h.isEmbedding.continuous

theorem mapsTo : MapsTo f U U' := fun _ hx => h.image_eq ▸ mem_image_of_mem f hx

theorem mem_interior {x : S} (hx : x ∈ U) (hi : x ∈ Canon.manifoldInterior 2 S) :
    f x ∈ Canon.manifoldInterior 2 T := by
  obtain ⟨e, he, hxe⟩ := o.exists_chart x hi
  have hxx := e.left_inv hxe
  have := (h.positive e.symm (e x) (hxx.symm ▸ hx)
    (Canon.SurfaceOrientation.isPositiveAt_symm he (e.map_source hxe) (hxx.symm ▸ hi))).1
  rwa [comp_apply, hxx] at this

theorem exists_preimage' (j : Fin B'.size) :
    ∃ i, B'.point j = f (B.point i) ∧ B'.colour j = B.colour i := by
  obtain ⟨i, hi⟩ := h.exists_preimage j
  obtain ⟨j', hj, hc⟩ := h.exists_point i
  obtain rfl := B'.point_injective (hj.trans hi)
  exact ⟨i, hj, hc⟩

/-- The carried boundary value, in the same order. -/
def value : BoundaryValue T C where
  size := B.size
  point := f ∘ B.point
  colour := B.colour
  point_injective i j e := B.point_injective (h.injOn (.inr ⟨i, rfl⟩) (.inr ⟨j, rfl⟩) e)

theorem exists_eq {y : T} (hy : y ∈ U' ∪ range B'.point) : ∃ x ∈ U ∪ range B.point, f x = y := by
  rcases hy with hy | ⟨j, rfl⟩
  · obtain ⟨x, hx, rfl⟩ := h.image_eq.symm ▸ hy
    exact ⟨x, .inl hx, rfl⟩
  · obtain ⟨i, hi⟩ := h.exists_preimage j
    exact ⟨_, .inr ⟨i, rfl⟩, hi⟩

/-- **The inverse carries string nets back.** -/
theorem symm [Nonempty S] : IsNetMap o' U' B' o U B (invFunOn f (U ∪ range B.point)) := by
  set g := invFunOn f (U ∪ range B.point)
  have hg : ∀ x ∈ U ∪ range B.point, g (f x) = x := h.injOn.leftInvOn_invFunOn
  have hgK : ∀ y ∈ U' ∪ range B'.point, g y ∈ U ∪ range B.point ∧ f (g y) = y := fun y hy =>
    invFunOn_pos (h.exists_eq hy)
  have he : IsEmbedding ((U' ∪ range B'.point).domRestrict g) := by
    let ψ : ↥(U' ∪ range B'.point) → ↥(U ∪ range B.point) := fun y => ⟨g y, (hgK y y.2).1⟩
    have hψ : (U ∪ range B.point).domRestrict f ∘ ψ = Subtype.val := funext fun y => (hgK y y.2).2
    have hc : Continuous ψ := h.isEmbedding.continuous_iff.2 (hψ ▸ continuous_subtype_val)
    exact IsEmbedding.subtypeVal.comp
      (.of_comp hc h.isEmbedding.continuous (hψ ▸ IsEmbedding.subtypeVal))
  have hU : g '' U' = U := by
    rw [← h.image_eq]
    exact (h.injOn.leftInvOn_invFunOn.mono subset_union_left).image_image
  refine ⟨h.isOpen', h.isOpen, he, hU, fun γ z hz hγ => ?_, fun j => ?_, fun i => ?_⟩
  · let F : OpenPartialHomeomorph S T :=
      { toFun := f
        invFun := g
        source := U
        target := U'
        map_source' := h.mapsTo
        map_target' := fun y hy => hU ▸ mem_image_of_mem g hy
        left_inv' := fun x hx => hg x (.inl hx)
        right_inv' := fun y hy => (hgK y (.inl hy)).2
        open_source := h.isOpen
        open_target := h.isOpen'
        continuousOn_toFun := h.continuousOn.mono subset_union_left
        continuousOn_invFun := (continuousOn_iff_continuous_domRestrict.2 he.continuous).mono
          subset_union_left }
    have hx : g (γ z) ∈ U := hU ▸ mem_image_of_mem g hz
    have hi : g (γ z) ∈ Canon.manifoldInterior 2 S :=
      (Canon.OpenPartialHomeomorph.mem_manifoldInterior_iff F.symm hz).1 hγ.1
    refine ⟨hi, (F.continuousAt_symm hz).comp hγ.2.1, fun e he hxe => ?_⟩
    have hxx := e.left_inv hxe
    exact Canon.SurfaceOrientation.isPlaneOrientationPreservingAt_chart_comp (e := F.symm.trans e)
      (h.positive e.symm (e (g (γ z))) (hxx.symm ▸ hx)
        (Canon.SurfaceOrientation.isPositiveAt_symm he (e.map_source hxe) (hxx.symm ▸ hi)))
      hγ ⟨hz, hxe⟩
  · obtain ⟨i, hi, hc⟩ := h.exists_preimage' j
    exact ⟨i, by rw [hi, hg _ (.inr ⟨i, rfl⟩)], hc.symm⟩
  · obtain ⟨j, hj, -⟩ := h.exists_point i
    exact ⟨j, by rw [hj, hg _ (.inr ⟨i, rfl⟩)]⟩

/-- Discs are carried to discs. -/
theorem isEmbeddedSquare {g : ℂ → S} (hg : IsEmbeddedSquare o (U \ range B.point) g) :
    IsEmbeddedSquare o' (U' \ range h.value.point) (f ∘ g) where
  isEmbedding := h.isEmbedding.comp
    (hg.isEmbedding.codRestrict (U ∪ range B.point) fun z => .inl (hg.mapsTo z.2).1)
  mapsTo _ hz := ⟨h.mapsTo (hg.mapsTo hz).1, fun ⟨b, hb⟩ => (hg.mapsTo hz).2
    ⟨b, h.injOn (.inr ⟨b, rfl⟩) (.inl (hg.mapsTo hz).1) hb⟩⟩
  positive z hz := h.positive g z (hg.mapsTo (openUnitSquare_subset hz)).1 (hg.positive z hz)

end IsNetMap

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The edges of a graph lie in the surface, up to their ends at boundary points. -/
theorem edge_mem_union (G : ColouredGraph o U B) (e : Fin G.numEdges) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : G.edge e t ∈ U ∪ range B.point := by
  rcases ht.1.eq_or_lt with rfl | h0
  · exact .inl (G.edge_zero e ▸ (vertex_mem G _).1)
  rcases ht.2.eq_or_lt with rfl | h1
  · rw [G.edge_one]
    cases G.target e with
    | inl v => exact .inl (vertex_mem G v).1
    | inr b => exact .inr ⟨b, rfl⟩
  · exact .inl (G.edge_mem e t ⟨h0, h1⟩).1.1

section Agree

variable [Preadditive C]

/-- The graph with vertices at the boundary points lies in the surface with these points. -/
theorem support_closeData (G : ColouredGraph o U B) :
    (closeData G.toGraphData).support ⊆ U ∪ range B.point := by
  rintro _ (⟨v, rfl⟩ | hx)
  · induction v using Fin.addCases with
    | left v =>
      exact .inl (mem_of_eq_of_mem (Fin.append_left G.vertex B.point v) (vertex_mem G v).1)
    | right b => exact .inr ⟨b, (Fin.append_right G.vertex B.point b).symm⟩
  · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hx
    exact edge_mem_union G e ht

omit [TopologicalSpace T] in
/-- A graph that is carried to another one is carried back by the inverse map. -/
theorem agreeOutside_inverse {G : ColouredGraph o U B} {g : T → S}
    (hg : ∀ x ∈ U ∪ range B.point, g (f x) = x)
    {D : BordismPresentation.StringNet.GraphData C T}
    (h : (mapData f (closeData G.toGraphData)).AgreeOutside D ∅) :
    (mapData g D).AgreeOutside (closeData G.toGraphData) ∅ :=
  have he : EqOn (g ∘ f) id (closeData G.toGraphData).support := fun x hx =>
    hg x (support_closeData G hx)
  AgreeOutside.trans (mapData_agree g ⟨h.2, h.1⟩)
    ⟨occursOutside_of_eqOn he, occursOutside_of_eqOn he.symm⟩

end Agree

namespace IsNetMap

variable (h : IsNetMap o U B o' U' B' f)

/-- The data of a carried graph. -/
@[reducible]
def carryData (G : GraphData B) : GraphData h.value where
  numVertices := G.numVertices
  numEdges := G.numEdges
  vertex := f ∘ G.vertex
  edge e := f ∘ G.edge e
  source := G.source
  target := G.target
  colour := G.colour
  halfEdges := G.halfEdges
  vertexColour := G.vertexColour

theorem presents (G : ColouredGraph o U B) {g : ℂ → S} (hg : MapsTo g unitSquare U)
    {L : List (C × Bool)} {N : SlicedNet C L} (hN : G.Presents g N) :
    (h.carryData G.toGraphData).Presents (f ∘ g) N :=
  GraphData.PartMap.presentsOn (G := G.toGraphData) (G' := h.carryData G.toGraphData) (R := f)
    (U := U)
    { vertexMap := id
      edgeMap := id
      scale := fun _ => 1
      scale_mem := fun _ => ⟨one_pos, le_rfl⟩
      scale_end := fun _ _ _ => rfl
      vertex_eq := fun _ => rfl
      edge_eq := fun e t _ => congrArg (f ∘ G.edge e) (one_mul t)
      colour_eq := fun _ => rfl
      halfEdges_eq := fun _ => (List.map_id _).symm
      vertexColour_eq := fun _ => ⟨rfl, Category.comp_id _⟩
      vertex_cover := fun v _ => ⟨v, rfl⟩
      edge_cover := fun e t ht _ => ⟨e, t, ht, rfl⟩ }
    h.injOn subset_union_left (fun e _ ht => edge_mem_union G e ht)
    (fun v => .inl (vertex_mem G v).1)
    (fun v a ha h => by simpa [h] using (G.mem_halfEdges v a).1 ha) hg hN

/-- What graphs have in common outside a set is carried along. -/
theorem occursOutside {G G' : GraphData B} {K : Set S} (hG : G.OccursOutside G' K) :
    (h.carryData G).OccursOutside (h.carryData G') (f '' K) := by
  refine ⟨fun e a ha b hb hab hout => ?_, fun v hv => ?_⟩
  · obtain ⟨e', ψ, h1, h2, h3, h4, h5⟩ := hG.1 e a ha b hb hab fun t ht hm =>
      hout t ht (mem_image_of_mem f hm)
    exact ⟨e', ψ, h1, h2, h3, h4, fun t ht => congrArg f (h5 t ht)⟩
  · obtain ⟨v', h1, he, h2, h3⟩ := hG.2 v fun hm => hv (mem_image_of_mem f hm)
    refine ⟨v', congrArg f h1, he, h2, fun i a hia => ?_⟩
    obtain ⟨a', ha', ε, hε, ψ, p1, p2, p3, p4, p5⟩ := h3 i a hia
    exact ⟨a', ha', ε, hε, ψ, p1, p2, p3, p4, fun t ht => congrArg f (p5 t ht)⟩

/-- **A graph carried from one surface to another.** -/
def carry (G : ColouredGraph o U B) : ColouredGraph o' U' h.value where
  toGraphData := h.carryData G.toGraphData
  vertex_injective v w e :=
    G.vertex_injective (h.injOn (.inl (vertex_mem G v).1) (.inl (vertex_mem G w).1) e)
  continuousOn_edge e := h.continuousOn.comp (G.continuousOn_edge e) fun _ ht =>
    edge_mem_union G e ht
  edge_zero e := congrArg f (G.edge_zero e)
  edge_one e := by
    refine (congrArg f (G.edge_one e)).trans ?_
    change _ = Sum.elim (f ∘ G.vertex) (f ∘ B.point) (G.target e)
    cases G.target e <;> rfl
  edge_injOn e a ha b hb hab := G.edge_injOn e ha hb
    (h.injOn (.inl (G.edge_mem e a ha).1.1) (.inl (G.edge_mem e b hb).1.1) hab)
  edge_mem e t ht := by
    have hm := G.edge_mem e t ht
    refine ⟨⟨h.mapsTo hm.1.1, h.mem_interior hm.1.1 hm.1.2⟩, ?_⟩
    rintro (⟨v, hv⟩ | ⟨b, hb⟩)
    · exact hm.2 (.inl ⟨v, h.injOn (.inl (vertex_mem G v).1) (.inl hm.1.1) hv⟩)
    · exact hm.2 (.inr ⟨b, h.injOn (.inr ⟨b, rfl⟩) (.inl hm.1.1) hb⟩)
  edge_disjoint e e' hne t ht t' ht' he := G.edge_disjoint e e' hne t ht t' ht'
    (h.injOn (.inl (G.edge_mem e t ht).1.1) (.inl (G.edge_mem e' t' ht').1.1) he)
  existsUnique_leg := G.existsUnique_leg
  leg_colour := G.leg_colour
  nodup_halfEdges := G.nodup_halfEdges
  mem_halfEdges := G.mem_halfEdges
  star v := by
    obtain ⟨g, hg, ⟨z, hz, hv⟩, hN⟩ := G.star v
    exact ⟨f ∘ g, h.isEmbeddedSquare hg, ⟨z, hz, congrArg f hv⟩,
      h.presents G (fun z hz => (hg.mapsTo hz).1) hN⟩

variable [Preadditive C]

/-- With vertices at the boundary points a carried graph is the graph moved by the map. -/
theorem closeData_carryData (G : GraphData B) :
    closeData (h.carryData G) = mapData f (closeData G) :=
  congrArg (fun p => { closeData (h.carryData G) with vertex := p }) (funext fun v => by
    induction v using Fin.addCases with
    | left v =>
      exact (Fin.append_left _ _ v).trans (congrArg f (Fin.append_left G.vertex B.point v).symm)
    | right b =>
      exact (Fin.append_right _ _ b).trans (congrArg f (Fin.append_right G.vertex B.point b).symm))

include h in
/-- **Every graph is carried to a graph.** -/
theorem exists_graph (G : ColouredGraph o U B) : ∃ G' : ColouredGraph o' U' B',
    (mapData f (closeData G.toGraphData)).AgreeOutside (closeData G'.toGraphData) ∅ :=
  h.closeData_carryData G.toGraphData ▸ exists_reorder h.exists_point h.exists_preimage' (h.carry G)

section Space

variable [PivotalCategoryB C] (k : Type w) [Field k] [Linear k C]

attribute [local instance] PivotalCategoryB.toOther

include h in
/-- The classes of carried graphs. -/
theorem exists_map : ∃ L : Space k o U B →ₗ[k] Space k o' U' B', ∀ G G',
    (mapData f (closeData G.toGraphData)).AgreeOutside (closeData G'.toGraphData) ∅ →
      L (toSpace k o U B G) = toSpace k o' U' B' G' := by
  obtain ⟨e, he⟩ := exists_reorderEquiv (B := h.value) (o := o') (R := U') h.exists_point
    h.exists_preimage' k
  refine ⟨e.toLinearMap ∘ₗ Submodule.mapQ _ _ (Finsupp.lmapDomain k k h.carry)
    (Submodule.span_le.2 fun c hcc => ?_), fun G G' hG => ?_⟩
  · rcases hcc with ⟨n, x, G, L, g, N, hd, ha, hv, rfl⟩ | ⟨G, G', ⟨p, γ, hp, hγ, h0, ht, h1⟩, rfl⟩
    · refine Submodule.subset_span (.inl ⟨n, x, fun i => h.carry (G i), L, fun i => f ∘ g i, N,
        fun i => ⟨h.isEmbeddedSquare (hd i).1,
          h.presents (G i) (fun z hz => ((hd i).1.mapsTo hz).1) (hd i).2⟩,
        fun i j => ⟨(ha i j).1.comp_left, ?_, ?_⟩, hv, ?_⟩)
      · rw [image_comp, image_comp, (ha i j).2.1]
      · rw [image_comp]
        exact ⟨h.occursOutside (ha i j).2.2.1, h.occursOutside (ha i j).2.2.2⟩
      · simp [map_sum, Finsupp.lmapDomain_apply]
    · exact Submodule.subset_span (.inr ⟨h.carry G, h.carry G',
        ⟨fun t v => f (p t v), fun t i r => f (γ t i r),
          fun v => h.continuousOn.comp (hp v) fun t ht' =>
            .inl (vertex_mem (ColouredGraph.ofExists _ (ht t ht')) v).1,
          fun i => h.continuousOn.comp (hγ i) fun x hx =>
            edge_mem_union (ColouredGraph.ofExists _ (ht x.1 hx.1)) i hx.2,
          ⟨funext fun v => congrArg f (congrFun h0.1 v),
            funext fun i => funext fun r => congrArg f (congrFun₂ h0.2 i r)⟩,
          fun t ht' => let ⟨H, hH⟩ := ht t ht'
            ⟨h.carry H, congrArg h.carryData hH⟩, congrArg h.carryData h1⟩,
        by simp [map_sub, Finsupp.lmapDomain_apply]⟩)
  · refine (congrArg e (congrArg (Submodule.Quotient.mk (p := relationSubspace k o' U' h.value))
      Finsupp.mapDomain_single)).trans (he _ G' ?_)
    exact h.closeData_carryData G.toGraphData ▸ hG

include h in
/-- On an empty surface there is only the empty graph. -/
theorem exists_equiv_of_isEmpty [IsEmpty S] : ∃ e : Space k o U B ≃ₗ[k] Space k o' U' B', ∀ G G',
    (mapData f (closeData G.toGraphData)).AgreeOutside (closeData G'.toGraphData) ∅ →
      e (toSpace k o U B G) = toSpace k o' U' B' G' := by
  have hS (G : ColouredGraph o U B) : IsEmpty (Fin (closeData G.toGraphData).numVertices) :=
    Function.isEmpty (closeData G.toGraphData).vertex
  have hT (G : ColouredGraph o' U' B') : IsEmpty (Fin (closeData G.toGraphData).numVertices) :=
    ⟨fun v => isEmptyElim (h.exists_eq (support_closeData G (.inl (mem_range_self v)))).choose⟩
  let E : ColouredGraph o U B :=
    { numVertices := 0, numEdges := 0, vertex := Fin.elim0, edge := Fin.elim0
      source := Fin.elim0, target := Fin.elim0, colour := Fin.elim0, halfEdges := Fin.elim0
      vertexColour := fun v => v.elim0, vertex_injective := fun v => v.elim0
      continuousOn_edge := fun e => e.elim0, edge_zero := fun e => e.elim0
      edge_one := fun e => e.elim0, edge_injOn := fun e => e.elim0
      edge_mem := fun e => e.elim0, edge_disjoint := fun e => e.elim0
      existsUnique_leg := fun b => isEmptyElim (B.point b), leg_colour := fun e => e.elim0
      nodup_halfEdges := fun v => v.elim0, mem_halfEdges := fun v => v.elim0
      star := fun v => v.elim0 }
  obtain ⟨L, hL⟩ := h.exists_map k
  let M : Space k o' U' B' →ₗ[k] Space k o U B :=
    Submodule.liftQ _ (Finsupp.linearCombination k fun _ => toSpace k o U B E)
      (Submodule.span_le.2 fun c hcc => by
        rcases hcc with ⟨n, x, G, L, g, N, hd, -, -, rfl⟩ | ⟨G, G', -, rfl⟩
        · rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i⟩⟩
          · simp
          · have := (hd i).1.mapsTo (openUnitSquare_subset squareCentre_mem)
            exact isEmptyElim (h.exists_eq (.inl this.1)).choose
        · simp)
  have hM (G) : M (toSpace k o' U' B' G) = toSpace k o U B E :=
    (Submodule.liftQ_apply _ _ _).trans (by rw [Finsupp.linearCombination_single, one_smul])
  refine ⟨.ofLinearMap L M ?_ ?_, hL⟩ <;>
    refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun G => LinearMap.ext_ring ?_)
  · exact (congrArg L (hM G)).trans (hL E G (agreeOutside_of_isEmpty (hS E) (hT G)))
  · obtain ⟨G', hG⟩ := h.exists_graph G
    exact (congrArg M (hL G G' hG)).trans ((hM G').trans
      (toSpace_eq_of_close (agreeOutside_of_isEmpty (hS E) (hS G))))

include h in
/-- **The string nets of the one part are those of the other.** -/
theorem exists_equiv : ∃ e : Space k o U B ≃ₗ[k] Space k o' U' B', ∀ G G',
    (mapData f (closeData G.toGraphData)).AgreeOutside (closeData G'.toGraphData) ∅ →
      e (toSpace k o U B G) = toSpace k o' U' B' G' := by
  rcases isEmpty_or_nonempty S with hS | hS
  · exact h.exists_equiv_of_isEmpty k
  obtain ⟨L, hL⟩ := h.exists_map k
  obtain ⟨M, hM⟩ := h.symm.exists_map k
  refine ⟨.ofLinearMap L M ?_ ?_, hL⟩ <;>
    refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun G => LinearMap.ext_ring ?_)
  · obtain ⟨G', hG⟩ := h.symm.exists_graph G
    exact (congrArg L (hM G G' hG)).trans (hL G' G (agreeOutside_inverse
      (fun y hy => (invFunOn_pos (h.exists_eq hy)).2) hG))
  · obtain ⟨G', hG⟩ := h.exists_graph G
    exact (congrArg M (hL G G' hG)).trans (hM G' G (agreeOutside_inverse
      (fun x hx => h.injOn.leftInvOn_invFunOn hx) hG))

end Space

end IsNetMap

end Links5.StringNet

end
