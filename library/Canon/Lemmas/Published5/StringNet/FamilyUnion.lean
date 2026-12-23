import Canon.Lemmas.FurtherNotions.StringNetUnion
import Canon.Lemmas.Published5.StringNet.GraphOf

/-!
# The union of a finite family of coloured graphs

Coloured graphs in disjoint parts of a surface are together one coloured graph.

## Main definitions

* `Published5.StringNet.familyUnion`: the union.

## Main results

* `Published5.StringNet.familyUnion_occursOutside`: the union occurs where its members occur.
* `Published5.StringNet.occursOutside_familyUnion`: the members occur in the union.
-/

open CategoryTheory MonoidalCategory Set Function
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherNotions.StringNetUnion
open scoped Manifold

universe s v u

namespace Published5.StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}
  {A : Type}

/-- The vertices, edges and colours of the union of a finite family of coloured graphs. -/
noncomputable abbrev familyData [Fintype A] (G : A → GraphData C S) : GraphData C S :=
  numbered (V := Σ a, Fin (G a).numVertices) (E := Σ a, Fin (G a).numEdges)
    (vertex := fun v => (G v.1).vertex v.2) (edge := fun e => (G e.1).edge e.2)
    (source := fun e => ⟨e.1, (G e.1).source e.2⟩) (target := fun e => ⟨e.1, (G e.1).target e.2⟩)
    (colour := fun e => (G e.1).colour e.2)
    (halfEdges := fun v => ((G v.1).halfEdges v.2).map fun a => (⟨v.1, a.1⟩, a.2))
    fun v => (G v.1).vertexColour v.2 ≫
      eqToHom (congrArg lineObj (by simp [Function.comp_def]))

/-- The edges of a drawing after numbering. -/
theorem numbered_edge {V E : Type} [Fintype V] [Fintype E] (D : Drawing C S V E) (y : E) :
    D.toData.colour (Fintype.equivFin E y) = D.colour y ∧
      D.toData.edge (Fintype.equivFin E y) = D.edge y := by
  simp

/-- The union of a family of graphs, as a drawing. -/
def familyDrawing (G : A → GraphData C S) :
    Drawing C S (Σ a, Fin (G a).numVertices) (Σ a, Fin (G a).numEdges) where
  vertex v := (G v.1).vertex v.2
  edge e := (G e.1).edge e.2
  source e := ⟨e.1, (G e.1).source e.2⟩
  target e := ⟨e.1, (G e.1).target e.2⟩
  colour e := (G e.1).colour e.2
  halfEdges v := ((G v.1).halfEdges v.2).map fun a => (⟨v.1, a.1⟩, a.2)
  vertexColour v := (G v.1).vertexColour v.2 ≫
    eqToHom (congrArg lineObj (by simp [Function.comp_def]))

/-- A vertex of a member of the family looks alike in the union. -/
theorem looksAlike_family [Fintype A] (G : A → GraphData C S) (a : A) (v : Fin (G a).numVertices) :
    LooksAlike (G a) (familyDrawing G).toData v
      (Fintype.equivFin (Σ a, Fin (G a).numVertices) ⟨a, v⟩) := by
  refine Drawing.looksAlike _ rfl (by simp [familyDrawing, Function.comp_def]) rfl
    fun i x b ha hb => ?_
  simp only [familyDrawing, List.getElem?_map, ha, Option.map_some, Option.some.injEq] at hb
  rw [← hb]
  rfl

variable [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : A → Set S}

/-- The laws of a coloured graph hold for the union of graphs in disjoint parts. -/
theorem isGraph_familyDrawing (G : ∀ a, ColouredGraph C σ (U a))
    (hU : Pairwise fun a b => Disjoint (U a) (U b)) :
    (familyDrawing fun a => (G a).toGraphData).IsGraph (⋃ a, U a) where
  vertex_injective := by
    rintro ⟨a, v⟩ ⟨b, w⟩ h
    obtain rfl : a = b := by
      by_contra hab
      exact disjoint_left.1 (hU hab) ((G a).vertex_mem v)
        ((show (G a).vertex v = (G b).vertex w from h) ▸ (G b).vertex_mem w)
    exact congrArg (Sigma.mk a) ((G a).vertex_injective h)
  vertex_mem v := mem_iUnion.2 ⟨v.1, (G v.1).vertex_mem v.2⟩
  isPLPath e := (G e.1).isPLPath e.2
  edge_zero e := (G e.1).edge_zero e.2
  edge_one e := (G e.1).edge_one e.2
  edge_injOn e := (G e.1).edge_injOn e.2
  edge_mem := by
    rintro ⟨a, e⟩ t ht
    refine ⟨mem_iUnion.2 ⟨a, ((G a).edge_mem e t ht).1⟩, ?_⟩
    rintro ⟨b, v⟩ hv
    by_cases hab : a = b
    · subst hab
      exact ((G a).edge_mem e t ht).2 ⟨v, hv⟩
    · exact disjoint_left.1 (hU hab) ((G a).edge_mem e t ht).1
        ((show (G b).vertex v = (G a).edge e t from hv) ▸ (G b).vertex_mem v)
  edge_disjoint := by
    rintro ⟨a, e⟩ ⟨b, f⟩ hne t ht t' ht' h
    by_cases hab : a = b
    · subst hab
      exact (G a).edge_disjoint e f (fun h => hne (by rw [h])) t ht t' ht' h
    · exact disjoint_left.1 (hU hab) ((G a).edge_mem e t ht).1
        ((show (G a).edge e t = (G b).edge f t' from h) ▸ ((G b).edge_mem f t' ht').1)
  nodup_halfEdges v := ((G v.1).nodup_halfEdges v.2).map fun a b h => by
    simpa [Prod.ext_iff] using h
  mem_halfEdges := by
    rintro ⟨a, v⟩ ⟨⟨b, e⟩, s⟩
    by_cases hab : a = b
    · subst hab
      have := (G a).mem_halfEdges v (e, s)
      cases s <;> simpa [familyDrawing] using this
    · have hba : b ≠ a := fun h => hab h.symm
      cases s <;> simp [familyDrawing, hab, hba]

variable [Fintype A] (G : ∀ a, ColouredGraph C σ (U a))
  (hU : Pairwise fun a b => Disjoint (U a) (U b))

include hU in
/-- The laws of a coloured graph hold for the union. -/
theorem exists_familyData :
    ∃ H : ColouredGraph C σ (⋃ a, U a), H.toGraphData = familyData fun a => (G a).toGraphData :=
  ⟨(familyDrawing fun a => (G a).toGraphData).toGraph (isGraph_familyDrawing G hU) (by
    rintro ⟨a, v⟩
    obtain ⟨h, hd, hs⟩ := (G a).star v
    refine ⟨h, hd.mono (subset_iUnion U a), ?_⟩
    have := (looksAlike_family (fun a => (G a).toGraphData) a v).isStar hs (fun w' hw' => ?_)
      fun e' t ht he' => ?_
    · simpa [familyDrawing] using this
    · obtain ⟨⟨b, w⟩, rfl⟩ := Drawing.exists_vertex _ w'
      have hw' : (G b).vertex w ∈ h '' unitSquare := by simpa [familyDrawing] using hw'
      by_cases hab : a = b
      · subst hab
        rw [hs.2.2.2.2.2.1 w hw']
      · exact (disjoint_left.1 (hU hab) (hd.mapsTo.image_subset hw') ((G b).vertex_mem w)).elim
    · obtain ⟨⟨b, e⟩, rfl⟩ := Drawing.exists_edge _ e'
      have he' : (G b).edge e t ∈ h '' unitSquare := by simpa [familyDrawing] using he'
      by_cases hab : a = b
      · subst hab
        exact ⟨e, by simp [familyDrawing]⟩
      · exact (disjoint_left.1 (hU hab) (hd.mapsTo.image_subset he')
          (support_subset_part (G b) (edge_mem_support _ e ht))).elim), rfl⟩

/-- The union of a finite family of coloured graphs in disjoint parts of a surface. -/
noncomputable def familyUnion : ColouredGraph C σ (⋃ a, U a) :=
  graphOf (familyData fun a => (G a).toGraphData) (exists_familyData G hU)

/-- The members of a family occur in its union. -/
theorem occursOutside_familyUnion (a : A) (K : Set S) :
    (G a).OccursOutside (familyUnion G hU).toGraphData K :=
  occursOutside_of_looksAlike
    (fun e _ => ⟨_, numbered_edge (familyDrawing fun a => (G a).toGraphData) ⟨a, e⟩⟩)
    fun v _ => ⟨_, looksAlike_family (fun a => (G a).toGraphData) a v⟩

/-- The union of a family occurs in a graph in which all members occur. -/
theorem familyUnion_occursOutside {G' : GraphData C S} {K : Set S}
    (h : ∀ a, (G a).OccursOutside G' K) : (familyUnion G hU).OccursOutside G' K := by
  refine ⟨fun e' p hp q hq hpq hn => ?_, fun v' hv => ?_⟩
  · obtain ⟨⟨a, e⟩, he⟩ : ∃ x, (Fintype.equivFin (Σ a, Fin (G a).numEdges)).symm e' = x := ⟨_, rfl⟩
    have hc : (familyUnion G hU).colour e' = (G a).colour e :=
      congrArg (fun x : Σ a, Fin (G a).numEdges => (G x.1).colour x.2) he
    have he : (familyUnion G hU).edge e' = (G a).edge e :=
      congrArg (fun x : Σ a, Fin (G a).numEdges => (G x.1).edge x.2) he
    rw [hc, he]
    exact (h a).1 e p hp q hq hpq fun t ht => he ▸ hn t ht
  · obtain ⟨⟨a, v⟩, rfl⟩ := (familyDrawing fun a => (G a).toGraphData).exists_vertex v'
    have hl := (looksAlike_family (fun a => (G a).toGraphData) a v).symm
    obtain ⟨hv₁, he₁, hc₁, -⟩ := id hl
    obtain ⟨w, hv₂, he₂, hc₂, hg⟩ := (h a).2 v fun hm => hv (hv₁ ▸ hm)
    refine ⟨w, hv₂.trans hv₁, he₁.trans he₂, ?_, fun i x hx => ?_⟩
    · rw [← hc₂, ← hc₁, Category.assoc, eqToHom_trans]
      rfl
    · obtain ⟨x', hx', hg'⟩ := hl.exists_germ hx
      obtain ⟨x'', hx'', ε, hε, ψ, h0, h1, h2, h3, h4⟩ := hg i x' hx'
      exact ⟨x'', hx'', ε, hε, ψ, h0, h1, h2, h3, fun t ht => (h4 t ht).trans (congrFun hg' t)⟩

/-- In the part of one member the union is this member. -/
theorem familyUnion_agreeOutside (a : A) :
    (familyUnion G hU).AgreeOutside (G a).toGraphData (U a)ᶜ := by
  refine ⟨familyUnion_occursOutside G hU fun b => ?_, occursOutside_familyUnion G hU a _⟩
  by_cases hab : b = a
  · subst hab
    exact (agreeOutside_self (G b) _).1
  · exact OccursOutside.of_support (K := univ) ⟨fun e s _ t _ hst hn => absurd trivial
      (hn s ⟨le_rfl, hst.le⟩), fun v hv => absurd trivial hv⟩ fun x hx =>
        disjoint_left.1 (hU hab) (support_subset_part (G b) hx.1)

/-- The points of the union of a family. -/
theorem exists_of_mem_support_familyUnion {x : S} (hx : x ∈ (familyUnion G hU).support) :
    ∃ a, x ∈ (G a).support := by
  rcases hx with ⟨v', rfl⟩ | hx
  · obtain ⟨⟨a, v⟩, hv⟩ : ∃ x, (Fintype.equivFin (Σ a, Fin (G a).numVertices)).symm v' = x :=
      ⟨_, rfl⟩
    exact ⟨a, .inl ⟨v, congrArg (fun x : Σ a, Fin (G a).numVertices => (G x.1).vertex x.2) hv.symm⟩⟩
  · obtain ⟨e', t, ht, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨⟨a, e⟩, he⟩ : ∃ x, (Fintype.equivFin (Σ a, Fin (G a).numEdges)).symm e' = x := ⟨_, rfl⟩
    refine ⟨a, .inr (mem_iUnion.2 ⟨e, t, ht, ?_⟩)⟩
    exact congrArg (fun x : Σ a, Fin (G a).numEdges => (G x.1).edge x.2 t) he.symm

/-- The start of a leg of a member of the family in the union. -/
theorem exists_source_familyUnion {a : A} {e : Fin (G a).numEdges}
    (h : (G a).halfEdges ((G a).source e) = [(e, true)]) :
    ∃ e', (familyUnion G hU).colour e' = (G a).colour e ∧
      (familyUnion G hU).edge e' = (G a).edge e ∧
      (familyUnion G hU).halfEdges ((familyUnion G hU).source e') = [(e', true)] := by
  have key : ∀ {V E : Type} [Fintype V] [Fintype E] (D : Drawing C S V E) (y : E),
      D.halfEdges (D.source y) = [(y, true)] →
      D.toData.halfEdges (D.toData.source (Fintype.equivFin E y)) =
        [(Fintype.equivFin E y, true)] := fun D y hy => by simp [hy]
  obtain ⟨h₁, h₂⟩ := numbered_edge (familyDrawing fun a => (G a).toGraphData) ⟨a, e⟩
  exact ⟨_, h₁, h₂, key (familyDrawing fun a => (G a).toGraphData) ⟨a, e⟩
    (by simp [familyDrawing, h])⟩

end Published5.StringNet
