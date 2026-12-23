import Canon.Lemmas.RefinedNotions.StringNet.StraightArms
import Canon.Lemmas.Published5.StringNet.Near

/-!
# A vertex of a graph and the directions of its half-edges

## Main definitions

* `RefinedNotions.StringNet.HasNode`: a vertex at a point, whose half-edges start in given sets.

## Main results

* `RefinedNotions.StringNet.HasNode.congr`: graphs that agree near the point.
* `RefinedNotions.StringNet.HasNode.image`: the image of a graph.
* `RefinedNotions.StringNet.HasNode.hasValue`: the value in a piece with straight legs.
-/

namespace RefinedNotions.StringNet

open CategoryTheory MonoidalCategory Set Filter Topology
open BordismPresentation.StringNet BordismPresentation.StringNets Published5.StringNet
open scoped Manifold

universe s t v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}
  {x : S} {G G' : GraphData C S} {N : List (Set S)} {L : List (C × Bool)} {c : 𝟙_ C ⟶ lineObj L}

/-- At the point `x` the graph has a vertex with the colour `c`. Its half-edges have the signed
colours `L`, and the `i`-th one starts in the `i`-th set of the list `N`. -/
def HasNode (G : GraphData C S) (x : S) (N : List (Set S)) (L : List (C × Bool))
    (c : 𝟙_ C ⟶ lineObj L) : Prop :=
  ∃ v, G.vertex v = x ∧ (∃ he : G.ends v = L, G.vertexColour v ≫ castLine he = c) ∧
    ∀ (i : ℕ) a K, (G.halfEdges v)[i]? = some a → N[i]? = some K →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), G.germ a t ∈ K

/-- **Graphs that agree near a point** have the same vertex there. -/
theorem HasNode.congr [TopologicalSpace S] (H : HasNode G x N L c) (h : AgreeNear x G G') :
    HasNode G' x N L c := by
  obtain ⟨v, rfl, ⟨rfl, rfl⟩, hN⟩ := H
  obtain ⟨K, hK, ⟨-, h⟩, -⟩ := h
  obtain ⟨v', hv, he, hc, hg⟩ := h v fun h => h (mem_of_mem_nhds hK)
  refine ⟨v', hv, ⟨he.symm, ?_⟩, fun i a' M ha' hM => ?_⟩
  · rw [← hc]
    simp [castLine]
  obtain ⟨a, ha⟩ : ∃ a, (G.halfEdges v)[i]? = some a := by
    have hlen : (G.halfEdges v).length = (G'.halfEdges v').length := by
      simpa [GraphData.ends] using congrArg List.length he
    exact ⟨_, List.getElem?_eq_getElem (hlen ▸ (List.getElem?_eq_some_iff.1 ha').1)⟩
  obtain ⟨a'', ha'', ε, hε, ψ, ψ0, ψm, ψc, -, hψ⟩ := hg i a ha
  obtain rfl : a'' = a' := Option.some.inj (ha''.symm.trans ha')
  obtain ⟨δ, hδ, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hN i a M ha hM)
  have hδ : 0 < δ := hδ
  obtain ⟨b, hb0, hbε, hbδ⟩ : ∃ b : ℝ, 0 < b ∧ b ≤ ε ∧ b < δ :=
    ⟨min ε (δ / 2), by have := hε.1; positivity, min_le_left _ _,
      (min_le_right _ _).trans_lt (half_lt_self hδ)⟩
  have hI : Icc 0 b ⊆ Icc 0 ε := Icc_subset_Icc_right hbε
  have hb : 0 < ψ b := ψ0 ▸ ψm ⟨le_rfl, hε.1.le⟩ ⟨hb0.le, hbε⟩ hb0
  filter_upwards [Ioo_mem_nhdsGT hb] with u hu
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hb0.le (ψc.mono hI)
    ⟨ψ0.trans_le hu.1.le, hu.2.le⟩
  rw [hψ t (hI ht)]
  refine h ⟨ht.1.lt_of_ne' fun e => hu.1.ne' (e ▸ ψ0), ht.2.trans_lt hbδ⟩

/-- The image of a vertex. -/
theorem HasNode.image {T : Type t} (H : HasNode G x N L c) (φ : S → T) :
    HasNode (mapData φ G) (φ x) (N.map (φ '' ·)) L c := by
  obtain ⟨v, rfl, hc, hN⟩ := H
  refine ⟨v, rfl, hc, fun i a K ha hK => ?_⟩
  rw [List.getElem?_map, Option.map_eq_some_iff] at hK
  obtain ⟨K, hK, rfl⟩ := hK
  exact (hN i a K ha hK).mono fun t ht => mem_image_of_mem φ ht

/-- The half-edges start in larger sets as well. -/
theorem HasNode.mono {N' : List (Set S)} (H : HasNode G x N L c)
    (h : List.Forall₂ (· ⊆ ·) N N') : HasNode G x N' L c := by
  obtain ⟨v, hv, hc, hN⟩ := H
  refine ⟨v, hv, hc, fun i a K ha hK => ?_⟩
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hK
  have hi' : i < N.length := h.length_eq ▸ hi
  exact (hN i a _ ha (List.getElem?_eq_getElem hi')).mono fun t ht => h.get hi' hi ht

variable [PivotalCategoryB C] [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S} {h : ℂ → S}
  {Q : Set ℂ} {m : ℂ}

/-- **The value of a vertex** whose half-edges start along the segments from an inner point of a
piece to its frontier on which the graph lies. -/
theorem HasNode.hasValue (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q)
    {q : List (Leg C)} {c : 𝟙_ C ⟶ legsObj q}
    (H : HasNode G.toGraphData (h m) N (q.map Leg.colour) c) (hm : m ∈ interior Q)
    (hq : ∀ z ∈ q, z.point ∈ frontier Q)
    (hN : List.Forall₂ (fun K z => ∀ x ∈ Q, h x ∈ K → x ∈ segment ℝ m z.point) N q)
    (hone : ∀ w, ∀ x ∈ Q, G.vertex w = h x → x = m)
    (hsup : ∀ x ∈ Q, h x ∈ G.support → ∃ z ∈ q, x ∈ segment ℝ m z.point) :
    HasValue G.toGraphData h Q q c := by
  obtain ⟨v, hv, ⟨he, rfl⟩, hg⟩ := H
  refine HasValue.vertex v m he (isStar_of_starts G hd hQ hm ?_ hv
    (fun w ⟨x, hx, e⟩ => G.vertex_injective ?_) ?_ ?_ fun i a z ha hz => ?_)
  · simpa using hq
  · rw [hv, ← e, hone w x hx e.symm]
  · simpa using hsup
  · simpa [GraphData.ends] using (congrArg List.length he).symm
  · rw [List.getElem?_map, Option.map_eq_some_iff] at hz
    obtain ⟨z, hz, rfl⟩ := hz
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hz
    have hi' : i < N.length := hN.length_eq ▸ hi
    have hQo : IsOpen (h '' interior Q) :=
      isOpen_image_disc hd isOpen_interior (interior_unitSquare ▸ interior_mono hQ.subset)
    have hc : ContinuousWithinAt (G.germ a) (Icc 0 1) 0 :=
      continuousOn_iff_continuous_domRestrict.2 (isPLPath_germ G a).1 0 ⟨le_rfl, zero_le_one⟩
    have h0 : G.germ a 0 = h m := by
      rw [← hv]
      obtain ⟨e, _ | _⟩ := a
      · obtain rfl : G.target e = v := (G.mem_halfEdges v (e, false)).1 (List.mem_of_getElem? ha)
        simpa [GraphData.germ] using G.edge_one e
      · obtain rfl : G.source e = v := (G.mem_halfEdges v (e, true)).1 (List.mem_of_getElem? ha)
        simpa [GraphData.germ] using G.edge_zero e
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), G.germ a t ∈ h '' interior Q := by
      refine (hc.mono_left ?_).eventually (hQo.mem_nhds (h0 ▸ mem_image_of_mem h hm))
      rw [← nhdsWithin_Ioo_eq_nhdsGT one_pos]
      exact nhdsWithin_mono _ Ioo_subset_Icc_self
    filter_upwards [hev, hg i a _ ha (List.getElem?_eq_getElem hi')] with t ⟨x, hx, e⟩ hK
    exact ⟨x, hN.get hi' hi x (interior_subset hx) (e ▸ hK), e⟩

end RefinedNotions.StringNet
