/-
Coloured graphs with the same values in several discs.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Marked.SameLegs
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.Class

/-!
# Several discs at once

An equivalence of coloured graphs that joins two graphs as soon as they have one value in one of
finitely many disjoint discs, and agree outside it, joins two graphs that have the same values in
all these discs and agree outside them.

## Main results

* `RefinedNotions.StringNet.exists_stars`: one vertex in every disc.
* `RefinedNotions.StringNet.rel_of_forall_hasValue`: several discs at once.
* `RefinedNotions.StringNet.rel_of_forall_sameStar`: the same for graphs with the same points and
  vertices outside the discs.
-/

namespace RefinedNotions.StringNet

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets
open scoped Manifold

universe t s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S}
  {ι : Type t} [Finite ι] {E : ι → ℂ → S} {R : ColouredGraph C σ U → ColouredGraph C σ U → Prop}

/-- **One vertex in every disc** with the value of the graph there. -/
theorem exists_stars (hE : ∀ i, IsEmbeddedDisc σ U (E i))
    (hdis : Pairwise fun i j => Disjoint (E i '' unitSquare) (E j '' unitSquare))
    (hR : Equivalence R)
    (h1 : ∀ i (G G' : ColouredGraph C σ U) (L : List (Leg C)) (y : 𝟙_ C ⟶ legsObj L),
      HasValue G.toGraphData (E i) unitSquare L y → HasValue G'.toGraphData (E i) unitSquare L y →
        G.AgreeOutside G'.toGraphData (E i '' unitSquare) → R G G')
    (G : ColouredGraph C σ U) {L : ι → List (Leg C)} {y : ∀ i, 𝟙_ C ⟶ legsObj (L i)}
    (hv : ∀ i, HasValue G.toGraphData (E i) unitSquare (L i) (y i)) :
    ∃ G₁ : ColouredGraph C σ U, R G G₁ ∧
      G.AgreeOutside G₁.toGraphData (⋃ i, E i '' unitSquare) ∧
      ∀ i, ∃ v, G₁.IsStar (E i) unitSquare v squareCentre ((L i).map Leg.point) ∧
        ∃ he : G₁.ends v = (L i).map Leg.colour, G₁.vertexColour v ≫ castLine he = y i := by
  classical
  have := σ.t2Space
  have := Fintype.ofFinite ι
  have hcl : ∀ i, IsClosed (E i '' unitSquare) := fun i =>
    (isCompact_unitSquare.image_of_continuousOn (continuousOn_disc (hE i))).isClosed
  suffices key : ∀ T : Finset ι, ∃ G₁ : ColouredGraph C σ U, R G G₁ ∧
      G.AgreeOutside G₁.toGraphData (⋃ i, E i '' unitSquare) ∧
      (∀ i ∈ T, ∃ v, G₁.IsStar (E i) unitSquare v squareCentre ((L i).map Leg.point) ∧
        ∃ he : G₁.ends v = (L i).map Leg.colour, G₁.vertexColour v ≫ castLine he = y i) ∧
      ∀ i ∉ T, HasValue G₁.toGraphData (E i) unitSquare (L i) (y i) by
    obtain ⟨G₁, hG, ha, hs, -⟩ := key Finset.univ
    exact ⟨G₁, hG, ha, fun i => hs i (Finset.mem_univ i)⟩
  intro T
  induction T using Finset.induction with
  | empty =>
    exact ⟨G, hR.refl G, agreeOutside_self _ _, fun i hi => absurd hi (Finset.notMem_empty i),
      fun i _ => hv i⟩
  | @insert i T hiT ih =>
    obtain ⟨G₂, hG₂, ha₂, hdone, htodo⟩ := ih
    obtain ⟨G₃, v₀, E', hr, ha, hs⟩ := exists_replacement G₂ (hE i) isPiece_unitSquare
      (hasLegs_of_hasValue G₂ (hE i) (htodo i hiT) isPiece_unitSquare)
      squareCentre_mem_interior (y i)
    obtain ⟨he, hcol⟩ := hr.colour_new
    have hval : HasValue G₃.toGraphData (E i) unitSquare _ (y i) :=
      hcol ▸ .vertex v₀ squareCentre he hs
    refine ⟨G₃, hR.trans hG₂ (h1 i _ _ _ _ (htodo i hiT) hval ha), AgreeOutside.trans ha₂
      (agreeOutside_mono (subset_iUnion (fun i => E i '' unitSquare) i) ha), fun j hj => ?_,
      fun j hj => ?_⟩
    · rcases Finset.mem_insert.1 hj with rfl | hj
      · exact ⟨v₀, hs, he, hcol⟩
      · obtain ⟨v₁, hs₁, he₁, hc₁⟩ := hdone j hj
        obtain ⟨v, hev, hcv, hsv⟩ := exists_isStar_of_agreeOutside (hcl i) ha isPiece_unitSquare
          (hdis fun e => hiT (e ▸ hj)) hs₁
        refine ⟨v, hsv, hev.symm.trans he₁, ?_⟩
        rw [← hcv, ← hc₁, Category.assoc, castLine, eqToHom_trans]
    · rw [Finset.mem_insert, not_or] at hj
      exact hasValue_of_agreeOutside (hcl i) ha (htodo j hj.2) isPiece_unitSquare (hdis hj.1)

omit [PivotalCategoryB C] in
/-- Graphs that agree outside a closed set have the same points there. -/
theorem support_sdiff_eq {K : Set S} (hK : IsClosed K) {G G' : ColouredGraph C σ U}
    (ha : G.AgreeOutside G'.toGraphData K) : G.support \ K = G'.support \ K :=
  subset_antisymm (fun _ hx => ⟨support_sdiff_subset hK ha.1 hx, hx.2⟩)
    fun _ hx => ⟨support_sdiff_subset hK ha.2 hx, hx.2⟩

omit [PivotalCategoryB C] [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- Graphs that agree outside a set have the same vertices there. -/
theorem range_vertex_sdiff_eq {K : Set S} {G G' : GraphData C S} (ha : G.AgreeOutside G' K) :
    range G.vertex \ K = range G'.vertex \ K := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨⟨v, rfl⟩, hv⟩
    obtain ⟨w, hw, -⟩ := ha.1.2 v hv
    exact ⟨⟨w, hw⟩, hv⟩
  · rintro _ ⟨⟨v, rfl⟩, hv⟩
    obtain ⟨w, hw, -⟩ := ha.2.2 v hv
    exact ⟨⟨w, hw⟩, hv⟩

/-- **Several discs at once**, for graphs with the same points and vertices outside finitely many
disjoint discs, whose half-edges begin there along the same paths: when they have the same values in
these discs, they are equivalent, if this holds for graphs that differ in one disc. -/
theorem rel_of_forall_sameStar (hE : ∀ i, IsEmbeddedDisc σ U (E i))
    (hdis : Pairwise fun i j => Disjoint (E i '' unitSquare) (E j '' unitSquare))
    (hR : Equivalence R)
    (h0 : ∀ G G' : ColouredGraph C σ U, G.AgreeOutside G'.toGraphData ∅ → R G G')
    (h1 : ∀ i (G G' : ColouredGraph C σ U) (L : List (Leg C)) (y : 𝟙_ C ⟶ legsObj L),
      HasValue G.toGraphData (E i) unitSquare L y → HasValue G'.toGraphData (E i) unitSquare L y →
        G.AgreeOutside G'.toGraphData (E i '' unitSquare) → R G G')
    {G G' : ColouredGraph C σ U}
    (hs : G.support \ (⋃ i, E i '' unitSquare) = G'.support \ ⋃ i, E i '' unitSquare)
    (hr : range G.vertex \ (⋃ i, E i '' unitSquare) = range G'.vertex \ ⋃ i, E i '' unitSquare)
    (hst : ∀ v v', G.vertex v = G'.vertex v' → G.vertex v ∉ ⋃ i, E i '' unitSquare →
      SameStar G.toGraphData G'.toGraphData v v')
    (hv : ∀ i, ∃ (L : List (Leg C)) (y : 𝟙_ C ⟶ legsObj L),
      HasValue G.toGraphData (E i) unitSquare L y ∧ HasValue G'.toGraphData (E i) unitSquare L y) :
    R G G' := by
  have := σ.t2Space
  choose L y hG hG' using hv
  obtain ⟨G₁, hR₁, ha₁, hs₁⟩ := exists_stars hE hdis hR h1 G hG
  obtain ⟨G₂, hR₂, ha₂, hs₂⟩ := exists_stars hE hdis hR h1 G' hG'
  refine hR.trans hR₁ (hR.trans (h0 _ _ ?_) (hR.symm hR₂))
  clear h0 h1 hR₁ hR₂ hG hG'
  have hD : IsClosed (⋃ i, E i '' unitSquare) := isClosed_iUnion_of_finite fun i =>
    (isCompact_unitSquare.image_of_continuousOn (continuousOn_disc (hE i))).isClosed
  have hin : ∀ {A : ColouredGraph C σ U} {i} {v : Fin A.numVertices},
      A.IsStar (E i) unitSquare v squareCentre ((L i).map Leg.point) →
      range A.vertex ∩ E i '' unitSquare = {E i squareCentre} := by
    intro A i v hs
    refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨⟨v, hs.2.2.2.1⟩,
      mem_image_of_mem _ (interior_subset hs.1)⟩)
    rintro _ ⟨⟨w, rfl⟩, hw⟩
    exact hs.2.2.2.2.2.1 w hw ▸ hs.2.2.2.1
  refine agreeOutside_of_support_eq G₁ G₂ ?_ ?_ fun v v' e => ?_
  · rw [← sdiff_union_inter G₁.support (⋃ i, E i '' unitSquare),
      ← sdiff_union_inter G₂.support (⋃ i, E i '' unitSquare), inter_iUnion, inter_iUnion]
    refine congrArg₂ _ ((support_sdiff_eq hD ha₁).symm.trans (hs.trans (support_sdiff_eq hD ha₂)))
      (iUnion_congr fun i => ?_)
    obtain ⟨v₁, h₁, -⟩ := hs₁ i
    obtain ⟨v₂, h₂, -⟩ := hs₂ i
    rw [support_inter_of_isStar isPiece_unitSquare.convex isPiece_unitSquare.isClosed h₁,
      support_inter_of_isStar isPiece_unitSquare.convex isPiece_unitSquare.isClosed h₂]
  · rw [← sdiff_union_inter (range G₁.vertex) (⋃ i, E i '' unitSquare),
      ← sdiff_union_inter (range G₂.vertex) (⋃ i, E i '' unitSquare), inter_iUnion, inter_iUnion]
    refine congrArg₂ _ ((range_vertex_sdiff_eq ha₁).symm.trans (hr.trans
      (range_vertex_sdiff_eq ha₂))) (iUnion_congr fun i => ?_)
    obtain ⟨v₁, h₁, -⟩ := hs₁ i
    obtain ⟨v₂, h₂, -⟩ := hs₂ i
    rw [hin h₁, hin h₂]
  · by_cases hv : G₁.vertex v ∈ ⋃ i, E i '' unitSquare
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hv
      obtain ⟨v₁, h₁, he₁, hc₁⟩ := hs₁ i
      obtain ⟨v₂, h₂, he₂, hc₂⟩ := hs₂ i
      obtain rfl := h₁.2.2.2.2.2.1 v hi
      obtain rfl := h₂.2.2.2.2.2.1 v' (e ▸ hi)
      refine ⟨he₁.trans he₂.symm, ?_, fun j a a' ha ha' => ?_⟩
      · rw [← cancel_mono (castLine he₂), hc₂, ← hc₁, Category.assoc, eqToHom_trans]
      · have hj : j < ((L i).map Leg.point).length :=
          h₁.2.2.1.symm ▸ (List.getElem?_eq_some_iff.1 ha).1
        obtain ⟨ψ, h0, hm, hc, hI, hg⟩ := h₁.2.2.2.2.1 j a _ ha (List.getElem?_eq_getElem hj)
        obtain ⟨ψ', h0', hm', hc', hI', hg'⟩ :=
          h₂.2.2.2.2.1 j a' _ ha' (List.getElem?_eq_getElem hj)
        exact ⟨1, ⟨one_pos, le_rfl⟩, ψ, ψ', ⟨h0, hm, hc, hI⟩, ⟨h0', hm', hc', hI'⟩,
          fun t ht => (hg t ht).trans (hg' t ht).symm⟩
    · obtain ⟨w, hw, -⟩ := ha₁.2.2 v hv
      obtain ⟨w', hw', -⟩ := ha₂.2.2 v' (e ▸ hv)
      exact ((SameStar.of_agreeOutside G ⟨ha₁.2, ha₁.1⟩ hw.symm hv).trans
        (hst w w' (hw.trans (e.trans hw'.symm)) (hw ▸ hv))).trans
          (SameStar.of_agreeOutside G₂ ha₂ hw' (hw' ▸ e ▸ hv))

/-- **Several discs at once**: two graphs with the same values in finitely many disjoint discs that
agree outside them are equivalent, if this holds for one disc at a time. -/
theorem rel_of_forall_hasValue (hE : ∀ i, IsEmbeddedDisc σ U (E i))
    (hdis : Pairwise fun i j => Disjoint (E i '' unitSquare) (E j '' unitSquare))
    (hR : Equivalence R)
    (h0 : ∀ G G' : ColouredGraph C σ U, G.AgreeOutside G'.toGraphData ∅ → R G G')
    (h1 : ∀ i (G G' : ColouredGraph C σ U) (L : List (Leg C)) (y : 𝟙_ C ⟶ legsObj L),
      HasValue G.toGraphData (E i) unitSquare L y → HasValue G'.toGraphData (E i) unitSquare L y →
        G.AgreeOutside G'.toGraphData (E i '' unitSquare) → R G G')
    {G G' : ColouredGraph C σ U} (ha : G.AgreeOutside G'.toGraphData (⋃ i, E i '' unitSquare))
    (hv : ∀ i, ∃ (L : List (Leg C)) (y : 𝟙_ C ⟶ legsObj L),
      HasValue G.toGraphData (E i) unitSquare L y ∧ HasValue G'.toGraphData (E i) unitSquare L y) :
    R G G' :=
  have := σ.t2Space
  rel_of_forall_sameStar hE hdis hR h0 h1 (support_sdiff_eq (isClosed_iUnion_of_finite fun i =>
    (isCompact_unitSquare.image_of_continuousOn (continuousOn_disc (hE i))).isClosed) ha)
      (range_vertex_sdiff_eq ha) (fun _ _ => SameStar.of_agreeOutside G' ha) hv

end RefinedNotions.StringNet
