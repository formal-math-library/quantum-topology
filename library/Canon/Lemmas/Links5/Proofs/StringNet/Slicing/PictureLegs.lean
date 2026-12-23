/-
The legs of a sliced picture.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.Slicing.PictureValue

/-!
# The legs of a sliced picture

A sliced picture leaves the square at evenly spaced points of the bottom. So the value of a graph in
a disc where it is a sliced picture is the value of the picture, with the same identification of
the products for all graphs, discs and pictures with the same ends.

## Main results

* `Links5.StringNet.exists_hasValue_of_presents`: the value.
-/

open CategoryTheory MonoidalCategory Set
open scoped Manifold

namespace Links5.StringNet

open BordismPresentation.StringNet BordismPresentation.StringNets
open Canon.StringNet (SlicedNet)

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] {L : List (C × Bool)}

/-- A graph that is a sliced picture leaves the square at the ends of the picture. -/
theorem mem_support_iff {G : GraphData C S} {g : ℂ → S} (hg : InjOn g unitSquare)
    {N : SlicedNet C L} (hp : (topData G).Presents g N) {z : ℂ} (hz : z ∈ frontier unitSquare) :
    g z ∈ G.support ↔ ∃ i < L.length, z = SlicedNet.bottomPoint L.length i := by
  have hzQ := isPiece_unitSquare.frontier_subset hz
  constructor
  · rintro (⟨v, hv⟩ | hx)
    · obtain ⟨w, hw, hwe⟩ := hp.vertex_mem v ⟨z, hzQ, hv.symm⟩
      obtain ⟨-, -, -, -, htop⟩ := Collar.exists_bottom N
      have hw' : w.point ∈ openUnitSquare :=
        ⟨(htop w hw).1, (by norm_num : (0 : ℝ) < 1 / 4).trans_le (htop w hw).2.1, (htop w hw).2.2⟩
      rw [hg hzQ (interior_subset (interior_unitSquare ▸ hw')) (hv.symm.trans hwe)] at hz
      exact absurd hz (openUnitSquare_disjoint_frontier hw')
    · obtain ⟨e, t, ht, he⟩ := mem_iUnion.1 hx
      obtain ⟨s, hs, u, hu, hue⟩ := hp.edge_mem e t ht ⟨z, hzQ, he.symm⟩
      have hm := path_mem N hs hu
      obtain rfl := hg hzQ ⟨Ioo_subset_Icc_self hm.1, Ico_subset_Icc_self hm.2⟩ (he.symm.trans hue)
      rcases hm.2.1.eq_or_lt with h0 | h0
      · exact exists_eq_bottomPoint N hs hu h0.symm
      · exact absurd hz (openUnitSquare_disjoint_frontier ⟨hm.1, h0, hm.2.2⟩)
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨s, hs, u, hu, hue⟩ := exists_path_eq_bottomPoint N hi
    obtain ⟨e, φ, -, -, -, hI, hφ⟩ := hp.segment s hs
    exact .inr (mem_iUnion.2 ⟨e, φ u, hI hu, (hφ u hu).trans (congrArg g hue)⟩)

variable [PivotalCategoryB C] [ChartedSpace ℂ S] [T2Space S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]

attribute [local instance] PivotalCategoryB.toOther

/-- **The value of a graph in a disc where it is a sliced picture** is the value of the picture. -/
theorem exists_hasValue_of_presents (hC : IsUnitCentral C) (σ : SurfaceOrientation S) (U : Set S)
    (L : List (C × Bool)) : ∃ (Lg : List (Leg C)) (θ : Canon.endsObject id L ⟶ legsObj Lg),
      ∀ (Γ : ColouredGraph C σ U) (g : ℂ → S) (N : SlicedNet C L), IsEmbeddedDisc σ U g →
        (topData Γ.toGraphData).Presents g N →
          HasValue Γ.toGraphData g unitSquare Lg (N.value ≫ θ) := by
  have hcol : (L.mapIdx (lowLeg L.length)).map Leg.colour = L :=
    List.ext_getElem (by simp) (by simp)
  refine ⟨L.mapIdx (lowLeg L.length), eqToHom ((lineObj_eq L).symm.trans
    (congrArg lineObj hcol.symm)), fun Γ g N hd hp => ?_⟩
  obtain ⟨c, hc, Lb, Lr, Lt, Ll, hs, eb, er, et, el, hv⟩ := exists_isBottomValue hC Γ N hd hp
  obtain rfl := List.map_eq_nil_iff.1 er
  obtain rfl := List.map_eq_nil_iff.1 et
  obtain rfl := List.map_eq_nil_iff.1 el
  have H := hasLegs_of_hasValue Γ hd hv isPiece_unitSquare
  have hpt : Lb.map Leg.point = (List.range L.length).map (SlicedNet.bottomPoint L.length) := by
    refine List.Pairwise.eq_of_mem_iff (r := fun z w : ℂ => z.re < w.re)
      (List.pairwise_map.2 hs.bottom_order) (List.pairwise_map.2 ?_) fun z => ?_
    · refine List.pairwise_lt_range.imp fun {i j} hij => ?_
      simp only [SlicedNet.bottomPoint, SlicedNet.abscissa]
      gcongr
    · simp only [List.mem_map, List.mem_range]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hx' := List.mem_append_left ([] ++ ([] ++ [])) hx
        obtain ⟨i, hi, h⟩ := (mem_support_iff hd.injOn hp (H.mem_frontier x hx')).1
          (mem_support_of_isLegAt (H.isLegAt x hx'))
        exact ⟨i, hi, h.symm⟩
      · rintro ⟨i, hi, rfl⟩
        have hf : SlicedNet.bottomPoint L.length i ∈ frontier unitSquare :=
          ⟨subset_closure ⟨Ioo_subset_Icc_self (Collar.abscissa_mem hi), le_rfl, zero_le_one⟩,
            fun h => (interior_unitSquare ▸ h).2.1.ne rfl⟩
        obtain ⟨x, hx, h⟩ := H.exists_leg _ hf ((mem_support_iff hd.injOn hp hf).2 ⟨i, hi, rfl⟩)
        exact ⟨x, by simpa using hx, h⟩
  have hLb : Lb = L.mapIdx (lowLeg L.length) := by
    have hlen : Lb.length = L.length := by simpa using congrArg List.length eb
    refine List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => ?_
    have e₁ : Lb[i].point = SlicedNet.bottomPoint L.length i := by
      have := List.getElem_of_eq hpt (by simpa using h₁)
      simpa using this
    have e₂ : Lb[i].colour = L[i] := by
      have := List.getElem_of_eq eb (by simpa using h₁)
      simpa using this
    rw [List.getElem_mapIdx, lowLeg, ← e₁, ← e₂]
  subst hLb
  have key := hasValue_congr hv (List.append_nil _) c hcol.symm
    ((comp_castLine_heq _ _).trans (comp_castLine_heq _ _))
  have e : N.value ≫ eqToHom ((lineObj_eq L).symm.trans (congrArg lineObj hcol.symm)) =
      c ≫ castLine hcol.symm := by
    rw [hc, toEnds]
    simp
  exact e ▸ key

end Links5.StringNet
