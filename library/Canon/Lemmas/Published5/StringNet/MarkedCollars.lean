import Canon.Lemmas.BordismPresentation.StringNet.Marked.StraightDiscs
import Canon.Lemmas.Published5.StringNet.MarkedLegs
import Canon.Lemmas.Published5.StringNet.ReversedSpace
import Canon.Lemmas.Published5.StringNet.SquareCollarLegs

/-!
# String nets with boundary circles as string nets with marked points

A surface without small squares round its marked points has the rims of these squares as boundary
circles. The string nets with one leg at every circle are the string nets with marked points: the
legs are lengthened to the marked points, and all edges are reversed, because the edges from the
marked points are stored from these points on.

## Main results

* `Published5.StringNet.exists_markedCollarsEquiv`: the isomorphism.
-/

open CategoryTheory MonoidalCategory Set Function
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open Supplements.StringNet
open scoped Manifold

universe w s v u b

namespace Published5.StringNet

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {D : C → C}
  (θ : ∀ X : C, (Xᘁ : C) ≅ D X) {A : Type} [Fintype A] {B : Type b} {h : A → ℂ → S}

/-- **String nets with boundary circles as string nets with marked points.** The graphs on the
surface without small squares round the marked points, with one leg at every boundary circle, are
the graphs with marked points with all edges reversed: outside the squares they coincide, in the
squares there are only the edges from the marked points. -/
theorem exists_markedCollarsEquiv (k : Type w) [Field k] [Linear k C] (hC : IsUnitCentral C)
    (hd : ∀ a, IsEmbeddedDisc σ univ (h a))
    (hdis : Pairwise fun a b => Disjoint (h a '' unitSquare) (h b '' unitSquare)) [Nonempty S]
    (h8 : (1 / 8 : ℝ) ∈ Ioo (0 : ℝ) (1 / 2)) (X : A → C) (hX : ∀ a b, D (X a) = D (X b) → X a = X b)
    {W : A → CircleValue C} (hW : ∀ a, (W a).points = [(0, X a)]) (α : A ≃ B) {v : B → ℝ → S}
    {V : B → C} (hv : ∀ a, SameStart (straightLeg (h a)) (v (α a)) ∧ V (α a) = D (X a)) :
    ∃ Θ : SpaceWithLegs k (openOrientation σ (holedSurface hd)) (squareCollars hd hdis).interior
        ((squareCollars hd hdis).value W) ≃ₗ[k] MarkedSpace k σ (range fun b => v b 0) v V,
      ∀ Γ (Γ' : GraphWithLegs σ (outerPart h (1 / 8)) (straightValue hd hdis (fun a => D (X a)) h8))
        (G : MarkedGraph σ (range fun b => v b 0) v V), G.1 = Γ'.toColouredGraph →
        Γ'.AgreeOutside (reverseData θ (mapData Subtype.val Γ.toGraphData)) (outerPart h (1 / 8))ᶜ →
          Θ (SpaceWithLegs.mk k Γ) = markedMk k G := by
  have := σ.t2Space
  have hL := isLegFamily_straightLegs hd hdis h8 X
  have hU : IsOpen (outerPart h (1 / 8)) := hL.1
  -- the legs that run to the marked points, and those that run from them
  let Vo : LegFamily C (outerPart h (1 / 8)) := ⟨_, isLegFamily_reverse hL id⟩
  have hVo : Vo.1 = Finset.univ.toList.map fun a => (fun t : ℝ => h a ⟨1 / 2, 1 - t / 2⟩, X a) := by
    refine (List.map_map ..).trans (List.map_congr_left fun a _ =>
      Prod.ext (funext fun t => ?_) rfl)
    exact congrArg (fun y : ℝ => h a ⟨1 / 2, y⟩) (by ring)
  have hmap : ∀ D' : C → C, Vo.1.map (reverseStrand D') = straightLegs h fun a => D' (X a) :=
    fun D' => by
      refine (List.map_map ..).trans ((List.map_map ..).trans ?_)
      refine List.map_congr_left fun a _ => Prod.ext (funext fun t => ?_) rfl
      exact congrArg (straightLeg (h a)) (by ring)
  have hcol : ∀ p ∈ Vo.1, ∃ a, p.2 = X a := fun p hp => by
    rw [hVo] at hp
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hp
    exact ⟨a, rfl⟩
  obtain ⟨e₁, R, hR, he₁⟩ := exists_squareCollarsEquiv (U' := outerPart h (1 / 8)) k hd hdis X
    hW rfl hVo
  obtain ⟨e₂, he₂⟩ := exists_reverseEquiv (σ := σ) k θ (W := straightValue hd hdis _ h8)
    (hmap D).symm fun p hp q hq hpq => by
      obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro (hcol p hp) (hcol q hq)
      rw [ha, hb] at hpq ⊢
      exact hX a b hpq
  obtain ⟨T, hT⟩ := exists_markedSpace_equiv k σ (P := range fun a => straightLeg (h a) 0)
    (P' := range fun b => v b 0) (v := fun a => straightLeg (h a)) (V := fun a => D (X a)) (v' := v)
    (V' := V) (by
      rw [← α.surjective.range_comp]
      exact congrArg range (funext fun a => (hv a).1.zero.symm)) α hv
  refine ⟨e₁.trans (e₂.trans ((LinearEquiv.ofBijective (toMarked hd hdis k h8)
    (bijective_toMarked hd hdis hC h8 (by norm_num))).trans T)), fun Γ Γ' G hG ha => ?_⟩
  obtain ⟨Γ₁, hΓ₁, h₁⟩ := he₁ Γ
  obtain ⟨Γ₂, hΓ₂⟩ := exists_reverseGraph θ (W := straightValue hd hdis _ h8) (hmap D).symm Γ₁
  have h₂ : SpaceWithLegs.mk k Γ₂ = SpaceWithLegs.mk k Γ' := by
    obtain ⟨K, hK, hKc, hΓK⟩ := Γ₂.agree
    obtain ⟨K', hK', hKc', hΓK'⟩ := Γ'.agree
    refine SpaceWithLegs.mk_eq_of_agreeOutside (by
      rw [hU.interior_eq]
      exact compl_boxes_nonempty hd hdis) ?_
    rw [← (disjoint_compl_right.mono_left (union_subset hK hK')).inter_eq]
    refine agreeOutside_inter Γ₂.toColouredGraph Γ'.toColouredGraph (hKc.union hKc').isClosed
      hU.isClosed_compl ?_ ?_
    · exact AgreeOutside.trans (agreeOutside_mono subset_union_left hΓK)
        (agreeOutside_mono subset_union_right ⟨hΓK'.2, hΓK'.1⟩)
    · refine AgreeOutside.trans ?_ ⟨ha.2, ha.1⟩
      rw [hΓ₂, hΓ₁]
      exact AgreeOutside.reverse θ (agreeOutside_mapData_comp
        (isSurfaceEmbedding_val σ (holedSurface hd)) hU hR Γ.toColouredGraph)
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply, h₁,
    he₂ Γ₁ Γ₂ hΓ₂, h₂]
  exact (congrArg T (toMarked_mk hd hdis k h8 Γ')).trans (hT _ _ hG)

end Published5.StringNet
