import Canon.Lemmas.BordismPresentation.StringNet.ReversedAgree
import Canon.Lemmas.Published5.StringNet.CrossingGraph
import Canon.Lemmas.Published5.StringNet.InsertionCollar
import Canon.Lemmas.Published5.StringNet.InsertionUpdate
import Canon.Lemmas.Published5.StringNet.RingLoopCross
import Canon.Published5.StringNet.Identity

/-!
# A crossing in a collar as a small loop round a marked point

On a surface without small squares round its marked points the collars are rings round these
points. When a loop that crosses a strand is inserted into a collar of a graph that is a strand
there, the result, with all edges reversed, is the graph with a small loop round the marked point.

## Main results

* `Published5.StringNet.agreeOutside_inserted_crossing`: the two graphs agree outside the squares.
-/

open CategoryTheory MonoidalCategory Set Function
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open Supplements.StringNet
open scoped Manifold

universe s v u

namespace Published5.StringNet

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {A : Type} [Fintype A]
  {h : A → ℂ → S} (hd : ∀ a, IsEmbeddedDisc σ univ (h a))
  (hdis : Pairwise fun a b => Disjoint (h a '' unitSquare) (h b '' unitSquare))

/-- **A crossing in a collar is a small loop round the marked point.** -/
theorem agreeOutside_inserted_crossing [DecidableEq A] {V : A → CircleValue C} {D : C → C}
    (θ : ∀ X : C, (Xᘁ : C) ≅ D X) {a : A} {N : AnnulusGraph (V a) (V a)}
    (hN : (identityGraph (V a)).AgreeOutside N.toGraphData {y | y.2 ∈ Icc (-1 : ℝ) (1 / 2)})
    {y : Center C} {B : C} (hNr : IsRingCross (h a) (1 / 4) (ringRadius (1 / 8)) (35 / 128) y B
      (reverseData θ (mapData (h a ∘ squareRing) (lowerGraph N).toGraphData)))
    {G L : ColouredGraph C σ univ} {γ : ℝ → S} {κ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) 1)
    (hγ : ∀ x ∈ Icc (0 : ℝ) 1, γ (κ * x) = straightLeg (h a) x)
    (hG : IsLegIn (h a) γ y.1 G.toGraphData)
    (hL : IsCrossLoop (h a) (5 / 8) (ringRadius (1 / 8)) y B G.toGraphData L.toGraphData)
    {Γ : GraphWithLegs (openOrientation σ (holedSurface hd)) (squareCollars hd hdis).interior
      ((squareCollars hd hdis).value V)}
    (hΓ : (collarInsertion Γ fun b => identityGraph (V b)).AgreeOutside Γ.toGraphData ∅)
    (hGΓ : G.AgreeOutside (reverseData θ (mapData Subtype.val Γ.toGraphData))
      (outerPart h (1 / 8))ᶜ) :
    L.AgreeOutside (reverseData θ (mapData Subtype.val (collarInsertion Γ
      (update (fun b => identityGraph (V b)) a N)).toGraphData)) (outerPart h (1 / 8))ᶜ := by
  have hr0 : ringRadius (1 / 8) = 131 / 512 := by
    rw [ringRadius_eq (by norm_num)]
    norm_num
  have hr : ringRadius (1 / 8) ∈ Ioc (0 : ℝ) 1 := by
    rw [hr0]
    norm_num
  set P := collarInsertion Γ (update (fun b => identityGraph (V b)) a N) with hP
  let P' : ColouredGraph C σ univ := reverseGraph θ (imageGraph
    (isSurfaceEmbedding_val σ (holedSurface hd)) (mapsTo_univ _ univ) P.toColouredGraph)
  let Q : ColouredGraph C σ univ := reverseGraph θ (imageGraph
    (isSurfaceEmbedding_squareRing (hd a)) (mapsTo_univ _ univ) (lowerGraph N))
  have hbox : IsClosed (outerPart h (1 / 8))ᶜ := by
    rw [outerPart, compl_compl]
    exact isClosed_boxes hd (by norm_num)
  -- outside the small disc
  have h₁ : L.AgreeOutside P'.toGraphData
      (shrunkDisc (h a) (ringRadius (1 / 8)) '' unitSquare ∪ (outerPart h (1 / 8))ᶜ) := by
    have e₁ := agreeOutside_image (φ := Subtype.val) hΓ
    have e₂ := agreeOutside_image (φ := Subtype.val) ((squareCollars hd hdis)
      |>.insertion_update_agreeOutside Γ (fun b => identityGraph (V b)) a N hN)
    rw [image_empty] at e₁
    refine AgreeOutside.trans (agreeOutside_mono subset_union_left hL.agree.symm)
      (AgreeOutside.trans (agreeOutside_mono subset_union_right hGΓ) (AgreeOutside.reverse θ
        (AgreeOutside.trans (agreeOutside_mono (empty_subset _) ⟨e₁.2, e₁.1⟩)
          (agreeOutside_mono ?_ e₂))))
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine .inl ((mem_shrunkDisc_iff (hd a) hr (openUnitSquare_subset (squareRing_mem x))).2 ?_)
    have := mem_centredBox_iff.1 (squareRing_mem_centredBox_iff.2
      (show ringRadius x.2 ≤ 2 * (ringRadius (1 / 8) / 2) by
        rw [mul_div_cancel₀ _ two_ne_zero]
        exact strictMono_ringRadius.monotone hx.2))
    linarith
  -- in the ring
  have h₂ : L.AgreeOutside P'.toGraphData (openRing (h a) (1 / 4) (35 / 128))ᶜ := by
    have e₁ := agreeOutside_image (φ := Subtype.val)
      ((squareCollars hd hdis).insertion_agreeOutside_lowerGraph Γ
        (update (fun b => identityGraph (V b)) a N) a)
    rw [update_self] at e₁
    refine AgreeOutside.trans (agreeOutside_openRing (Q := Q) (hd a) (by norm_num)
      (by rw [hr0]; norm_num) (by rw [hr0]; norm_num) (by norm_num) hL hκ hγ hG hNr)
      (AgreeOutside.reverse θ (agreeOutside_mono ?_ ⟨e₁.2, e₁.1⟩))
    rintro _ ⟨x, hx, rfl⟩ ⟨z, hz, hzx⟩
    obtain ⟨u, rfl⟩ := exists_squareRing_eq (z := z) (s := boxDist squareCentre z)
      (fun h => by linarith [mem_centredBox_iff.1 h, hz.1]) (by linarith [hz.2])
      (mem_centredBox_iff.2 le_rfl)
    refine hx ⟨u, ?_, Subtype.ext hzx⟩
    have h1 := squareRing_mem_centredBox_iff.1 (mem_centredBox_iff.2
      (le_refl (boxDist squareCentre (squareRing u))))
    refine strictMono_ringRadius.lt_iff_lt.1 (h1.trans_lt (hz.2.trans_eq ?_))
    rw [ringRadius_eq (by norm_num)]
    norm_num
  refine agreeOutside_mono ?_ (agreeOutside_inter L P' ((isClosed_shrunkDisc (hd a) hr).union hbox)
    (isOpen_openRing (hd a) (by norm_num)).isClosed_compl h₁ h₂)
  rintro x ⟨⟨z, hz, rfl⟩ | hx, hx'⟩
  · have hz' := homothety_mem_unitSquare (Ioc_subset_Icc_self hr) hz
    have h1 := (mem_shrunkDisc_iff (hd a) hr hz').1 (mem_image_of_mem _ hz)
    exact fun hxo => hx' ⟨_, ⟨by linarith [(mem_outerPart_iff hd hdis (by norm_num) hz').1 hxo],
      h1.trans_lt (by rw [hr0]; norm_num)⟩, rfl⟩
  · exact hx

end Published5.StringNet
