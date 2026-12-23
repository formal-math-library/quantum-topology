/-
The marking of a surface with a filled hole.
-/
import Canon.Lemmas.GroupTheory.FreeGroupHopfian
import Canon.Lemmas.StableMappingClass.Closing.Push.DiscKernel
import Canon.Lemmas.StableMappingClass.Holed.FillingMap
import Canon.Lemmas.StableMappingClass.Holed.Proofs.MarkingExistence
import Canon.Lemmas.Surface.DiscFillingSurjective
import Canon.Lemmas.StableMappingClass.Closing.Push.Fill
import Canon.Lemmas.StableMappingClass.Holed.Filling

/-!
# Filling the last hole of a marked surface

Filling the last circle of a marking gives a marking of the filled surface, in which filling the
hole is `Closing.holedMap` of the map of holes that omits the last one; so filling is
`Closing.discMap` of that map on mapping classes.

## Main definitions

* `StableMappingClass.HoledMarking.fillMarking`: the marking of the filled surface.

## Main results

* `StableMappingClass.HoledMarking.fillMarking_map`: compatibility of the markings.
* `StableMappingClass.HoledMarking.action_fill`: naturality of the action.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff
open FundamentalGroup

noncomputable section

namespace StableMappingClass

open Closing

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {S' : Type} [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
  [IsManifold (𝓡∂ 2) ∞ S'] {o' : Manifold.Orientation (𝓡∂ 2) S'}

namespace HoledMarking

variable {h q : ℕ} (M : HoledMarking (𝓡∂ 2) S h (q + 1)) (Φ : DiscFilling o o')

/-- The map on fundamental groups at the base point, from the holed group. -/
def pushMarking : holedGroup h (q + 1) →* FundamentalGroup S' (Φ.mapC (M.circle 0 1)) :=
  (FundamentalGroup.map Φ.mapC _).comp M.marking.symm.toMonoidHom

/-- The candidate inverse of the marking of the filled surface. -/
def fillInverse : holedGroup h q →* FundamentalGroup S' (Φ.mapC (M.circle 0 1)) :=
  liftHom (fun x => M.pushMarking Φ (FreeGroup.of (Sum.inl x)))
    fun j => M.pushMarking Φ (Closing.circle h (q + 1) j.castSucc)

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The element of a hole represents its circle. -/
theorem representsLoop_circle {p : ℕ} (N : HoledMarking (𝓡∂ 2) S h p) (j : Fin (p + 1)) :
    RepresentsLoop (N.marking.symm (Closing.circle h p j)) (N.circle j) := by
  rw [← N.marking_circle, N.marking.symm_apply_apply]
  obtain ⟨a, ha⟩ := Path.Homotopic.Quotient.mk_surjective (N.arc j)
  refine representsLoop_iff_exists_hom.2 ⟨FundamentalGroupoid.fromPath (N.arc j), ?_⟩
  change (N.arc _).symm.trans (((N.arc _).trans ((toPath (circleClass _)).trans
    (N.arc _).symm)).trans (N.arc _)) = toPath (circleClass _)
  rw [← ha]
  simp [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans_trans]

variable {M Φ} [T2Space S']
  (hlast : Φ.map '' range (M.circle (Fin.last (q + 1))) = Φ.disc '' sphere 0 1)
include hlast

/-- The loop of the last hole dies in the filled surface. -/
theorem pushMarking_last : M.pushMarking Φ (Closing.circle h (q + 1) (Fin.last (q + 1))) = 1 := by
  have hrep := M.representsLoop_circle (Fin.last (q + 1))
  refine (hrep.map Φ.mapC).eq_one_iff_nullhomotopic.2 (Φ.nullhomotopic_of_rim ?_)
  rw [← hlast, ← range_comp]
  rfl

/-- The candidate inverse agrees with the map of fundamental groups. -/
theorem fillInverse_holedMap (x : holedGroup h (q + 1)) :
    M.fillInverse Φ (holedMap h (fillMap q) x) = M.pushMarking Φ x := by
  refine DFunLike.congr_fun (holedGroup_hom_ext (f := (M.fillInverse Φ).comp
    (holedMap h (fillMap q))) (f' := M.pushMarking Φ) (fun s => ?_) fun j => ?_) x
  · simp [fillInverse]
  · induction j using Fin.lastCases with
    | last =>
      exact ((congrArg (M.fillInverse Φ) holedMap_fillMap_last).trans (map_one _)).trans
        (pushMarking_last hlast).symm
    | cast j =>
      rw [MonoidHom.comp_apply, holedMap_fillMap_castSucc, fillInverse, liftHom_circle]
      have hrel := map_relation (M.pushMarking Φ)
      rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
        pushMarking_last hlast, mul_one] at hrel
      exact hrel

/-- The marking of the filled surface is an isomorphism. -/
theorem bijective_fillInverse [CompactSpace S] (hS : Surface.IsOfType S h (q + 2) 0)
    (hS' : Surface.IsOfType S' h (q + 1) 0) : Bijective (M.fillInverse Φ) := by
  have := hS.pathConnectedSpace
  have hsurj : Surjective (M.fillInverse Φ) := fun b => by
    obtain ⟨a, rfl⟩ := Surface.map_surjective_of_compl_disc Φ.disc Φ.isOpenEmbedding_disc Φ.mapC
      Φ.isClosedEmbedding_map.isEmbedding Φ.range_map _ b
    exact ⟨holedMap h (fillMap q) (M.marking a), (fillInverse_holedMap hlast _).trans
      (congrArg _ (M.marking.symm_apply_apply a))⟩
  obtain ⟨γ, hγi, hγd, hγc⟩ := exists_circles o' hS'
  obtain ⟨N, -⟩ := exists_marking hS' γ hγi hγd hγc
  have := hS'.pathConnectedSpace
  let e : FundamentalGroup S' (Φ.mapC (M.circle 0 1)) ≃* holedGroup h q :=
    (fundamentalGroupMulEquivOfPathConnected _ _).trans N.marking
  have hinj := FreeGroup.injective_of_surjective_endomorphism
    (f := e.toMonoidHom.comp (M.fillInverse Φ)) (e.surjective.comp hsurj)
  exact ⟨fun a b hab => hinj (congrArg e hab), hsurj⟩

variable [CompactSpace S] (hS : Surface.IsOfType S h (q + 2) 0)
  (hS' : Surface.IsOfType S' h (q + 1) 0)
  (hbd : (𝓡∂ 2).boundary S' =
    Φ.map '' ((𝓡∂ 2).boundary S \ range (M.circle (Fin.last (q + 1)))))

/-- **The marking of the filled surface.** -/
def fillMarking : HoledMarking (𝓡∂ 2) S' h q where
  circle j := Φ.mapC.comp (M.circle j.castSucc)
  injective_circle j := Φ.injective_map.comp (M.injective_circle _)
  pairwise_disjoint i j hij := by
    show Disjoint (range (Φ.map ∘ M.circle i.castSucc)) (range (Φ.map ∘ M.circle j.castSucc))
    rw [range_comp, range_comp, disjoint_image_iff Φ.injective_map]
    exact M.pairwise_disjoint (fun h' => hij (Fin.castSucc_injective _ h'))
  iUnion_range := by
    rw [hbd, ← M.iUnion_range]
    show (⋃ j : Fin (q + 1), range (Φ.map ∘ M.circle j.castSucc)) = _
    simp only [range_comp, ← image_iUnion]
    congr 1
    ext y
    simp only [mem_iUnion, Set.mem_sdiff]
    refine ⟨fun ⟨j, hj⟩ => ⟨⟨j.castSucc, hj⟩, fun hl =>
      disjoint_left.1 (M.pairwise_disjoint (Fin.castSucc_lt_last j).ne) hj hl⟩,
          fun ⟨⟨j, hj⟩, hl⟩ => ?_⟩
    induction j using Fin.lastCases with
    | last => exact absurd hj hl
    | cast j => exact ⟨j, hj⟩
  arc j := mapClass Φ.mapC rfl rfl (M.arc j.castSucc)
  arc_zero := by
    show mapClass Φ.mapC rfl rfl (M.arc 0) = _
    rw [M.arc_zero]
    rfl
  marking := (MulEquiv.ofBijective _ (bijective_fillInverse hlast hS hS')).symm
  marking_circle j := by
    refine (MulEquiv.symm_apply_eq _).2 (Eq.symm ?_)
    show M.fillInverse Φ (Closing.circle h q j) = _
    rw [← holedMap_fillMap_castSucc, fillInverse_holedMap hlast, ← M.marking_circle]
    refine (congrArg (FundamentalGroup.map Φ.mapC _) (M.marking.symm_apply_apply _)).trans
      ((map_fromPath Φ.mapC _).trans (congrArg fromPath ?_))
    exact (mapClass_trans Φ.mapC rfl rfl rfl _ _).trans (congrArg _
      ((mapClass_trans Φ.mapC rfl rfl rfl _ _).trans (congrArg₂ Path.Homotopic.Quotient.trans
        (congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)) (mapClass_symm Φ.mapC rfl rfl _))))

/-- The markings are compatible. -/
theorem fillMarking_map (a : FundamentalGroup S (M.circle 0 1)) :
    (fillMarking hlast hS hS' hbd).marking (FundamentalGroup.map Φ.mapC (M.circle 0 1) a) =
      holedMap h (fillMap q) (M.marking a) := by
  refine (MulEquiv.symm_apply_eq _).2 ?_
  show _ = M.fillInverse Φ (holedMap h (fillMap q) (M.marking a))
  rw [fillInverse_holedMap hlast]
  exact (congrArg _ (M.marking.symm_apply_apply a)).symm

/-- Extension fills the framed automorphism. -/
theorem diffeoAction_extend (k : nearFixing o) :
    (fillMarking hlast hS hS' hbd).diffeoAction (Φ.extend k) =
      framedMap h (fillMap q) (M.diffeoAction ⟨k, nearFixing_le k.2⟩) := by
  set N := fillMarking hlast hS hS' hbd
  set f : Surface.diffeoGroup o (∅ : Set S) := ⟨k, nearFixing_le k.2⟩
  set F := Φ.extend k
  have key : ∀ {a b : S} (ha : (f : S ≃ₜ S) a = a) (hb : (f : S ≃ₜ S) b = b)
      (P : Path.Homotopic.Quotient a b),
      mapClass ((F : S' ≃ₜ S') : C(S', S'))
          ((Φ.extend_map k a).trans (congrArg Φ.map ha))
          ((Φ.extend_map k b).trans (congrArg Φ.map hb)) (mapClass Φ.mapC rfl rfl P) =
        mapClass Φ.mapC rfl rfl (mapClass ((f : S ≃ₜ S) : C(S, S)) ha hb P) := by
    intro a b ha hb P
    induction P using Path.Homotopic.Quotient.ind with | mk p => ?_
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => Φ.extend_map k (p t)))
  refine framedAut_ext (fun j => ?_) fun x => ?_
  · rw [framedMap_left, fillMap_apply, diffeoAction_left, diffeoAction_left, ← fillMarking_map
      hlast hS hS' hbd]
    refine congrArg N.marking ?_
    have hl : N.frameLoop F j = fromPath ((mapClass ((F : S' ≃ₜ S') : C(S', S'))
        ((Φ.extend_map k _).trans (congrArg Φ.map (M.apply_circle f 0 1)))
        ((Φ.extend_map k _).trans (congrArg Φ.map (M.apply_circle f j.castSucc 1)))
        (mapClass Φ.mapC rfl rfl (M.arc j.castSucc))).trans
        (mapClass Φ.mapC rfl rfl (M.arc j.castSucc)).symm) := rfl
    refine hl.trans (Eq.symm ((map_fromPath Φ.mapC _).trans (congrArg fromPath ?_)))
    exact (mapClass_trans Φ.mapC rfl rfl rfl _ _).trans (congrArg₂ Path.Homotopic.Quotient.trans
      (key _ _ _).symm (mapClass_symm Φ.mapC rfl rfl _))
  · obtain ⟨a, ha⟩ := M.marking.surjective (FreeGroup.of (Sum.inl x))
    rw [← holedMap_handle (fillMap q) x, ← ha]
    rw [framedMap_right, transportEnd_holedMap, M.diffeoAction_right]
    refine (congrArg _ (fillMarking_map hlast hS hS' hbd a).symm).trans
      ((N.diffeoAction_right F _).trans
        ((congrArg N.marking ?_).trans (fillMarking_map hlast hS hS' hbd _)))
    refine (diffeoBoundaryAction_apply _ F _).trans (Eq.trans ?_
      (congrArg _ (diffeoBoundaryAction_apply _ f a).symm))
    refine (mapOfEq_eq_mapClass _ _ _).trans ((congrArg fromPath ?_).trans
      ((map_fromPath Φ.mapC _).symm.trans (congrArg _ (mapOfEq_eq_mapClass _ _ _).symm)))
    exact (congrArg (mapClass _ _ _) (congrArg toPath (map_fromPath Φ.mapC (toPath a)))).trans
      (key _ _ _)

/-- **Filling is the filling of the model.** -/
theorem action_fill [T2Space S] (φ : Surface.Mod o (∅ : Set S)) :
    (fillMarking hlast hS hS' hbd).action (Φ.fill φ) = discMap h (fillMap q) (M.action φ) := by
  obtain ⟨k, rfl⟩ := DiscFilling.classHom_surjective o φ
  rw [Φ.fill_mk]
  show QuotientGroup.mk ((fillMarking hlast hS hS' hbd).diffeoAction (Φ.extend k)) =
    discMap h (fillMap q) (QuotientGroup.mk (M.diffeoAction ⟨k, nearFixing_le k.2⟩))
  rw [discMap_mk, diffeoAction_extend]

end HoledMarking

end StableMappingClass
