import Canon.Lemmas.MainEquivalence.Contraction.Proofs.StratumImages
import Canon.Lemmas.MainEquivalence.Lines.GerbeLoci
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.UniversalElements
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.UnitFunctions

/-!
# Half-twisted crystals on equivalent prestacks

An equivalence of prestacks with an isomorphism of lines is one of their gerbes of square roots, so
pullback of half-twisted crystals along it is an equivalence.

## Main results

* `SatakeTheory.MainEquivalence.isPointEquivalence_squareRootGerbeMap`: the gerbes.
* `SatakeTheory.MainEquivalence.isEquivalence_pullHalfTwisted`: half-twisted crystals.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsStatement

namespace SatakeTheory.MainEquivalence

/-- **Equivalent prestacks have equivalent gerbes** of square roots. -/
theorem isPointEquivalence_squareRootGerbeMap {k : Type u} [CommRing k] {A B : ClassicalPrestack k}
    {F : A.toBasedCategory ⥤ᵇ B.toBasedCategory} {L : StackLine B} {K : StackLine A}
    (hF : IsPointEquivalence F) (e : K.Iso (L.pullback F)) :
    IsPointEquivalence (squareRootGerbeMap F e) where
  bijective_map _ _ := bijective_map_squareRootGerbeMap e (hF.1 _ _)
  reachesPoints y := by
    obtain ⟨x, φ, hφ⟩ := hF.2 (SquareRootPoint.point y)
    let R := B.p.obj (SquareRootPoint.point y)
    let i := @asIso _ _ _ _ φ (LanglandsTheory.BunPicard.isIso_of_isHomLift_id B φ (R := R))
    obtain ⟨Q, rfl, m, hm⟩ := HeckeKernel.exists_hom_image F e y x i.inv
    rw [eqToHom_refl, F.map_id] at hm
    have h : SquareRootPoint.Hom.point m = i.inv := (Category.comp_id _).symm.trans hm
    have hi : B.p.IsHomLift (𝟙 R) i.inv := @IsHomLift.lift_id_inv _ _ _ _ B.p R _ _ i hφ
    have hm : (squareRootGerbe L).p.IsHomLift (𝟙 R) m := IsHomLift.of_fac' _ _ _ rfl
      (@IsHomLift.codomain_eq _ _ _ _ B.p _ _ _ _ _ _ hi)
      ((congrArg B.p.map h).trans (@IsHomLift.fac' _ _ _ _ B.p _ _ _ _ _ _ hi))
    let j := @asIso _ _ _ _ m
      (LanglandsTheory.BunPicard.isIso_of_isHomLift_id (squareRootGerbe L) m (R := R))
    exact ⟨Q, j.inv, @IsHomLift.lift_id_inv _ _ _ _ (squareRootGerbe L).p R _ _ j hm⟩

variable {k : Type u} [Field k] [CharZero k] {A B : ClassicalPrestack k}
  {F : A.toBasedCategory ⥤ᵇ B.toBasedCategory} {L : StackLine B} {K : StackLine A}

/-- **Pullback of half-twisted crystals** along an equivalence is an equivalence. -/
theorem isEquivalence_pullHalfTwisted (hF : IsPointEquivalence F) (e : K.Iso (L.pullback F)) :
    (pullHalfTwisted F e).IsEquivalence := by
  let P := pullbackCrystals (squareRootGerbeMap F e)
  have : P.IsEquivalence := Tori.isEquivalence_hoPullback
    (isPointEquivalence_squareRootGerbeMap hF e).isPointwiseEquivalence
  have h : pullHalfTwisted F e ⋙ ofHalfTwisted K = ofHalfTwisted L ⋙ P :=
    pullHalfTwisted_comp_ofHalfTwisted F e
  have : (pullHalfTwisted F e).Faithful := .of_comp_eq h
  have : (pullHalfTwisted F e).Full := .of_comp_faithful_iso (eqToIso h)
  refine { essSurj := ⟨fun W => ?_⟩ }
  let i := P.objObjPreimageIso ((ofHalfTwisted K).obj W)
  obtain ⟨S, ⟨j⟩⟩ := essImage_ofHalfTwisted_of_injective F e P.map_injective ⟨W, ⟨i.symm⟩⟩
  exact ⟨S, ⟨(ofHalfTwisted K).preimageIso (eqToIso (Functor.congr_obj h S) ≪≫ P.mapIso j ≪≫ i)⟩⟩

end SatakeTheory.MainEquivalence

end
