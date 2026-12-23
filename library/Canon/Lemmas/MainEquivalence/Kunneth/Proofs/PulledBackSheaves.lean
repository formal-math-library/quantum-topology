import Canon.Lemmas.MainEquivalence.FiniteAction.Proofs.CoherentPushforward
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.ProductUnits
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.VanishingPushforwards
import Canon.Lemmas.MainEquivalence.Kunneth.PulledBackObjects
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ChartCoefficients

/-!
# Sheaves whose pushforwards depend on sections

Let the sheaves on `Z` be those on a product of two perfect Artin stacks `W` and `T`, and let the
direct images of the structure sheaves of fields generate the sheaves on `W`.  Let `K` be a sheaf on
`Z` such that the pushforward to `T` of its product with the inverse image of `N` from `W` is the
value of a functor `H` at the sections of `N`, naturally in `N`.  Then `K` is the inverse image of
`H k`.

## Main results

* `MainEquivalence.eq_pullbackClass_of_pushforwards`: the theorem.
-/

universe u

open CategoryTheory MonoidalCategory SSet InfinityCat InfinityCat.Operators DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory
  SatakeTheory.CoarseFunctor
open InfinityCat.SymmetricMonoidalInfinityCategory
open Limits (IsZero IsColimit Cofan PreservesColimitsOfShape)
open SatakeTheory.MainEquivalence (fieldSheaves mapsInDegreeZero_of_fieldSheaves
  nonempty_pushforward_iso)

noncomputable section

namespace MainEquivalence

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap hasCoproductsColours Tori.preservesCoproducts_tensorLeft
  Tori.preservesCoproducts_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] {W T Z : Prestack k}

/-- The sections of the direct image of the structure sheaf of a field are a sum of copies of the
unit. -/
theorem exists_isColimit_sections [Quasicategory (DGAlgebra k)]
    {hm : IsCoCartesianFamily (moduleFamilyProj k)}
    {Γ : ColoursQCoh hm W ⥤ ColoursQCoh hm (point k)}
    (adj : pullbackColourMap hm (toPoint W) ⊣ Γ) {A} (hA : fieldSheaves W A) :
    ∃ (J : Type u) (x : J → (𝟙_ _ ⟶ Γ.obj ((toColours hm W).obj A))),
      Nonempty (IsColimit (Cofan.mk _ x)) := by
  let := adj.rightAdjointCommShift ℤ
  have := adj.right_adjoint_additive
  obtain ⟨J, n, i, ⟨hi⟩⟩ := exists_isColimit_unitShifts (Γ.obj ((toColours hm W).obj A))
  exact (MapsInDegreeZero.of_adjunction adj fun n hn f => (cancel_epi (Functor.LaxMonoidal.ε _)).1
    ((mapsInDegreeZero_toColours (mapsInDegreeZero_of_fieldSheaves hA) n hn _).trans
      Limits.comp_zero.symm)).exists_isColimit hi

variable (hW : IsPerfectArtinStack W) (hT : IsPerfectArtinStack T)
  (hF : ∀ B, (fieldSheaves W).localizingClosure.{u} B)
  {Γ : StableHomotopy (isStableCategory_qcoh W) ⥤ StableHomotopy (isStableCategory_qcoh (point k))}
  (adjW : hoPull (toPoint W) ⊣ Γ)
  {H : StableHomotopy (isStableCategory_qcoh (point k)) ⥤ StableHomotopy (isStableCategory_qcoh T)}
  [∀ J : Type u, PreservesColimitsOfShape (Discrete J) H]

include hW hT hF adjW

/-- Sheaves on a product whose pushforwards depend on the sections of one factor come from the other
factor. -/
theorem eq_pullbackClass_snd {R : StableHomotopy (isStableCategory_qcoh (prod W T)) ⥤
      StableHomotopy (isStableCategory_qcoh T)}
    (adj : hoPull (prod.snd W T) ⊣ R) {a : SheafClasses (prod W T)}
    (ψ : hoPull (prod.fst W T) ⋙ Tori.tensorClass a ⋙ R ≅ Γ ⋙ H) :
    a = pullbackClass (prod.snd W T) (sheafClass (H.obj (unitObject (point k))).as.as) := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  let t := toColours hm
  obtain ⟨K, rfl⟩ := Quotient.exists_rep a
  have := isLeftAdjoint_pullback_prodSnd (hq := hm) hW T
  let adj' := CategoryTheory.Adjunction.ofIsLeftAdjoint (pullbackColourMap hm (prod.snd W T))
  let G := CategoryTheory.Functor.rightAdjoint (pullbackColourMap hm (prod.snd W T))
  obtain ⟨i⟩ := nonempty_pushforward_iso adj' adj
  obtain ⟨S₀, a₀, -⟩ := exists_pushforward_toPoint hm W hW.2.1 hW.2.2
  have := isLeftAdjoint_colourFunctor (C := qcohMonoidal hm (point k)) (D := qcohMonoidal hm W)
    (isSymMonFunctor_pullback hm (toPoint W)) a₀
  let adjW' := CategoryTheory.Adjunction.ofIsLeftAdjoint (pullbackColourMap hm (toPoint W))
  obtain ⟨i'⟩ := nonempty_pushforward_iso adjW' adjW
  obtain ⟨e, _, _⟩ := exists_productSquare_snd hW adjW' adj'
  let H' := (t (point k)).inv ⋙ H ⋙ t T
  obtain ⟨j⟩ := Tori.nonempty_toSheafColours_comp_tensorRight_iso K
  let ψ' : pullbackColourMap hm (prod.fst W T) ⋙ tensorLeft K ⋙ G ≅
      CategoryTheory.Functor.rightAdjoint (pullbackColourMap hm (toPoint W)) ⋙ H' :=
    ((Functor.whiskeringLeft _ _ _).obj (t W)).preimageIso
      (Functor.isoWhiskerRight (toColoursPull hm (prod.fst W T)).symm (tensorLeft K ⋙ G) ≪≫
        Functor.isoWhiskerLeft (hoPull (prod.fst W T) ⋙ t _)
          (Functor.isoWhiskerRight (BraidedCategory.tensorLeftIsoTensorRight K) G) ≪≫
        Functor.isoWhiskerLeft (hoPull (prod.fst W T)) (Functor.isoWhiskerRight j G) ≪≫
        Functor.isoWhiskerLeft (hoPull (prod.fst W T) ⋙ Tori.tensorClass (toSkeleton K)) i.symm ≪≫
        Functor.isoWhiskerRight ψ (t T) ≪≫
        Functor.isoWhiskerLeft Γ
          (Functor.isoWhiskerRight (t (point k)).asEquivalence.unitIso (H ⋙ t T)) ≪≫
        Functor.isoWhiskerRight i' H')
  obtain ⟨u, hu⟩ := exists_isIso_map_whiskerRight.{u} e adjW' adj'
    (Functor.Monoidal.εIso _).symm ψ'
  obtain ⟨C, g, h, hC⟩ := Pretriangulated.distinguished_cocone_triangle u
  have hC' : IsZero ((t _).inv.obj C) := by
    refine isZero_of_pushforwards (isPerfectArtinStack_prod hW hT) hW hT (q := prod.fst W T) ?_ hF
      adj fun A M hA hM => ?_
    · have h₀ : prod.lift (prod.fst W T) (prod.snd W T) = 𝟙 _ := prod.hom_ext
        ((prod.lift_fst _ _).trans (Category.id_comp _).symm)
        ((prod.lift_snd _ _).trans (Category.id_comp _).symm)
      have := quasicategory_qcoh (prod W T)
      rw [h₀, underlyingPullback_id]
      exact isEquivalence_identity _
    · let := adj'.rightAdjointCommShift ℤ
      have := adj'.commShift_of_leftAdjoint ℤ
      have := adj'.isTriangulated_rightAdjoint
      obtain ⟨J, x, ⟨hx⟩⟩ := exists_isColimit_sections adjW' hA
      have hz : IsZero (G.obj (C ⊗ (pullbackColourMap hm (prod.fst W T)).obj ((t W).obj A))) :=
        Pretriangulated.Triangle.isZero₃_of_isIso₁ _ ((tensorRight _ ⋙ G).map_distinguished _ hC)
          (hu _ x hx)
      obtain ⟨l⟩ : Nonempty ((t _).obj M ≅
          C ⊗ (pullbackColourMap hm (prod.fst W T)).obj ((t W).obj A)) := by
        refine CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (hM.trans ?_)
        rw [Skeleton.toSkeleton_tensorObj, toSkeleton_pullbackColourMap, mul_comm]
        exact congrArg (· * _) (CategoryTheory.toSkeleton_eq_toSkeleton_iff.2
          ⟨(t _).asEquivalence.counitIso.app C⟩)
      exact IsZero.of_full_of_faithful_of_isZero (t T) _ (hz.of_iso (i.app M ≪≫ G.mapIso l))
  have : IsIso u := (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _ hC).1
    (((t _).map_isZero hC').of_iso ((t _).asEquivalence.counitIso.app C).symm)
  obtain ⟨v⟩ := nonempty_toColours_unitObject_iso hm (point k)
  exact (CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨(asIso u).symm⟩).trans
    ((toSkeleton_pullbackColourMap hm _ _).trans (congrArg _
      (CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨(H ⋙ t T).mapIso
        ((t _).inv.mapIso v.symm ≪≫ (t _).asEquivalence.unitIso.symm.app _)⟩)))

/-- **Sheaves whose pushforwards depend on the sections of one factor** come from the other factor,
if the sheaves are those on the product. -/
theorem eq_pullbackClass_of_pushforwards {q : Z ⟶ W} {p : Z ⟶ T}
    (h : InfinityCat.IsEquivalence (underlyingPullback (prod.lift q p)))
    {R : StableHomotopy (isStableCategory_qcoh Z) ⥤ StableHomotopy (isStableCategory_qcoh T)}
    (adj : hoPull p ⊣ R) {a : SheafClasses Z}
    (ψ : hoPull q ⋙ Tori.tensorClass a ⋙ R ≅ Γ ⋙ H) :
    a = pullbackClass p (sheafClass (H.obj (unitObject (point k))).as.as) := by
  let L := hoPull (prod.lift q p)
  have : L.IsEquivalence := StableHomotopy.isEquivalence_map (hC := isStableCategory_qcoh _)
    (hD := isStableCategory_qcoh Z) h
  obtain ⟨A, rfl⟩ := exists_sheafClass_eq a
  let A' := L.objPreimage (hoObj A)
  have hA : pullbackClass (prod.lift q p) (sheafClass A'.as.as) = sheafClass A :=
    (pullbackClass_sheafClass _ _).trans (sheafClass_eq_iff.2 ⟨L.objObjPreimageIso (hoObj A)⟩)
  obtain ⟨i⟩ := Tori.nonempty_tensorClass_comp_sheafPullback_iso (prod.lift q p)
    (sheafClass A'.as.as)
  rw [hA] at i
  let adj' : hoPull (prod.snd W T) ⊣ L ⋙ R :=
    (adj.comp L.asEquivalence.symm.toAdjunction).ofNatIsoLeft
      (Functor.isoWhiskerRight (hoPullComp (prod.lift_snd q p)).symm L.inv ≪≫
        Functor.isoWhiskerLeft (hoPull (prod.snd W T)) L.asEquivalence.unitIso.symm)
  have := eq_pullbackClass_snd hW hT hF adjW adj' (a := sheafClass A'.as.as) (H := H)
    (Functor.isoWhiskerLeft (hoPull (prod.fst W T)) (Functor.isoWhiskerRight i R) ≪≫
      Functor.isoWhiskerRight (hoPullComp (prod.lift_fst q p)) (Tori.tensorClass _ ⋙ R) ≪≫ ψ)
  rw [← hA, this, pullbackClass_pullbackClass, prod.lift_snd]

end MainEquivalence
