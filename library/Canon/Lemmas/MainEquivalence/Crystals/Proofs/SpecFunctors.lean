import Canon.Lemmas.MainEquivalence.Crystals.Proofs.InverseAtPoints
import Canon.Lemmas.MainEquivalence.Exponential.Proofs.PullbackFunction

/-!
# Morphisms from spectra to prestacks

A morphism from the spectrum of an algebra to a prestack in groupoids is determined, for crystals,
by its value at the universal point.

## Main definitions

* `SatakeTheory.CoarseFunctor.Frame.specMap`: the morphism of spectra of a map of algebras.

## Main results

* `SatakeTheory.CoarseFunctor.Frame.areNaturallyEquivalent_deRhamMap_pointFunctor`: inverse images.
* `SatakeTheory.CoarseFunctor.Frame.areNaturallyEquivalent_deRhamMap_of_hom`: the spectrum of a point.
-/

noncomputable section

universe u

open CategoryTheory Opposite SSet AlgebraicGeometry InfinityCat LanglandsStatement
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (underlyingPullback)
open DerivedGeometry.ReductionPoint (schemePointsPrestack schemeDeRhamPrestackMap
  schemeDeRhamPrestackMap_id)

namespace SatakeTheory.CoarseFunctor.Frame

/-- The morphism of spectra of a map of algebras. -/
abbrev specMap {k : Type u} [Field k] {A B : CommAlgCat.{u} k} (β : A ⟶ B) :
    (schemePointsPrestack ((algSpec (CommRingCat.of k)).obj (op B))).toBasedCategory ⥤ᵇ
      (schemePointsPrestack ((algSpec (CommRingCat.of k)).obj (op A))).toBasedCategory :=
  ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map ((algSpec _).map β.op))

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]

/-- The spectrum of an algebra. -/
abbrev specScheme (k R : Type u) [Field k] [CommRing R] [Algebra k R] :
    Over (Spec (CommRingCat.of k)) :=
  (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R))

/-- The morphism from the universal point of a spectrum to a point. -/
def fromUniversal (z : (schemePointsPrestack (specScheme k R)).obj) :
    specPoint (𝟙 (specScheme k R)) ⟶ z :=
  CategoryOfElements.homMk _ _
    ((algSpec.fullyFaithful (R := CommRingCat.of k)).preimage (X := op z.1)
      (Y := op (CommAlgCat.of k R)) z.2).unop
    ((Category.comp_id _).trans ((algSpec.fullyFaithful (R := CommRingCat.of k)).map_preimage _))

/-- There is only one morphism from the universal point to another point. -/
theorem eq_fromUniversal {z : (schemePointsPrestack (specScheme k R)).obj}
    (f : specPoint (𝟙 (specScheme k R)) ⟶ z) : f = fromUniversal z := by
  have h (g : specPoint (𝟙 (specScheme k R)) ⟶ z) :
      (algSpec (CommRingCat.of k)).map g.val.op = z.2 := (Category.comp_id _).symm.trans g.2
  have h' : f.val.op = (fromUniversal z).val.op :=
    (algSpec.fullyFaithful (R := CommRingCat.of k)).map_injective
      ((h f).trans (h (fromUniversal z)).symm)
  exact CategoryOfElements.ext _ _ _ (congrArg Quiver.Hom.unop h')

/-- The points of a spectrum as morphisms from the universal one. -/
def universalMaps : (schemePointsPrestack (specScheme k R)).obj ⥤
    ((schemePointsPrestack (specScheme k R)).mapsFrom
      (specPoint (𝟙 (specScheme k R)))).Elements where
  obj z := ⟨z, ULift.up (fromUniversal z)⟩
  map χ := ⟨χ, congrArg ULift.up (eq_fromUniversal _)⟩
  map_id _ := CategoryOfElements.ext _ _ _ rfl
  map_comp _ _ := CategoryOfElements.ext _ _ _ rfl

/-- The morphism from the universal point gives back the point. -/
theorem universalMaps_comp_sliceToScheme : universalMaps ⋙ sliceToScheme
    (schemePointsPrestack (specScheme k R)) (𝟙 (specScheme k R)) = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun z => Sigma.ext rfl (heq_of_eq (fromUniversal z).2))
    fun z w χ => CategoryOfElements.ext _ _ _ ?_
  refine Eq.trans ?_ (CategoryOfElements.comp_val.trans (congrArg₂ (· ≫ ·) (val_eqToHom _)
    (CategoryOfElements.comp_val.trans (congrArg₂ (· ≫ ·) rfl (val_eqToHom _))))).symm
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

variable {X : ClassicalPrestack k}
  (F : (schemePointsPrestack (specScheme k R)).toBasedCategory ⥤ᵇ X.toBasedCategory)
  (e : (algSpec (CommRingCat.of k)).obj (op (X.p.obj (F.obj (specPoint (𝟙 _))))) ⟶ specScheme k R)
  (h : (algSpec (CommRingCat.of k)).map (eqToHom (F.w_obj (specPoint (𝟙 _)))).op ≫ e = 𝟙 _)
  [IsIso e]

include h in
/-- **Inverse images along a morphism from a spectrum** are those at its value at the universal
point. -/
theorem areNaturallyEquivalent_deRhamMap_pointFunctor [CharZero k] :
    AreNaturallyEquivalent (underlyingPullback (deRhamMap F))
      (underlyingPullback (deRhamMap (pointFunctor X e))) := by
  obtain ⟨_, _, -⟩ := full_faithful_surjective_sliceToScheme X e
  have h₁ : (universalMaps ⋙ mapsFromMap F (specPoint (𝟙 (specScheme k R)))) ⋙
      sliceToScheme X e = sliceSection X e ⋙ sliceToScheme X e := by
    exact (congrArg (universalMaps ⋙ ·) (mapsFromMap_comp_sliceToScheme F (𝟙 _) e h)).trans
      (universalMaps_comp_sliceToScheme.trans (sliceSection_comp X e).symm)
  let α := Functor.fullyFaithfulCancelRight (sliceToScheme X e) (eqToIso h₁)
  have hα (z : ((Scheme.schemePoints (CommRingCat.of k)).obj (specScheme k R)).Elements) :
      (sliceToScheme X e).map (α.hom.app z) = eqToHom (Functor.congr_obj h₁ z) :=
    (Functor.map_preimage _ _).trans (eqToHom_app _ _)
  exact LanglandsSpectral.areNaturallyEquivalent_dmodPullback_of_reduced
    (F := F) (G := pointFunctor X e)
    (fun z _ => (CategoryOfElements.π (X.mapsFrom (F.obj (specPoint (𝟙 _))))).map (α.hom.app z))
    (fun z _ => (congrArg Subtype.val (hα z)).trans (val_eqToHom _)) fun _ _ f =>
      (Functor.map_comp _ _ _).symm.trans ((congrArg (CategoryOfElements.π _).map
        (α.hom.naturality f)).trans (Functor.map_comp _ _ _))

/-- Natural equivalences after an identity. -/
theorem of_comp_eq_id {A B : SSet.{u}} {f f' : A ⟶ B} {g : B ⟶ B}
    (h : AreNaturallyEquivalent (f ≫ g) f') (hg : g = 𝟙 B) : AreNaturallyEquivalent f f' := by
  rwa [hg, Category.comp_id] at h

/-- The spectra of equal algebras. -/
theorem map_eqToHom_comp_eq_id {A B : CommAlgCat.{u} k} (h : A = B) (h' : B = A) :
    (algSpec (CommRingCat.of k)).map (eqToHom h).op ≫
      (algSpec (CommRingCat.of k)).map (eqToHom h').op = 𝟙 _ := by
  subst h
  simp

/-- **Inverse images along a morphism from the spectrum of a point** are those at the point, if the
value at the universal point is isomorphic to it. -/
theorem areNaturallyEquivalent_deRhamMap_of_hom [CharZero k] {r : X.obj}
    (F : (schemePointsPrestack (pointSpec r)).toBasedCategory ⥤ᵇ X.toBasedCategory)
    (m : r ⟶ F.obj (specPoint (𝟙 (pointSpec r)))) {h : _} (hm : X.p.map m = eqToHom h) :
    AreNaturallyEquivalent (underlyingPullback (deRhamMap F)) (pointRestriction X r) := by
  let S := algSpec (CommRingCat.of k)
  let e : S.obj (op (X.p.obj (F.obj (specPoint (𝟙 (pointSpec r)))))) ⟶ pointSpec r :=
    S.map (eqToHom h).op
  have he : IsIso e := inferInstanceAs (IsIso (S.map (eqToHom h).op))
  have := Prestack.quasicategory_qcoh (schemeDeRham (pointSpec r))
  have := Prestack.quasicategory_qcoh (schemePointsPrestack (pointSpec r)).deRham
  have k₁ : AreNaturallyEquivalent (underlyingPullback (deRhamMap F))
      (underlyingPullback (deRhamMap (pointFunctor X e))) :=
    areNaturallyEquivalent_deRhamMap_pointFunctor F e (map_eqToHom_comp_eq_id _ _)
  have hf : e ≫ 𝟙 (pointSpec r) = S.map (X.p.map m).op ≫ 𝟙 (pointSpec r) := by rw [hm]
  have k₂ : AreNaturallyEquivalent (pointRestriction X r)
      (underlyingPullback (deRhamMap (pointFunctor X e))) :=
    of_comp_eq_id (areNaturallyEquivalent_pointFunctor m (𝟙 (pointSpec r)) e (𝟙 _) hf)
      ((congrArg underlyingPullback (schemeDeRhamPrestackMap_id _)).trans
        (Prestack.underlyingPullback_id _))
  exact k₁.trans k₂.symm

end SatakeTheory.CoarseFunctor.Frame

end
