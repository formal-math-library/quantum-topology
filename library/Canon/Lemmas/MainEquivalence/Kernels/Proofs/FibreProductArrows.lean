import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.FibreProductAdjointable
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SliceUniversal

/-!
# Universal arrows on fibre products of prestacks in groupoids

Let `F : W → V` be a functor along which crystals may be pushed forward universally, and `G : U → V`
any functor.  An arrow `η : M → F* N` of crystals that is universal along `F` stays universal along
the projection of the fibre product `W ×_V U` to `U`, when it is composed with one isomorphism of
functors between the two pullbacks, the same for all arrows.

## Main results

* `SatakeTheory.MainEquivalence.exists_imageArrow`: the points with an isomorphism from their image.
* `SatakeTheory.MainEquivalence.exists_fibreProductArrow`: fibre products.
-/

universe u

open CategoryTheory Opposite SSet DerivedGeometry LanglandsSpectral
open DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (sheafPullback qcohHo IsPointwiseEquivalence
  IsUniversallyLeftAdjointable)

noncomputable section

/-- **Universal arrows are carried along an equivalence with a given inverse.** -/
theorem CategoryTheory.Functor.exists_iso_isUniversalArrowTo {C D I : Type*} [Category* C]
    [Category* D] [Category* I] {G : D ⥤ C} {t : C ⥤ I} {s : D ⥤ I} (K : I ⥤ C) [K.IsEquivalence]
    (e₁ : s ⋙ K ≅ G) (e₂ : t ⋙ K ≅ 𝟭 C) :
    ∃ i : G ⋙ t ≅ s, ∀ {M : C} {N : D} {η : M ⟶ G.obj N}, G.IsUniversalArrowTo η →
      s.IsUniversalArrowTo (t.map η ≫ i.hom.app N) := by
  let i : G ⋙ t ≅ s := ((FullyFaithful.ofFullyFaithful K).whiskeringRight D).preimageIso
    (Functor.isoWhiskerLeft G e₂ ≪≫ e₁.symm)
  have hi (N : D) : K.map (i.hom.app N) = e₂.hom.app (G.obj N) ≫ e₁.inv.app N :=
    (NatTrans.congr_app (((FullyFaithful.ofFullyFaithful K).whiskeringRight D).map_preimage _)
      N).trans (by simp)
  refine ⟨i, fun {M N η} hη => (Functor.IsUniversalArrowTo.map_equivalence_iff (K := K) (U := 𝟭 D)
    (e₁ ≪≫ G.leftUnitor.symm) _).1 ?_⟩
  have hn := e₂.hom.naturality η
  have e : K.map (t.map η ≫ i.hom.app N) ≫ (e₁ ≪≫ G.leftUnitor.symm).hom.app N =
      e₂.hom.app M ≫ η := by
    rw [Functor.map_comp, hi]
    dsimp at hn ⊢
    simp [reassoc_of% hn]
  rw [e]
  exact (Functor.IsUniversalArrowTo.precomp_iff _ _).2 hη

/-- Universal arrows after a strict change of categories. -/
theorem CategoryTheory.Functor.exists_iso_isUniversalArrowTo_of_eq {C D I P U : Type*}
    [Category* C] [Category* D] [Category* I] [Category* P] [Category* U] {G : D ⥤ C} {t : C ⥤ I}
    {s : D ⥤ I} (i : G ⋙ t ≅ s) {m : I ⥤ P} {f : C ⥤ P} (e : t ⋙ m = f) {g : D ⥤ U} {p : U ⥤ P}
    (e' : s ⋙ m = g ⋙ p) :
    ∃ i' : G ⋙ f ≅ g ⋙ p, ∀ {M : C} {N : D} {η : M ⟶ G.obj N},
      p.IsUniversalArrowTo (N := g.obj N) (m.map (t.map η ≫ i.hom.app N) ≫
        eqToHom (CategoryTheory.Functor.congr_obj e' N)) →
      p.IsUniversalArrowTo (N := g.obj N) (f.map η ≫ i'.hom.app N) := by
  subst e
  refine ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i m ≪≫ eqToIso e',
    fun {M N η} h => ?_⟩
  have e : (eqToIso e').hom.app N = eqToHom (CategoryTheory.Functor.congr_obj e' N) :=
    eqToHom_app e' N
  dsimp only [Functor.comp_map, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app]
  rw [e, ← Category.assoc, ← Category.assoc]
  simpa using h

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {W V U : ClassicalPrestack k}
  (F : W.toBasedCategory ⥤ᵇ V.toBasedCategory)

/-- The points with an isomorphism from their image, as points. -/
abbrev imageFst : (imagePoints F).toBasedCategory ⥤ᵇ W.toBasedCategory :=
  fiberProductFst F (BasedFunctor.id V.toBasedCategory)

/-- The image of a point. -/
abbrev imageSnd : (imagePoints F).toBasedCategory ⥤ᵇ V.toBasedCategory :=
  fiberProductSnd F (BasedFunctor.id V.toBasedCategory)

/-- Universal arrows are those on the points with an isomorphism from their image. -/
theorem exists_imageArrow :
    ∃ i : sheafPullback (deRhamMap F) ⋙ sheafPullback (deRhamMap (imageFst F)) ≅
        sheafPullback (deRhamMap (imageSnd F)),
      ∀ {M : qcohHo.obj (op (deRham W))} {N : qcohHo.obj (op (deRham V))}
        {η : M ⟶ (sheafPullback (deRhamMap F)).obj N},
        (sheafPullback (deRhamMap F)).IsUniversalArrowTo η →
          (sheafPullback (deRhamMap (imageSnd F))).IsUniversalArrowTo
            ((sheafPullback (deRhamMap (imageFst F))).map η ≫ i.hom.app N) := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have h₁ : IsPointwiseEquivalence (deRhamMap (toImagePoints F)) :=
    isWeakEquivalence_fibre_deRhamMap _ fun R _ => isEquivalence_fiber_toImagePoints F R
  have := h₁.isEquivalence_qcohHo_map
  exact Functor.exists_iso_isUniversalArrowTo (sheafPullback (deRhamMap (toImagePoints F)))
    (eqToIso ((Prestack.sheafPullback_comp _ _).symm.trans
      (congrArg sheafPullback (deRhamMap_comp' _ _).symm)))
    (eqToIso ((Prestack.sheafPullback_comp _ _).symm.trans ((congrArg sheafPullback
      ((deRhamMap_comp' _ _).symm.trans (ObjectProperty.hom_ext _
        (Over.OverMorphism.ext rfl)))).trans (Prestack.sheafPullback_id _))))

variable {F} (G : U.toBasedCategory ⥤ᵇ V.toBasedCategory)

/-- **Universal arrows on 2-fibre products.** -/
theorem exists_fibreProductArrow (hF : IsUniversallyLeftAdjointable (deRhamMap F)) :
    ∃ i : sheafPullback (deRhamMap F) ⋙
          sheafPullback (deRhamMap
            (fiberProductFst F (G.comp (BasedFunctor.id V.toBasedCategory)))) ≅
        sheafPullback (deRhamMap G) ⋙ sheafPullback (deRhamMap
          (fiberProductSnd F (G.comp (BasedFunctor.id V.toBasedCategory)))),
      ∀ {M : qcohHo.obj (op (deRham W))} {N : qcohHo.obj (op (deRham V))}
        {η : M ⟶ (sheafPullback (deRhamMap F)).obj N},
        (sheafPullback (deRhamMap F)).IsUniversalArrowTo η →
          (sheafPullback (deRhamMap (fiberProductSnd F
              (G.comp (BasedFunctor.id V.toBasedCategory))))).IsUniversalArrowTo
            ((sheafPullback (deRhamMap (fiberProductFst F
              (G.comp (BasedFunctor.id V.toBasedCategory))))).map η ≫ i.hom.app N) := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  obtain ⟨i, hi⟩ := exists_imageArrow F
  let m := fiberProductMap F (BasedFunctor.id V.toBasedCategory) G
  have w : deRhamMap m ≫ deRhamMap (imageSnd F) = deRhamMap (fiberProductSnd F
      (G.comp (BasedFunctor.id V.toBasedCategory))) ≫ deRhamMap G :=
    (deRhamMap_comp' _ _).symm.trans ((congrArg deRhamMap (fiberProductMap_snd F G)).trans
      (deRhamMap_comp' _ _))
  have hI : IsUniversallyLeftAdjointable (deRhamMap (imageSnd F)) :=
    LanglandsTheory.Hecke.isUniversallyLeftAdjointable_deRhamMap_fiberProductSnd hF
      (BasedFunctor.id V.toBasedCategory)
  obtain ⟨i', hi'⟩ := Functor.exists_iso_isUniversalArrowTo_of_eq i
    (m := sheafPullback (deRhamMap m))
    (f := sheafPullback (deRhamMap
      (fiberProductFst F (G.comp (BasedFunctor.id V.toBasedCategory)))))
    (g := sheafPullback (deRhamMap G))
    (p := sheafPullback (deRhamMap
      (fiberProductSnd F (G.comp (BasedFunctor.id V.toBasedCategory)))))
    ((Prestack.sheafPullback_comp _ _).symm.trans
      (congrArg sheafPullback (deRhamMap_comp' _ _).symm))
    (Prestack.sheafPullback_square w)
  exact ⟨i', fun hη => hi' ((hI.isLeftAdjointableAt_field (𝟙 _)).isKeptUniversal_of_isPullback
    (leftFibrations_points_deRhamMap _ (leftFibrations_pointsMap_imagePoints F))
    (isPullback_points_deRhamMap (isPullback_pointsMap_fiberProduct F G) w) w (hi hη))⟩

end SatakeTheory.MainEquivalence
