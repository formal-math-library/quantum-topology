import Canon.Lemmas.LanglandsSpectral.HK.Proofs.HeckeSquare
import Canon.Lemmas.SatakeTheory.Hecke.Proofs.AdjointableCompose

/-!
# Universal left adjointability and 2-fibre products

The de Rham map of a projection from a 2-fibre product of prestacks in groupoids is universally
left adjointable once the de Rham map of the opposite side is.  So the map over `h'` on the gerbes
of roots over a prestack `T'` over `T` is universally left adjointable once the one over `T` is.

## Main results

* `SatakeTheory.isUniversallyLeftAdjointable_deRhamMap_of_square`
* `SatakeTheory.isUniversallyLeftAdjointable_heckeGerbeTarget_comp`
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite SSet
open InfinityCat ClassicalLanglands LanglandsStatement LanglandsSpectral DerivedGeometry
open DerivedGeometry.Prestack
open DerivedGeometry.ClassicalPrestack (fiberProduct fiberProductFst fiberProductSnd fiberProductMap
  fiberInclusion_comp_eq)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [CommRing k] [Algebra ℚ k] [InnerFibration (moduleFamilyProj k)]
  [SSet.Quasicategory (moduleFamily k)] {X U V T : ClassicalPrestack k}
  {F : X.toBasedCategory ⥤ᵇ V.toBasedCategory} {G : U.toBasedCategory ⥤ᵇ V.toBasedCategory}

/-- **Universal left adjointability passes to 2-fibre products** of prestacks in groupoids. -/
theorem isUniversallyLeftAdjointable_deRhamMap_of_square
    (hF : IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap F))
    {b : T.toBasedCategory ⥤ᵇ U.toBasedCategory}
    (i : T.toBasedCategory ⥤ᵇ (fiberProduct F (G.comp (BasedFunctor.id _))).toBasedCategory)
    (hi₂ : i.comp (fiberProductSnd F (G.comp (BasedFunctor.id _))) = b)
    (hi : ∀ R : CommAlgCat.{u} k, IsReduced R →
      (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq i R)).IsEquivalence) :
    IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap b) := by
  let e := ClassicalPrestack.deRhamMap (toImagePoints F)
  let F₁ := ClassicalPrestack.deRhamMap (fiberProductSnd F (BasedFunctor.id V.toBasedCategory))
  let t₁ := ClassicalPrestack.deRhamMap (fiberProductMap F (BasedFunctor.id V.toBasedCategory) G)
  let b₁ := ClassicalPrestack.deRhamMap (fiberProductSnd F (G.comp (BasedFunctor.id _)))
  have he : e ≫ F₁ = ClassicalPrestack.deRhamMap F :=
    (deRhamMap_comp' _ _).symm.trans (congrArg ClassicalPrestack.deRhamMap (toImagePoints_snd F))
  have hde : IsPointwiseEquivalence e :=
    ClassicalPrestack.isWeakEquivalence_fibre_deRhamMap (toImagePoints F)
      fun R _ => isEquivalence_fiber_toImagePoints F R
  have hdi : IsPointwiseEquivalence (ClassicalPrestack.deRhamMap i) :=
    ClassicalPrestack.isWeakEquivalence_fibre_deRhamMap i hi
  have hw₁ : t₁ ≫ F₁ = b₁ ≫ ClassicalPrestack.deRhamMap G :=
    (deRhamMap_comp' _ _).symm.trans ((congrArg ClassicalPrestack.deRhamMap
      (fiberProductMap_snd F G)).trans (deRhamMap_comp' _ _))
  have hF₁ : IsUniversallyLeftAdjointable F₁ :=
    isUniversallyLeftAdjointable_iff_forall.2 fun A t =>
      (hasKeptUniversalArrows_comp_iff hde F₁ t).1
        (isUniversallyLeftAdjointable_iff_forall.1 (he ▸ hF) A t)
  have hb₁ : IsUniversallyLeftAdjointable b₁ := hF₁.of_isPullback
    (ClassicalPrestack.leftFibrations_points_deRhamMap _ (leftFibrations_pointsMap_imagePoints F))
    (ClassicalPrestack.isPullback_points_deRhamMap (isPullback_pointsMap_fiberProduct F G) hw₁)
  rw [← hi₂, deRhamMap_comp']
  exact Hecke.IsUniversallyLeftAdjointable.of_pointwiseEquivalence_comp hdi hb₁

/-- Universal left adjointability of the map of `R ×_P T` to `S × T` passes to prestacks over
`T`. -/
theorem isUniversallyLeftAdjointable_imageProd_comp {R S P T T' : ClassicalPrestack k}
    (a : R.toBasedCategory ⥤ᵇ P.toBasedCategory) (c : R.toBasedCategory ⥤ᵇ S.toBasedCategory)
    (g : T.toBasedCategory ⥤ᵇ P.toBasedCategory) (t : T'.toBasedCategory ⥤ᵇ T.toBasedCategory)
    (hU : IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap (imageProd a c g))) :
    IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap (imageProd a c (t.comp g))) :=
  isUniversallyLeftAdjointable_deRhamMap_of_square hU (imageProdLift a c g t) rfl
    fun A _ => isEquivalence_fiber_imageProdLift a c g t A

section Hecke

variable {k : Type u} [Field k] [CharZero k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  [IsSeparated X.hom] {ι : Type u} [Fintype ι] (L : StackLine (bunStack X G))
  {H : ClassicalPrestack k} (ρ : StackLine H)
  (r : (heckeStack X G ι).toBasedCategory ⥤ᵇ H.toBasedCategory) {T T' : ClassicalPrestack k}
  (g : T.toBasedCategory ⥤ᵇ (pointsStack X ι).toBasedCategory)
  (t : T'.toBasedCategory ⥤ᵇ T.toBasedCategory)
  (φ : StackLine.Iso ((L.pullback (heckeSource X G ι)).tensor (ρ.pullback r))
    (L.pullback (heckeModified X G ι)))

/-- **Universal left adjointability of the map over `h'`** passes to prestacks over `T`. -/
theorem isUniversallyLeftAdjointable_heckeGerbeTarget_comp
    (hU : IsUniversallyLeftAdjointable
      (ClassicalPrestack.deRhamMap (heckeGerbeTarget L ρ r g φ))) :
    IsUniversallyLeftAdjointable
      (ClassicalPrestack.deRhamMap (heckeGerbeTarget L ρ r (t.comp g) φ)) := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have : SSet.Quasicategory (moduleFamily k) :=
    SSet.quasicategory_of_innerFibration (moduleFamilyProj k)
  exact isUniversallyLeftAdjointable_imageProd_comp (heckeRootsPoints L ρ r)
    ((squareRootGerbeTensor _ _).comp (squareRootGerbeMap (heckeModified X G ι) φ)) g t hU

end Hecke

end SatakeTheory
