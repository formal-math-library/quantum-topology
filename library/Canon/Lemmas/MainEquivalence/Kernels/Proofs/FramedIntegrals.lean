import Canon.Lemmas.MainEquivalence.Kernels.Products
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Composition.Proofs.FramedAdjoints

/-!
# Direct images along the affine Grassmannian, with parameters

The projection of a product with the affine Grassmannian is a base change of the map of the affine
Grassmannian to a point, so it has direct images of crystals, and they commute with base change.

## Main results

* `SatakeTheory.OneLabel.isUniversallyLeftAdjointable_framedSnd`: direct images.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedGeometry HopfAlgebra LanglandsSpectral
open DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable)

namespace SatakeTheory.OneLabel

open SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)

include hH

/-- **Direct images of crystals along the affine Grassmannian**, with parameters. -/
theorem isUniversallyLeftAdjointable_framedSnd (Z : ClassicalPrestack k) :
    IsUniversallyLeftAdjointable (deRhamMap (prodSnd (framedChains k H 1) Z)) := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  let K : ClassicalPrestack k := ofFunctor (coyoneda.obj (op (CommAlgCat.of k k)))
  let q (X : ClassicalPrestack k) : X.toBasedCategory ⥤ᵇ K.toBasedCategory :=
    toFunctor (fun z => CommAlgCat.ofHom (Algebra.ofId k (X.p.obj z))) fun _ =>
      CommAlgCat.hom_ext (Subsingleton.elim _ _)
  have hK {X : ClassicalPrestack k} (F G : X.toBasedCategory ⥤ᵇ K.toBasedCategory) : F = G :=
    ext_of_valueAt fun _ => CommAlgCat.hom_ext (Subsingleton.elim _ _)
  have hq (X : ClassicalPrestack k) : pointsMap (q X) ≫ K.pointsProjection = X.pointsProjection :=
    pointsMap_pointsProjection _
  have : IsIso K.pointsProjection := ⟨pointsMap (q (base k)), congrArg ClassicalPrestack.pointsMap
    (hK (K.toFinal.comp (q (base k))) (BasedFunctor.id _)), hq _⟩
  have hl : SSet.leftFibrations (pointsMap (q (framedChains k H 1))) :=
    (MorphismProperty.cancel_right_of_respectsIso SSet.leftHornInclusions.rlp _
      K.pointsProjection).1
      ((hq _).symm ▸ leftFibrations_pointsProjection _)
  have s := LanglandsTheory.isPullback_pointsMap_prod (framedChains k H 1) Z
  rw [← hq, ← hq Z, ← Category.comp_id (pointsMap (prodSnd _ Z))] at s
  have w := hK ((prodFst (framedChains k H 1) Z).comp (q _)) ((prodSnd _ Z).comp (q _))
  have w' : ClassicalPrestack.pointsMap (prodFst (framedChains k H 1) Z) ≫
      ClassicalPrestack.pointsMap (q _) = ClassicalPrestack.pointsMap (prodSnd _ Z) ≫
        ClassicalPrestack.pointsMap (q Z) := congrArg ClassicalPrestack.pointsMap w
  have t : IsPullback (ClassicalPrestack.pointsMap (q Z)) (𝟙 _) K.pointsProjection
      (ClassicalPrestack.pointsMap (q Z) ≫ K.pointsProjection) :=
    IsPullback.of_vert_isIso ⟨(Category.id_comp _).symm⟩
  exact (isUniversallyLeftAdjointable_framedToPoint hH (q _)).of_isPullback
    (leftFibrations_points_deRhamMap _ hl) (isPullback_points_deRhamMap
      (s.of_bot w' t)
      ((deRhamMap_comp' _ _).symm.trans ((congrArg deRhamMap w).trans (deRhamMap_comp' _ _))))

end SatakeTheory.OneLabel
