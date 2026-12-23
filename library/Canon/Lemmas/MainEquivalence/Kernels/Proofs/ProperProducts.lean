import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ToFunctor
import Canon.Lemmas.DerivedGeometry.IndProper.StrictSquares
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.AssemblySteps
import Canon.Lemmas.MainEquivalence.Kernels.Products

/-!
# Direct images along proper schemes, with parameters

The projection of a product with a proper scheme is a base change of the map of the scheme to a
point, so it has direct images of crystals, and they commute with base change.

## Main results

* `SatakeTheory.MainEquivalence.isUniversallyLeftAdjointable_prodSnd_of_subsingleton`: products with a
  prestack that has direct images.
* `SatakeTheory.MainEquivalence.isUniversallyLeftAdjointable_prodSnd_of_isProper`: proper schemes.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedGeometry
open DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- **Products with a prestack that has direct images** have direct images. -/
theorem isUniversallyLeftAdjointable_prodSnd_of_subsingleton {G : CommAlgCat.{u} k ⥤ Type u}
    [∀ R, Subsingleton (G.obj R)] (g : ∀ R, G.obj R) {X : ClassicalPrestack k}
    {q : X.toBasedCategory ⥤ᵇ (ofFunctor G).toBasedCategory}
    (hq : IsUniversallyLeftAdjointable (deRhamMap q)) (Z : ClassicalPrestack k) :
    IsUniversallyLeftAdjointable (deRhamMap (prodSnd X Z)) := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have hK {Y : ClassicalPrestack k} (F F' : Y.toBasedCategory ⥤ᵇ (ofFunctor G).toBasedCategory) :
      F = F' := ext_of_valueAt fun _ => Subsingleton.elim _ _
  let r (Y : ClassicalPrestack k) : Y.toBasedCategory ⥤ᵇ (ofFunctor G).toBasedCategory :=
    toFunctor (fun y => g (Y.p.obj y)) fun _ => Subsingleton.elim _ _
  have : IsIso (ofFunctor G).pointsProjection := ⟨pointsMap (r (base k)),
    congrArg ClassicalPrestack.pointsMap
      (hK ((ofFunctor G).toFinal.comp (r (base k))) (BasedFunctor.id _)),
    pointsMap_pointsProjection _⟩
  have hl : SSet.leftFibrations (pointsMap q) :=
    (MorphismProperty.cancel_right_of_respectsIso SSet.leftHornInclusions.rlp _
      (ofFunctor G).pointsProjection).1
      ((pointsMap_pointsProjection q).symm ▸ leftFibrations_pointsProjection _)
  have s := LanglandsTheory.isPullback_pointsMap_prod X Z
  rw [← pointsMap_pointsProjection q, ← pointsMap_pointsProjection (r Z),
    ← Category.comp_id (pointsMap (prodSnd _ Z))] at s
  have w := hK ((prodFst X Z).comp q) ((prodSnd X Z).comp (r Z))
  have t : IsPullback (pointsMap (r Z)) (𝟙 _) (ofFunctor G).pointsProjection
      (pointsMap (r Z) ≫ (ofFunctor G).pointsProjection) :=
    IsPullback.of_vert_isIso ⟨(Category.id_comp _).symm⟩
  have w' : pointsMap (prodFst X Z) ≫ pointsMap q = pointsMap (prodSnd X Z) ≫ pointsMap (r Z) :=
    congrArg ClassicalPrestack.pointsMap w
  exact hq.of_isPullback (leftFibrations_points_deRhamMap _ hl) (isPullback_points_deRhamMap
    (s.of_bot w' t) ((LanglandsTheory.deRhamMap_comp_eq _ _).trans ((congrArg deRhamMap w).trans
      (LanglandsTheory.deRhamMap_comp_eq _ _).symm)))

/-- **Products with a proper scheme** have direct images. -/
theorem isUniversallyLeftAdjointable_prodSnd_of_isProper {Q : Over (Spec (CommRingCat.of k))}
    [IsProper Q.hom] (Z : ClassicalPrestack k) : IsUniversallyLeftAdjointable (deRhamMap
      (prodSnd (ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj Q)) Z)) := by
  let E : Over (Spec (CommRingCat.of k)) := Over.mk (𝟙 _)
  let f : Q ⟶ E := Over.homMk Q.hom (Category.comp_id _)
  have : IsProper f.left := ‹IsProper Q.hom›
  have (R : CommAlgCat.{u} k) :
      Subsingleton (((Scheme.schemePoints (CommRingCat.of k)).obj E).obj R) :=
    ⟨fun a b => Over.mkIdTerminal.hom_ext a b⟩
  exact isUniversallyLeftAdjointable_prodSnd_of_subsingleton (fun R => Over.mkIdTerminal.from _)
    (LanglandsTheory.isUniversallyLeftAdjointable_schemeDeRham_of_isProper f
      ⟨inferInstanceAs (IsSeparated (𝟙 _)), inferInstanceAs (LocallyOfFiniteType (𝟙 _)),
        inferInstanceAs (QuasiCompact (𝟙 _))⟩) Z

end SatakeTheory.MainEquivalence
