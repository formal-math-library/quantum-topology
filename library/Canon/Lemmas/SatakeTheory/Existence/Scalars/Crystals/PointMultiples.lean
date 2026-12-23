import Canon.Lemmas.SatakeTheory.Existence.Scalars.Crystals.ScaledEdges
import Canon.Lemmas.SatakeTheory.Existence.Scalars.Crystals.SectionMultiples
import Canon.Lemmas.SatakeTheory.SmoothCrystalsLight.Descent.PointTuples

/-!
# Multiples of complexes of D-modules at points

The modules of a complex of D-modules at the points of a smooth scheme are functorial in the point
and in the complex.  A multiple of the identity of the complex gives this multiple of the identity
of the modules.

## Main results

* `SatakeTheory.crystalModel_map_smul`: the modules at a point of a multiple.
* `SatakeTheory.crystalFamily_eq`: the family of crystals comes from these modules.
-/

universe u

open AlgebraicGeometry CategoryTheory Opposite InfinityCat DerivedGeometry
open DerivedGeometry.SmoothCrystals (CrystalPoint)

noncomputable section

namespace SatakeTheory

/-- Families of global sections are families of functors. -/
theorem nerveProdMap_affineFamily {k : Type u} [Field k] [CharZero k] {A D : Type (u + 1)}
    [Category.{u} A] [Category.{u} D] (G : A × D ⥤ Scheme.KFlatTuple (qcsSchemes k))
    (b : A × D ⥤ CommAlgCat.{u} k × FinPtd.{u + 1})
    (h : G ⋙ Scheme.KFlatTuple.proj = b ⋙ (affineSchemes k).prod (𝟭 FinPtd.{u + 1})) :
    nerveProdMap A D ≫ affineFamily G b h =
      familyOfFunctor (affineModel G b h ⋙ tupleConstantForms k) := by
  rw [affineFamily, SemifreeTuples.toFamily]
  exact congrArg (nerveProdMap A D ≫ ·) (Category.assoc _ _ _).symm

open SmoothCrystalsLight SmoothCrystalsLight.ReductionPoint

variable {k : Type u} [Field k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  [∀ X : P.FullSubcategory, Smooth X.obj.hom] [∀ X : P.FullSubcategory, IsSeparated X.obj.hom]
  (X : P.FullSubcategory) (z : ReductionPoint X.obj)
  (K : (isKFlatDModuleComplex X.obj).FullSubcategory) (c : k)

/-- Inverse images at a point of a multiple. -/
theorem crystalTuple_map_smul [Algebra ℚ k] :
    (crystalTuple X).map (((𝟙 z, ObjectProperty.homMk (c • 𝟙 K.obj)) :
      (⟨z, K⟩ : ReductionPoint X.obj × _) ⟶ ⟨z, K⟩)) =
        tupleMultiple ((crystalTuple X).obj ⟨z, K⟩) c := by
  refine crystalTuples_map_eq ?_ ?_
  · exact congrArg (fun f => f.unop.hom) ((affineSchemes k).map_id _)
  · exact scalarMap_eq_tupleMultiple X K c

/-- **The modules at a point of a multiple.** -/
theorem crystalModel_map_smul [CharZero k] :
    (affineModel (crystalTuple X) (crystalBase X) (crystalTuple_proj X) ⋙ tupleConstantForms k).map
        ((𝟙 z, ObjectProperty.homMk (c • 𝟙 K.obj)) :
          (⟨z, K⟩ : ReductionPoint X.obj × _) ⟶ ⟨z, K⟩) = scaleHom _ fun _ => c :=
  affineModel_map_eq_scaleTuple _ (crystalTuple_map_smul X z K c)

/-- The family of modules of complexes at points is that of a functor. -/
theorem crystalFamily_eq [CharZero k] :
    nerveProdMap _ _ ≫ crystalFamily X = familyOfFunctor
      (affineModel (crystalTuple X) (crystalBase X) (crystalTuple_proj X) ⋙
        tupleConstantForms k) :=
  nerveProdMap_affineFamily _ _ _

end SatakeTheory
