import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.GeneratingMap

/-!
# Free crystals along étale maps

Along a formally étale map of algebras the differential operators of the target are the operators
from the source to the target.  So the inverse image of the crystal of the free module of rank one
over the operators is the crystal of the free module.

## Main results

* `DerivedGeometry.bijective_toSpanSingleton_transferUnit`: the operators of the target.
* `SatakeTheory.Transforms.nonempty_pull_freeCrystal`: inverse images of free crystals.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsSpectral
  SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
open DerivedCategory (freeObject singleFunctor)
open DerivedGeometry.SmoothCrystals
open InfinityCat.Operators (underlyingToColoursIso)

/-- **Along a formally étale map** the operators of the target are the transfer module. -/
theorem DerivedGeometry.bijective_toSpanSingleton_transferUnit (k A B : Type u) [CommRing k]
    [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [Algebra.FormallyEtale A B] : Function.Bijective (LinearMap.toSpanSingleton
      (differentialOperators k B) (transferOperators k A B) (transferUnit k A B)) := by
  have h := restrictOperator_bijOn_operators (k := k) (R := A) (S := B) (N := B)
  refine ⟨fun P Q hPQ => Subtype.ext (h.injOn ((mem_operators k B B).2 P.2)
    ((mem_operators k B B).2 Q.2) (congrArg Subtype.val hPQ)), fun t => ?_⟩
  obtain ⟨P, hP, hPt⟩ := h.surjOn ((mem_operators k A B).2 t.2)
  exact ⟨⟨P, (mem_operators k B B).1 hP⟩, Subtype.ext hPt⟩

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Along an étale map** the inverse image of the free crystal is free. -/
theorem nonempty_pull_freeCrystal {A A' : CommAlgCat.{u} k} [Algebra.Smooth k A]
    [Algebra.Smooth k A'] {φ : A ⟶ A'} (hφ : φ.hom.toRingHom.Etale) :
    Nonempty ((Crystals.pull (affineMap φ)).obj (freeCrystal A) ≅ freeCrystal A') := by
  let := φ.hom.toRingHom.toAlgebra
  have : IsScalarTower k A A' := .of_algebraMap_eq fun c => (φ.hom.commutes c).symm
  have : Algebra.Etale A A' := hφ
  obtain ⟨G, -, -, -, e, -, hG⟩ := exists_derivedInverseImage (k := k) A A'
  obtain ⟨a⟩ := (isInverseImageAlong_derivedPullback φ.hom).nonempty_iso hG.isInverseImageAlong
  let i : freeObject (differentialOperators k A') ≅ transferObject k A A' :=
    (singleFunctor _ 0).mapIso (LinearEquiv.ofBijective _
      (bijective_toSpanSingleton_transferUnit k A A')).toModuleIso
  exact ⟨(underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback
    (deRhamMap (affineMap φ)))).app _ ≪≫ (Crystals.ofStable _).mapIso
      ((derivedPullbackCompCrystal φ.hom).symm.app _ ≪≫
        (crystal k A').mapIso (a.app _ ≪≫ e ≪≫ i.symm))⟩

end SatakeTheory.Transforms

end
