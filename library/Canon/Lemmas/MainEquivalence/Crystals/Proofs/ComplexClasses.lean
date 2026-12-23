import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ShiftedUnits
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.CoverInvariants

/-!
# The classes of the crystals of complexes

A complex of modules over the differential operators of a smooth algebra gives a crystal on the
spectrum of the algebra, and so the class of a sheaf.

## Main definition and results

* `SatakeTheory.MainEquivalence.complexClass`: the class of a complex.
* `SatakeTheory.MainEquivalence.toSkeleton_eq_complexClass`: sheaves on the points of the algebra.
* `SatakeTheory.MainEquivalence.complexClass_shift`: shifts.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite LanglandsSpectral
open DerivedGeometry (Prestack differentialOperators)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (SheafClasses pullbackClass sheafClass schemeDeRham)
open SatakeTheory.CoarseFunctor.Joint (moduleCrystal nonempty_moduleCrystal_shift_iso)
open SatakeTheory.Tori (toSkeleton_colourPullback)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {S : CommAlgCat.{u} k} [Algebra.Smooth k S]

/-- The class of the crystal of a complex. -/
abbrev complexClass (K : DerivedCategory (ModuleCat.{u} (differentialOperators k S))) :
    SheafClasses ((schemeDeRham k).obj ((algSpec (.of k)).obj (op S))) :=
  sheafClass ((moduleCrystal k S).obj K).as.as

/-- Isomorphic complexes have the same class. -/
theorem complexClass_eq_of_iso {K K' : DerivedCategory (ModuleCat.{u} (differentialOperators k S))}
    (i : K ≅ K') : complexClass K = complexClass K' :=
  Prestack.sheafClass_eq_iff.2 ⟨(moduleCrystal k S).mapIso i⟩

/-- The class of a sheaf on the points of an algebra is that of its complex. -/
theorem toSkeleton_eq_complexClass (K : sheafColours (affineBase S).deRham) :
    toSkeleton K = pullbackClass (deRhamMap (toSpec S))
      (complexClass ((colourComplex (basePoint S)).obj K)) := by
  obtain ⟨i⟩ := nonempty_iso_colourPullback_moduleCrystal K
  have h : pointsToScheme (𝟙 ((algSpec (.of k)).obj (op S))) = deRhamMap (toSpec S) :=
    (congrArg (deRhamMap (toSpec S) ≫ ·) ((schemeDeRham k).map_id _)).trans (Category.comp_id _)
  exact (toSkeleton_eq_toSkeleton_iff.2 ⟨i⟩).trans
    ((toSkeleton_colourPullback _ _).trans (congrArg (fun f => pullbackClass f _) h))

/-- The class of a shift. -/
theorem complexClass_shift (K : DerivedCategory (ModuleCat.{u} (differentialOperators k S)))
    (n : ℤ) : complexClass (K⟦n⟧) =
      complexClass K * pullbackClass (Prestack.toPoint _) (shiftClass k n) := by
  obtain ⟨i⟩ := nonempty_moduleCrystal_shift_iso k S K n
  exact (Prestack.sheafClass_eq_iff.2 ⟨i⟩).trans (sheafClass_shift _ n)

end SatakeTheory.MainEquivalence

end
