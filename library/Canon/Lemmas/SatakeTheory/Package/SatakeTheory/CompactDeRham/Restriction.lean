import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Weight.ClauseHolonomic

/-!
# Compactly supported de Rham cohomology of holonomic modules on a proper variety

On a smooth proper variety over an algebraically closed field of characteristic zero, Poincaré
duality holds for holonomic modules.  So restriction from de Rham cohomology to the compactly
supported cohomology of the whole variety is bijective for them, and for a piece `Z` of a closed
`Z'` with closed rest the classes of `Z'` that vanish on the rest are those extended from `Z`.

## Main results

* `SatakeTheory.bijective_deRhamRestriction_univ`
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
  DerivedCategory

noncomputable section

namespace SatakePackage.SatakeTheory

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom] [IsProper X.hom]

/-- **`H^e = H_c^e` on a proper variety**, for holonomic modules. -/
theorem bijective_deRhamRestriction_univ
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsHolonomicDModule M)
    {Z : Set X.left} (hZ : IsClosed Z) (hZu : Z = Set.univ) (e : ℤ) :
    Function.Bijective ((deRhamRestriction X hZ e).app M).hom := by
  let _ := fun Y : Over (Spec (CommRingCat.of k)) =>
    HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf Y))
  choose Φ h₁ h₂ using LanglandsSatake.hasNatDuality_structureModuleOfDim X
  exact LanglandsStatement.bijective_deRhamRestriction_univ X (holonomicComplexes X)
    (LanglandsSatake.holonomicComplexes_shift_structureModuleOfDim X) Φ h₁ h₂ M
    (fun a => (holonomicComplexes X).le_shift a _ (holonomicComplexes_single hM)) hZ hZu e

end SatakePackage.SatakeTheory

end
