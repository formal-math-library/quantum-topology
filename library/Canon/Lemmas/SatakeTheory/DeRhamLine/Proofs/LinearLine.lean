import Canon.Lemmas.SatakeTheory.DeRhamLine.LinearEquivalence
import Canon.Lemmas.SatakeTheory.DeRhamLine.Proofs.ForgetConnection
import Canon.Lemmas.SatakeTheory.DeRhamLine.Proofs.LineLocalisation
import Canon.Lemmas.SatakeTheory.DeRhamLine.StructureSheafUnit

/-!
# Weyl modules as D-modules on the line

The derived infinity-category of modules over the Weyl algebra is that of D-modules on the line,
linearly over the ground field and compatibly with the forgetful functor and the structure sheaf.

## Main results

* `SatakeTheory.DeRhamLine.exists_linearEquivalence`
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.DeRhamLine
  DerivedGeometry.Prestack CobordismGeneral.Localisation

namespace SatakeTheory.DeRhamLine

/-- **D-modules on the line are the derived infinity-category of Weyl modules**, linearly over the
ground field and compatibly with the forgetful functor and the structure sheaf. -/
theorem exists_linearEquivalence {k : Type u} [Field k] [CharZero k]
    {q : linePrestack k ⟶ deRham (linePrestack k)} (hq : IsToDeRham (Y := linePrestack k) q) :
    ∃ E : derivedInfinityCategory (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ⟶ DMod (linePrestack k),
      InfinityCat.IsEquivalence E ∧ IsGroundLinear E ∧ IsForgetfulFunctor (E ≫ lineForget q) ∧
        ∀ (M : (IsFibrantComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1)))).FullSubcategory)
          (f : (HomologicalComplex.single _ (ComplexShape.down ℤ) 0).obj
            (AffineDModule.structureSheaf k (Fin 1)) ⟶ M.obj),
          QuasiIso f → ∃ h, SymmetricMonoidalInfinityCategory.IsUnitObject
            ⟨_, qcohProj (deRham (linePrestack k)), h⟩
            ((derivedOfFibrant _ ≫ E).app _ (ComposableArrows.mk₀ M)) := by
  obtain ⟨hY, hpt, hline⟩ := deRham_line_equiv_weylModules_proved k
  obtain ⟨q₀, hq₀⟩ := (hY _).1
  obtain ⟨V, Λ, L, E, π, -, hV, hΛ, hΛl, hf, ⟨-, hVπ⟩, hL, hLs, hE, hEL, h, hu⟩ :=
    hline q₀ q hq₀ hq
  have hEL' : AreNaturallyEquivalent
      (derivedOfFibrant (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ≫ E)
      (nerveMap (IsFibrantComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1)))).ι ≫ L) :=
    AreNaturallyEquivalentOver.of_comp_fibre_ι (by simpa only [Category.assoc] using hEL)
  have := hL.1
  exact ⟨E, hE, isGroundLinear_of_connections (hpt q₀ hq₀) hV hΛ hΛl hVπ hL hLs hEL,
    isForgetfulFunctor_comp_lineForget hf hL hLs hEL', fun M f hfM =>
      ⟨h, isUnitObject_of_quasiIso (C := ⟨_, qcohProj (deRham (linePrestack k)), h⟩)
        (fun K M f hf => (isLocalizationAt_mem_of_isLocalization hL).1 (ComposableArrows.mk₁ f) hf)
        hEL' hu M f hfM⟩⟩

end SatakeTheory.DeRhamLine
