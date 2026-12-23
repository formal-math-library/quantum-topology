/-
Localisations of regular local rings.
-/
import Canon.Lemmas.RingTheory.RegularLocal.GlobalDimension
import Canon.Lemmas.RingTheory.RegularLocal.SerreCriterion

/-!
# Localisations of regular local rings are regular

The residue field of a prime `p` is a localisation of `R ⧸ p`, so it has finite projective dimension
over the localisation of `R` at `p`, and Serre's criterion applies.

* `IsRegularLocalRing.isRegularRing`: a regular local ring is a regular ring.
-/

open IsLocalRing

/-- **Localisations of a regular local ring** are regular. -/
theorem IsRegularLocalRing.isRegularRing (R : Type*) [CommRing R] [IsRegularLocalRing R] :
    IsRegularRing R := by
  refine isRegularRing_iff.2 fun p _ => ?_
  let L := Localization.AtPrime p
  let n := (maximalIdeal R).spanFinrank
  let M := ModuleCat.of R (R ⧸ p)
  have h : CategoryTheory.HasProjectiveDimensionLE M n :=
    (IsRegularLocalRing.syzygiesFree R (R ⧸ p)).hasProjectiveDimensionLE
  have h' := M.localizedModule_hasProjectiveDimensionLE n p.primeCompl
  have := M.localizedModule_isLocalizedModule p.primeCompl
  have hp : Submodule.localized' L p.primeCompl (Algebra.linearMap R L) p = maximalIdeal L :=
    (Ideal.localized'_eq_map L p.primeCompl p).trans Localization.AtPrime.map_eq_maximalIdeal
  let e : M.localizedModule p.primeCompl ≃ₗ[L] ResidueField L :=
    (LinearEquiv.extendScalarsOfIsLocalization p.primeCompl L
      (IsLocalizedModule.linearEquiv p.primeCompl (M.localizedModuleMkLinearMap p.primeCompl)
        (Submodule.toLocalizedQuotient' L p.primeCompl (Algebra.linearMap R L) p))).trans
      (Submodule.quotEquivOfEq _ _ hp)
  exact of_hasProjectiveDimensionLE_residueField L n
    (CategoryTheory.hasProjectiveDimensionLT_of_iso e.toModuleIso (n + 1))
