/-
Change of coefficients from the integers to the rationals on Mathlib's singular homology.
-/
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.SingularHomology.RationalRank

/-!
# Rational singular homology as a localisation of integral singular homology

For a space `X` in `Type` this file transports the change of coefficients
`H_k(X; ℤ) → H_k(X; ℚ)` of the homology of the singular chain complexes
(`AlgebraicTopology.homologyIntToRat`, a localisation at the nonzero integers) to Mathlib's
singular homology with coefficient modules `ℤ` and `ℚ`.

## Main definitions

* `AlgebraicTopology.singularHomologyEquivB X k R`: Mathlib's singular homology with
  coefficients in the module `R` is the homology of the singular chain complex with
  coefficients in the ring `R`.
* `AlgebraicTopology.singularHomologyIntToRat X k`: the change of coefficients
  `H_k(X; ℤ) → H_k(X; ℚ)`.

## Main results

* `AlgebraicTopology.singularHomologyIntToRat_map`: the change of coefficients commutes with
  the maps induced by continuous maps.
* `AlgebraicTopology.exists_int_smul_eq_singularHomologyIntToRat`: every rational class has a
  nonzero integral multiple that comes from an integral class.
* `AlgebraicTopology.exists_int_smul_eq_zero_of_singularHomologyIntToRat_eq_zero`: an integral
  class that vanishes rationally is a torsion class.
-/

open CategoryTheory

namespace AlgebraicTopology

variable (X : Type) [TopologicalSpace X] {Y : Type} [TopologicalSpace Y] (k : ℕ)

variable {X} in
/-- The change of coefficients from the integers to the rationals commutes with the maps induced
on homology by continuous maps. -/
theorem homologyIntToRat_homologyMap (f : C(X, Y)) (z : (singularChainComplexB ℤ X).homology k) :
    homologyIntToRat Y k ((HomologicalComplex.homologyMap (singularChainMap ℤ f) k).hom z) =
      (HomologicalComplex.homologyMap (singularChainMap ℚ f) k).hom (homologyIntToRat X k z) := by
  obtain ⟨x, hx, rfl⟩ := exists_cycleClass ℤ k z
  have hx' : IsCycle ℚ (singularChainComplexB ℚ X) k
      (singularChainComplexB.changeCoeff (Int.castRingHom ℚ) X k x) :=
    hx.map_addMonoidHom _ (fun _ x => singularChainComplexB.changeCoeff_d (Int.castRingHom ℚ) x)
  rw [homologyMap_cycleClass ℤ _ k x hx, homologyIntToRat_cycleClass _ (isCycle_map ℤ _ k x hx),
    homologyIntToRat_cycleClass x hx, homologyMap_cycleClass ℚ _ k _ hx',
    singularChainComplexB.changeCoeff_map]

/-- The identification of Mathlib's singular homology with coefficients in the ring `R` with
the homology of the singular chain complex with coefficients in `R`. -/
noncomputable def singularHomologyEquivB (R : Type) [CommRing R] :
    (((singularHomologyFunctor (ModuleCat.{0} R) k).obj (ModuleCat.of R R)).obj (TopCat.of X))
      ≃ₗ[R] (singularChainComplexB R X).homology k :=
  singularHomologyLinearEquivOfCoefficients
    (A := ModuleCat.of R R) (B := ModuleCat.of R (ULift.{0} R)) ULift.moduleEquiv.symm k X

variable {X} in
/-- The identification with the homology of the singular chain complex commutes with the maps
induced by continuous maps. -/
theorem singularHomologyEquivB_map (R : Type) [CommRing R] (f : C(X, Y))
    (z : ((singularHomologyFunctor (ModuleCat.{0} R) k).obj (ModuleCat.of R R)).obj (TopCat.of X)) :
    singularHomologyEquivB Y k R ((((singularHomologyFunctor (ModuleCat.{0} R) k).obj
        (ModuleCat.of R R)).map (TopCat.ofHom f)).hom z) =
      (HomologicalComplex.homologyMap (singularChainMap R f) k).hom
        (singularHomologyEquivB X k R z) := by
  have hnat := ((singularHomologyFunctor (ModuleCat.{0} R) k).map
    (ULift.moduleEquiv (R := R) (M := R)).symm.toModuleIso.hom).naturality (TopCat.ofHom f)
  exact congrArg (fun g => g.hom z) hnat

/-- **Change of coefficients from the integers to the rationals** on Mathlib's singular
homology, as a homomorphism of abelian groups `H_k(X; ℤ) → H_k(X; ℚ)`. -/
noncomputable def singularHomologyIntToRat :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) →+
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of X)) :=
  (singularHomologyEquivB X k ℚ).symm.toAddEquiv.toAddMonoidHom.comp
    ((homologyIntToRat X k).toAddMonoidHom.comp
      (singularHomologyEquivB X k ℤ).toAddEquiv.toAddMonoidHom)

variable {X k} in
/-- The change of coefficients in terms of the homology of the singular chain complexes. -/
theorem singularHomologyEquivB_singularHomologyIntToRat
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) :
    singularHomologyEquivB X k ℚ (singularHomologyIntToRat X k z) =
      homologyIntToRat X k (singularHomologyEquivB X k ℤ z) :=
  (singularHomologyEquivB X k ℚ).apply_symm_apply _

variable {X} in
/-- The change of coefficients from the integers to the rationals commutes with the maps induced
by continuous maps. -/
theorem singularHomologyIntToRat_map (f : C(X, Y))
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) :
    singularHomologyIntToRat Y k ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom f)).hom z) =
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)).map
        (TopCat.ofHom f)).hom (singularHomologyIntToRat X k z) := by
  apply (singularHomologyEquivB Y k ℚ).injective
  rw [singularHomologyEquivB_singularHomologyIntToRat, singularHomologyEquivB_map,
    singularHomologyEquivB_map, singularHomologyEquivB_singularHomologyIntToRat,
    homologyIntToRat_homologyMap]

variable {X k} in
/-- Every rational homology class has a nonzero integral multiple that comes from an integral
homology class. -/
theorem exists_int_smul_eq_singularHomologyIntToRat
    (v : ((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of X)) :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ z, (n : ℚ) • v = singularHomologyIntToRat X k z := by
  have hloc := isLocalizedModule_homologyIntToRat X k
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalizedModule.surj (nonZeroDivisors ℤ) (homologyIntToRat X k)
    (singularHomologyEquivB X k ℚ v)
  refine ⟨s, nonZeroDivisors.ne_zero s.2, (singularHomologyEquivB X k ℤ).symm a, ?_⟩
  apply (singularHomologyEquivB X k ℚ).injective
  rw [singularHomologyEquivB_singularHomologyIntToRat, LinearEquiv.apply_symm_apply, map_smul,
    Int.cast_smul_eq_zsmul]
  exact hs

variable {X k} in
/-- An integral homology class that vanishes rationally is killed by a nonzero integer. -/
theorem exists_int_smul_eq_zero_of_singularHomologyIntToRat_eq_zero
    {z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)}
    (hz : singularHomologyIntToRat X k z = 0) : ∃ n : ℤ, n ≠ 0 ∧ n • z = 0 := by
  have hloc := isLocalizedModule_homologyIntToRat X k
  have h1 : homologyIntToRat X k (singularHomologyEquivB X k ℤ z) = 0 := by
    rw [← singularHomologyEquivB_singularHomologyIntToRat, hz, map_zero]
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ)
    (homologyIntToRat X k)).mp h1
  refine ⟨s, nonZeroDivisors.ne_zero s.2, (singularHomologyEquivB X k ℤ).injective ?_⟩
  rw [map_zsmul, map_zero]
  exact (int_smul_eq_zsmul ((singularChainComplexB ℤ X).homology k).isModule (s : ℤ) _).symm.trans
    hs

end AlgebraicTopology
