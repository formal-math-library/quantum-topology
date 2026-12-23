import Canon.Lemmas.NilHecke.StaircaseMorita
import Canon.Lemmas.NilHecke.BlockStaircase
import Canon.Lemmas.PDG.UnitsModule

/-!
# The polynomial module of the presented nilHecke algebra

The polynomial representation of `NilHeckeAlgebra R n` is the module of the matrix units of the
staircase span, the multipliers being the symmetric polynomials
(`NilHeckeAlgebra.isUnitsModule_polynomialRep`).
-/

noncomputable section

open Module TensorProduct

namespace MvPolynomial

variable (R : Type*) [CommRing R] (n : ℕ)

/-- The exponent zero is a staircase exponent. -/
theorem zero_mem_staircase : (0 : Fin (n + 1) →₀ ℕ) ∈ staircase n := fun _ => Nat.zero_le _

/-- The basis of the staircase span consists of the staircase monomials. -/
theorem coe_basisRestrictSupport_staircase (i : staircase n) :
    (basisRestrictSupport R (staircase n) i : MvPolynomial (Fin (n + 1)) R) =
      monomial (i : Fin (n + 1) →₀ ℕ) 1 := by
  classical
  have h : basisRestrictSupport R (staircase n) i =
      ⟨monomial (i : Fin (n + 1) →₀ ℕ) 1,
        (monomial_mem_restrictSupport (R := R)).mpr (Or.inl i.2)⟩ := by
    refine (basisRestrictSupport R (staircase n)).repr.injective (Finsupp.ext fun j => ?_)
    rw [Basis.repr_self]
    change _ = coeff (j : Fin (n + 1) →₀ ℕ) (monomial (i : Fin (n + 1) →₀ ℕ) (1 : R))
    rw [coeff_monomial, Finsupp.single_apply]
    simp [Subtype.ext_iff]
  rw [h]

end MvPolynomial

namespace NilHeckeAlgebra

open MvPolynomial

variable {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}

/-- The symmetric polynomials, as central elements of the nilHecke algebra. -/
def symmetricMultipliers (R : Type*) [CommRing R] (n : ℕ) :
    Submodule R (NilHeckeAlgebra R n) :=
  (symmetricSubalgebra (Fin (n + 1)) R).toSubmodule.map (polynomialInclusion R n).toLinearMap

/-- The polynomial representation is the module of the matrix units of the staircase span. -/
theorem isUnitsModule_polynomialRep
    {Φ : Module.End R (restrictSupport R (staircase n)) →ₐ[R] NilHeckeAlgebra R n}
    (hΦ : ∀ φ, polynomialRep R n (Φ φ) = staircaseExtension R n φ) {ι : Type*}
    (b : Basis ι R (restrictSupport R (staircase n))) {i₀ : ι}
    (h1 : (b i₀ : MvPolynomial (Fin (n + 1)) R) = 1) :
    PComplex.IsUnitsModule (polynomialRep R n) Φ b i₀
      (restrictSupport R (staircase n)).subtype (symmetricMultipliers R n) where
  equivariant e w := by rw [hΦ]; exact (staircaseExtension_apply n e w).symm
  generated x := ⟨polynomialInclusion R n x, by
    rw [polynomialRep_polynomialInclusion, LinearMap.mulLeft_apply, Submodule.subtype_apply, h1,
      mul_one]⟩
  faithful := polynomialRep_injective R n
  central c hc a := by
    obtain ⟨s, hs, rfl⟩ := hc
    refine polynomialRep_injective R n (LinearMap.ext fun P => ?_)
    have ha : polynomialRep R n a ∈ operatorAlgebra R n := by
      rw [← range_polynomialRep]
      exact ⟨a, rfl⟩
    simp only [AlgHom.toLinearMap_apply, map_mul, Module.End.mul_apply,
      polynomialRep_polynomialInclusion, LinearMap.mulLeft_apply]
    exact (apply_symmetric_mul_of_mem ha hs P).symm
  rankOne x := by
    obtain ⟨s, hs, hx⟩ := exists_symmetric_rankOne b i₀ x
    refine ⟨polynomialInclusion R n s, ⟨s, hs, rfl⟩, ?_⟩
    rw [hΦ, hx, polynomialRep_polynomialInclusion, LinearMap.mulLeft_apply, Submodule.subtype_apply]

end NilHeckeAlgebra
