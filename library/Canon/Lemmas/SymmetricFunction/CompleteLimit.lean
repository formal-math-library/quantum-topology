/-
The polynomials in the complete functions as symmetric functions.
-/
import Canon.Lemmas.FurtherTheory.SymmetricFunctionRing.Fundamental
import Canon.Lemmas.SymmetricFunction.PowerSumPlethysm

/-!
# Complete functions in the limit of the rings of symmetric polynomials

`SymmetricFunction.complete` takes the complete functions `h₁, h₂, …` as variables of a polynomial
ring. Macdonald defines them in the limit of the rings of symmetric polynomials, by the sums of all
monomials of one degree. Here the two are compared.

## Main results

* `SymmetricFunction.existsUnique_algEquiv_ring`: the polynomials in `h₁, h₂, …` are the symmetric
  functions, in one way only.
-/

namespace SymmetricFunction

open MvPolynomial FurtherTheory.SymmetricLimit

/-- **The polynomials in the complete functions are the symmetric functions.** There is exactly one
isomorphism with the limit of the rings of symmetric polynomials that takes `h_k` to the function
whose value in any number `N` of variables is the sum of all monomials of degree `k`. -/
theorem existsUnique_algEquiv_ring (R : Type*) [CommRing R] :
    ∃! e : MvPolynomial ℕ R ≃ₐ[R] SymmetricFunctionRing R,
      ∀ k N : ℕ, SymmetricFunctionRing.proj N (e (complete R k)) = hsymm (Fin N) R k := by
  have h (m : ℕ) : SymmetricFunctionRing.ofComplete R (X m) =
      SymmetricFunctionRing.complete R (m + 1) := by
    rw [SymmetricFunctionRing.ofComplete, aeval_X]
  refine ⟨AlgEquiv.ofBijective _ (bijective_ofComplete R), fun k N => ?_, fun e he => ?_⟩
  · rw [AlgEquiv.ofBijective_apply]
    cases k with
    | zero => rw [complete_zero, map_one, map_one, hsymm_zero]
    | succ k => rw [complete_succ, h, proj_complete]
  · refine AlgEquiv.coe_toAlgHom_injective (MvPolynomial.algHom_ext fun m => ext_proj fun N => ?_)
    have hm := he (m + 1) N
    rw [complete_succ] at hm
    exact hm.trans (congrArg (SymmetricFunctionRing.proj N) (h m)).symm

end SymmetricFunction
