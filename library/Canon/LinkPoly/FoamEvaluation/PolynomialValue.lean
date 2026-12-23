/-
The evaluation of closed foams as a symmetric polynomial.
-/
import Canon.LinkPoly.FoamEvaluation.Evaluation
import Canon.Lemmas.LinkPoly.FoamEvaluation.Assembly
import Canon.Lemmas.LinkPoly.FoamEvaluation.KempeSign
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# The evaluation as a symmetric polynomial

The evaluation of a closed decorated foam is a symmetric polynomial with integer coefficients.
Over a commutative ring `k` it gives a symmetric polynomial with coefficients in `k`.

## Main definitions

* `GlFoam.SymPoly`: the ring of symmetric polynomials in `N` variables over `k`.
* `GlFoam.DecoratedFoam.polynomialValue`: the evaluation in this ring.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

/-- The ring of symmetric polynomials in `N` variables over `k`. -/
abbrev SymPoly (N : ℕ) (k : Type) [CommRing k] : Type :=
  MvPolynomial.symmetricSubalgebra (Fin N) k

namespace DecoratedFoam

variable {α : Type} [DecidableEq α] (F : DecoratedFoam α) (N : ℕ)

/-- The evaluation of a closed foam is a symmetric polynomial with integer coefficients. -/
theorem exists_integralValue (hF : F.toFoam.IsClosed) :
    ∃ p : SymPoly N ℤ, algebraMap (MvPolynomial (Fin N) ℤ)
      (FractionRing (MvPolynomial (Fin N) ℤ)) p.1 = F.evaluation N := by
  obtain ⟨p, hp, he⟩ := F.exists_isSymmetric_of_kempeSign hF N
    fun _ _ hab hside _ _ hA => Colouring.even_sign_kempe hF hab hside hA
  exact ⟨⟨p, hp⟩, he⟩

open Classical in
/-- The evaluation of a closed decorated foam as the symmetric polynomial
with integer coefficients that it is, and `0` for a foam that is not closed. -/
noncomputable def integralValue : SymPoly N ℤ :=
  if hF : F.toFoam.IsClosed then (F.exists_integralValue N hF).choose else 0

/-- The evaluation of a closed decorated foam as a symmetric polynomial with coefficients in a
commutative ring `k`: the image of the integral one, which is the evaluation.

See more: robert-wagner-closed-formula-evaluation p.24
See more: robert-wagner-closed-formula-evaluation p.26
Convention: a foam that is not closed gets `0`, and on a closed foam the polynomial is the one that exists by Proposition 2, proved beforehand. -/
noncomputable def polynomialValue (k : Type) [CommRing k] : SymPoly N k :=
  ⟨MvPolynomial.map (Int.castRingHom k) (F.integralValue N).1, fun e => by
    rw [← MvPolynomial.map_rename]
    exact congrArg _ ((F.integralValue N).2 e)⟩

/-- The symmetric polynomial of a closed foam is its evaluation. -/
theorem algebraMap_integralValue (hF : F.toFoam.IsClosed) :
    algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
      (F.integralValue N).1 = F.evaluation N := by
  rw [integralValue, dif_pos hF]
  exact (F.exists_integralValue N hF).choose_spec

/-- The symmetric polynomial is the only one that is the evaluation. -/
theorem integralValue_eq (hF : F.toFoam.IsClosed) (p : SymPoly N ℤ)
    (h : algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ)) p.1 =
      F.evaluation N) : F.integralValue N = p :=
  Subtype.ext (IsFractionRing.injective _ _ ((F.algebraMap_integralValue N hF).trans h.symm))

end DecoratedFoam

end GlFoam
