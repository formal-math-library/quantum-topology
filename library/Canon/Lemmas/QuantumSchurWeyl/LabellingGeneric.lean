/-
Seminormal Specht modules at the indeterminate and at one.
-/
import Canon.Braid.Perm
import Canon.Lemmas.QuantumSchurWeyl.LabellingSymmetric
import Canon.Lemmas.QuantumSchurWeyl.LabellingTrace
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# The parameters that fix the labels

The indeterminate of `ℚ(X)` and the number `1` are generic parameters, and at `1` the traces of
the seminormal Specht modules are the characters of the Specht modules of the symmetric group.
-/

namespace HeckeAlgebraB

open Seminormal

variable {n : ℕ}

/-- The indeterminate of `ℚ(X)` has a generic square. -/
theorem isGeneric_ratFuncX_sq :
    IsGeneric (((Units.mk0 RatFunc.X RatFunc.X_ne_zero : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
      ((Units.mk0 RatFunc.X RatFunc.X_ne_zero : (RatFunc ℚ)ˣ) : RatFunc ℚ)) := by
  refine (isGeneric_iff_admissible (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero *
    Units.mk0 RatFunc.X RatFunc.X_ne_zero)).2 (ContentRep.admissible_of_pow_ne_one _
      fun j hj h => ?_)
  change ((RatFunc.X : RatFunc ℚ) * RatFunc.X) ^ j = 1 at h
  rw [← sq, ← pow_mul, ← RatFunc.algebraMap_X, ← map_pow,
    map_eq_one_iff _ (RatFunc.algebraMap_injective ℚ)] at h
  have h2 := congrArg Polynomial.natDegree h
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at h2
  omega

/-- At `v = 1` the traces of the products of generators on the Specht representation of a
diagram are the values of the character of the span of the polytabloids. -/
theorem trace_spechtRep_one (hv : IsGeneric (((1 : ℚˣ) : ℚ) * ((1 : ℚˣ) : ℚ)))
    (μ : YoungDiagram) (hμ : μ.card = n) (w : List (Fin (n - 1))) :
    LinearMap.trace ℚ _ ((spechtRep (1 : ℚˣ) hv μ hμ).ρ (w.map (T _ _)).prod) =
      (μ.spechtSubrep ℚ).toRepresentation.character
        ((finCongr hμ.symm).permCongr (w.map (Braid.BraidGroup.adjSwap n)).prod) := by
  change LinearMap.trace ℚ (Std μ.cells n →₀ ℚ)
    (yrep hv (⟨μ, hμ⟩ : YD n) (sqEquiv 1 (w.map (T _ _)).prod)) = _
  rw [sqEquiv_prod_map_T, show (((1 : ℚˣ)⁻¹ : ℚˣ) : ℚ) ^ w.length = 1 by simp, one_smul]
  exact trace_yrep_eq_character (1 * 1) (one_mul 1) hv μ hμ w

/-- The parameter `1` is generic over `ℚ`. -/
theorem isGeneric_one_mul_one : IsGeneric (((1 : ℚˣ) : ℚ) * ((1 : ℚˣ) : ℚ)) :=
  (isGeneric_iff_admissible ((1 : ℚˣ) * 1)).2 (by rw [one_mul]; exact ContentRep.admissible_one)

end HeckeAlgebraB
