import Canon.Lemmas.MatrixFactorization.OfMatrixSummands
import Canon.Lemmas.MatrixFactorization.BasisIso
import Canon.MatrixFactorization.Koszul
import Canon.MatrixFactorization.Operations

/-!
# A factorization of rank one is a Koszul factorization

The graded factorization of rank one with the two maps `a` and `b`
(`MatrixFactorization.GradedFactorization.rankOne`), whose even basis element has degree `c`, is
the Koszul factorization `{a, b}` (`MatrixFactorization.koszul`) with its grading shifted by `c`.

## Main definitions

* `MatrixFactorization.GradedFactorization.rankOneIsoKoszul`: the isomorphism.
-/

open CategoryTheory

namespace MatrixFactorization

variable {κ : Type}

namespace GradedFactorization

variable {n : ℕ} {w : MvPolynomial κ ℚ}

/-- The two basis elements of a factorization of rank one, numbered as those of a Koszul
factorization: the even one is `0` and the odd one is `1`. -/
def rankOneGenEquiv : Unit ⊕ Unit ≃ Fin 2 where
  toFun := Sum.elim (fun _ => 0) (fun _ => 1)
  invFun i := if i = 0 then Sum.inl () else Sum.inr ()
  left_inv := by rintro (⟨⟩ | ⟨⟩) <;> simp
  right_inv := by
    intro i
    fin_cases i <;> simp

/-- **A factorization of rank one is a Koszul factorization with its grading shifted.** The
factorization of rank one with the maps `a` and `b`, whose basis elements have the degrees `c`
and `n + 1 - k + c`, is isomorphic to the Koszul factorization `{a, b}`, `a` of degree `k`, with
all degrees raised by `c`. -/
noncomputable def rankOneIsoKoszul (x₀ x₁ : ℤ) (a b : MvPolynomial κ ℚ)
    (ha : HasDegree a (x₀ + (n + 1) - x₁)) (hb : HasDegree b (x₁ + (n + 1) - x₀))
    (hab : a * b = w) (a' b' : MvPolynomial κ ℚ) (k c : ℤ) (ha' : HasDegree a' k)
    (hb' : HasDegree b' (2 * (n + 1) - k)) (h : a' * b' = w) (hx₀ : x₀ = c)
    (hx₁ : x₁ = n + 1 - k + c) (e₁ : a = a') (e₂ : b = b') :
    rankOne x₀ x₁ a b ha hb hab ≅ ((koszul n a' b' k ha' hb').gradingShift c).ofEq h :=
  isoOfBasisEquiv (M := rankOne x₀ x₁ a b ha hb hab)
    (N := ((koszul n a' b' k ha' hb').gradingShift c).ofEq h)
    (LinearMap.funLeft (MvPolynomial κ ℚ) (MvPolynomial κ ℚ) rankOneGenEquiv.symm)
    rankOneGenEquiv
    (fun g => by
      change (Pi.basisFun (MvPolynomial κ ℚ) (Unit ⊕ Unit) g) ∘ rankOneGenEquiv.symm
        = Pi.basisFun (MvPolynomial κ ℚ) (Fin 2) (rankOneGenEquiv g)
      funext i
      rcases g with ⟨⟩ | ⟨⟩ <;> fin_cases i <;>
        simp [Pi.basisFun_apply, rankOneGenEquiv])
    (fun g => by rcases g with ⟨⟩ | ⟨⟩ <;> rfl)
    (fun g => by
      rcases g with ⟨⟩ | ⟨⟩
      · change (if (0 : Fin 2) = 0 then (0 : ℤ) else n + 1 - k) + c = x₀
        rw [if_pos rfl, zero_add, hx₀]
      · change (if (1 : Fin 2) = 0 then (0 : ℤ) else n + 1 - k) + c = x₁
        rw [if_neg (by decide), hx₁])
    (fun (x : Unit ⊕ Unit → MvPolynomial κ ℚ) => by
      subst e₁ e₂
      funext i
      change (Matrix.toLin' (Matrix.fromBlocks 0 (scalarUnit b) (scalarUnit a) 0) x)
          (rankOneGenEquiv.symm i)
        = Matrix.toLin' !![0, b; a, 0] (x ∘ rankOneGenEquiv.symm) i
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec, Matrix.mulVec, dotProduct,
        dotProduct, Fintype.sum_sum_type]
      fin_cases i <;> simp [rankOneGenEquiv])

end GradedFactorization

end MatrixFactorization
