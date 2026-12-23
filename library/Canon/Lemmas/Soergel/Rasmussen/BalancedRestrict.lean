import Canon.Lemmas.Soergel.EvalVar
import Canon.Lemmas.Soergel.Rasmussen.Complex

/-!
# Balance after forgetting a variable

A complex of bimodules over the polynomial ring in `n + 1` variables is balanced for the
exponent `N + 1` when the power sum of the variables acts on it alike from the left and from the
right (`Soergel.BimoduleComplex.IsBalanced`). If the last variable itself acts alike on both
sides, its powers do not contribute to the difference of the two power sums, so the complex is
still balanced as a complex of bimodules over the polynomial ring in the first `n` variables.

* `Soergel.BimoduleComplex.IsBalanced.restrict`
-/

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- Forgetting a last variable that acts alike on both sides preserves balance. -/
theorem IsBalanced.restrict {X : BimoduleComplex k (n + 1)} {N : ℕ} (h : X.IsBalanced N)
    (hX : X.xl (Fin.last n) = X.xr (Fin.last n)) : X.restrict.IsBalanced N := by
  have h1 : ∑ i : Fin (n + 1), (X.xl i ^ (N + 1) - X.xr i ^ (N + 1)) = 0 := h
  rw [Fin.sum_univ_castSucc, hX, sub_self, add_zero] at h1
  exact h1

end BimoduleComplex

end Soergel
