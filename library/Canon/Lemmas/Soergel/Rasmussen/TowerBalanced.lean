import Canon.Lemmas.Soergel.Extension
import Canon.Lemmas.Soergel.Rasmussen.BalancedModel
import Canon.Lemmas.Soergel.Rasmussen.Tower

/-!
# Balance of extensions and of towers

A complex of bimodules is balanced for the exponent `N + 1` when the power sum of the variables
acts on it alike from the left and from the right (`Soergel.BimoduleComplex.IsBalanced`). The
property passes to the complex `M[y]` with one more variable, because the new variable acts by
the same operator on both sides, and to the towers of Bott–Samelson functors, because it passes
to every functor `Bfun` (`Soergel.BimoduleComplex.IsBalanced.bfun`).

* `Soergel.BimoduleComplex.IsBalanced.extend`: adding a variable preserves balance.
* `Soergel.BimoduleComplex.IsBalanced.bsOn`: towers preserve balance.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- The powers of an operator that acts on the coefficients of a polynomial act on the
coefficients. -/
theorem mapRange_linearMap_pow_apply {V : Type} [AddCommGroup V] [Module k V] (f : V →ₗ[k] V)
    (j : ℕ) (m : ℕ →₀ V) (a : ℕ) :
    (((Finsupp.mapRange.linearMap f : (ℕ →₀ V) →ₗ[k] (ℕ →₀ V)) ^ j) m) a = (f ^ j) (m a) := by
  induction j generalizing m with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]
    rfl

/-- If the power sums of two families of operators agree, so do the power sums of the operators
that they induce on the coefficients of polynomials. -/
theorem sum_mapRange_linearMap_pow_sub_eq_zero {V : Type} [AddCommGroup V] [Module k V]
    (A B : Fin n → V →ₗ[k] V) (j : ℕ) (h : ∑ i, (A i ^ j - B i ^ j) = 0) :
    ∑ i, ((Finsupp.mapRange.linearMap (A i) : (ℕ →₀ V) →ₗ[k] (ℕ →₀ V)) ^ j -
      (Finsupp.mapRange.linearMap (B i) : (ℕ →₀ V) →ₗ[k] (ℕ →₀ V)) ^ j) = 0 := by
  refine LinearMap.ext fun m => Finsupp.ext fun a => ?_
  have ha := LinearMap.congr_fun h (m a)
  rw [LinearMap.sum_apply] at ha
  rw [LinearMap.sum_apply, Finsupp.finsetSum_apply]
  simpa only [LinearMap.sub_apply, Finsupp.sub_apply, mapRange_linearMap_pow_apply,
    LinearMap.zero_apply, Finsupp.zero_apply] using ha

/-- Adding a variable preserves balance: the new variable acts alike on both sides, and the
power sum of the old variables acts on the coefficients. -/
theorem IsBalanced.extend {M : BimoduleComplex k n} {N : ℕ} (h : M.IsBalanced N) :
    M.extend.IsBalanced N := by
  unfold IsBalanced at h ⊢
  rw [Fin.sum_univ_castSucc, extend_xl_last, extend_xr_last, sub_self, add_zero]
  simp only [extend_xl_castSucc, extend_xr_castSucc]
  exact sum_mapRange_linearMap_pow_sub_eq_zero _ _ _ h

/-- Towers of Bott–Samelson functors preserve balance. -/
theorem IsBalanced.bsOn {Z : BimoduleComplex k n} {N : ℕ} (h : Z.IsBalanced N)
    (u : List (Fin (n - 1))) : (bsOn u Z).IsBalanced N := by
  induction u with
  | nil => exact h
  | cons i u ih => exact ih.bfun (lo_ne_hi n i)

end BimoduleComplex

end Soergel
