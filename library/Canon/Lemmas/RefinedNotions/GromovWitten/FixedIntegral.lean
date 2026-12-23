/-
The integrals over the fixed stable maps to the resolved conifold, for all parameters of its torus.
-/
import Canon.Lemmas.StatementNotions.GromovWitten.ConifoldNumber

/-!
# Integrals over the fixed maps to the resolved conifold

A point `u` of the three-torus of the threefold acts on the tangent line of `ℙ¹` at the first fixed
point with the weight `u 2 - u 0 - u 1`, and it fixes the volume form if `u 2 = 0`.

## Main results

* `RefinedNotions.fixedIntegral_smul`: the integral has degree zero in the parameters.
* `RefinedNotions.fixedIntegral_eq_conifoldNumber`: for every torus that fixes the volume form it is
  the multiple-cover number.
-/

open GromovWitten StatementNotions.GromovWitten

namespace RefinedNotions

/-- The integral over the fixed maps without marked points is the sum over the localisation graphs,
if the torus moves the line. -/
theorem fixedIntegral_eq_conifoldSum {u : Fin 3 → ℂ} (hu : u 2 - u 0 - u 1 ≠ 0) (g : ℕ) {d : ℕ}
    (hd : 0 < d) (k : Fin 0 → ℕ) (γ : Fin 0 → Fin resolvedConifold.numTriangles → ℂ) :
    resolvedConifold.fixedIntegral u g (conifoldClass d) k γ =
      conifoldSum (u 2 - u 0 - u 1) g d (u 0) (u 1) := by
  rw [← StatementNotions.GromovWitten.fixedIntegral_eq_conifoldSum hu g hd]
  congr 1
  · funext i
    fin_cases i <;> simp
  · exact Subsingleton.elim _ _
  · exact Subsingleton.elim _ _

/-- **The integral over the fixed maps does not change** when all parameters of the torus are
multiplied by a number. -/
theorem fixedIntegral_smul {s : ℂ} (hs : s ≠ 0) {u : Fin 3 → ℂ} (hu : u 2 - u 0 - u 1 ≠ 0) (g : ℕ)
    {d : ℕ} (hd : 0 < d) (k : Fin 0 → ℕ) (γ : Fin 0 → Fin resolvedConifold.numTriangles → ℂ) :
    resolvedConifold.fixedIntegral (s • u) g (conifoldClass d) k γ =
      resolvedConifold.fixedIntegral u g (conifoldClass d) k γ := by
  have h : (s • u) 2 - (s • u) 0 - (s • u) 1 = s * (u 2 - u 0 - u 1) := by
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [fixedIntegral_eq_conifoldSum (h ▸ mul_ne_zero hs hu) g hd, h,
    fixedIntegral_eq_conifoldSum hu g hd]
  exact finsum_congr fun Γ => conifoldTerm_smul hs _ _ Γ.1

/-- **The integral over the fixed maps is the multiple-cover number** for every torus that fixes the
volume form and moves the line, if the Hodge integrals up to its genus are the numbers of the
recursions. -/
theorem fixedIntegral_eq_conifoldNumber {g : ℕ} (H : HasHodgeNumbers g) {d : ℕ} (hd : 0 < d)
    {u : Fin 3 → ℂ} (hu : u 2 = 0) (h : u 0 + u 1 ≠ 0) (k : Fin 0 → ℕ)
    (γ : Fin 0 → Fin resolvedConifold.numTriangles → ℂ) :
    resolvedConifold.fixedIntegral u g (conifoldClass d) k γ =
      (GopakumarVafa.conifoldNumber g d : ℂ) := by
  have ht : u 2 - u 0 - u 1 ≠ 0 := fun h' => h (by linear_combination hu - h')
  rw [fixedIntegral_eq_conifoldSum ht g hd, conifoldSum_eq H hd ht (by linear_combination hu),
    eq_ratCast]

end RefinedNotions
