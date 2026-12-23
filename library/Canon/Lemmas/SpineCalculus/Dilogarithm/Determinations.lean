/-
Common determinations of the roots of numerators, turned by roots of unity.
-/
import Canon.QuantumHyperbolic.MatrixDilogarithm

/-!
# Turned determinations

The symmetrised quantum dilogarithm of a charged tetrahedron is taken at common determinations of
the roots of numerators of its moduli, turned by roots of unity.  Any three roots of numerators
arise in this way.

## Main results

* `SpineCalculus.Dilogarithm.turn_pow_sum`: the powers of turned roots have sum zero.
* `SpineCalculus.Dilogarithm.exists_turn_eq`: any roots are turned common determinations.
-/

noncomputable section

open QuantumHyperbolic

namespace SpineCalculus.Dilogarithm

variable {N : ℕ} {D : ChargedTetrahedron}

/-- The powers of turned roots have sum zero. -/
theorem turn_pow_sum (q : D.Roots N) (u : Fin 3 → rootsOfUnity N ℂ) :
    q.turn u 0 ^ N + q.turn u 1 ^ N + q.turn u 2 ^ N = 0 := by
  simp only [q.turn_pow, q.numerator_sum]

/-- Any three roots of numerators of the moduli are turned common determinations. -/
theorem exists_turn_eq [NeZero N] {x : Fin 3 → ℂ} (hs : x 0 ^ N + x 1 ^ N + x 2 ^ N = 0)
    (hx : ∀ j, D.modulus j = -(x (j + 1) ^ N) / x (j + 2) ^ N) :
    ∃ (q : D.Roots N) (u : Fin 3 → rootsOfUnity N ℂ), q.turn u = x := by
  let q : D.Roots N := ⟨fun j => x j ^ N, hs, hx, (· ^ (N : ℂ)⁻¹), fun p =>
    Complex.cpow_nat_inv_pow p (NeZero.ne N)⟩
  have hq : ∀ j, q.root j ≠ 0 := fun j => right_ne_zero_of_mul (q.turn_ne_zero 1 j)
  have hp : ∀ j, q.root j ^ N = x j ^ N := fun j => q.determination_pow _
  refine ⟨q, fun j => rootsOfUnity.mkOfPowEq (x j / q.root j) ?_, funext fun j => ?_⟩
  · rw [div_pow, ← hp, div_self (pow_ne_zero _ (hq j))]
  · exact div_mul_cancel₀ _ (hq j)

end SpineCalculus.Dilogarithm

end
