import Canon.Subfactor.RenormalizedProduct

/-!
# The products `v_k` commute with the smaller factor

The element `v_k = E k * ⋯ * E 1` of a Jones tower is a product of multiples of Jones
projections, each of which commutes with the level `T 0`, the copy of the smaller factor in the
tower. Hence `v_k` commutes with `T 0`.

## Main statements

* `Subfactor.renormalizedProduct_mul_comm`: `v_k * n = n * v_k` for `n` in `T 0`.
-/

namespace Subfactor

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- The element `v_k` of a Jones tower commutes with the level `T 0`. -/
theorem renormalizedProduct_mul_comm (h : IsJonesTower N M T e tr) (k : ℕ) {n : B}
    (hn : n ∈ T 0) : (renormalizedProduct h k : B) * n = n * renormalizedProduct h k := by
  induction k with
  | zero => exact (one_mul n).trans (mul_one n).symm
  | succ k ih =>
    change (jonesDelta N M : ℂ) • e (k + 1) * (renormalizedProduct h k : B) * n =
      n * ((jonesDelta N M : ℂ) • e (k + 1) * (renormalizedProduct h k : B))
    rw [mul_assoc, ih, ← mul_assoc, smul_mul_assoc,
      h.isAlgebraic.e_commute_of_le (Nat.zero_le k) hn, ← mul_smul_comm, mul_assoc]

end Subfactor
