/-
The exchange of the sides.
-/
import Canon.Lemmas.Manifold3.CyclicSurgery.Tower.Base

/-!
# Exchanging the sides

With the sides exchanged the circles and strands move on by one and the slope is conjugated by the
first strand, so it dies in a group iff it dies there with the sides exchanged.

## Main results

* `Manifold3.CyclicSurgery.Tower.strandWord_exchange`
* `Manifold3.CyclicSurgery.Tower.relator_eq_one_of_exchange`

This file contains lemmas and auxiliary definitions only.
-/

namespace Manifold3.CyclicSurgery.Tower

/-- The product along the exchanged strands. -/
theorem strandWord_exchange {W : Type*} [Group W] (a b : ℕ → W) :
    ∀ n, strandWord b (fun j => a (j + 1)) n * a 0 = a n * strandWord a b n
  | 0 => by simp [strandWord]
  | n + 1 => by
    show a (n + 1) * b n * strandWord b (fun j => a (j + 1)) n * a 0 =
      a (n + 1) * (b n * a n * strandWord a b n)
    rw [mul_assoc, strandWord_exchange a b n]
    simp [mul_assoc]

/-- The product along the cyclically exchanged strands is a conjugate. -/
theorem strandWord_exchange_mod {W : Type*} [Group W] (a b : ℕ → W) (m : ℕ) :
    strandWord b (fun j => a ((j + 1) % m)) m = a 0 * strandWord a b m * (a 0)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  have h := strandWord_exchange (fun j => a (j % m)) b m
  simp only [Nat.zero_mod, Nat.mod_self] at h
  rw [h, strandWord_congr (fun j hj => by rw [Nat.mod_eq_of_lt hj]) fun _ _ => rfl]

/-- The slope dies with the sides exchanged iff it dies. -/
theorem relator_eq_one_of_exchange {W : Type*} [Group W] {a b : ℕ → W} {m dist : ℕ} {k : ℤ}
    {x y : W} (hy : a 0 * x * (a 0)⁻¹ = y)
    (h : strandWord b (fun j => a ((j + 1) % m)) m ^ dist * y ^ k = 1) :
    strandWord a b m ^ dist * x ^ k = 1 := by
  rw [strandWord_exchange_mod, ← hy, conj_pow, conj_zpow] at h
  refine mul_left_cancel (a := a 0) (mul_right_cancel (b := (a 0)⁻¹) ?_)
  rw [mul_one, mul_inv_cancel]
  simpa [mul_assoc] using h

end Manifold3.CyclicSurgery.Tower
