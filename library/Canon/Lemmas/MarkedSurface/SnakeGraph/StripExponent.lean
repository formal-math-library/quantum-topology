/-
An exponent of the sum of the strip of a path of triangles.
-/
import Canon.Lemmas.MarkedSurface.SnakeGraph.StripDarts
import Mathlib.Algebra.Order.Group.Int

/-!
# An exponent of the sum of a strip

Let `f` turn products into sums and sums into minima. If the values of `f` at the coefficients of
the crossings are at least `-1`, and a negative one has positive ones on both sides, passed by
equal turns and not shared with another negative one, then `f` of the sum of the strip is zero.

## Main result

* `MarkedSurface.CrossingPath.map_stripSum_eq_zero`: the exponent.
-/

open Cluster.Farey

namespace MarkedSurface.CrossingPath

variable {F ι E : Type*} {side : F → Fin 3 → ι ⊕ E} {d : ℕ} (c : CrossingPath side d)
  {R : Type*} [Add R] [MulOneClass R] {f : R → ℤ} {y : F × Fin 3 → R}
  {glue : F × Fin 3 → F × Fin 3}

/-- **An exponent of the sum of a strip vanishes** when each negative exponent of a coefficient
is balanced by its two neighbours. -/
theorem map_stripSum_eq_zero (hmul : ∀ a b, f (a * b) = f a + f b)
    (hadd : ∀ a b, f (a + b) = min (f a) (f b)) (hone : f 1 = 0)
    (hglue : ∀ j, glue (c.exitDart j) = c.entryDart j) (hd : 0 < d) {a : Fin d → ℤ}
    (ha : ∀ j, f (y (c.entryDart j)) = a j) (hge : ∀ j, -1 ≤ a j)
    (hneg : ∀ j, a j < 0 → ∃ i k : Fin d, (i : ℕ) + 1 = j ∧ (j : ℕ) + 1 = k ∧ 0 < a i ∧ 0 < a k ∧
      (c.exit j = c.entry i + 1 ↔ c.exit k = c.entry j + 1))
    (hfar : ∀ i k : Fin d, (i : ℕ) + 2 = k → a i < 0 → 0 ≤ a k) :
    f (stripSum (fun e => (e.1, e.2 + 1)) glue (fun _ => (1 : R)) y
      (glue (c.exitDart ⟨0, hd⟩)) c.turnBits
      (stripStart (fun e => (e.1, e.2 + 1)) glue (fun _ => (1 : R)) y
        (c.exitDart ⟨0, hd⟩))) = 0 := by
  suffices key : ∀ n (j : ℕ) (hj : j < d), n + j + 1 = d → ∀ u v : R, f u = 0 →
      (0 ≤ f v - a ⟨j, hj⟩ ∨ -1 ≤ f v - a ⟨j, hj⟩ ∧ ∃ i : Fin d, (i : ℕ) + 1 = j ∧ a i < 0) →
      (∀ k : Fin d, (k : ℕ) = j + 1 → a ⟨j, hj⟩ < 0 → c.exit k ≠ c.entry ⟨j, hj⟩ + 1 →
        1 ≤ f v - a ⟨j, hj⟩) →
      f (stripSum (fun e => (e.1, e.2 + 1)) glue (fun _ => (1 : R)) y (c.entryDart ⟨j, hj⟩)
        (c.turnBits.drop j) (u, v)) = 0 by
    rw [stripStart, hglue, mul_one]
    refine key (d - 1) 0 hd (by omega) _ _ hone (Or.inl (by simp [ha])) fun k hk h0 => ?_
    obtain ⟨i, -, hi, -⟩ := hneg _ h0
    simp at hi
  intro n
  induction n with
  | zero =>
    intro j hj hjd u v hu hpre _
    have hlast : 0 ≤ a ⟨j, hj⟩ := by
      by_contra h
      obtain ⟨-, k, -, hk, -⟩ := hneg ⟨j, hj⟩ (by omega)
      have := k.2
      simp only at hk
      omega
    have hv : 0 ≤ f v := by
      rcases hpre with h | ⟨h, i, hi, hai⟩
      · omega
      · obtain ⟨-, k, -, hk, -, hpos, -⟩ := hneg i hai
        obtain rfl : k = ⟨j, hj⟩ := Fin.ext (by simp only; omega)
        omega
    rw [List.drop_eq_nil_of_le (by simp [turnBits]; omega), stripSum, one_mul, one_mul, hadd, hu]
    exact min_eq_left hv
  | succ n ih =>
    intro j hj hjd u v hu hpre hturn
    have hj' : j + 1 < d := by omega
    rw [c.turnBits_drop j hj']
    have hnext := c.stripNext_entryDart hglue j hj'
    by_cases hb : c.exit ⟨j + 1, hj'⟩ = c.entry ⟨j, hj⟩ + 1
    · rw [decide_eq_false (not_not.2 hb)] at hnext ⊢
      simp only [stripSum, one_mul, hnext]
      refine ih (j + 1) hj' (by omega) u _ hu ?_ ?_
      · simp only [hmul, hadd, ha, hu, add_sub_cancel_left]
        by_cases h0 : a ⟨j, hj⟩ < 0
        · refine Or.inr ⟨?_, ⟨j, hj⟩, rfl, h0⟩
          rcases hpre with h | ⟨-, i, hi, hai⟩
          · have := hge ⟨j, hj⟩
            omega
          · obtain ⟨-, k, -, hk, -, hpos, -⟩ := hneg i hai
            obtain rfl : k = ⟨j, hj⟩ := Fin.ext (by simp only; omega)
            omega
        · left
          rcases hpre with h | ⟨h, i, hi, hai⟩
          · omega
          · obtain ⟨-, k, -, hk, -, hpos, -⟩ := hneg i hai
            obtain rfl : k = ⟨j, hj⟩ := Fin.ext (by simp only; omega)
            omega
      · intro k hk h0 hbk
        obtain ⟨i, k', hi, hk', -, -, hiff⟩ := hneg _ h0
        obtain rfl : i = ⟨j, hj⟩ := Fin.ext (by simp only at hi ⊢; omega)
        obtain rfl : k = k' := Fin.ext (by simp only at hk' ⊢; omega)
        exact absurd (hiff.1 hb) hbk
    · rw [decide_eq_true hb] at hnext ⊢
      simp only [stripSum, one_mul, hnext]
      have hv : 0 ≤ f v := by
        by_cases h0 : a ⟨j, hj⟩ < 0
        · have := hturn ⟨j + 1, hj'⟩ rfl h0 hb
          have := hge ⟨j, hj⟩
          omega
        · rcases hpre with h | ⟨h, i, hi, hai⟩
          · omega
          · obtain ⟨-, k, -, hk, -, hpos, -⟩ := hneg i hai
            obtain rfl : k = ⟨j, hj⟩ := Fin.ext (by simp only; omega)
            omega
      refine ih (j + 1) hj' (by omega) _ _ (by rw [hadd, hu]; exact min_eq_left hv) ?_ ?_
      · simp only [hmul, ha, add_sub_cancel_left]
        exact Or.inl hv
      · intro k hk h0 hbk
        simp only [hmul, ha, add_sub_cancel_left]
        obtain ⟨i, -, hi, -, hpos, -⟩ := hneg _ h0
        obtain rfl : i = ⟨j, hj⟩ := Fin.ext (by simp only at hi ⊢; omega)
        rcases hpre with h | ⟨-, i', hi', hai⟩
        · omega
        · exact absurd (hfar i' ⟨j + 1, hj'⟩ (by simp only; omega) hai) (not_le.2 h0)

end MarkedSurface.CrossingPath
