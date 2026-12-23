import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# The full twist in a monoid with braid relations

In any monoid with elements `s 0, …, s (n - 1)` that satisfy the braid relations, the power `n + 1`
of `s 0 ⋯ s (n - 1)` is the power `n` of `s 1 ⋯ s (n - 1)` times the loop
`s 0 ⋯ s (n - 1) · s (n - 1) ⋯ s 0` of the first strand round the others.

## Main results

* `Canon.TorusKnotJones.ascProd_pow_succ_self`
-/

namespace Canon.TorusKnotJones

variable {G : Type*} [Monoid G] (s : ℕ → G)

/-- The product `s a * s (a + 1) * ⋯ * s (a + k - 1)`. -/
def ascProd (a k : ℕ) : G := ((List.range k).map fun i => s (a + i)).prod

/-- The product `s (a + k - 1) * ⋯ * s (a + 1) * s a`. -/
def descProd (a k : ℕ) : G := ((List.range k).map fun i => s (a + i)).reverse.prod

@[simp] theorem ascProd_zero (a : ℕ) : ascProd s a 0 = 1 := by simp [ascProd]

@[simp] theorem descProd_zero (a : ℕ) : descProd s a 0 = 1 := by simp [descProd]

theorem ascProd_succ (a k : ℕ) : ascProd s a (k + 1) = ascProd s a k * s (a + k) := by
  simp [ascProd, List.range_succ]

theorem descProd_succ (a k : ℕ) : descProd s a (k + 1) = s (a + k) * descProd s a k := by
  simp [descProd, List.range_succ]

theorem ascProd_add (a k l : ℕ) :
    ascProd s a (k + l) = ascProd s a k * ascProd s (a + k) l := by
  induction l with
  | zero => simp
  | succ l ih => rw [← add_assoc k, ascProd_succ, ih, ascProd_succ, mul_assoc, add_assoc]

theorem commute_ascProd {x : G} {a k : ℕ} (h : ∀ i, a ≤ i → i < a + k → Commute x (s i)) :
    Commute x (ascProd s a k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascProd_succ]
    exact (ih fun i hi hi' => h i hi (by omega)).mul_right (h _ (by omega) (by omega))

theorem commute_descProd {x : G} {a k : ℕ} (h : ∀ i, a ≤ i → i < a + k → Commute x (s i)) :
    Commute x (descProd s a k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descProd_succ]
    exact (h _ (by omega) (by omega)).mul_right (ih fun i hi hi' => h i hi (by omega))

variable {s} {n : ℕ} (hfar : ∀ i j, i + 2 ≤ j → j < n → Commute (s i) (s j))
  (hbraid : ∀ i, i + 1 < n → s i * s (i + 1) * s i = s (i + 1) * s i * s (i + 1))

include hfar hbraid

/-- Moving an ascending product to the left of a descending one. -/
theorem descProd_mul_ascProd : ∀ {a k : ℕ}, a + k < n →
    descProd s (a + 1) k * ascProd s a (k + 1) = ascProd s a k * descProd s a (k + 1)
  | a, 0, _ => by simp [ascProd_succ, descProd_succ]
  | a, k + 1, h => by
    have ih := descProd_mul_ascProd (a := a) (k := k) (by omega)
    have hA : Commute (s (a + k + 1)) (ascProd s a k) :=
      commute_ascProd s fun i _ hi => (hfar i _ (by omega) (by omega)).symm
    have hD : Commute (s (a + k + 1)) (descProd s a k) :=
      commute_descProd s fun i _ hi => (hfar i _ (by omega) (by omega)).symm
    calc descProd s (a + 1) (k + 1) * ascProd s a (k + 2)
        = s (a + k + 1) * (descProd s (a + 1) k * ascProd s a (k + 1)) * s (a + k + 1) := by
          rw [descProd_succ, ascProd_succ, show a + 1 + k = a + k + 1 by omega,
            show a + (k + 1) = a + k + 1 by omega]
          simp only [mul_assoc]
      _ = s (a + k + 1) * ascProd s a k * s (a + k) * (descProd s a k * s (a + k + 1)) := by
          rw [ih, descProd_succ]; simp only [mul_assoc]
      _ = ascProd s a k * (s (a + k + 1) * s (a + k) * s (a + k + 1)) * descProd s a k := by
          rw [hA.eq, ← hD.eq]; simp only [mul_assoc]
      _ = ascProd s a (k + 1) * descProd s a (k + 2) := by
          rw [← hbraid (a + k) (by omega), ascProd_succ, descProd_succ, descProd_succ,
            show a + (k + 1) = a + k + 1 by omega]
          simp only [mul_assoc]

/-- An ascending product carries each of its factors but the last to the next one. -/
theorem ascProd_mul_eq_mul {i : ℕ} (hi : i + 1 < n) :
    ascProd s 0 n * s i = s (i + 1) * ascProd s 0 n := by
  obtain ⟨r, hr⟩ : ∃ r, n = i + 2 + r := ⟨n - (i + 2), by omega⟩
  subst hr
  have hR : Commute (s i) (ascProd s (i + 2) r) :=
    commute_ascProd s fun j hj hj' => hfar i j hj (by omega)
  have hL : Commute (s (i + 1)) (ascProd s 0 i) :=
    commute_ascProd s fun j _ hj => (hfar j _ (by omega) (by omega)).symm
  have e : ascProd s 0 (i + 2 + r) = ascProd s 0 i * (s i * s (i + 1)) * ascProd s (i + 2) r := by
    rw [ascProd_add, ascProd_succ, ascProd_succ, zero_add, zero_add, zero_add,
        mul_assoc (ascProd s 0 i)]
  calc ascProd s 0 (i + 2 + r) * s i
      = ascProd s 0 i * (s i * s (i + 1) * s i) * ascProd s (i + 2) r := by
        rw [e, mul_assoc, ← hR.eq]; simp only [mul_assoc]
    _ = s (i + 1) * ascProd s 0 (i + 2 + r) := by
        rw [hbraid i (by omega), e]
        simp only [← mul_assoc]
        rw [hL.eq]

/-- The powers of the product of all generators up to the number of them. -/
theorem ascProd_pow {k : ℕ} (h : k ≤ n) :
    ascProd s 0 n ^ k = ascProd s 0 (n - 1) ^ k * descProd s (n - k) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨a, rfl⟩ : ∃ a, n = a + (k + 1) := ⟨n - (k + 1), by omega⟩
    have hc : Commute (ascProd s 0 a) (descProd s (a + 1) k) :=
      commute_descProd s fun j hj hj' =>
        (commute_ascProd s (x := s j) fun i _ hi => (hfar i j (by omega) (by omega)).symm).symm
    rw [pow_succ, ih (Nat.le_of_succ_le h), show a + (k + 1) - k = a + 1 by omega,
      show a + (k + 1) - (k + 1) = a by omega, show a + (k + 1) - 1 = a + k by omega]
    calc ascProd s 0 (a + k) ^ k * descProd s (a + 1) k * ascProd s 0 (a + (k + 1))
        = ascProd s 0 (a + k) ^ k * (ascProd s 0 a * (descProd s (a + 1) k *
            ascProd s a (k + 1))) := by
          rw [ascProd_add s 0 a (k + 1), zero_add, ← mul_assoc (ascProd s 0 a), hc.eq]
          simp only [mul_assoc]
      _ = ascProd s 0 (a + k) ^ (k + 1) * descProd s a (k + 1) := by
          rw [descProd_mul_ascProd hfar hbraid (by omega), pow_succ, ascProd_add s 0 a k, zero_add]
          simp only [mul_assoc]

/-- The full twist is the full twist on the strands after the first times the loop of the first
strand round them. -/
theorem ascProd_pow_succ_self :
    ascProd s 0 n ^ (n + 1) =
      ascProd s 1 (n - 1) ^ n * (ascProd s 0 n * descProd s 0 n) := by
  have hshift : ∀ k, k < n →
      ascProd s 0 n * ascProd s 0 k = ascProd s 1 k * ascProd s 0 n := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ascProd_succ s 0 k, ascProd_succ s 1 k, ← mul_assoc, ih (by omega), mul_assoc, zero_add,
        ascProd_mul_eq_mul hfar hbraid (by omega), add_comm 1 k, mul_assoc]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hpow : ∀ k, ascProd s 0 n * ascProd s 0 (n - 1) ^ k =
      ascProd s 1 (n - 1) ^ k * ascProd s 0 n := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, hshift _ (by omega), ← mul_assoc, ← pow_succ]
  rw [pow_succ', ascProd_pow hfar hbraid (Nat.le_refl n), Nat.sub_self, ← mul_assoc, hpow,
      mul_assoc]

end Canon.TorusKnotJones
