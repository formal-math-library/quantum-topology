import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Algebra.Group.Nat.Even

/-!
# The parity of the number of steps between two points of a cycle

Two points lie on one cycle of `f ^ 2` exactly if an even number of steps of `f` leads from one
to the other.

* `Equiv.Perm.sameCycle_sq_iff`, `Equiv.Perm.sameCycle_sq_apply_iff`: the cycles of `f ^ 2` in
  terms of even and odd numbers of steps of `f`.
* `Equiv.Perm.sameCycle_sq_of_neighbours`: moving both points by one step, forwards or backwards,
  does not change whether they lie on one cycle of `f ^ 2`.
* `Equiv.Perm.odd_of_paired`: if the points of a set are paired into neighbours, every passage of
  `f` through the set, from a point outside it to the next point outside it, takes an odd number
  of steps.
* `Equiv.Perm.sameCycle_sq_firstReturn_iff`: if `g` is the first-return map of `f` along an
  injection `ι` and every return takes an odd number of steps, then `ι` carries the cycles of
  `g ^ 2` to those of `f ^ 2`, also after one step.
-/

namespace Equiv.Perm

variable {α β : Type*}

/-- Two points lie on one cycle of `f ^ 2` exactly if an even number of steps of `f` leads from
the first to the second. -/
theorem sameCycle_sq_iff [Finite α] (f : Perm α) (p q : α) :
    (f ^ 2).SameCycle p q ↔ ∃ n, n % 2 = 0 ∧ (f ^ n) p = q := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
    exact ⟨2 * i, by omega, by rw [pow_mul]; exact hi⟩
  · rintro ⟨n, hn, h⟩
    refine ⟨(n / 2 : ℕ), ?_⟩
    rw [zpow_natCast, ← pow_mul, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hn)]
    exact h

/-- The point after `p` lies on the cycle of `q` under `f ^ 2` exactly if an odd number of steps
of `f` leads from `p` to `q`. -/
theorem sameCycle_sq_apply_iff [Finite α] (f : Perm α) (p q : α) :
    (f ^ 2).SameCycle (f p) q ↔ ∃ n, n % 2 = 1 ∧ (f ^ n) p = q := by
  rw [sameCycle_sq_iff]
  constructor
  · rintro ⟨n, hn, h⟩
    exact ⟨n + 1, by omega, by rw [pow_succ, Perm.mul_apply]; exact h⟩
  · rintro ⟨n, hn, h⟩
    refine ⟨n - 1, by omega, ?_⟩
    rw [← Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel (by omega)]
    exact h

/-- One step of `f` on both points does not change whether they lie on one cycle of `f ^ 2`. -/
theorem sameCycle_sq_apply_apply (f : Perm α) (p q : α) :
    (f ^ 2).SameCycle (f p) (f q) ↔ (f ^ 2).SameCycle p q := by
  have key : ∀ i : ℤ, ((f ^ 2) ^ i) (f p) = f (((f ^ 2) ^ i) p) := fun i => by
    rw [← Perm.mul_apply, ← Perm.mul_apply, (((Commute.refl f).pow_left 2).zpow_left i).eq]
  unfold SameCycle
  simp only [key, EmbeddingLike.apply_eq_iff_eq]

/-- If `p'` is a neighbour of `p` and `q'` a neighbour of `q`, each one step before or after,
then `p'`, `q'` lie on one cycle of `f ^ 2` exactly if `p`, `q` do. -/
theorem sameCycle_sq_of_neighbours (f : Perm α) {p p' q q' : α} (hp : f p = p' ∨ f p' = p)
    (hq : f q = q' ∨ f q' = q) : (f ^ 2).SameCycle p q ↔ (f ^ 2).SameCycle p' q' := by
  have hr : ∀ a b : α, (f ^ 2).SameCycle a (f (f b)) ↔ (f ^ 2).SameCycle a b := fun a b => by
    rw [← Perm.mul_apply, ← sq]
    exact sameCycle_apply_right
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · exact (sameCycle_sq_apply_apply f p q).symm
  · rw [← sameCycle_sq_apply_apply f p (f q'), hr]
  · rw [← sameCycle_sq_apply_apply f p' (f q), hr]
  · exact sameCycle_sq_apply_apply f p' q'

/-- Suppose `σ` pairs the points of `D`: it maps `D` to itself, is its own inverse there, and
each point of `D` comes right before or right after its partner along `f`.  If `f` leaves `v`
into `D`, not onto the partner that would pair the next point with `v`, and first comes out of
`D` after `k` steps, then `k` is odd: the points passed in between go in pairs. -/
theorem odd_of_paired {f : Perm α} {D : Set α} {σ : α → α}
    (hσ : ∀ u ∈ D, σ u ∈ D ∧ σ (σ u) = u ∧ (f u = σ u ∨ f (σ u) = u)) (k : ℕ) :
    ∀ v, (f v ∈ D → σ (f v) ≠ v) → 0 < k → (f ^ k) v ∉ D →
      (∀ j, 0 < j → j < k → (f ^ j) v ∈ D) → k % 2 = 1 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro v hv hk hend hmid
    rcases Nat.lt_or_ge k 2 with h2 | h2
    · omega
    · have hu1 : f v ∈ D := by simpa using hmid 1 one_pos (by omega)
      obtain ⟨hσu, hinv, hadj⟩ := hσ _ hu1
      have hstep : f (f v) = σ (f v) := by
        rcases hadj with h | h
        · exact h
        · exact absurd (f.injective h) (hv hu1)
      have hsq : (f ^ 2) v = σ (f v) := by rw [sq, Perm.mul_apply, hstep]
      have hu2 : (f ^ 2) v ∈ D := hsq ▸ hσu
      have hk3 : 3 ≤ k := by
        rcases Nat.eq_or_lt_of_le h2 with h | h
        · subst h
          exact absurd hu2 hend
        · omega
      have key : (k - 2) % 2 = 1 := by
        refine ih (k - 2) (by omega) ((f ^ 2) v) (fun h3 h4 => ?_) (by omega) ?_ ?_
        · rw [hsq] at h3 h4
          have h5 : f (σ (f v)) = f v := by
            have h6 := congrArg σ h4
            rwa [(hσ _ h3).2.1, hinv] at h6
          rw [← hstep] at h5
          exact hv hu1 (hstep ▸ f.injective h5)
        · rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel h2]
          exact hend
        · intro j hj hjk
          rw [← Perm.mul_apply, ← pow_add]
          exact hmid (j + 2) (by omega) (by omega)
      omega

/-- Let `g` be the first-return map of `f` along the injection `ι`: from `ι b` the first point
of the range of `ι` that `f` reaches is `ι (g b)`.  If every such return takes an odd number of
steps, then `ι` carries the cycles of `g ^ 2` to the cycles of `f ^ 2`, and the same holds after
one step of `g`, respectively of `f`, on the first point. -/
theorem sameCycle_sq_firstReturn_iff [Finite α] [Finite β] {f : Perm α} {g : Perm β} {ι : β → α}
    (hι : Function.Injective ι)
    (hret : ∀ b, ∃ k, k % 2 = 1 ∧ (f ^ k) (ι b) = ι (g b) ∧
      ∀ j, 0 < j → j < k → (f ^ j) (ι b) ∉ Set.range ι) (b c : β) :
    ((g ^ 2).SameCycle b c ↔ (f ^ 2).SameCycle (ι b) (ι c)) ∧
      ((g ^ 2).SameCycle (g b) c ↔ (f ^ 2).SameCycle (f (ι b)) (ι c)) := by
  have up : ∀ n b, ∃ k, k % 2 = n % 2 ∧ (f ^ k) (ι b) = ι ((g ^ n) b) := by
    intro n b
    induction n with
    | zero => exact ⟨0, rfl, rfl⟩
    | succ n ih =>
      obtain ⟨k, hk, h⟩ := ih
      obtain ⟨j, hj, hjk, -⟩ := hret ((g ^ n) b)
      refine ⟨j + k, by omega, ?_⟩
      rw [pow_add, Perm.mul_apply, h, hjk, pow_succ', Perm.mul_apply]
  have down : ∀ k b c, (f ^ k) (ι b) = ι c → ∃ n, n % 2 = k % 2 ∧ (g ^ n) b = c := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro b c h
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0
        exact ⟨0, rfl, hι h⟩
      · obtain ⟨j, hj, hjk, hmid⟩ := hret b
        have hle : j ≤ k := by
          by_contra hlt
          exact hmid k h0 (by omega) ⟨c, h.symm⟩
        have h1 : (f ^ (k - j)) (ι (g b)) = ι c := by
          rw [← hjk, ← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hle, h]
        obtain ⟨n, hn, h2⟩ := ih (k - j) (by omega) (g b) c h1
        exact ⟨n + 1, by omega, by rw [pow_succ, Perm.mul_apply]; exact h2⟩
  refine ⟨?_, ?_⟩
  · rw [sameCycle_sq_iff, sameCycle_sq_iff]
    constructor
    · rintro ⟨n, hn, rfl⟩
      obtain ⟨k, hk, h⟩ := up n b
      exact ⟨k, by omega, h⟩
    · rintro ⟨k, hk, h⟩
      obtain ⟨n, hn, h2⟩ := down k b c h
      exact ⟨n, by omega, h2⟩
  · rw [sameCycle_sq_apply_iff, sameCycle_sq_apply_iff]
    constructor
    · rintro ⟨n, hn, rfl⟩
      obtain ⟨k, hk, h⟩ := up n b
      exact ⟨k, by omega, h⟩
    · rintro ⟨k, hk, h⟩
      obtain ⟨n, hn, h2⟩ := down k b c h
      exact ⟨n, by omega, h2⟩

end Equiv.Perm
