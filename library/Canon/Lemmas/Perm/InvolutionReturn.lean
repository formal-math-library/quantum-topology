/-
First returns along the circles of a pair of involutions.
-/
import Mathlib.GroupTheory.OrderOfElement

/-!
# First returns along the circles of a pair of involutions

Let `e` and `a` be two involutions of a finite type and `T` a set that `a` maps onto itself.  From a
point of `T` one walks along `e`, then along `a` and `e` in turn, until one arrives in `T` along
`e`.  This pairs the points of `T`.  When the points are the ends of strands at the crossings of a
diagram, `e` exchanges the two ends of every arc and `a` opposite ends at every crossing, the pairs
are the ends of the arcs that are left when the crossings outside `T` are erased.

## Main results

* `InvolutionPair.exists_return`: the pairing of `T`.
* `InvolutionPair.exists_extension`: a function on `T` that changes sign from each point to its
  partner extends along the walks.
-/

open Equiv Function

namespace InvolutionPair

variable {X : Type*} {e a : Perm X} {T : Set X}

/-- The walk from `t` passes the point `x` before it arrives in `T`. -/
def Passes (e a : Perm X) (T : Set X) (t x : X) : Prop :=
  ∃ n, x = (a * e)^[n] t ∧ ∀ i < n, e ((a * e)^[i] t) ∉ T

/-- The walk from `t` arrives in `T` at the point `t'`. -/
def Arrives (e a : Perm X) (T : Set X) (t t' : X) : Prop :=
  ∃ n, t' = e ((a * e)^[n] t) ∧ t' ∈ T ∧ ∀ i < n, e ((a * e)^[i] t) ∉ T

/-- Going back along a walk. -/
theorem iterate_apply (he : ∀ x, e (e x) = x) (ha : ∀ x, a (a x) = x) {n k : ℕ} (hk : k ≤ n)
    (x : X) : (a * e)^[n - k] (e ((a * e)^[n] x)) = e ((a * e)^[k] x) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterate_succ_apply, show m + 1 + k = (m + k) + 1 by omega, iterate_succ_apply']
    simp only [Perm.mul_apply, he, ha]
    exact ih (Nat.le_add_left _ _)

/-- Two walks that pass one point start at one point. -/
theorem Passes.eq (hT : ∀ x, a x ∈ T ↔ x ∈ T) {s t x : X} (hs : s ∈ T) (ht : t ∈ T)
    (h : Passes e a T s x) (h' : Passes e a T t x) : s = t := by
  have key : ∀ {s t : X} {n k : ℕ}, s ∈ T → (a * e)^[n] s = (a * e)^[n + k] t →
      (∀ i < n + k, e ((a * e)^[i] t) ∉ T) → s = t := by
    intro s t n k hs h hk
    rw [iterate_add_apply] at h
    have h₁ := (a * e).injective.iterate n h
    obtain _ | k := k
    · exact h₁
    · rw [iterate_succ_apply'] at h₁
      exact absurd ((hT _).1 (h₁ ▸ hs)) (hk k (by omega))
  obtain ⟨n, rfl, hn⟩ := h
  obtain ⟨m, hx, hm⟩ := h'
  obtain hle | hle := le_total n m
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact key hs hx hm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact (key ht hx.symm hn).symm

/-- Two walks that start at one point arrive at one point. -/
theorem Arrives.eq {t t' t'' : X} (h : Arrives e a T t t') (h' : Arrives e a T t t'') :
    t' = t'' := by
  obtain ⟨n, rfl, hnT, hn⟩ := h
  obtain ⟨m, rfl, hmT, hm⟩ := h'
  obtain hlt | rfl | hlt := lt_trichotomy n m
  · exact absurd hnT (hm n hlt)
  · rfl
  · exact absurd hmT (hn m hlt)

/-- The walk that arrives at `t'` from `t` passes the points of the walk back, in the other
direction. -/
theorem Passes.apply (he : ∀ x, e (e x) = x) (ha : ∀ x, a (a x) = x) (hT : ∀ x, a x ∈ T ↔ x ∈ T)
    {t t' x : X} (h : Passes e a T t x) (h' : Arrives e a T t t') : Passes e a T t' (e x) := by
  obtain ⟨k, rfl, hk⟩ := h
  obtain ⟨n, rfl, hnT, hn⟩ := h'
  have hkn : k ≤ n := not_lt.1 fun h => hk n h hnT
  refine ⟨n - k, (iterate_apply he ha hkn t).symm, fun i hi => ?_⟩
  have h₁ : e ((a * e)^[i] (e ((a * e)^[n] t))) = (a * e)^[n - i] t := by
    have h := iterate_apply he ha (Nat.sub_le n i) t
    rw [Nat.sub_sub_self (by omega : i ≤ n)] at h
    rw [h, he]
  obtain ⟨m, hm⟩ : ∃ m, n - i = m + 1 := ⟨n - i - 1, by omega⟩
  rw [h₁, hm, iterate_succ_apply']
  exact mt (hT _).1 (hn m (by omega))

/-- A walk back leads to the point where the walk started. -/
theorem Arrives.symm (he : ∀ x, e (e x) = x) (ha : ∀ x, a (a x) = x)
    (hT : ∀ x, a x ∈ T ↔ x ∈ T) {t t' : X} (ht : t ∈ T) (h : Arrives e a T t t') :
    Arrives e a T t' t := by
  obtain ⟨n, h₁, h₂⟩ := Passes.apply he ha hT ⟨0, rfl, by simp⟩ h
  exact ⟨n, by rw [← h₁, he]; rfl, ht, h₂⟩

/-- Every walk arrives. -/
theorem exists_arrives [Finite X] (hT : ∀ x, a x ∈ T ↔ x ∈ T) {t : X}
    (ht : t ∈ T) : ∃ t', Arrives e a T t t' := by
  classical
  cases nonempty_fintype X
  have h : ∃ n, e ((a * e)^[n] t) ∈ T := by
    refine ⟨orderOf (a * e) - 1, (hT _).1 ?_⟩
    have h := Nat.sub_add_cancel (orderOf_pos (a * e))
    have h₁ : a (e ((a * e)^[orderOf (a * e) - 1] t)) = (a * e)^[orderOf (a * e)] t := by
      conv_rhs => rw [← h, iterate_succ_apply']
      rfl
    rw [h₁, Perm.iterate_eq_pow, pow_orderOf_eq_one]
    exact ht
  exact ⟨_, Nat.find h, rfl, Nat.find_spec h, fun i hi => Nat.find_min h hi⟩

/-- **The pairing** of the points of `T` by the walks between them. -/
theorem exists_return [Finite X] (he : ∀ x, e (e x) = x) (ha : ∀ x, a (a x) = x)
    (hT : ∀ x, a x ∈ T ↔ x ∈ T) :
    ∃ r : Perm T, (∀ t, r (r t) = t) ∧ ∀ t : T, Arrives e a T t (r t) := by
  choose r hr using fun t : T => exists_arrives (e := e) hT t.2
  have hr' : ∀ t, r t ∈ T := fun t => by
    obtain ⟨n, -, h, -⟩ := hr t
    exact h
  have hrr : ∀ t : T, r ⟨r t, hr' t⟩ = t := fun t =>
    (hr ⟨r t, hr' t⟩).eq ((hr t).symm he ha hT t.2)
  have h : Involutive fun t : T => (⟨r t, hr' t⟩ : T) := fun t => Subtype.ext (hrr t)
  exact ⟨h.toPerm, h, hr⟩

/-- A function on `T` that changes sign from each point to its partner **extends** to a function
that changes sign along `e`, and along `a` outside `T`. -/
theorem exists_extension (he : ∀ x, e (e x) = x) (ha : ∀ x, a (a x) = x)
    (hT : ∀ x, a x ∈ T ↔ x ∈ T) {r : Perm T} (hr : ∀ t : T, Arrives e a T t (r t)) {z : T → ℤ}
    (hz : ∀ t, z (r t) = -z t) :
    ∃ w : X → ℤ, (∀ t : T, w t = z t) ∧ (∀ x, w (e x) = -w x) ∧ ∀ x ∉ T, w (a x) = -w x := by
  classical
  obtain ⟨w, hw⟩ : ∃ w : X → ℤ, ∀ x, w x =
      if h : ∃ t : T, Passes e a T t x then z h.choose else 0 := ⟨_, fun _ => rfl⟩
  have hw₁ : ∀ {t : T} {x}, Passes e a T t x → w x = z t := by
    intro t x h
    have h' : ∃ t : T, Passes e a T t x := ⟨t, h⟩
    rw [hw, dif_pos h', Subtype.ext (Passes.eq hT h'.choose.2 t.2 h'.choose_spec h)]
  have hw₀ : ∀ {x}, (¬ ∃ t : T, Passes e a T t x) → w x = 0 := fun h => by rw [hw, dif_neg h]
  have hwe : ∀ x, w (e x) = -w x := by
    intro x
    by_cases h : ∃ t : T, Passes e a T t x
    · obtain ⟨t, ht⟩ := h
      rw [hw₁ ht, hw₁ (ht.apply he ha hT (hr t)), hz]
    · rw [hw₀ h, hw₀, neg_zero]
      rintro ⟨t, ht⟩
      exact h ⟨r t, he x ▸ ht.apply he ha hT (hr t)⟩
  refine ⟨w, fun t => hw₁ ⟨0, rfl, by simp⟩, hwe, fun x hx => ?_⟩
  have hstep : ∀ t : T, Passes e a T t (a x) ↔ Passes e a T t (e x) := by
    intro t
    constructor
    · rintro ⟨n, h, hn⟩
      obtain _ | n := n
      · exact absurd ((hT x).1 (h ▸ t.2)) hx
      · rw [iterate_succ_apply'] at h
        refine ⟨n, ?_, fun i hi => hn i (by omega)⟩
        rw [a.injective h, he]
    · rintro ⟨n, h, hn⟩
      refine ⟨n + 1, by rw [iterate_succ_apply', ← h, Perm.mul_apply, he], fun i hi => ?_⟩
      obtain h' | rfl := Nat.lt_succ_iff_lt_or_eq.1 hi
      · exact hn i h'
      · rwa [← h, he]
  rw [← hwe, hw, hw]
  simp only [hstep]

end InvolutionPair
