/-
Signs of the faces of finite sets whose elements are ordered by labels.
-/
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring

/-!
# Signs of faces

A set of vertices with distinct labels in a linear order has its faces signed by the number of
earlier vertices, and the signs of the two ways to remove two vertices cancel.

## Main definitions

* `TorusTheorem.vertexSign`: the sign of the face opposite a vertex.

## Main results

* `TorusTheorem.vertexSign_mul_erase`: the signs at two vertices.
* `TorusTheorem.sum_sum_erase_eq_zero`: a sum over the two ways cancels.
-/

namespace TorusTheorem

variable {α β : Type*} [DecidableEq α] [LinearOrder β] {c : α → β}

/-- The sign of the face of `a` opposite `v`: minus one to the number of earlier vertices. -/
def vertexSign (c : α → β) (a : Finset α) (v : α) : ℚ :=
  (-1) ^ (a.filter fun u => c u < c v).card

omit [DecidableEq α] in
/-- A sign is not zero. -/
theorem vertexSign_ne_zero (c : α → β) (a : Finset α) (v : α) : vertexSign c a v ≠ 0 :=
  pow_ne_zero _ (by norm_num)

omit [DecidableEq α] in
/-- A sign is its own inverse. -/
theorem vertexSign_mul_self (c : α → β) (a : Finset α) (v : α) :
    vertexSign c a v * vertexSign c a v = 1 := by
  rw [vertexSign, ← mul_pow, neg_mul_neg, one_mul, one_pow]

omit [DecidableEq α] in
/-- An injective map which keeps the labels keeps the signs. -/
theorem vertexSign_image {α' : Type*} [DecidableEq α'] {f : α → α'} {c' : α' → β} {a : Finset α}
    (hf : Set.InjOn f (a : Set α)) (hc : ∀ u ∈ a, c' (f u) = c u) {v : α} (hv : v ∈ a) :
    vertexSign c' (a.image f) (f v) = vertexSign c a v := by
  rw [vertexSign, vertexSign, Finset.filter_image, Finset.card_image_of_injOn
    (hf.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))]
  exact congrArg (fun s : Finset α => ((-1 : ℚ)) ^ s.card)
    (Finset.filter_congr fun u hu => by rw [hc u hu, hc v hv])

/-- The signs at two vertices change by one when they are removed in the other order. -/
theorem vertexSign_mul_erase {a : Finset α} (hc : Set.InjOn c (a : Set α)) {v u : α} (hv : v ∈ a)
    (hu : u ∈ a) (hne : v ≠ u) :
    vertexSign c a v * vertexSign c (a.erase v) u =
      -(vertexSign c a u * vertexSign c (a.erase u) v) := by
  have key : ∀ x ∈ a, ∀ y : α, vertexSign c a y =
      vertexSign c (a.erase x) y * (if c x < c y then -1 else 1) := by
    intro x hx y
    simp only [vertexSign, Finset.filter_erase]
    split_ifs with h
    · rw [← pow_succ, Finset.card_erase_add_one (Finset.mem_filter.2 ⟨hx, h⟩)]
    · rw [mul_one]
      rw [Finset.erase_eq_of_notMem (a := x) (s := a.filter fun u => c u < c y)
        fun hm => h (Finset.mem_filter.1 hm).2]
  rw [key u hu v, key v hv u]
  rcases lt_or_gt_of_ne (fun e => hne (hc hv hu e) : c v ≠ c u) with h | h
  · rw [if_pos h, if_neg h.le.not_gt]
    ring
  · rw [if_pos h, if_neg h.le.not_gt]
    ring

/-- A function of two vertices of a set that changes its sign with their order has sum zero. -/
theorem sum_sum_erase_eq_zero {a : Finset α} {M : Type*} [AddCommGroup M] [IsAddTorsionFree M]
    (f : α → α → M) (hf : ∀ v ∈ a, ∀ u ∈ a, v ≠ u → f v u = -f u v) :
    ∑ v ∈ a, ∑ u ∈ a.erase v, f v u = 0 := by
  set S := ∑ v ∈ a, ∑ u ∈ a.erase v, f v u with hS
  have h : S = -S := by
    conv_lhs => rw [hS, Finset.sum_comm' (t' := a) (s' := fun u => a.erase u)
      (fun v u => by simp only [Finset.mem_erase]; tauto)]
    rw [hS, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun u hu => hf u (Finset.mem_of_mem_erase hu) v hv
      (Finset.ne_of_mem_erase hu)
  exact self_eq_neg.1 h

/-- A further vertex changes the signs of the later ones. -/
theorem vertexSign_insert {a : Finset α} {x : α} (hx : x ∉ a) (v : α) :
    vertexSign c (insert x a) v = (if c x < c v then -1 else 1) * vertexSign c a v := by
  simp only [vertexSign, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem fun hm => hx (Finset.mem_filter.1 hm).1, pow_succ']
  · rw [one_mul]

omit [DecidableEq α] in
/-- The sign of the only vertex is one. -/
theorem vertexSign_singleton (v : α) : vertexSign c {v} v = 1 := by
  simp [vertexSign, Finset.filter_singleton]

/-- The two ends of an edge have opposite signs. -/
theorem vertexSign_pair {u v : α} (hne : c u ≠ c v) :
    vertexSign c {u, v} v = -vertexSign c {u, v} u := by
  have huv : u ≠ v := fun e => hne (e ▸ rfl)
  have h1 := vertexSign_insert (c := c) (show u ∉ ({v} : Finset α) by simpa using huv) v
  have h2 := vertexSign_insert (c := c) (show v ∉ ({u} : Finset α) by simpa using huv.symm) u
  rw [Finset.pair_comm v u] at h2
  rw [h1, h2, vertexSign_singleton, vertexSign_singleton]
  rcases lt_or_gt_of_ne hne with hlt | hlt <;> simp [hlt, hlt.not_gt]

/-- In an increasing enumeration the sign at the `i`th vertex is minus one to the power `i`. -/
theorem vertexSign_of_strictMono {n : ℕ} {b : Fin n → α} (hb : StrictMono fun i => c (b i))
    (i : Fin n) : vertexSign c (Finset.univ.image b) (b i) = (-1) ^ (i : ℕ) := by
  rw [vertexSign, Finset.filter_image, Finset.card_image_of_injective _
    (fun x y e => hb.injective (congrArg c e))]
  congr 1
  rw [show (Finset.univ.filter fun j => c (b j) < c (b i)) = Finset.Iio i by
    ext j; simp [hb.lt_iff_lt], Fin.card_Iio]

end TorusTheorem
