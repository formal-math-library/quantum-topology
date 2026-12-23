/-
A point of a permutohedron determines its chain and its parameters.
-/
import Canon.Lemmas.Burnside.CubeLaxIso
import Canon.Lemmas.StatementNotions.FlowCategory.Composites
import Canon.Lemmas.StatementNotions.KhovanovFlow.ChainPoint
import Mathlib.Tactic.LinearCombination

/-!
# The chain of a point of a permutohedron is unique

The point of a sequence of non-identity morphisms of the cube with parameters less than `1`
determines the sequence and the parameters. The coordinates that drop last are those with the
smallest value, and the rest follows by induction on the length, for the points from which a
multiple of the weights is subtracted.

## Main results

* `StatementNotions.KhovanovFlow.eq_of_chainPoint_eq`: the uniqueness.
-/

open CategoryTheory Finset Burnside

namespace StatementNotions.KhovanovFlow

variable {n : ℕ} {u v v' w : Cube n}

/-- The coordinates of the point of a sequence with one more morphism, from which a multiple of the
weights is subtracted, for a coordinate that drops before the last morphism. -/
theorem chainPoint_cons_sub_of_mem (p : Quiver.Path u v) (f : v ⟶ w) (t : ℕ → unitInterval)
    (m : ℝ) {i : Fin n} (hi : i ∈ dropped u v) :
    chainPoint (p.cons f) t i - m / 2 * chainWeight (p.cons f) t i =
      chainPoint p t i - (#(dropped v w) + m * t p.length) / 2 * chainWeight p t i +
        #(dropped v w) := by
  rw [chainPoint_cons, chainWeight_cons, glue, if_pos hi, if_neg (notMem_dropped_of_mem hi)]
  ring

/-- The coordinates of the point of a sequence with one more morphism, from which a multiple of the
weights is subtracted, for a coordinate that drops at the last morphism. -/
theorem chainPoint_cons_sub_of_mem' (p : Quiver.Path u v) (f : v ⟶ w) (t : ℕ → unitInterval)
    (m : ℝ) {i : Fin n} (hi : i ∈ dropped v w) :
    chainPoint (p.cons f) t i - m / 2 * chainWeight (p.cons f) t i =
      (1 + #(dropped v w) + ∑ j, chainWeight p t j - m * t p.length) / 2 := by
  have h := notMem_dropped_of_mem' (u := u) hi
  rw [chainPoint_cons, chainWeight_cons, glue, if_neg h, if_pos hi, if_pos hi,
    chainWeight_of_notMem p t h]
  ring

/-- A coordinate that drops along a sequence with one more morphism drops before the last morphism
or at the last morphism. -/
theorem mem_dropped_cons (p : Quiver.Path u v) (f : v ⟶ w) {i : Fin n} :
    i ∈ dropped u w ↔ i ∈ dropped u v ∨ i ∈ dropped v w := by
  rw [← dropped_union_dropped (composePath p) f, mem_union]

/-- A lower bound for the coordinates of the point of a sequence, from which a multiple of the
weights is subtracted. -/
theorem le_chainPoint_sub (p : Quiver.Path u v) (t : ℕ → unitInterval) {m : ℝ} (hm : 0 ≤ m)
    {i : Fin n} (hi : i ∈ dropped u v) :
    (1 + ∑ j, chainWeight p t j - m) / 2 ≤ chainPoint p t i - m / 2 * chainWeight p t i := by
  induction p generalizing m with
  | nil => exact absurd hi (by rw [dropped_self]; exact notMem_empty i)
  | @cons v w p f ih =>
    have h₀ : 0 ≤ ∑ j, chainWeight p t j := sum_nonneg fun j _ => chainWeight_nonneg p t j
    have h₁ : (0 : ℝ) ≤ #(dropped v w) := Nat.cast_nonneg _
    have h₂ := (t p.length).2
    have h₃ : 0 ≤ (1 - (t p.length : ℝ)) * (∑ j, chainWeight p t j + #(dropped v w) + m) :=
      mul_nonneg (sub_nonneg.mpr h₂.2) (by linarith)
    rw [sum_chainWeight_cons]
    rcases (mem_dropped_cons p f).mp hi with h | h
    · have := ih (m := #(dropped v w) + m * t p.length)
        (add_nonneg h₁ (mul_nonneg hm h₂.1)) h
      rw [chainPoint_cons_sub_of_mem p f t m h]
      nlinarith
    · rw [chainPoint_cons_sub_of_mem' p f t m h]
      nlinarith

/-- The lower bound is strict if the last parameter is less than `1`. -/
theorem lt_chainPoint_sub (p : Quiver.Path u v) (f : v ⟶ w) (t : ℕ → unitInterval) {m : ℝ}
    (hm : 0 ≤ m) (hf : (dropped v w).Nonempty) (ht : t p.length ≠ 1) {i : Fin n}
    (hi : i ∈ dropped u w) : (1 + ∑ j, chainWeight (p.cons f) t j - m) / 2 <
      chainPoint (p.cons f) t i - m / 2 * chainWeight (p.cons f) t i := by
  have h₀ : 0 ≤ ∑ j, chainWeight p t j := sum_nonneg fun j _ => chainWeight_nonneg p t j
  have h₁ : (0 : ℝ) < #(dropped v w) := Nat.cast_pos.mpr hf.card_pos
  have h₂ := (t p.length).2
  have h₃ : 0 < (1 - (t p.length : ℝ)) * (∑ j, chainWeight p t j + #(dropped v w) + m) :=
    mul_pos (sub_pos.mpr (lt_of_le_of_ne h₂.2 fun h => ht (Subtype.ext h))) (by linarith)
  rw [sum_chainWeight_cons]
  rcases (mem_dropped_cons p f).mp hi with h | h
  · have := le_chainPoint_sub p t (m := #(dropped v w) + m * t p.length)
      (add_nonneg h₁.le (mul_nonneg hm h₂.1)) h
    rw [chainPoint_cons_sub_of_mem p f t m h]
    nlinarith
  · rw [chainPoint_cons_sub_of_mem' p f t m h]
    nlinarith

/-- A non-identity morphism drops a coordinate. -/
theorem dropped_nonempty (f : v ⟶ w) (hf : ∀ h, f ≠ eqToHom h) : (dropped v w).Nonempty := by
  rw [nonempty_iff_ne_empty]
  intro h
  refine hf ?_ (Subsingleton.elim _ _)
  obtain ⟨v⟩ := v
  obtain ⟨w⟩ := w
  refine congrArg Cube.mk (funext fun i => le_antisymm (not_lt.mp fun hi => ?_) (f.down.down i))
  exact notMem_empty i (h ▸ mem_filter.mpr ⟨mem_univ i, hi⟩)

/-- The coordinates that drop last are those with the smallest value. -/
theorem mem_dropped_iff_forall_le (p : Quiver.Path u v) (f : v ⟶ w) (t : ℕ → unitInterval) {m : ℝ}
    (hm : 0 ≤ m) (hp : NoIdentity (p.cons f)) (ht : ∀ j, j + 1 < (p.cons f).length → t j ≠ 1)
    {i : Fin n} (hi : i ∈ dropped u w) : i ∈ dropped v w ↔ ∀ j ∈ dropped u w,
      chainPoint (p.cons f) t i - m / 2 * chainWeight (p.cons f) t i ≤
        chainPoint (p.cons f) t j - m / 2 * chainWeight (p.cons f) t j := by
  rw [noIdentity_cons] at hp
  have h₁ : (0 : ℝ) ≤ #(dropped v w) + m * t p.length :=
    add_nonneg (Nat.cast_nonneg _) (mul_nonneg hm (t p.length).2.1)
  constructor
  · intro h j hj
    rw [chainPoint_cons_sub_of_mem' p f t m h]
    rcases (mem_dropped_cons p f).mp hj with h' | h'
    · have := le_chainPoint_sub p t h₁ h'
      rw [chainPoint_cons_sub_of_mem p f t m h']
      linarith
    · rw [chainPoint_cons_sub_of_mem' p f t m h']
  · intro h
    refine ((mem_dropped_cons p f).mp hi).resolve_left fun h' => ?_
    obtain ⟨j, hj⟩ := dropped_nonempty f hp.2
    have h₂ := h j ((mem_dropped_cons p f).mpr (Or.inr hj))
    rw [chainPoint_cons_sub_of_mem' p f t m hj, chainPoint_cons_sub_of_mem p f t m h'] at h₂
    cases p with
    | nil => exact notMem_empty i (dropped_self u ▸ h')
    | cons p e =>
      have h₃ := lt_chainPoint_sub p e t h₁
        (dropped_nonempty e ((noIdentity_cons p e).mp hp.1).2)
        (ht p.length (by simp only [Quiver.Path.length_cons]; omega)) h'
      linarith

/-- **The chain of a point of a permutohedron is unique**, for the points from which a multiple of
the weights is subtracted. -/
theorem eq_of_chainPoint_sub_eq (p : Quiver.Path u v) : ∀ (p' : Quiver.Path u v)
    (t t' : ℕ → unitInterval) {m : ℝ}, 0 ≤ m → NoIdentity p → NoIdentity p' →
      (∀ j, j + 1 < p.length → t j ≠ 1) → (∀ j, j + 1 < p'.length → t' j ≠ 1) →
      ∑ i, chainWeight p t i = ∑ i, chainWeight p' t' i →
      (∀ i, chainPoint p t i - m / 2 * chainWeight p t i =
        chainPoint p' t' i - m / 2 * chainWeight p' t' i) →
      p = p' ∧ ∀ j, j < p.length → t j = t' j := by
  induction p with
  | nil =>
    intro p' t t' m _ _ hp' _ _ _ _
    have := Cube.weight_add_length_le p' hp'
    exact ⟨(Quiver.Path.eq_nil_of_length_zero p' (by omega)).symm,
      fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | @cons v w p f ih =>
    intro p' t t' m hm hp hp' ht ht' hsum h
    cases p' with
    | nil =>
      have := Cube.weight_add_length_le _ hp
      rw [Quiver.Path.length_cons] at this
      omega
    | @cons v' _ p' f' =>
      have hd : dropped v w = dropped v' w := by
        ext i
        by_cases hi : i ∈ dropped u w
        · rw [mem_dropped_iff_forall_le p f t hm hp ht hi,
            mem_dropped_iff_forall_le p' f' t' hm hp' ht' hi]
          exact forall₂_congr fun j _ => by rw [h i, h j]
        · exact iff_of_false (fun h' => hi ((mem_dropped_cons p f).mpr (Or.inr h')))
            fun h' => hi ((mem_dropped_cons p' f').mpr (Or.inr h'))
      obtain rfl := FlowCategory.vertex_eq_of_dropped_eq f f' hd
      obtain rfl : f = f' := Subsingleton.elim _ _
      rw [noIdentity_cons] at hp hp'
      obtain ⟨i, hi⟩ := dropped_nonempty f hp.2
      have h₀ : 0 ≤ ∑ j, chainWeight p t j := sum_nonneg fun j _ => chainWeight_nonneg p t j
      have h₁ : (0 : ℝ) < #(dropped v w) := Nat.cast_pos.mpr (card_pos.mpr ⟨i, hi⟩)
      have h₂ := h i
      rw [chainPoint_cons_sub_of_mem' p f t m hi, chainPoint_cons_sub_of_mem' p' f t' m hi] at h₂
      rw [sum_chainWeight_cons, sum_chainWeight_cons] at hsum
      have h₃ : ((t p.length : ℝ) - t' p'.length) *
          (∑ j, chainWeight p t j + #(dropped v w) + m * t' p'.length) = 0 := by
        linear_combination hsum - 2 * (t' p'.length : ℝ) * h₂
      have h₄ : (t p.length : ℝ) = t' p'.length := by
        refine sub_eq_zero.mp ((mul_eq_zero.mp h₃).resolve_right (ne_of_gt ?_))
        have := mul_nonneg hm (t' p'.length).2.1
        linarith
      have h₅ : ∑ j, chainWeight p t j = ∑ j, chainWeight p' t' j := by
        rw [h₄] at h₂
        linarith
      have h₆ := ih p' t t' (m := #(dropped v w) + m * t p.length)
        (add_nonneg h₁.le (mul_nonneg hm (t p.length).2.1)) hp.1 hp'.1
        (fun j hj => ht j (by rw [Quiver.Path.length_cons]; omega))
        (fun j hj => ht' j (by rw [Quiver.Path.length_cons]; omega)) h₅ fun j => by
          by_cases hj : j ∈ dropped u v
          · have := h j
            rw [chainPoint_cons_sub_of_mem p f t m hj, chainPoint_cons_sub_of_mem p' f t' m hj,
              ← h₄] at this
            linarith
          · rw [(chainPoint_mem_permutohedron p t).1 j hj,
              (chainPoint_mem_permutohedron p' t').1 j hj, chainWeight_of_notMem p t hj,
              chainWeight_of_notMem p' t' hj]
      obtain ⟨rfl, h₆⟩ := h₆
      refine ⟨rfl, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact h₆ j hj
      · exact Subtype.ext h₄

/-- **The chain of a point of a permutohedron is unique.** Two sequences of non-identity morphisms
with the same ends, with parameters less than `1` between their morphisms, and with the same point
are equal and have the same parameters. -/
theorem eq_of_chainPoint_eq (p p' : Quiver.Path u v) (t t' : ℕ → unitInterval)
    (hp : NoIdentity p) (hp' : NoIdentity p') (ht : ∀ j, j + 1 < p.length → t j ≠ 1)
    (ht' : ∀ j, j + 1 < p'.length → t' j ≠ 1) (h : chainPoint p t = chainPoint p' t') :
    p = p' ∧ ∀ j, j + 1 < p.length → t j = t' j := by
  have key : ∀ (q : Quiver.Path u v) (s : ℕ → unitInterval),
      ∑ i, chainWeight q (Function.update s (q.length - 1) 0) i = 0 := by
    intro q s
    cases q with
    | nil => exact sum_const_zero
    | cons q f =>
      rw [sum_chainWeight_cons, Quiver.Path.length_cons, Nat.add_sub_cancel, Function.update_self]
      exact zero_mul _
  have hc : ∀ (q : Quiver.Path u v) (s : ℕ → unitInterval),
      chainPoint q (Function.update s (q.length - 1) 0) = chainPoint q s := fun q s =>
    chainPoint_congr q fun j hj => Function.update_of_ne (by omega) _ _
  have h₁ := eq_of_chainPoint_sub_eq p p' (Function.update t (p.length - 1) 0)
    (Function.update t' (p'.length - 1) 0) le_rfl hp hp'
    (fun j hj => by rw [Function.update_of_ne (by omega)]; exact ht j hj)
    (fun j hj => by rw [Function.update_of_ne (by omega)]; exact ht' j hj)
    ((key p t).trans (key p' t').symm) fun i => by rw [hc, hc, h]; ring
  obtain ⟨rfl, h₁⟩ := h₁
  refine ⟨rfl, fun j hj => ?_⟩
  have := h₁ j (by omega)
  rwa [Function.update_of_ne (by omega), Function.update_of_ne (by omega)] at this

end StatementNotions.KhovanovFlow
