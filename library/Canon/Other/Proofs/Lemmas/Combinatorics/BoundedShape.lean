import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith

/-!
# Young shapes with a bounded number of rows

A Young shape with at most `n` rows and `k` boxes is given by its antitone family of row lengths.
We record how boxes are added and removed, and the passage to the weight of `SL(n)`, which is
injective for a fixed number of boxes.

## Main definitions

* `Canon.BoundedShape n k`, with `CanAdd`, `CanRemove`, `add`, `remove`;
* `Canon.BoundedShape.weight`.
-/

open Finset Function

namespace Canon

/-- A family of row lengths is a shape with `k` boxes: it is antitone and adds up to `k`. -/
def IsShapeOfSize {n : ℕ} (k : ℕ) (μ : Fin n → ℕ) : Prop :=
  Antitone μ ∧ ∑ i, μ i = k

/-- Young shapes with at most `n` rows and exactly `k` boxes, by their row lengths. -/
abbrev BoundedShape (n k : ℕ) : Type :=
  {μ : Fin n → ℕ // IsShapeOfSize (n := n) k μ}

namespace BoundedShape

variable {n k : ℕ}

theorem antitone (μ : BoundedShape n k) : Antitone μ.1 := μ.2.1

theorem sum_eq (μ : BoundedShape n k) : ∑ i, μ.1 i = k := μ.2.2

theorem le_size (μ : BoundedShape n k) (i : Fin n) : μ.1 i ≤ k :=
  (single_le_sum (fun j _ => Nat.zero_le (μ.1 j)) (mem_univ i)).trans_eq μ.sum_eq

instance : Finite (BoundedShape n k) :=
  Finite.of_injective
    (fun μ (i : Fin n) => (⟨μ.1 i, Nat.lt_succ_of_le (μ.le_size i)⟩ : Fin (k + 1)))
    fun _ _ h => Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i))

noncomputable instance : Fintype (BoundedShape n k) := Fintype.ofFinite _

/-- The empty shape is the only one without boxes. -/
instance : Unique (BoundedShape n 0) where
  default := ⟨0, fun _ _ _ => le_rfl, by simp⟩
  uniq μ := Subtype.ext (funext fun i => Nat.le_zero.mp (μ.le_size i))

/-- A box can be added at the end of row `i`. -/
def CanAdd (μ : BoundedShape n k) (i : Fin n) : Prop :=
  ∀ j < i, μ.1 i + 1 ≤ μ.1 j

/-- The last box of row `i` can be removed. -/
def CanRemove (lam : BoundedShape n k) (i : Fin n) : Prop :=
  0 < lam.1 i ∧ ∀ j, i < j → lam.1 j + 1 ≤ lam.1 i

instance (μ : BoundedShape n k) : DecidablePred μ.CanAdd := fun _ => by
  unfold CanAdd; infer_instance

instance (lam : BoundedShape n k) : DecidablePred lam.CanRemove := fun _ => by
  unfold CanRemove; infer_instance

/-- The shape with one box added at the end of row `i`. -/
def add (μ : BoundedShape n k) (i : Fin n) (h : μ.CanAdd i) : BoundedShape n (k + 1) :=
  ⟨update μ.1 i (μ.1 i + 1), by
    refine ⟨fun a b hab => ?_, by
      simp [sum_update_of_mem, ← μ.sum_eq, ← sum_erase_add univ μ.1 (mem_univ i), erase_eq]
      omega⟩
    simp only [update_apply]
    split_ifs with hb ha ha
    · rfl
    · subst hb
      exact h a (lt_of_le_of_ne hab ha)
    · subst ha
      exact (μ.antitone hab).trans (Nat.le_succ _)
    · exact μ.antitone hab⟩

/-- The shape with the last box of row `i` removed. -/
def remove (lam : BoundedShape n (k + 1)) (i : Fin n) (h : lam.CanRemove i) : BoundedShape n k :=
  ⟨update lam.1 i (lam.1 i - 1), by
    refine ⟨fun a b hab => ?_, by
      have h1 := h.1
      have h2 := lam.sum_eq
      rw [← sum_erase_add univ lam.1 (mem_univ i)] at h2
      simp [sum_update_of_mem, erase_eq] at h2 ⊢
      omega⟩
    simp only [update_apply]
    split_ifs with hb ha ha
    · rfl
    · subst hb
      exact (Nat.sub_le _ _).trans (lam.antitone hab)
    · subst ha
      exact Nat.le_sub_one_of_lt (h.2 b (lt_of_le_of_ne hab (Ne.symm hb)))
    · exact lam.antitone hab⟩

@[simp]
theorem add_val (μ : BoundedShape n k) (i : Fin n) (h : μ.CanAdd i) :
    (μ.add i h).1 = update μ.1 i (μ.1 i + 1) := rfl

@[simp]
theorem remove_val (lam : BoundedShape n (k + 1)) (i : Fin n) (h : lam.CanRemove i) :
    (lam.remove i h).1 = update lam.1 i (lam.1 i - 1) := rfl

theorem CanAdd.canRemove {μ : BoundedShape n k} {i : Fin n} (h : μ.CanAdd i) :
    (μ.add i h).CanRemove i :=
  ⟨by simp, fun j hj => by
    simp only [add_val, update_self, update_of_ne hj.ne']
    exact Nat.succ_le_succ (μ.antitone hj.le)⟩

theorem CanRemove.canAdd {lam : BoundedShape n (k + 1)} {i : Fin n} (h : lam.CanRemove i) :
    (lam.remove i h).CanAdd i := fun j hj => by
  simp only [remove_val, update_self, update_of_ne hj.ne]
  rw [Nat.sub_add_cancel h.1]
  exact lam.antitone hj.le

@[simp]
theorem remove_add (μ : BoundedShape n k) (i : Fin n) (h : μ.CanAdd i) :
    (μ.add i h).remove i h.canRemove = μ :=
  Subtype.ext (by simp)

@[simp]
theorem add_remove (lam : BoundedShape n (k + 1)) (i : Fin n) (h : lam.CanRemove i) :
    (lam.remove i h).add i h.canAdd = lam :=
  Subtype.ext (by simp [Nat.sub_add_cancel h.1])

theorem remove_injective {lam : BoundedShape n (k + 1)} {i j : Fin n} (hi : lam.CanRemove i)
    (hj : lam.CanRemove j) (h : lam.remove i hi = lam.remove j hj) : i = j := by
  by_contra hne
  have := congrFun (congrArg Subtype.val h) i
  simp [update_of_ne hne] at this
  have := hi.1
  omega

theorem add_injective {μ : BoundedShape n k} {i j : Fin n} (hi : μ.CanAdd i) (hj : μ.CanAdd j)
    (h : μ.add i hi = μ.add j hj) : i = j := by
  by_contra hne
  have := congrFun (congrArg Subtype.val h) i
  simp [update_of_ne hne] at this

/-- The relation that `lam` is obtained from `μ` by adding one box. -/
def Covers (μ : BoundedShape n k) (lam : BoundedShape n (k + 1)) : Prop :=
  ∃ i, lam.1 = update μ.1 i (μ.1 i + 1)

theorem covers_add (μ : BoundedShape n k) (i : Fin n) (h : μ.CanAdd i) : μ.Covers (μ.add i h) :=
  ⟨i, rfl⟩

theorem covers_remove (lam : BoundedShape n (k + 1)) (i : Fin n) (h : lam.CanRemove i) :
    (lam.remove i h).Covers lam :=
  ⟨i, by simp [Nat.sub_add_cancel h.1]⟩

theorem Covers.exists_add {μ : BoundedShape n k} {lam : BoundedShape n (k + 1)}
    (h : μ.Covers lam) : ∃ i, ∃ hi : μ.CanAdd i, lam = μ.add i hi := by
  obtain ⟨i, hi⟩ := h
  refine ⟨i, fun j hj => ?_, Subtype.ext hi⟩
  have := lam.antitone hj.le
  simpa [hi, update_of_ne hj.ne] using this

theorem Covers.exists_remove {μ : BoundedShape n k} {lam : BoundedShape n (k + 1)}
    (h : μ.Covers lam) : ∃ i, ∃ hi : lam.CanRemove i, μ = lam.remove i hi := by
  obtain ⟨i, hi, rfl⟩ := h.exists_add
  exact ⟨i, hi.canRemove, (remove_add μ i hi).symm⟩

/-- A non-empty shape has a removable box. -/
theorem exists_canRemove (lam : BoundedShape n (k + 1)) : ∃ i, lam.CanRemove i := by
  have hne : (univ.filter fun i => 0 < lam.1 i).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h
    have h2 := lam.sum_eq
    rw [sum_eq_zero fun i hi => by simpa using h hi] at h2
    omega
  refine ⟨max' _ hne, (mem_filter.mp (max'_mem _ hne)).2, fun j hj => ?_⟩
  have hj0 : ¬ 0 < lam.1 j := fun h =>
    absurd (le_max' _ j (mem_filter.mpr ⟨mem_univ j, h⟩)) (not_le.mpr hj)
  have := (mem_filter.mp (max'_mem _ hne)).2
  omega

/-- The weight of `SL(n)` of a shape, in fundamental weights. -/
def weight (μ : BoundedShape n k) : Fin (n - 1) → ℤ :=
  fun j => (μ.1 ⟨j, by omega⟩ : ℤ) - μ.1 ⟨j + 1, by omega⟩

theorem weight_nonneg (μ : BoundedShape n k) (j : Fin (n - 1)) : 0 ≤ μ.weight j := by
  have h := μ.antitone (a := ⟨j, by omega⟩) (b := ⟨j + 1, by omega⟩)
    (Fin.mk_le_mk.mpr (Nat.le_succ _))
  simp only [weight]
  omega

/-- For a fixed number of boxes the weight determines the shape. -/
theorem weight_injective : Injective (weight (n := n) (k := k)) := by
  intro μ ν h
  rcases n with _ | m
  · exact Subtype.ext (funext fun i => i.elim0)
  have step : ∀ i : Fin (m + 1), (μ.1 i : ℤ) - ν.1 i = μ.1 0 - ν.1 0 := by
    intro i
    induction i using Fin.induction with
    | zero => rfl
    | succ j ih =>
      have := congrFun h ⟨j, j.isLt⟩
      simp only [weight] at this
      have e1 : (⟨(j : ℕ), by omega⟩ : Fin (m + 1)) = j.castSucc := rfl
      have e2 : (⟨(j : ℕ) + 1, by omega⟩ : Fin (m + 1)) = j.succ := rfl
      rw [e1, e2] at this
      omega
  have hsum : (∑ i, ((μ.1 i : ℤ) - ν.1 i)) = 0 := by
    rw [sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, μ.sum_eq, ν.sum_eq, sub_self]
  rw [sum_congr rfl fun i _ => step i, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have h0 : (μ.1 0 : ℤ) - ν.1 0 = 0 :=
    (mul_eq_zero.mp hsum).resolve_left (by exact_mod_cast Nat.succ_ne_zero m)
  exact Subtype.ext (funext fun i => by have := step i; omega)

/-- Adding a full column. -/
def addColumn (ν : BoundedShape n k) : BoundedShape n (k + n) :=
  ⟨fun i => ν.1 i + 1, fun _ _ h => Nat.succ_le_succ (ν.antitone h), by
    rw [sum_add_distrib, ν.sum_eq, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]⟩

theorem weight_addColumn (ν : BoundedShape n k) : ν.addColumn.weight = ν.weight := by
  funext j; simp [weight, addColumn]

end BoundedShape

end Canon
