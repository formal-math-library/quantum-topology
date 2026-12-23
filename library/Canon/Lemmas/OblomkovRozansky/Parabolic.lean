import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.LinearCombination

/-!
# Crossings on any number of strands

The graph closure of a crossing of adjacent strands consists of an upper triangular `X` and an
invertible `g` in the parabolic of the two strands with one equation on the block of the two
strands. A path of crossings composes them: the next crossing sees the conjugate of `X` by the
ones before it, and the path remembers the product. The images of paths are the fibre products
that occur in convolutions of generators of Oblomkov and Rozansky.

Taking the block of a window of consecutive strands is multiplicative on matrices that are block
triangular for the window. So crossings inside a window reduce to the block, and crossings in
disjoint windows commute.
-/

namespace OblomkovRozansky

open Matrix

variable {A : Type*} [CommRing A] {n : ℕ}

/-- The map that merges the indices of a window of `m` consecutive indices starting at `i`. -/
def window (i m k : ℕ) : ℕ := if i ≤ k ∧ k < i + m then i else k

theorem window_monotone (i m : ℕ) : Monotone (window i m) := fun _ _ h => by
  unfold window
  split_ifs <;> omega

theorem window_lt_window {i m k l : ℕ} (h : l < k) (hne : ¬(i ≤ l ∧ k < i + m)) :
    window i m l < window i m k := by
  unfold window
  split_ifs <;> omega

theorem window_add (i t m k : ℕ) : window (i + t) m (i + k) = i + window t m k := by
  unfold window
  split_ifs <;> omega

/-- Matrices that are zero below the diagonal outside the window. -/
abbrev IsParabolic (i m : ℕ) (M : Matrix (Fin n) (Fin n) A) : Prop :=
  M.BlockTriangular fun k : Fin n => window i m k

/-- A block triangular matrix stays so after merging blocks monotonically. -/
theorem blockTriangular_merge {α β : Type*} [LinearOrder α] [Preorder β]
    {M : Matrix (Fin n) (Fin n) A} {b : Fin n → α} (hM : M.BlockTriangular b) {φ : α → β}
    (hφ : Monotone φ) : M.BlockTriangular (φ ∘ b) := fun _ _ h =>
  hM (lt_of_not_ge fun hge => (hφ hge).not_gt h)

theorem isParabolic_of_isUpperTriangular {M : Matrix (Fin n) (Fin n) A}
    (hM : M.IsUpperTriangular) (i m : ℕ) : IsParabolic i m M :=
  blockTriangular_merge hM
    (φ := fun k : Fin n => window i m k) fun _ _ h => window_monotone i m (Fin.le_def.1 h)

/-- The parabolic of a window is inside that of a larger one. -/
theorem IsParabolic.of_le {i m j m' : ℕ} {M : Matrix (Fin n) (Fin n) A} (hM : IsParabolic i m M)
    (hji : j ≤ i) (him : i + m ≤ j + m') : IsParabolic j m' M := by
  have e : (fun k : Fin n => window j m' k) = window j m' ∘ fun k : Fin n => window i m k := by
    funext k
    simp only [Function.comp_apply, window]
    split_ifs <;> omega
  rw [IsParabolic, e]
  exact blockTriangular_merge hM (window_monotone j m')

/-- A left inverse of a block triangular matrix is block triangular. -/
theorem blockTriangular_of_mul_eq_one {α : Type*} [LinearOrder α] {b : Fin n → α}
    {M M' : Matrix (Fin n) (Fin n) A} (hM : M.BlockTriangular b) (h : M' * M = 1) :
    M'.BlockTriangular b := by
  let := invertibleOfLeftInverse M M' h
  rw [← inv_eq_left_inv h]
  exact blockTriangular_inv_of_blockTriangular hM

/-- A matrix with a given block in the window and the entries of `M` elsewhere. -/
def replaceWindow {m : ℕ} (i : ℕ) (M : Matrix (Fin n) (Fin n) A) (p : Matrix (Fin m) (Fin m) A) :
    Matrix (Fin n) (Fin n) A := fun k l =>
  if hkl : (i ≤ k ∧ (k : ℕ) < i + m) ∧ i ≤ l ∧ (l : ℕ) < i + m then
    p ⟨k - i, by omega⟩ ⟨l - i, by omega⟩
  else M k l

/-- The identity with a given block in the window. -/
def embedWindow {m : ℕ} (i : ℕ) (p : Matrix (Fin m) (Fin m) A) : Matrix (Fin n) (Fin n) A :=
  replaceWindow i 1 p

section Block

variable {i m : ℕ} (h : i + m ≤ n)

/-- The indices of a window. -/
def windowIdx (a : Fin m) : Fin n := ⟨i + a, by omega⟩

theorem window_windowIdx (a : Fin m) : window i m (windowIdx h a) = i :=
  if_pos ⟨Nat.le_add_right _ _, Nat.add_lt_add_left a.2 _⟩

theorem windowIdx_cases (k : Fin n) :
    (∃ a, windowIdx h a = k) ∨ (k : ℕ) < i ∨ i + m ≤ k := by
  by_cases hk : i ≤ k ∧ (k : ℕ) < i + m
  · exact .inl ⟨⟨k - i, by omega⟩, Fin.ext (Nat.add_sub_cancel' hk.1)⟩
  · exact .inr (by omega)

theorem windowIdx_windowIdx {t k : ℕ} (htm : t + k ≤ m) (ht : i + t + k ≤ n) (a : Fin k) :
    windowIdx h (windowIdx htm a) = windowIdx ht a :=
  Fin.ext (Nat.add_assoc _ _ _).symm

/-- The block of a window. -/
def block (M : Matrix (Fin n) (Fin n) A) : Matrix (Fin m) (Fin m) A :=
  M.submatrix (windowIdx h) (windowIdx h)

omit [CommRing A] in
theorem block_apply (M : Matrix (Fin n) (Fin n) A) (a b : Fin m) :
    block h M a b = M (windowIdx h a) (windowIdx h b) := rfl

omit [CommRing A] in
/-- A block of a block is a block. -/
theorem block_block {t k : ℕ} (htm : t + k ≤ m) (ht : i + t + k ≤ n)
    (M : Matrix (Fin n) (Fin n) A) : block htm (block h M) = block ht M := by
  ext a b
  simp only [block_apply, windowIdx_windowIdx h htm ht]

theorem block_one : block h (1 : Matrix (Fin n) (Fin n) A) = 1 := by
  refine submatrix_one _ fun a b hab => Fin.ext ?_
  simpa [windowIdx] using hab

theorem block_isUpperTriangular {M : Matrix (Fin n) (Fin n) A} (hM : M.IsUpperTriangular) :
    (block h M).IsUpperTriangular := fun a b hab =>
  hM (show windowIdx h b < windowIdx h a from Nat.add_lt_add_left hab _)

/-- The block is multiplicative on matrices with zeros to the left and below the window. -/
theorem block_mul_of_blockTriangular {α : Type*} [Preorder α] {b : Fin n → α}
    (hb : ∀ (k : Fin n) a, ((k : ℕ) < i → b k < b (windowIdx h a)) ∧
      (i + m ≤ k → b (windowIdx h a) < b k))
    {M N : Matrix (Fin n) (Fin n) A} (hM : M.BlockTriangular b) (hN : N.BlockTriangular b) :
    block h (M * N) = block h M * block h N := by
  ext x y
  rw [block_apply, mul_apply, mul_apply]
  simp only [block_apply]
  rw [← Finset.sum_image (s := Finset.univ) (g := windowIdx h)
    (f := fun k => M (windowIdx h x) k * N k (windowIdx h y))
    fun a _ c _ hac => Fin.ext (by simpa [windowIdx] using hac)]
  refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
  rcases windowIdx_cases h k with ⟨a, rfl⟩ | hlt | hge
  · exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ a)) hk
  · rw [hM ((hb k x).1 hlt), zero_mul]
  · rw [hN ((hb k y).2 hge), mul_zero]

theorem block_mul {M N : Matrix (Fin n) (Fin n) A} (hM : IsParabolic i m M)
    (hN : IsParabolic i m N) : block h (M * N) = block h M * block h N := by
  refine block_mul_of_blockTriangular h (fun k a => ?_) hM hN
  have := a.2
  rw [window_windowIdx]
  unfold window
  constructor <;> intro hk <;> split_ifs <;> omega

/-- A parabolic matrix with upper triangular block is upper triangular. -/
theorem isUpperTriangular_of_block {M : Matrix (Fin n) (Fin n) A} (hM : IsParabolic i m M)
    (hb : (block h M).IsUpperTriangular) : M.IsUpperTriangular := by
  intro k l hlk
  have hlk' : (l : ℕ) < k := hlk
  by_cases hw : i ≤ (l : ℕ) ∧ (k : ℕ) < i + m
  swap
  · exact hM (window_lt_window hlk' hw)
  obtain ⟨a, ha⟩ := (windowIdx_cases h k).resolve_right (by omega)
  obtain ⟨c, hc⟩ := (windowIdx_cases h l).resolve_right (by omega)
  subst ha hc
  exact hb (show c < a from Fin.lt_def.2 (Nat.lt_of_add_lt_add_left hlk'))

omit [CommRing A] in
theorem block_replaceWindow (M : Matrix (Fin n) (Fin n) A) (p : Matrix (Fin m) (Fin m) A) :
    block h (replaceWindow i M p) = p := by
  ext a b
  simp [block_apply, replaceWindow, windowIdx]

omit [CommRing A] in
/-- A matrix is determined by its block and its entries elsewhere. -/
theorem replaceWindow_block (M : Matrix (Fin n) (Fin n) A) :
    replaceWindow i M (block h M) = M := by
  ext k l
  unfold replaceWindow
  split_ifs with hkl
  · rw [block_apply]
    congr 1 <;> exact Fin.ext (by simp only [windowIdx]; omega)
  · rfl

theorem isParabolic_replaceWindow {M : Matrix (Fin n) (Fin n) A} (hM : M.IsUpperTriangular)
    (p : Matrix (Fin m) (Fin m) A) : IsParabolic i m (replaceWindow i M p) := by
  intro k l hlk
  have hne : ¬((i ≤ k ∧ (k : ℕ) < i + m) ∧ i ≤ l ∧ (l : ℕ) < i + m) := by
    simp only [window] at hlk
    split_ifs at hlk <;> omega
  rw [replaceWindow, dif_neg hne]
  exact isParabolic_of_isUpperTriangular hM i m hlk

theorem isParabolic_embedWindow (p : Matrix (Fin m) (Fin m) A) :
    IsParabolic i m (embedWindow i p : Matrix (Fin n) (Fin n) A) :=
  isParabolic_replaceWindow blockTriangular_one p

theorem block_embedWindow (p : Matrix (Fin m) (Fin m) A) :
    block h (embedWindow i p : Matrix (Fin n) (Fin n) A) = p :=
  block_replaceWindow h 1 p

theorem block_embedWindow_of_disjoint {j l : ℕ} (hij : i + m ≤ j ∨ j + l ≤ i)
    (q : Matrix (Fin l) (Fin l) A) :
    block h (embedWindow j q : Matrix (Fin n) (Fin n) A) = 1 := by
  ext a b
  refine (dif_neg ?_).trans (congrFun (congrFun (block_one h) a) b)
  have := a.2
  simp only [windowIdx]
  omega

include h in
theorem embedWindow_one : embedWindow i (1 : Matrix (Fin m) (Fin m) A) =
    (1 : Matrix (Fin n) (Fin n) A) := by
  conv_rhs => rw [← replaceWindow_block h (1 : Matrix (Fin n) (Fin n) A), block_one]
  rfl

include h in
theorem embedWindow_mul (p q : Matrix (Fin m) (Fin m) A) :
    (embedWindow i (p * q) : Matrix (Fin n) (Fin n) A) = embedWindow i p * embedWindow i q := by
  have row : ∀ (r : Matrix (Fin m) (Fin m) A) (k l : Fin n),
      ((k : ℕ) < i ∨ i + m ≤ k) ∨ ((l : ℕ) < i ∨ i + m ≤ l) →
        (embedWindow i r : Matrix (Fin n) (Fin n) A) k l = (1 : Matrix (Fin n) (Fin n) A) k l :=
    fun r k l hkl => dif_neg (by omega)
  ext k l
  rcases windowIdx_cases h k with ⟨a, rfl⟩ | hk
  · rcases windowIdx_cases h l with ⟨b, rfl⟩ | hl
    · have key : block h (embedWindow i (p * q) : Matrix (Fin n) (Fin n) A) =
          block h (embedWindow i p * embedWindow i q) := by
        rw [block_mul h (isParabolic_embedWindow p) (isParabolic_embedWindow q),
          block_embedWindow, block_embedWindow, block_embedWindow]
      exact congrFun (congrFun key a) b
    · rw [row _ _ _ (.inr hl), mul_apply, Finset.sum_eq_single l
        (fun x _ hx => by rw [row q x l (.inr hl), one_apply_ne hx, mul_zero]) (by simp),
        row p _ _ (.inr hl), row q l l (.inr hl), one_apply_eq, mul_one]
  · rw [row _ _ _ (.inl hk), mul_apply, Finset.sum_eq_single k
      (fun x _ hx => by rw [row p k x (.inl hk), one_apply_ne (Ne.symm hx), zero_mul]) (by simp),
      row p k k (.inl hk), row q k l (.inl hk), one_apply_eq, one_mul]

include h in
theorem embedWindow_mul_eq_one {p q : Matrix (Fin m) (Fin m) A} (hpq : p * q = 1) :
    (embedWindow i p : Matrix (Fin n) (Fin n) A) * embedWindow i q = 1 := by
  rw [← embedWindow_mul h, hpq, embedWindow_one h]

/-- A parabolic matrix is its block times an upper triangular matrix. -/
theorem exists_eq_embedWindow_mul {M M' : Matrix (Fin n) (Fin n) A} (hM : IsParabolic i m M)
    (hMM : M * M' = 1) (hMM' : M' * M = 1) :
    ∃ r r' : Matrix (Fin n) (Fin n) A, r * r' = 1 ∧ r' * r = 1 ∧ r.IsUpperTriangular ∧
      block h r = 1 ∧ M = embedWindow i (block h M) * r ∧
      M' = r' * embedWindow i (block h M') := by
  have hM' := blockTriangular_of_mul_eq_one hM hMM'
  have hb : block h M * block h M' = 1 := by rw [← block_mul h hM hM', hMM, block_one]
  have hb' : block h M' * block h M = 1 := by rw [← block_mul h hM' hM, hMM', block_one]
  refine ⟨embedWindow i (block h M') * M, M' * embedWindow i (block h M), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc M, hMM, Matrix.one_mul, embedWindow_mul_eq_one h hb']
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (embedWindow i (block h M)),
      embedWindow_mul_eq_one h hb, Matrix.one_mul, hMM']
  · refine isUpperTriangular_of_block h ((isParabolic_embedWindow _).mul hM) ?_
    rw [block_mul h (isParabolic_embedWindow _) hM, block_embedWindow, hb']
    exact blockTriangular_one
  · rw [block_mul h (isParabolic_embedWindow _) hM, block_embedWindow, hb']
  · rw [← Matrix.mul_assoc, embedWindow_mul_eq_one h hb, Matrix.one_mul]
  · rw [Matrix.mul_assoc, embedWindow_mul_eq_one h hb, Matrix.mul_one]

end Block

/-- The equation of a crossing, on the block of its two strands. -/
def crossingEq (X g : Matrix (Fin 2) (Fin 2) A) : A :=
  (X 0 0 - X 1 1) * g 0 0 + X 0 1 * g 1 0

theorem crossingEq_mul_right (X g r : Matrix (Fin 2) (Fin 2) A) (hr : r 1 0 = 0) :
    crossingEq X (g * r) = r 0 0 * crossingEq X g := by
  simp only [crossingEq, mul_apply, Fin.sum_univ_two, hr, mul_zero, add_zero]
  ring

theorem crossingEq_mul_left {X r r' : Matrix (Fin 2) (Fin 2) A} (g : Matrix (Fin 2) (Fin 2) A)
    (hX : X 1 0 = 0) (hr : r 1 0 = 0) (hr' : r' 1 0 = 0) (hrr : r' * r = 1) :
    crossingEq X (r * g) = r 0 0 * crossingEq (r' * X * r) g := by
  have e00 := congrFun (congrFun hrr 0) 0
  have e01 := congrFun (congrFun hrr 0) 1
  have e11 := congrFun (congrFun hrr 1) 1
  simp [mul_apply, Fin.sum_univ_two, hr, hr'] at e00 e01 e11
  simp only [crossingEq, mul_apply, Fin.sum_univ_two, hX, hr, hr', mul_zero, zero_mul, add_zero,
    zero_add]
  linear_combination -(X 0 0 * r 0 0 * g 0 0 + X 0 0 * r 0 1 * g 1 0 + X 0 1 * r 1 1 * g 1 0) * e00
    + X 1 1 * r 0 0 * g 0 0 * e11 - X 1 1 * r 0 0 * g 1 0 * e01 + X 1 1 * g 1 0 * r 0 1 * e00

/-- A crossing conjugates an upper triangular matrix to an upper triangular one. -/
theorem conj_entry_eq_zero {X p p' : Matrix (Fin 2) (Fin 2) A} (hX : X 1 0 = 0)
    (hp : p' * p = 1) (h : crossingEq X p = 0) : (p' * X * p) 1 0 = 0 := by
  have e := congrFun (congrFun hp 1) 0
  simp [mul_apply, Fin.sum_univ_two] at e
  simp only [crossingEq] at h
  simp only [mul_apply, Fin.sum_univ_two, hX, mul_zero, add_zero]
  linear_combination p' 1 0 * h + X 1 1 * e

/-- A point of the graph closure of the crossing of the strands `i` and `i + 1`. -/
structure IsCrossing (i : ℕ) (X g g' : Matrix (Fin n) (Fin n) A) : Prop where
  le : i + 2 ≤ n
  upper : X.IsUpperTriangular
  mul_left : g * g' = 1
  mul_right : g' * g = 1
  parabolic : IsParabolic i 2 g
  eqn : crossingEq (block le X) (block le g) = 0

namespace IsCrossing

variable {i : ℕ} {X g g' r r' : Matrix (Fin n) (Fin n) A}

theorem parabolic' (h : IsCrossing i X g g') : IsParabolic i 2 g' :=
  blockTriangular_of_mul_eq_one h.parabolic h.mul_right

theorem block_conj (h : IsCrossing i X g g') {j m : ℕ} (hj : j + m ≤ n) (hji : j ≤ i)
    (him : i + 2 ≤ j + m) : block hj (g' * X * g) = block hj g' * block hj X * block hj g := by
  have hg' := h.parabolic'.of_le hji him
  have hX := isParabolic_of_isUpperTriangular h.upper j m
  rw [block_mul hj (hg'.mul hX) (h.parabolic.of_le hji him), block_mul hj hg' hX]

theorem conj_isUpperTriangular (h : IsCrossing i X g g') :
    (g' * X * g).IsUpperTriangular := by
  refine isUpperTriangular_of_block h.le
    ((h.parabolic'.mul (isParabolic_of_isUpperTriangular h.upper i 2)).mul h.parabolic) ?_
  have hb : block h.le g' * block h.le g = 1 := by
    rw [← block_mul h.le h.parabolic' h.parabolic, h.mul_right, block_one]
  intro a b hab
  obtain ⟨rfl, rfl⟩ : a = 1 ∧ b = 0 := by
    revert a b; decide
  rw [h.block_conj h.le le_rfl le_rfl]
  exact conj_entry_eq_zero (block_isUpperTriangular h.le h.upper Fin.zero_lt_one) hb h.eqn

theorem mul_upper (h : IsCrossing i X g g') (hr : r * r' = 1) (hr' : r' * r = 1)
    (hru : r.IsUpperTriangular) : IsCrossing i X (g * r) (r' * g') := by
  refine ⟨h.le, h.upper, ?_, ?_, h.parabolic.mul (isParabolic_of_isUpperTriangular hru i 2), ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc r, hr, Matrix.one_mul, h.mul_left]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc g', h.mul_right, Matrix.one_mul, hr']
  · rw [block_mul h.le h.parabolic (isParabolic_of_isUpperTriangular hru i 2),
      crossingEq_mul_right _ _ _ (block_isUpperTriangular h.le hru Fin.zero_lt_one), h.eqn,
      mul_zero]

theorem upper_mul (h : IsCrossing i (r' * X * r) g g') (hX : X.IsUpperTriangular)
    (hr : r * r' = 1) (hr' : r' * r = 1) (hru : r.IsUpperTriangular) :
    IsCrossing i X (r * g) (g' * r') := by
  have hru' : r'.IsUpperTriangular := blockTriangular_of_mul_eq_one hru hr'
  have P := fun {M : Matrix (Fin n) (Fin n) A} (hM : M.IsUpperTriangular) =>
    isParabolic_of_isUpperTriangular hM i 2
  refine ⟨h.le, hX, ?_, ?_, (P hru).mul h.parabolic, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc g, h.mul_left, Matrix.one_mul, hr]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc r', hr', Matrix.one_mul, h.mul_right]
  · have he := h.eqn
    rw [block_mul h.le ((P hru').mul (P hX)) (P hru), block_mul h.le (P hru') (P hX)] at he
    rw [block_mul h.le (P hru) h.parabolic, crossingEq_mul_left (block h.le g)
      (block_isUpperTriangular h.le hX Fin.zero_lt_one)
      (block_isUpperTriangular h.le hru Fin.zero_lt_one)
      (block_isUpperTriangular h.le hru' Fin.zero_lt_one)
      (by rw [← block_mul h.le (P hru') (P hru), hr', block_one]), he, mul_zero]

end IsCrossing

/-- `c` is the product of a path of crossings from `X` along the word, with inverse `c'`. -/
inductive IsPath :
    List ℕ → Matrix (Fin n) (Fin n) A → Matrix (Fin n) (Fin n) A → Matrix (Fin n) (Fin n) A → Prop
  | nil {X : Matrix (Fin n) (Fin n) A} : X.IsUpperTriangular → IsPath [] X 1 1
  | cons {i : ℕ} {w : List ℕ} {X g g' c c' : Matrix (Fin n) (Fin n) A} :
      IsCrossing i X g g' → IsPath w (g' * X * g) c c' → IsPath (i :: w) X (g * c) (c' * g')

namespace IsPath

variable {w : List ℕ} {X c c' r r' : Matrix (Fin n) (Fin n) A}

theorem upper (h : IsPath w X c c') : X.IsUpperTriangular := by
  cases h with
  | nil hX => exact hX
  | cons hg _ => exact hg.upper

theorem mul_eq_one (h : IsPath w X c c') : c * c' = 1 ∧ c' * c = 1 := by
  induction h with
  | nil => simp
  | @cons i w X g g' c c' hg _ ih =>
    refine ⟨?_, ?_⟩
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc c, ih.1, Matrix.one_mul, hg.mul_left]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc g', hg.mul_right, Matrix.one_mul, ih.2]

theorem isParabolic {j m : ℕ} (h : IsPath w X c c') (hw : ∀ i ∈ w, j ≤ i ∧ i + 2 ≤ j + m) :
    IsParabolic j m c ∧ IsParabolic j m c' := by
  induction h with
  | nil => exact ⟨blockTriangular_one, blockTriangular_one⟩
  | @cons i w X g g' c c' hg _ ih =>
    obtain ⟨hji, him⟩ := hw i (by simp)
    obtain ⟨hc, hc'⟩ := ih fun k hk => hw k (List.mem_cons_of_mem _ hk)
    exact ⟨(hg.parabolic.of_le hji him).mul hc, hc'.mul (hg.parabolic'.of_le hji him)⟩

/-- The product of a nonempty path absorbs upper triangular matrices on the right. -/
theorem mul_upper (h : IsPath w X c c') (hw : w ≠ []) (hr : r * r' = 1) (hr' : r' * r = 1)
    (hru : r.IsUpperTriangular) : IsPath w X (c * r) (r' * c') := by
  induction h with
  | nil => exact absurd rfl hw
  | @cons i w X g g' c c' hg hrest ih =>
    rcases w with _ | ⟨j, w⟩
    · cases hrest
      have hu := hg.mul_upper hr hr' hru
      simpa using IsPath.cons hu (.nil hu.conj_isUpperTriangular)
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc r']
      exact .cons hg (ih (List.cons_ne_nil _ _))

/-- The product of a nonempty path absorbs upper triangular matrices on the left. -/
theorem upper_mul (h : IsPath w (r' * X * r) c c') (hw : w ≠ []) (hX : X.IsUpperTriangular)
    (hr : r * r' = 1) (hr' : r' * r = 1) (hru : r.IsUpperTriangular) :
    IsPath w X (r * c) (c' * r') := by
  cases h with
  | nil => exact absurd rfl hw
  | @cons i w _ g g' c c' hg hrest =>
    rw [← Matrix.mul_assoc r, Matrix.mul_assoc c']
    refine .cons (hg.upper_mul hX hr hr' hru) ?_
    simpa only [Matrix.mul_assoc] using hrest

end IsPath

section Reduction

variable {i m : ℕ} (h : i + m ≤ n)

theorem IsCrossing.restrict {t : ℕ} {X g g' : Matrix (Fin n) (Fin n) A}
    (hg : IsCrossing (i + t) X g g') (ht : t + 2 ≤ m) :
    IsCrossing t (block h X) (block h g) (block h g') := by
  have hp := hg.parabolic.of_le (j := i) (m' := m) (by omega) (by omega)
  have hp' := hg.parabolic'.of_le (j := i) (m' := m) (by omega) (by omega)
  refine ⟨ht, block_isUpperTriangular h hg.upper, ?_, ?_, fun a b hab => hg.parabolic ?_, ?_⟩
  · rw [← block_mul h hp hp', hg.mul_left, block_one]
  · rw [← block_mul h hp' hp, hg.mul_right, block_one]
  · simp only [windowIdx, window_add] at hab ⊢
    omega
  · rw [block_block h ht hg.le, block_block h ht hg.le]
    exact hg.eqn

theorem IsCrossing.extend {t : ℕ} {p p' : Matrix (Fin m) (Fin m) A}
    {X : Matrix (Fin n) (Fin n) A} (hX : X.IsUpperTriangular)
    (hp : IsCrossing t (block h X) p p') :
    IsCrossing (i + t) X (embedWindow i p) (embedWindow i p') := by
  have ht := hp.le
  refine ⟨by omega, hX, embedWindow_mul_eq_one h hp.mul_left,
    embedWindow_mul_eq_one h hp.mul_right, ?_, ?_⟩
  · intro k l hkl
    by_cases hb : (i ≤ k ∧ (k : ℕ) < i + m) ∧ i ≤ l ∧ (l : ℕ) < i + m
    · rw [embedWindow, replaceWindow, dif_pos hb]
      refine hp.parabolic ?_
      simp only [window] at hkl ⊢
      split_ifs at hkl ⊢ <;> omega
    · rw [embedWindow, replaceWindow, dif_neg hb]
      refine one_apply_ne fun hkl' => ?_
      subst hkl'
      exact lt_irrefl _ hkl
  · rw [← block_block h ht (by omega), ← block_block h ht (by omega), block_embedWindow]
    exact hp.eqn

/-- Paths inside a window give paths in the block. -/
theorem IsPath.restrict {w : List ℕ} {X c c' : Matrix (Fin n) (Fin n) A}
    (hc : IsPath (w.map (i + ·)) X c c') (hw : ∀ t ∈ w, t + 2 ≤ m) :
    IsPath w (block h X) (block h c) (block h c') := by
  induction w generalizing X c c' with
  | nil =>
    obtain ⟨hX⟩ := hc
    rw [block_one]
    exact .nil (block_isUpperTriangular h hX)
  | cons t w ih =>
    rw [List.map_cons] at hc
    cases hc with
    | @cons _ _ _ g g' d d' hg hrest =>
      have ht := hw t (by simp)
      have hw' : ∀ s ∈ w, s + 2 ≤ m := fun s hs => hw s (List.mem_cons_of_mem _ hs)
      have hd := hrest.isParabolic (j := i) (m := m) fun s hs => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hs
        exact ⟨Nat.le_add_right _ _, by have := hw' u hu; omega⟩
      rw [block_mul h (hg.parabolic.of_le (by omega) (by omega)) hd.1,
        block_mul h hd.2 (hg.parabolic'.of_le (by omega) (by omega))]
      refine .cons (hg.restrict h ht) ?_
      rw [← hg.block_conj h (by omega) (by omega)]
      exact ih hrest hw'

/-- Paths in the block give paths inside the window. -/
theorem IsPath.extend {w : List ℕ} {p p' : Matrix (Fin m) (Fin m) A}
    {X : Matrix (Fin n) (Fin n) A} (hX : X.IsUpperTriangular) (hp : IsPath w (block h X) p p') :
    IsPath (w.map (i + ·)) X (embedWindow i p) (embedWindow i p') := by
  induction w generalizing X p p' with
  | nil =>
    cases hp
    rw [embedWindow_one h]
    exact .nil hX
  | cons t w ih =>
    cases hp with
    | @cons _ _ _ g g' d d' hg hrest =>
      rw [List.map_cons, embedWindow_mul h, embedWindow_mul h]
      have hg' := hg.extend h hX
      have ht := hg.le
      refine .cons hg' (ih hg'.conj_isUpperTriangular ?_)
      rw [hg'.block_conj h (by omega) (by omega), block_embedWindow, block_embedWindow]
      exact hrest

/-- The paths inside a window are the points of the paths in the block with free coordinates: the
upper triangular `X` and the parabolic product. -/
theorem isPath_map_iff {w : List ℕ} (hw : w ≠ []) (hwm : ∀ t ∈ w, t + 2 ≤ m)
    {X c c' : Matrix (Fin n) (Fin n) A} :
    IsPath (w.map (i + ·)) X c c' ↔ X.IsUpperTriangular ∧ IsParabolic i m c ∧ c * c' = 1 ∧
      c' * c = 1 ∧ IsPath w (block h X) (block h c) (block h c') := by
  refine ⟨fun hp => ⟨hp.upper, (hp.isParabolic fun t ht => ?_).1, hp.mul_eq_one.1, hp.mul_eq_one.2,
    hp.restrict h hwm⟩, fun ⟨hX, hc, hcc, hcc', hb⟩ => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact ⟨Nat.le_add_right _ _, by have := hwm u hu; omega⟩
  · obtain ⟨r, r', hrr, hrr', hru, -, e, e'⟩ := exists_eq_embedWindow_mul h hc hcc hcc'
    rw [e, e']
    exact (hb.extend h hX).mul_upper (by simpa using hw) hrr hrr' hru

end Reduction

/-- Crossings in disjoint windows commute. -/
theorem IsPath.far_comm {i j : ℕ} {X c c' : Matrix (Fin n) (Fin n) A}
    (h : IsPath [i, j] X c c') (hij : i + 2 ≤ j ∨ j + 2 ≤ i) : IsPath [j, i] X c c' := by
  cases h with
  | @cons _ _ _ g g' d d' hg hrest =>
  cases hrest with
  | @cons _ _ _ k k' e e' hk hrest' =>
  cases hrest'
  simp only [Matrix.mul_one, Matrix.one_mul]
  set β : Fin n → ℕ := fun l => window i 2 (window j 2 l)
  have hk2 : k.BlockTriangular β := blockTriangular_merge hk.parabolic (window_monotone i 2)
  have hg2 : g.BlockTriangular β := by
    have : (fun l : Fin n => window i 2 (window j 2 l)) =
        window j 2 ∘ fun l : Fin n => window i 2 l := by
      funext l
      simp only [Function.comp_apply, window]
      split_ifs <;> omega
    rw [show β = _ from this]
    exact blockTriangular_merge hg.parabolic (window_monotone j 2)
  have hg2' := blockTriangular_of_mul_eq_one hg2 hg.mul_right
  have hk2' := blockTriangular_of_mul_eq_one hk2 hk.mul_right
  have hup : ∀ {M : Matrix (Fin n) (Fin n) A}, M.IsUpperTriangular → M.BlockTriangular β :=
    fun hM => blockTriangular_merge hM
      fun _ _ hle => window_monotone i 2 (window_monotone j 2 (Fin.le_def.1 hle))
  have hsep : ∀ {l : ℕ} (hl : l + 2 ≤ n), l = i ∨ l = j → ∀ (x : Fin n) (a : Fin 2),
      ((x : ℕ) < l → β x < β (windowIdx hl a)) ∧ (l + 2 ≤ x → β (windowIdx hl a) < β x) := by
    intro l hl hl' x a
    simp only [β, window, windowIdx]
    constructor <;> intro hx <;> split_ifs <;> omega
  have bi := fun {M N : Matrix (Fin n) (Fin n) A} (hM : M.BlockTriangular β)
    (hN : N.BlockTriangular β) =>
      block_mul_of_blockTriangular hg.le (hsep hg.le (.inl rfl)) hM hN
  have bj := fun {M N : Matrix (Fin n) (Fin n) A} (hM : M.BlockTriangular β)
    (hN : N.BlockTriangular β) =>
      block_mul_of_blockTriangular hk.le (hsep hk.le (.inr rfl)) hM hN
  -- away from its own window a crossing is upper triangular
  have off : ∀ {M : Matrix (Fin n) (Fin n) A} {s t : ℕ} (hs : s + 2 ≤ n),
      IsParabolic t 2 M → (s + 2 ≤ t ∨ t + 2 ≤ s) → (block hs M).IsUpperTriangular := by
    intro M s t hs hM hst a b hab
    refine hM (window_lt_window (Nat.add_lt_add_left (Fin.lt_def.1 hab) _) ?_)
    have := a.2
    simp only [windowIdx]
    omega
  have hgj := off hk.le hg.parabolic hij.symm
  have hki := off hg.le hk.parabolic hij
  have hgj1 : block hk.le g' * block hk.le g = 1 := by
    rw [← bj hg2' hg2, hg.mul_right, block_one]
  have hgk : g * k * (k' * g') = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc k, hk.mul_left, Matrix.one_mul, hg.mul_left]
  have hkg : k' * g' * (g * k) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc g', hg.mul_right, Matrix.one_mul, hk.mul_right]
  -- the new first crossing is the block of the product in the window of `j`
  set p : Matrix (Fin n) (Fin n) A := embedWindow j (block hk.le (g * k))
  set p' : Matrix (Fin n) (Fin n) A := embedWindow j (block hk.le (k' * g'))
  have hbl : block hk.le (g * k) * block hk.le (k' * g') = 1 := by
    rw [← bj (hg2.mul hk2) (hk2'.mul hg2'), hgk, block_one]
  have hpp : p * p' = 1 := embedWindow_mul_eq_one hk.le hbl
  have hpp' : p' * p = 1 := mul_eq_one_comm.1 hpp
  have hfirst : IsCrossing j X p p' := by
    refine ⟨hk.le, hg.upper, hpp, hpp', isParabolic_embedWindow _, ?_⟩
    have he := hk.eqn
    rw [bj (hg2'.mul (hup hg.upper)) hg2, bj hg2' (hup hg.upper)] at he
    rw [block_embedWindow, bj hg2 hk2, crossingEq_mul_left (block hk.le k)
      (block_isUpperTriangular hk.le hg.upper Fin.zero_lt_one) (hgj Fin.zero_lt_one)
      (blockTriangular_of_mul_eq_one hgj hgj1 Fin.zero_lt_one) hgj1, he, mul_zero]
  have hp2 : p.BlockTriangular β := blockTriangular_merge hfirst.parabolic (window_monotone i 2)
  have hp2' : p'.BlockTriangular β := blockTriangular_merge hfirst.parabolic' (window_monotone i 2)
  have hq2 : (p' * (g * k)).BlockTriangular β := hp2'.mul (hg2.mul hk2)
  have hqj : block hk.le (p' * (g * k)) = 1 := by
    rw [bj hp2' (hg2.mul hk2), block_embedWindow, mul_eq_one_comm.1 hbl]
  have hsecond : IsCrossing i (p' * X * p) (p' * (g * k)) (k' * g' * p) := by
    refine ⟨hg.le, hfirst.conj_isUpperTriangular, ?_, ?_, fun x y hxy => ?_, ?_⟩
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (g * k), hgk, Matrix.one_mul, hpp']
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc p, hpp, Matrix.one_mul, hkg]
    · by_cases hβ : β y < β x
      · exact hq2 hβ
      have hlt : (y : ℕ) < x := lt_of_not_ge fun hle => (window_monotone i 2 hle).not_gt hxy
      obtain ⟨a, ha⟩ := (windowIdx_cases hk.le x).resolve_right (by
        simp only [β, window] at hβ hxy
        split_ifs at hβ hxy <;> omega)
      obtain ⟨b, hb⟩ := (windowIdx_cases hk.le y).resolve_right (by
        simp only [β, window] at hβ hxy
        split_ifs at hβ hxy <;> omega)
      subst ha hb
      refine (congrFun (congrFun hqj a) b).trans (one_apply_ne fun hab => ?_)
      subst hab
      exact lt_irrefl _ hlt
    · rw [bi (hp2'.mul (hup hg.upper)) hp2, bi hp2' (hup hg.upper), bi hp2' (hg2.mul hk2),
        block_embedWindow_of_disjoint hg.le hij, block_embedWindow_of_disjoint hg.le hij,
        Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, bi hg2 hk2,
        crossingEq_mul_right _ _ _ (hki Fin.zero_lt_one), hg.eqn, mul_zero]
  have := IsPath.cons hfirst (.cons hsecond (.nil hsecond.conj_isUpperTriangular))
  simp only [Matrix.mul_one, Matrix.one_mul] at this
  rwa [← Matrix.mul_assoc p, hpp, Matrix.one_mul, Matrix.mul_assoc (k' * g'), hpp,
    Matrix.mul_one] at this

end OblomkovRozansky
