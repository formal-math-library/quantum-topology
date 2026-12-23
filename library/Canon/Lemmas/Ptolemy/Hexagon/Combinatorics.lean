/-
The face form of the Ptolemy coordinates of one triangle.
-/
import Canon.Lemmas.Ptolemy.Hexagon.Jet
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The face form of a triangle

The sum over the small triangles of the pairings of the three logarithmic derivatives at their
sides, and the sum along the three sides of the large triangle of the pairings of consecutive
ones; how both change when the size grows by one.

## Main definitions

* `Ptolemy.Jet.wedge`, `Ptolemy.Jet.faceForm`, `Ptolemy.Jet.sideForm`.

## Main results

* `Ptolemy.Jet.faceForm_succ`, `Ptolemy.Jet.sideForm_succ_row`: the recursion in the size.
-/

noncomputable section

open Finset

namespace Ptolemy.Jet

/-- The pairing of two pairs of derivatives. -/
def wedge (u v : Fin 2 → ℂ) : ℂ := u 0 * v 1 - u 1 * v 0

lemma wedge_sub_left (u u' v : Fin 2 → ℂ) : wedge (u - u') v = wedge u v - wedge u' v := by
  simp only [wedge, Pi.sub_apply]
  ring

lemma wedge_sub_right (u v v' : Fin 2 → ℂ) : wedge u (v - v') = wedge u v - wedge u v' := by
  simp only [wedge, Pi.sub_apply]
  ring

lemma wedge_swap (u v : Fin 2 → ℂ) : wedge v u = -wedge u v := by
  simp only [wedge]
  ring

@[simp] lemma wedge_zero_left (v : Fin 2 → ℂ) : wedge 0 v = 0 := by simp [wedge]

@[simp] lemma wedge_zero_right (u : Fin 2 → ℂ) : wedge u 0 = 0 := by simp [wedge]

variable (L : ℕ → ℕ → ℕ → Fin 2 → ℂ)

/-- The term of the small triangle with lowest corner `(a, b, m)`. -/
def smallTriangle (a b m : ℕ) : ℂ :=
  wedge (L a (b + 1) (m + 1)) (L (a + 1) b (m + 1)) +
    wedge (L (a + 1) b (m + 1)) (L (a + 1) (b + 1) m) +
    wedge (L (a + 1) (b + 1) m) (L a (b + 1) (m + 1))

/-- The sum over the small triangles of the triangle of size `n`. -/
def faceForm (n : ℕ) : ℂ :=
  ∑ a ∈ range (n - 1), ∑ b ∈ range (n - 1 - a), smallTriangle L a b (n - 2 - a - b)

/-- The sum along the three sides of the triangle of size `n`. -/
def sideForm (n : ℕ) : ℂ :=
  (∑ k ∈ range n, wedge (L (n - k) k 0) (L (n - (k + 1)) (k + 1) 0)) +
    (∑ k ∈ range n, wedge (L 0 (n - k) k) (L 0 (n - (k + 1)) (k + 1))) +
    ∑ k ∈ range n, wedge (L k 0 (n - k)) (L (k + 1) 0 (n - (k + 1)))

lemma faceForm_succ (m : ℕ) :
    faceForm L (m + 1) =
      ∑ b ∈ range m, smallTriangle L 0 b (m - 1 - b) + faceForm (fun a => L (a + 1)) m := by
  obtain - | m := m
  · simp [faceForm]
  simp only [faceForm, Nat.add_sub_cancel]
  rw [sum_range_succ' _ m, Nat.sub_zero]
  refine (add_comm _ _).trans (congrArg₂ (· + ·) ?_ ?_)
  · refine sum_congr rfl fun b _ => ?_
    rw [show m + 1 + 1 - 2 - 0 - b = m - b by omega]
  · refine sum_congr rfl fun a _ => ?_
    rw [show m + 1 - (a + 1) = m - a by omega]
    refine sum_congr rfl fun b _ => ?_
    simp only [smallTriangle]
    rw [show m + 1 + 1 - 2 - (a + 1) - b = m + 1 - 2 - a - b by omega]

/-- Adding one vector to every value keeps both forms. -/
lemma faceForm_add (γ : Fin 2 → ℂ) (n : ℕ) :
    faceForm (fun a b m => L a b m + γ) n = faceForm L n := by
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [smallTriangle, wedge, Pi.add_apply]
  ring

lemma sideForm_add (γ : Fin 2 → ℂ) (n : ℕ) :
    sideForm (fun a b m => L a b m + γ) n = sideForm L n := by
  have h : ∀ f : ℕ → Fin 2 → ℂ, ∑ k ∈ range n, wedge (f k + γ) (f (k + 1) + γ) =
      (∑ k ∈ range n, wedge (f k) (f (k + 1))) + wedge γ (f n - f 0) := by
    intro f
    rw [← sum_range_sub f n]
    have : wedge γ (∑ k ∈ range n, (f (k + 1) - f k)) =
        ∑ k ∈ range n, wedge γ (f (k + 1) - f k) := by
      simp [wedge, Finset.sum_apply, mul_sum, ← sum_sub_distrib]
    rw [this, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    simp only [wedge, Pi.add_apply, Pi.sub_apply]
    ring
  simp only [sideForm, h fun k => L (n - k) k 0, h fun k => L 0 (n - k) k,
    h fun k => L k 0 (n - k), Nat.sub_zero, Nat.sub_self, wedge_sub_right]
  ring

lemma faceForm_congr {L' : ℕ → ℕ → ℕ → Fin 2 → ℂ} {n : ℕ}
    (h : ∀ a b m, a + b + m = n → L a b m = L' a b m) : faceForm L n = faceForm L' n := by
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  rw [mem_range] at ha hb
  simp only [smallTriangle]
  rw [h a (b + 1) (n - 2 - a - b + 1) (by omega), h (a + 1) b (n - 2 - a - b + 1) (by omega),
    h (a + 1) (b + 1) (n - 2 - a - b) (by omega)]

lemma sideForm_congr {L' : ℕ → ℕ → ℕ → Fin 2 → ℂ} {n : ℕ}
    (h : ∀ a b m, a + b + m = n → L a b m = L' a b m) : sideForm L n = sideForm L' n := by
  simp only [sideForm]
  congr 1
  · congr 1 <;> refine sum_congr rfl fun k hk => ?_ <;> rw [mem_range] at hk <;>
      rw [h _ _ _ (by omega), h _ _ _ (by omega)]
  · refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    rw [h _ _ _ (by omega), h _ _ _ (by omega)]

section Row

variable (D Q : ℕ → Fin 2 → ℂ)

/-- The pairing of `D` and `Q` along the `k`-th antidiagonal. -/
def diagonalPairing (k : ℕ) : ℂ := ∑ i ∈ range k, wedge (D i) (Q (k - 1 - i))

variable {m : ℕ}
  (h0 : ∀ i j, i + j = m + 1 → L 0 i j = ∑ l ∈ range i, D l + ∑ l ∈ range j, Q l)
  (h1 : ∀ i j, i + j = m → L 1 i j = ∑ l ∈ range i, D l + ∑ l ∈ range j, Q l)

include h0 h1 in
/-- The new small triangles when the size grows by one. -/
lemma faceForm_succ_row :
    faceForm L (m + 1) = diagonalPairing D Q m + faceForm (fun a => L (a + 1)) m := by
  rw [faceForm_succ]
  congr 1
  refine sum_congr rfl fun b hb => ?_
  rw [mem_range] at hb
  obtain ⟨c, rfl⟩ : ∃ c, m = b + c + 1 := ⟨m - b - 1, by omega⟩
  rw [show b + c + 1 - 1 - b = c by omega, smallTriangle, h0 (b + 1) (c + 1) (by omega),
    h1 b (c + 1) (by omega), h1 (b + 1) c (by omega), sum_range_succ D b, sum_range_succ Q c]
  simp only [wedge, Pi.add_apply]
  ring

include h0 h1 in
/-- The new sides when the size grows by one. -/
lemma sideForm_succ_row :
    sideForm L (m + 1) =
      sideForm (fun a => L (a + 1)) m + diagonalPairing D Q (m + 1) + diagonalPairing D Q m := by
  set S : ℕ → Fin 2 → ℂ := fun i => ∑ l ∈ range i, D l with hS
  set T : ℕ → Fin 2 → ℂ := fun j => ∑ l ∈ range j, Q l with hT
  set P : ℕ → ℂ := fun k => ∑ i ∈ range (k + 1), wedge (S i) (T (k - i)) with hP
  have hS0 : S 0 = 0 := by simp [hS]
  have hT0 : T 0 = 0 := by simp [hT]
  have hDS : ∀ i, D i = S (i + 1) - S i := fun i => by simp [hS, sum_range_succ]
  have hQT : ∀ j, Q j = T (j + 1) - T j := fun j => by simp [hT, sum_range_succ]
  have cut0 : ∀ k, ∑ i ∈ range k, wedge (S (i + 1)) (T (k - 1 - i)) = P k := fun k => by
    simp only [hP]
    rw [sum_range_succ' _ k, hS0, wedge_zero_left, add_zero]
    exact sum_congr rfl fun i _ => by rw [show k - 1 - i = k - (i + 1) by omega]
  have cut1 : ∀ k, ∑ i ∈ range k, wedge (S i) (T (k - i)) = P k := fun k => by
    simp [hP, sum_range_succ _ k, hT0]
  have cut2 : ∀ k, ∑ i ∈ range k, wedge (S (i + 1)) (T (k - i)) = P (k + 1) := fun k => by
    rw [← cut1 (k + 1), sum_range_succ' _ k, hS0, wedge_zero_left, add_zero]
    exact sum_congr rfl fun i _ => by rw [Nat.add_sub_add_right]
  have hdiag : ∀ k, diagonalPairing D Q k =
      P (k + 1) - 2 * P k + if k = 0 then 0 else P (k - 1) := by
    intro k
    have e : diagonalPairing D Q k = ∑ i ∈ range k,
        (wedge (S (i + 1)) (T (k - i)) - wedge (S (i + 1)) (T (k - 1 - i)) -
          wedge (S i) (T (k - i)) + wedge (S i) (T (k - 1 - i))) := by
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [hDS, hQT, show k - 1 - i + 1 = k - i by omega, wedge_sub_left, wedge_sub_right,
        wedge_sub_right]
      ring
    rw [e, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, cut2, cut0, cut1]
    obtain - | k := k
    · simp [hP, hS0]
    · simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, hP]
      ring
  have hmid : ∀ k, ∑ i ∈ range k, wedge (S (k - i) + T i) (S (k - (i + 1)) + T (i + 1)) =
      ∑ i ∈ range k, wedge (S (i + 1)) (S i) + ∑ i ∈ range k, wedge (T i) (T (i + 1)) +
        (P (k + 1) - if k = 0 then 0 else P (k - 1)) := by
    intro k
    have e : ∀ i ∈ range k, wedge (S (k - i) + T i) (S (k - (i + 1)) + T (i + 1)) =
        wedge (S (k - i)) (S (k - (i + 1))) + wedge (T i) (T (i + 1)) +
          (wedge (S (k - i)) (T (i + 1)) - wedge (S (k - (i + 1))) (T i)) := by
      intro i _
      simp only [wedge, Pi.add_apply]
      ring
    rw [sum_congr rfl e, sum_add_distrib, sum_add_distrib, sum_sub_distrib,
      ← sum_range_reflect (fun i => wedge (S (k - i)) (S (k - (i + 1)))),
      ← sum_range_reflect (fun i => wedge (S (k - i)) (T (i + 1))),
      ← sum_range_reflect (fun i => wedge (S (k - (i + 1))) (T i))]
    congr 1
    · congr 1
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [show k - (k - 1 - i) = i + 1 by omega, show k - (k - 1 - i + 1) = i by omega]
    · rw [← cut2 k]
      congr 1
      · refine sum_congr rfl fun i hi => ?_
        rw [mem_range] at hi
        rw [show k - (k - 1 - i) = i + 1 by omega, show k - 1 - i + 1 = k - i by omega]
      · obtain - | k := k
        · simp
        · simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
          refine sum_congr rfl fun i hi => ?_
          rw [mem_range] at hi
          rw [show k + 1 - (k - i + 1) = i by omega]
  simp only [sideForm]
  have s01 : ∑ k ∈ range (m + 1), wedge (L (m + 1 - k) k 0) (L (m + 1 - (k + 1)) (k + 1) 0) =
      (∑ k ∈ range m, wedge (L (m - k + 1) k 0) (L (m - (k + 1) + 1) (k + 1) 0)) +
        wedge (S m) (S (m + 1)) := by
    rw [sum_range_succ _ m]
    congr 1
    · refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      rw [show m + 1 - k = m - k + 1 by omega, show m + 1 - (k + 1) = m - (k + 1) + 1 by omega]
    · rw [show m + 1 - m = 1 by omega, Nat.sub_self, h1 m 0 (by omega), h0 (m + 1) 0 (by omega)]
      simp [hS]
  have s20 : ∑ k ∈ range (m + 1), wedge (L k 0 (m + 1 - k)) (L (k + 1) 0 (m + 1 - (k + 1))) =
      (∑ k ∈ range m, wedge (L (k + 1) 0 (m - k)) (L (k + 1 + 1) 0 (m - (k + 1)))) +
        wedge (T (m + 1)) (T m) := by
    rw [sum_range_succ' _ m]
    congr 1
    · refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      rw [show m + 1 - (k + 1) = m - k by omega,
        show m + 1 - (k + 1 + 1) = m - (k + 1) by omega]
    · simp only [Nat.sub_zero, zero_add, Nat.add_sub_cancel]
      rw [h0 0 (m + 1) (by omega), h1 0 m (by omega)]
      simp [hT]
  have s12 : ∀ a k, (∀ i j, i + j = k → L a i j = S i + T j) →
      ∑ i ∈ range k, wedge (L a (k - i) i) (L a (k - (i + 1)) (i + 1)) =
        ∑ i ∈ range k, wedge (S (i + 1)) (S i) + ∑ i ∈ range k, wedge (T i) (T (i + 1)) +
          (P (k + 1) - if k = 0 then 0 else P (k - 1)) := by
    intro a k ha
    rw [← hmid k]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [ha _ _ (by omega), ha _ _ (by omega)]
  rw [s01, s20, s12 0 (m + 1) h0, s12 1 m h1, hdiag, hdiag, sum_range_succ _ m,
    sum_range_succ _ m, wedge_swap (S (m + 1)) (S m), wedge_swap (T m) (T (m + 1))]
  simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
  ring

end Row

end Ptolemy.Jet
