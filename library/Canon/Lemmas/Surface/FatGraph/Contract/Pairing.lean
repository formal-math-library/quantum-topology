/-
The intersection pairing of formal sums of points on a line.
-/
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The pairing of chords on a line

Points are placed on a line by a position `pos : S → ℕ`.  The pairing of two formal sums of
points is the bilinear extension of the sign which says whether the first point lies before the
second one.  For differences of two points it is the signed crossing number of two chords, and
it tells the cyclic order of three points.

## Main definitions

* `Surface.FatGraph.orderPairing`: the pairing.
* `Surface.FatGraph.point`, `Surface.FatGraph.chord`: points and their differences.

## Main results

* `Surface.FatGraph.cyclic_iff_orderPairing`: the cyclic order of three points.
* `Surface.FatGraph.not_cyclic_of_orderPairing`: chords pairing to zero do not cross, and
  `Surface.FatGraph.orderPairing_eq_zero_of_not_cyclic` conversely.
* `Surface.FatGraph.orderPairing_add_add`: two sums of old and new parts whose new parts are
  orthogonal pair like their old parts.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {S : Type*} [Fintype S] (pos : S → ℕ)

/-- The sign of the order of two points. -/
def orderSign (x y : S) : ℤ :=
  (if pos x < pos y then 1 else 0) - (if pos y < pos x then 1 else 0)

omit [Fintype S] in
theorem orderSign_swap (x y : S) : orderSign pos y x = -orderSign pos x y := by
  unfold orderSign
  omega

omit [Fintype S] in
theorem orderSign_self (x : S) : orderSign pos x x = 0 :=
  sub_self _

omit [Fintype S] in
theorem orderSign_of_lt {x y : S} (h : pos x < pos y) : orderSign pos x y = 1 := by
  unfold orderSign
  split_ifs <;> omega

omit [Fintype S] in
theorem orderSign_of_gt {x y : S} (h : pos y < pos x) : orderSign pos x y = -1 := by
  unfold orderSign
  split_ifs <;> omega

/-- The bilinear extension of the sign of the order to formal sums of points. -/
def orderPairing : (S → ℤ) →ₗ[ℤ] (S → ℤ) →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun U V => ∑ x, ∑ y, U x * V y * orderSign pos x y)
    (fun U U' V => by simp [add_mul, Finset.sum_add_distrib])
    (fun c U V => by simp [Finset.mul_sum, mul_assoc])
    (fun U V V' => by simp [mul_add, add_mul, Finset.sum_add_distrib])
    (fun c U V => by simp [Finset.mul_sum, mul_assoc, mul_left_comm])

/-- A point as a formal sum. -/
def point (x : S) : S → ℤ :=
  Pi.single x 1

/-- The difference of two points. -/
def chord (x y : S) : S → ℤ :=
  point y - point x

omit [Fintype S] in
theorem chord_self (x : S) : chord x x = 0 :=
  sub_self _

omit [Fintype S] in
theorem chord_add_chord (x y z : S) : chord x y + chord y z = chord x z := by
  unfold chord
  abel

omit [Fintype S] in
theorem neg_chord (x y : S) : -chord x y = chord y x := by
  unfold chord
  abel

theorem orderPairing_single (x y : S) :
    orderPairing pos (point x) (point y) = orderSign pos x y := by
  simp [orderPairing, point, Pi.single_apply]

theorem orderPairing_chord_chord (a c b d : S) :
    orderPairing pos (chord a c) (chord b d) =
      orderSign pos c d - orderSign pos c b - orderSign pos a d + orderSign pos a b := by
  simp only [chord, map_sub, LinearMap.sub_apply, orderPairing_single]
  ring

/-- Three points are in cyclic order on the line. -/
def Cyclic (a b c : S) : Prop :=
  (pos a < pos b ∧ pos b < pos c) ∨ (pos b < pos c ∧ pos c < pos a) ∨
    (pos c < pos a ∧ pos a < pos b)

/-- The cyclic order of three points is read from the pairing. -/
theorem cyclic_iff_orderPairing (a b c : S) :
    Cyclic pos a b c ↔ orderPairing pos (chord a b) (chord a c) = 1 := by
  simp only [Cyclic, orderPairing_chord_chord, orderSign]
  split_ifs <;> omega

/-- The pairing of two chords is the sum of two cyclic orders. -/
theorem orderPairing_chord_add (a b c d : S) :
    orderPairing pos (chord a c) (chord b d) =
      orderPairing pos (chord a b) (chord a c) + orderPairing pos (chord c d) (chord c a) := by
  simp only [orderPairing_chord_chord, orderSign_self]
  rw [orderSign_swap pos a d, orderSign_swap pos a c, orderSign_swap pos b a,
    orderSign_swap pos d c, orderSign_swap pos c b]
  ring

omit [Fintype S] in
/-- Three different points are in one of the two cyclic orders. -/
theorem cyclic_or_cyclic {a b c : S} (hab : pos a ≠ pos b) (hac : pos a ≠ pos c)
    (hbc : pos b ≠ pos c) : Cyclic pos a b c ∨ Cyclic pos a c b := by
  unfold Cyclic
  omega

/-- The pairing at three points changes its sign with their order. -/
theorem orderPairing_chord_comm (a b c : S) :
    orderPairing pos (chord a c) (chord a b) = -orderPairing pos (chord a b) (chord a c) := by
  simp only [orderPairing_chord_chord, orderSign_self]
  rw [orderSign_swap pos c b, orderSign_swap pos a b, orderSign_swap pos a c]
  ring

/-- Chords which pair to zero do not cross. -/
theorem not_cyclic_of_orderPairing {a b c d : S}
    (h : orderPairing pos (chord a c) (chord b d) = 0) (h₁ : Cyclic pos a b c) :
    ¬ Cyclic pos c d a := by
  intro h₂
  rw [orderPairing_chord_add, (cyclic_iff_orderPairing pos a b c).1 h₁,
    (cyclic_iff_orderPairing pos c d a).1 h₂] at h
  omega

/-- Chords with four different ends which do not cross pair to zero. -/
theorem orderPairing_eq_zero_of_not_cyclic {a b c d : S} (hac : pos a ≠ pos c)
    (hab : pos a ≠ pos b) (hcb : pos c ≠ pos b) (had : pos a ≠ pos d) (hcd : pos c ≠ pos d)
    (h₁ : Cyclic pos a b c → ¬ Cyclic pos c d a)
    (h₂ : Cyclic pos a d c → ¬ Cyclic pos c b a) :
    orderPairing pos (chord a c) (chord b d) = 0 := by
  rw [orderPairing_chord_add]
  have hr : ∀ {x y z : S}, Cyclic pos x y z → Cyclic pos y z x :=
    fun h => by unfold Cyclic at *; omega
  have h' : ∀ {x y z : S}, Cyclic pos x z y → orderPairing pos (chord x y) (chord x z) = -1 :=
    fun {x y z} h => by
      rw [orderPairing_chord_comm, (cyclic_iff_orderPairing pos x z y).1 h]
  rcases cyclic_or_cyclic pos hab hac hcb.symm with h | h <;>
    rcases cyclic_or_cyclic pos hcd hac.symm had.symm with k | k
  · exact absurd k (h₁ h)
  · rw [(cyclic_iff_orderPairing pos a b c).1 h, h' k]
    rfl
  · rw [h' h, (cyclic_iff_orderPairing pos c d a).1 k]
    rfl
  · exact absurd (hr h) (h₂ (hr k))

theorem orderPairing_swap (U V : S → ℤ) : orderPairing pos V U = -orderPairing pos U V := by
  simp only [orderPairing, LinearMap.mk₂_apply, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [orderSign_swap pos x y]
  ring

/-- Sums of orthogonal points are orthogonal. -/
theorem orderPairing_eq_zero_of_mem {A B : Set (S → ℤ)}
    (h : ∀ a ∈ A, ∀ b ∈ B, orderPairing pos a b = 0) {U V : S → ℤ}
    (hU : U ∈ AddSubgroup.closure A) (hV : V ∈ AddSubgroup.closure B) :
    orderPairing pos U V = 0 := by
  induction hU using AddSubgroup.closure_induction with
  | mem a ha =>
    induction hV using AddSubgroup.closure_induction with
    | mem b hb => exact h a ha b hb
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | neg x _ hx => simp [hx]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | neg x _ hx => simp [hx]

/-- If the second parts are orthogonal to one another and to the two totals, the totals pair
like the first parts. -/
theorem orderPairing_add_add {U U' V V' : S → ℤ} (h₁ : orderPairing pos U' V' = 0)
    (h₂ : orderPairing pos U' (V + V') = 0) (h₃ : orderPairing pos (U + U') V' = 0) :
    orderPairing pos (U + U') (V + V') = orderPairing pos U V := by
  simp only [map_add, LinearMap.add_apply] at h₂ h₃ ⊢
  omega

end FatGraph

end Surface

end
