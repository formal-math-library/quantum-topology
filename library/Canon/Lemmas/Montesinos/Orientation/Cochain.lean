import Canon.Lemmas.Montesinos.RogersCochain
import Mathlib.LinearAlgebra.Projectivization.Action

/-!
# The invariant 3-cochain on the fibred ideal boundary

Write `o(a, b, c)` for the cyclic orientation of three points of the real projective line `X` and,
for a number `κ` and a base point `ξ`, put `τ((x, s), (y, t)) = t - s + κ/2 o(ξ, x, y)` on `X × ℝ`,
so that `δτ = κ/2 o`.  The alternation of `o ∪ τ`, less `48κ/π²` times the Rogers cochain, is a
closed alternating 3-cochain `F` on `X × ℝ`.

## Main results

* `FibredBoundary.orientation_cocycle`: the orientation is a cocycle.
* `FibredBoundary.cochain_closed`: `δF = 0`.
* `FibredBoundary.cochain_map`: `F` is invariant under maps over projective transformations that
  multiply `τ` by the sign of their determinant.
-/

noncomputable section

open CrossRatioCocycle (area)
open scoped LinearAlgebra.Projectivization

namespace FibredBoundary

/-- The real projective line. -/
abbrev Line : Type := ℙ ℝ (ℝ × ℝ)

/-- The sign of a real number, as a real number. -/
def sgn (x : ℝ) : ℝ :=
  (SignType.sign x : ℝ)

/-- The sign of a negative is the negative of the sign. -/
theorem sgn_neg (x : ℝ) : sgn (-x) = -sgn x := by
  rw [sgn, sgn, Left.sign_neg, SignType.coe_neg]

/-- The sign is multiplicative. -/
theorem sgn_mul (x y : ℝ) : sgn (x * y) = sgn x * sgn y := by
  rw [sgn, sgn, sgn, sign_mul, SignType.coe_mul]

/-- The sign of the square of a nonzero number is one. -/
theorem sgn_mul_self {x : ℝ} (hx : x ≠ 0) : sgn (x * x) = 1 := by
  rw [sgn, sign_pos (mul_self_pos.2 hx), SignType.coe_one]

/-- For three reals the product of the signs around the cycle is minus their sum. -/
theorem sgn_cycle (a b c : ℝ) :
    sgn ((a - b) * (b - c) * (c - a)) = -(sgn (a - b) + sgn (b - c) + sgn (c - a)) := by
  have hp : ∀ {u : ℝ}, 0 < u → sgn u = 1 := fun h => by rw [sgn, sign_pos h, SignType.coe_one]
  have hn : ∀ {u : ℝ}, u < 0 → sgn u = -1 := fun h => by rw [sgn, sign_neg h, SignType.coe_neg_one]
  have h0 : sgn 0 = 0 := by rw [sgn, sign_zero, SignType.coe_zero]
  rw [sgn_mul, sgn_mul]
  rcases lt_trichotomy a b with hab | rfl | hab
  · rcases lt_trichotomy b c with hbc | rfl | hbc
    · rw [hn (sub_neg.2 hab), hn (sub_neg.2 hbc), hp (sub_pos.2 (hab.trans hbc))]; ring
    · rw [sub_self, h0, ← neg_sub a b, sgn_neg]; ring
    · rw [hn (sub_neg.2 hab), hp (sub_pos.2 hbc)]
      rcases lt_trichotomy c a with h | rfl | h
      · rw [hn (sub_neg.2 h)]; ring
      · rw [sub_self, h0]; ring
      · rw [hp (sub_pos.2 h)]; ring
  · rw [sub_self, h0, ← neg_sub a c, sgn_neg]; ring
  · rcases lt_trichotomy b c with hbc | rfl | hbc
    · rw [hp (sub_pos.2 hab), hn (sub_neg.2 hbc)]
      rcases lt_trichotomy c a with h | rfl | h
      · rw [hn (sub_neg.2 h)]; ring
      · rw [sub_self, h0]; ring
      · rw [hp (sub_pos.2 h)]; ring
    · rw [sub_self, h0, ← neg_sub a b, sgn_neg]; ring
    · rw [hp (sub_pos.2 hab), hp (sub_pos.2 hbc), hn (sub_neg.2 (hbc.trans hab))]; ring

/-- Finitely many nonzero vectors in a common affine chart of the projective line. -/
theorem exists_chart {n : ℕ} (v : Fin n → ℝ × ℝ) (hv : ∀ i, v i ≠ 0) :
    ∃ p w : Fin n → ℝ, (∀ i, w i ≠ 0) ∧ ∀ i j, area (v i) (v j) = w i * w j * (p i - p j) := by
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
    (Finset.univ.image fun i => -(v i).2 / (v i).1)
  have hw : ∀ i, (v i).2 + t * (v i).1 ≠ 0 := by
    intro i e
    by_cases h1 : (v i).1 = 0
    · exact hv i (Prod.ext h1 (by simpa [h1] using e))
    · exact ht (Finset.mem_image.2 ⟨i, Finset.mem_univ _, by
        rw [div_eq_iff h1]; linarith⟩)
  refine ⟨fun i => (v i).1 / ((v i).2 + t * (v i).1), fun i => (v i).2 + t * (v i).1, hw,
    fun i j => ?_⟩
  have hi := hw i
  have hj := hw j
  simp only [area]
  rw [div_sub_div _ _ hi hj, mul_div_cancel₀ _ (mul_ne_zero hi hj)]
  ring

/-- The cyclic orientation of three points of the projective line. -/
def orientation (x y z : Line) : ℝ :=
  sgn (area x.rep y.rep * area y.rep z.rep * area z.rep x.rep)

/-- In a chart the orientation is minus the sum of the signs around the cycle. -/
theorem orientation_eq_of_chart {n : ℕ} {x : Fin n → Line} {p w : Fin n → ℝ}
    (hw : ∀ i, w i ≠ 0) (hA : ∀ i j, area (x i).rep (x j).rep = w i * w j * (p i - p j))
    (i j k : Fin n) :
    orientation (x i) (x j) (x k) =
      -(sgn (p i - p j) + sgn (p j - p k) + sgn (p k - p i)) := by
  rw [orientation, hA, hA, hA, ← sgn_cycle,
    show w i * w j * (p i - p j) * (w j * w k * (p j - p k)) * (w k * w i * (p k - p i)) =
      w i * w i * (w j * w j) * (w k * w k) * ((p i - p j) * (p j - p k) * (p k - p i)) by ring,
    sgn_mul, sgn_mul, sgn_mul, sgn_mul_self (hw i), sgn_mul_self (hw j), sgn_mul_self (hw k)]
  ring

/-- Exchanging the first two points changes the orientation. -/
theorem orientation_swap01 (x y z : Line) : orientation y x z = -orientation x y z := by
  rw [orientation, orientation, ← sgn_neg]
  congr 1
  simp only [area]
  ring

/-- Exchanging the last two points changes the orientation. -/
theorem orientation_swap12 (x y z : Line) : orientation x z y = -orientation x y z := by
  rw [orientation, orientation, ← sgn_neg]
  congr 1
  simp only [area]
  ring

/-- The orientation is a cocycle. -/
theorem orientation_cocycle (a b c d : Line) :
    orientation b c d - orientation a c d + orientation a b d - orientation a b c = 0 := by
  obtain ⟨p, w, hw, hA⟩ := exists_chart (fun i => (![a, b, c, d] i).rep)
    fun i => Projectivization.rep_nonzero _
  have h := orientation_eq_of_chart hw hA
  rw [show orientation b c d = _ from h 1 2 3, show orientation a c d = _ from h 0 2 3,
    show orientation a b d = _ from h 0 1 3, show orientation a b c = _ from h 0 1 2,
    ← neg_sub (p 0) (p 3), ← neg_sub (p 1) (p 3), ← neg_sub (p 0) (p 2), sgn_neg, sgn_neg, sgn_neg]
  ring

/-- The height between two points of the fibred boundary. -/
def tau (κ : ℝ) (ξ : Line) (p q : Line × ℝ) : ℝ :=
  q.2 - p.2 + κ / 2 * orientation ξ p.1 q.1

/-- The height is antisymmetric. -/
theorem tau_swap (κ : ℝ) (ξ : Line) (p q : Line × ℝ) : tau κ ξ q p = -tau κ ξ p q := by
  rw [tau, tau, orientation_swap12 ξ p.1 q.1]
  ring

/-- The invariant cochain: twice the sum over the four triples of the orientation times the
heights to the fourth point, which is the alternation of the orientation and the height, less
`48κ/π²` times the Rogers cochain. -/
def cochain (κ : ℝ) (ξ : Line) (a b c d : Line × ℝ) : ℝ :=
  2 * (orientation a.1 b.1 c.1 * (tau κ ξ a d + tau κ ξ b d + tau κ ξ c d) -
      orientation a.1 b.1 d.1 * (tau κ ξ a c + tau κ ξ b c + tau κ ξ d c) +
      orientation a.1 c.1 d.1 * (tau κ ξ a b + tau κ ξ c b + tau κ ξ d b) -
      orientation b.1 c.1 d.1 * (tau κ ξ b a + tau κ ξ c a + tau κ ξ d a)) -
    48 * κ / Real.pi ^ 2 * RogersCochain.value a.1.rep b.1.rep c.1.rep d.1.rep

/-- Exchanging the first two arguments changes the sign. -/
theorem cochain_swap_first (κ : ℝ) (ξ : Line) (a b c d : Line × ℝ) :
    cochain κ ξ b a c d = -cochain κ ξ a b c d := by
  rw [cochain, cochain, RogersCochain.value_swap01, orientation_swap01 a.1 b.1 c.1,
    orientation_swap01 a.1 b.1 d.1]
  ring

/-- Exchanging the middle arguments changes the sign. -/
theorem cochain_swap_middle (κ : ℝ) (ξ : Line) (a b c d : Line × ℝ) :
    cochain κ ξ a c b d = -cochain κ ξ a b c d := by
  rw [cochain, cochain, RogersCochain.value_swap12, orientation_swap12 a.1 b.1 c.1,
    orientation_swap01 b.1 c.1 d.1]
  ring

/-- Exchanging the last two arguments changes the sign. -/
theorem cochain_swap_last (κ : ℝ) (ξ : Line) (a b c d : Line × ℝ) :
    cochain κ ξ a b d c = -cochain κ ξ a b c d := by
  rw [cochain, cochain, RogersCochain.value_swap23, orientation_swap12 a.1 c.1 d.1,
    orientation_swap12 b.1 c.1 d.1]
  ring

/-- The coboundary of the Pfaffian of the signs of the differences of five reals. -/
def pfaffianDefect (p : Fin 5 → ℝ) : ℝ :=
  let pf := fun a b c d => sgn (a - b) * sgn (c - d) - sgn (a - c) * sgn (b - d) +
    sgn (a - d) * sgn (b - c)
  pf (p 1) (p 2) (p 3) (p 4) - pf (p 0) (p 2) (p 3) (p 4) + pf (p 0) (p 1) (p 3) (p 4) -
      pf (p 0) (p 1) (p 2) (p 4) + pf (p 0) (p 1) (p 2) (p 3) -
    sgn (p 0 - p 1) * sgn (p 0 - p 2) * sgn (p 0 - p 3) * sgn (p 0 - p 4) * sgn (p 1 - p 2) *
      sgn (p 1 - p 3) * sgn (p 1 - p 4) * sgn (p 2 - p 3) * sgn (p 2 - p 4) * sgn (p 3 - p 4)

/-- Exchanging neighbouring reals changes the sign of the defect. -/
theorem pfaffianDefect_swap (p : Fin 5 → ℝ) (i : Fin 4) :
    pfaffianDefect (p ∘ Equiv.swap i.castSucc i.succ) = -pfaffianDefect p := by
  have e : ∀ a b : ℝ, sgn (b - a) = -sgn (a - b) := fun a b => by rw [← neg_sub a b, sgn_neg]
  fin_cases i <;>
    simp [pfaffianDefect, Equiv.swap_apply_def, e (p 0) (p 1), e (p 1) (p 2), e (p 2) (p 3),
      e (p 3) (p 4)] <;> ring

/-- **The Pfaffian identity**: for five reals the coboundary of the Pfaffian of the signs of the
differences is their product. -/
theorem pfaffianDefect_eq_zero (p : Fin 5 → ℝ) : pfaffianDefect p = 0 := by
  suffices h : pfaffianDefect (p ∘ Tuple.sort p) = 0 by
    generalize Tuple.sort p = σ at h
    induction σ using Submonoid.induction_of_closure_eq_top_right
        (Equiv.Perm.mclosure_swap_castSucc_succ 4) generalizing p with
    | one => simpa using h
    | mul_right x s hs ih =>
      obtain ⟨i, rfl⟩ := hs
      apply ih
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, pfaffianDefect_swap, neg_eq_zero] at h
      exact h
  have hm := Tuple.monotone_sort p
  by_cases hd : ∃ i : Fin 4, (p ∘ Tuple.sort p) i.castSucc = (p ∘ Tuple.sort p) i.succ
  · obtain ⟨i, hi⟩ := hd
    have he : (p ∘ Tuple.sort p) ∘ Equiv.swap i.castSucc i.succ = p ∘ Tuple.sort p := by
      funext j
      simp only [Function.comp_apply, Equiv.swap_apply_def]
      split_ifs with h1 h2
      · rw [h1]; exact hi.symm
      · rw [h2]; exact hi
      · rfl
    have h := pfaffianDefect_swap (p ∘ Tuple.sort p) i
    rw [he] at h
    linarith
  · push Not at hd
    generalize p ∘ Tuple.sort p = q at hm hd ⊢
    have hs : StrictMono q := by
      rw [Fin.strictMono_iff_lt_succ]
      exact fun i => lt_of_le_of_ne (hm (Fin.castSucc_lt_succ (i := i)).le) (hd i)
    have hlt : ∀ {i j : Fin 5}, i < j → sgn (q i - q j) = -1 := fun {i j} h => by
      rw [sgn, sign_neg (sub_neg.2 (hs h)), SignType.coe_neg_one]
    simp only [pfaffianDefect]
    repeat rw [hlt (by decide)]
    ring

/-- **The cochain is closed.** -/
theorem cochain_closed (κ : ℝ) (ξ : Line) (a b c d e : Line × ℝ) :
    cochain κ ξ b c d e - cochain κ ξ a c d e + cochain κ ξ a b d e - cochain κ ξ a b c e +
      cochain κ ξ a b c d = 0 := by
  obtain ⟨p, w, hw, hA⟩ := exists_chart (fun i => (![a.1, b.1, c.1, d.1, e.1, ξ] i).rep)
    fun i => Projectivization.rep_nonzero _
  have hp := orientation_eq_of_chart hw hA
  have hR := RogersCochain.sum_value_face (fun i => (![a.1, b.1, c.1, d.1, e.1] i).rep)
    fun i => Projectivization.rep_nonzero _
  have hor : (RogersCochain.orientation (fun i => (![a.1, b.1, c.1, d.1, e.1] i).rep) : ℝ) =
      sgn (p 0 - p 1) * sgn (p 0 - p 2) * sgn (p 0 - p 3) * sgn (p 0 - p 4) * sgn (p 1 - p 2) *
        sgn (p 1 - p 3) * sgn (p 1 - p 4) * sgn (p 2 - p 3) * sgn (p 2 - p 4) *
        sgn (p 3 - p 4) := by
    have hA' : ∀ i j : Fin 6, (SignType.sign (area (![a.1, b.1, c.1, d.1, e.1, ξ] i).rep
        (![a.1, b.1, c.1, d.1, e.1, ξ] j).rep) : ℝ) = sgn (w i) * sgn (w j) * sgn (p i - p j) :=
      fun i j => by rw [hA, ← sgn, sgn_mul, sgn_mul]
    have hsq : ∀ i, sgn (w i) * sgn (w i) = 1 := fun i => by rw [← sgn_mul, sgn_mul_self (hw i)]
    simp only [RogersCochain.orientation, SignType.coe_mul, Matrix.cons_val]
    rw [show (SignType.sign (area a.1.rep b.1.rep) : ℝ) = _ from hA' 0 1,
      show (SignType.sign (area a.1.rep c.1.rep) : ℝ) = _ from hA' 0 2,
      show (SignType.sign (area a.1.rep d.1.rep) : ℝ) = _ from hA' 0 3,
      show (SignType.sign (area a.1.rep e.1.rep) : ℝ) = _ from hA' 0 4,
      show (SignType.sign (area b.1.rep c.1.rep) : ℝ) = _ from hA' 1 2,
      show (SignType.sign (area b.1.rep d.1.rep) : ℝ) = _ from hA' 1 3,
      show (SignType.sign (area b.1.rep e.1.rep) : ℝ) = _ from hA' 1 4,
      show (SignType.sign (area c.1.rep d.1.rep) : ℝ) = _ from hA' 2 3,
      show (SignType.sign (area c.1.rep e.1.rep) : ℝ) = _ from hA' 2 4,
      show (SignType.sign (area d.1.rep e.1.rep) : ℝ) = _ from hA' 3 4]
    have h1 : (sgn (w 0) * sgn (w 0)) ^ 2 * (sgn (w 1) * sgn (w 1)) ^ 2 *
        (sgn (w 2) * sgn (w 2)) ^ 2 * (sgn (w 3) * sgn (w 3)) ^ 2 *
        (sgn (w 4) * sgn (w 4)) ^ 2 = 1 := by simp only [hsq]; norm_num
    linear_combination (sgn (p 0 - p 1) * sgn (p 0 - p 2) * sgn (p 0 - p 3) * sgn (p 0 - p 4) *
      sgn (p 1 - p 2) * sgn (p 1 - p 3) * sgn (p 1 - p 4) * sgn (p 2 - p 3) * sgn (p 2 - p 4) *
      sgn (p 3 - p 4)) * h1
  rw [hor] at hR
  simp only [Matrix.cons_val] at hR
  have hP := pfaffianDefect_eq_zero ![p 0, p 1, p 2, p 3, p 4]
  simp only [pfaffianDefect, Matrix.cons_val] at hP
  have hπ : Real.pi ^ 2 ≠ 0 := by positivity
  have hc : 48 * κ / Real.pi ^ 2 * (Real.pi ^ 2 / 12) = 4 * κ := by field_simp; ring
  have e' : ∀ i j : Fin 6, sgn (p j - p i) = -sgn (p i - p j) := fun i j => by
    rw [← neg_sub (p i) (p j), sgn_neg]
  simp only [cochain, tau]
  rw [show orientation a.1 b.1 c.1 = _ from hp 0 1 2,
    show orientation a.1 b.1 d.1 = _ from hp 0 1 3,
    show orientation a.1 b.1 e.1 = _ from hp 0 1 4,
    show orientation a.1 c.1 d.1 = _ from hp 0 2 3,
    show orientation a.1 c.1 e.1 = _ from hp 0 2 4,
    show orientation a.1 d.1 e.1 = _ from hp 0 3 4,
    show orientation b.1 c.1 d.1 = _ from hp 1 2 3,
    show orientation b.1 c.1 e.1 = _ from hp 1 2 4,
    show orientation b.1 d.1 e.1 = _ from hp 1 3 4,
    show orientation c.1 d.1 e.1 = _ from hp 2 3 4,
    show orientation ξ a.1 b.1 = _ from hp 5 0 1,
    show orientation ξ a.1 c.1 = _ from hp 5 0 2,
    show orientation ξ a.1 d.1 = _ from hp 5 0 3,
    show orientation ξ a.1 e.1 = _ from hp 5 0 4,
    show orientation ξ b.1 a.1 = _ from hp 5 1 0,
    show orientation ξ b.1 c.1 = _ from hp 5 1 2,
    show orientation ξ b.1 d.1 = _ from hp 5 1 3,
    show orientation ξ b.1 e.1 = _ from hp 5 1 4,
    show orientation ξ c.1 a.1 = _ from hp 5 2 0,
    show orientation ξ c.1 b.1 = _ from hp 5 2 1,
    show orientation ξ c.1 d.1 = _ from hp 5 2 3,
    show orientation ξ c.1 e.1 = _ from hp 5 2 4,
    show orientation ξ d.1 a.1 = _ from hp 5 3 0,
    show orientation ξ d.1 b.1 = _ from hp 5 3 1,
    show orientation ξ d.1 c.1 = _ from hp 5 3 2,
    show orientation ξ d.1 e.1 = _ from hp 5 3 4,
    show orientation ξ e.1 a.1 = _ from hp 5 4 0,
    show orientation ξ e.1 b.1 = _ from hp 5 4 1,
    show orientation ξ e.1 c.1 = _ from hp 5 4 2,
    show orientation ξ e.1 d.1 = _ from hp 5 4 3]
  simp only [e' 0 1, e' 0 2, e' 0 3, e' 0 4, e' 0 5, e' 1 2, e' 1 3, e' 1 4, e' 1 5, e' 2 3,
    e' 2 4, e' 2 5, e' 3 4, e' 3 5, e' 4 5]
  linear_combination 4 * κ * hP - (48 * κ / Real.pi ^ 2) * hR -
    (sgn (p 0 - p 1) * sgn (p 0 - p 2) * sgn (p 0 - p 3) * sgn (p 0 - p 4) * sgn (p 1 - p 2) *
      sgn (p 1 - p 3) * sgn (p 1 - p 4) * sgn (p 2 - p 3) * sgn (p 2 - p 4) *
      sgn (p 3 - p 4)) * hc

/-- Moving the last point along its fibre adds eight times the orientation of the others. -/
theorem cochain_shift_last (κ : ℝ) (ξ : Line) (a b c d : Line × ℝ) (s : ℝ) :
    cochain κ ξ a b c (d.1, d.2 + s) =
      cochain κ ξ a b c d + 8 * s * orientation a.1 b.1 c.1 := by
  simp only [cochain, tau]
  linear_combination 2 * s * orientation_cocycle a.1 b.1 c.1 d.1

/-- Moving the third point along its fibre takes away eight times the orientation of the
others. -/
theorem cochain_shift_third (κ : ℝ) (ξ : Line) (a b c d : Line × ℝ) (s : ℝ) :
    cochain κ ξ a b (c.1, c.2 + s) d =
      cochain κ ξ a b c d - 8 * s * orientation a.1 b.1 d.1 := by
  rw [cochain_swap_last κ ξ a b d, cochain_shift_last, cochain_swap_last κ ξ a b d c]
  ring

/-- Moving the second point along its fibre adds eight times the orientation of the others. -/
theorem cochain_shift_second (κ : ℝ) (ξ : Line) (a b c d : Line × ℝ) (s : ℝ) :
    cochain κ ξ a (b.1, b.2 + s) c d =
      cochain κ ξ a b c d + 8 * s * orientation a.1 c.1 d.1 := by
  rw [cochain_swap_middle κ ξ a c, cochain_shift_third, cochain_swap_middle κ ξ a c b]
  ring

/-- Moving the first point along its fibre takes away eight times the orientation of the
others. -/
theorem cochain_shift_first (κ : ℝ) (ξ : Line) (a b c d : Line × ℝ) (s : ℝ) :
    cochain κ ξ (a.1, a.2 + s) b c d =
      cochain κ ξ a b c d - 8 * s * orientation b.1 c.1 d.1 := by
  rw [cochain_swap_first κ ξ b, cochain_shift_second, cochain_swap_first κ ξ b a]
  ring

/-- The factor by which a linear automorphism of the plane multiplies determinants. -/
def areaFactor (L : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ) : ℝ :=
  area (L (1, 0)) (L (0, 1))

/-- A linear automorphism multiplies all determinants by its factor. -/
theorem area_apply (L : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ) (u v : ℝ × ℝ) :
    area (L u) (L v) = areaFactor L * area u v := by
  have h : ∀ u : ℝ × ℝ, L u = u.1 • L (1, 0) + u.2 • L (0, 1) := fun u => by
    rw [← map_smul, ← map_smul, ← map_add]
    exact congrArg L (Prod.ext (by simp) (by simp))
  rw [h u, h v]
  simp only [areaFactor, area, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring

/-- The factor of a composite is the product of the factors. -/
theorem areaFactor_mul (L L' : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ) :
    areaFactor (L * L') = areaFactor L * areaFactor L' :=
  area_apply L (L' (1, 0)) (L' (0, 1))

/-- The factor of the identity is one. -/
theorem areaFactor_one : areaFactor 1 = 1 := by
  simp [areaFactor, area]

/-- The factor is never zero. -/
theorem areaFactor_ne_zero (L : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ) : areaFactor L ≠ 0 := fun h => by
  have := areaFactor_mul L L⁻¹
  rw [mul_inv_cancel, areaFactor_one, h, zero_mul] at this
  exact one_ne_zero this

/-- The representative of the image of a point is a multiple of the image of its
representative. -/
theorem exists_rep_smul (L : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ) (x : Line) :
    ∃ r : ℝ, r ≠ 0 ∧ (L • x).rep = r • L x.rep := by
  have h : L • x = Projectivization.mk ℝ (L x.rep) (by simp [x.rep_nonzero]) := by
    conv_lhs => rw [← x.mk_rep]
    rfl
  obtain ⟨r, hr⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ (L • x).rep_nonzero _).1
    ((L • x).mk_rep.trans h)
  exact ⟨r, fun h0 => (L • x).rep_nonzero (by rw [← hr, h0, zero_smul]), hr.symm⟩

/-- A projective transformation multiplies orientations by the sign of its factor. -/
theorem orientation_smul (L : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ) (x y z : Line) :
    orientation (L • x) (L • y) (L • z) = sgn (areaFactor L) * orientation x y z := by
  obtain ⟨r, hr, ex⟩ := exists_rep_smul L x
  obtain ⟨s, hs, ey⟩ := exists_rep_smul L y
  obtain ⟨t, ht, ez⟩ := exists_rep_smul L z
  have hA : ∀ (r s : ℝ) (u v : ℝ × ℝ),
      area (r • L u) (s • L v) = r * s * (areaFactor L * area u v) := fun r s u v => by
    rw [← area_apply]
    simp only [area, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [orientation, orientation, ex, ey, ez, hA, hA, hA, ← sgn_mul]
  rw [show r * s * (areaFactor L * area x.rep y.rep) * (s * t * (areaFactor L * area y.rep z.rep)) *
      (t * r * (areaFactor L * area z.rep x.rep)) = r * r * (s * s) * (t * t) *
        (areaFactor L * areaFactor L) * (areaFactor L *
          (area x.rep y.rep * area y.rep z.rep * area z.rep x.rep)) by ring,
    sgn_mul, sgn_mul, sgn_mul, sgn_mul, sgn_mul_self hr, sgn_mul_self hs, sgn_mul_self ht,
    sgn_mul_self (areaFactor_ne_zero L)]
  ring

/-- The Rogers cochain is invariant under projective transformations. -/
theorem value_smul (L : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ) (x y z u : Line) :
    RogersCochain.value (L • x).rep (L • y).rep (L • z).rep (L • u).rep =
      RogersCochain.value x.rep y.rep z.rep u.rep := by
  obtain ⟨r, hr, ex⟩ := exists_rep_smul L x
  obtain ⟨s, hs, ey⟩ := exists_rep_smul L y
  obtain ⟨t, ht, ez⟩ := exists_rep_smul L z
  obtain ⟨q, hq, eu⟩ := exists_rep_smul L u
  rw [ex, ey, ez, eu, RogersCochain.value_smul _ _ _ _ hr hs ht hq]
  have hd := areaFactor_ne_zero L
  have hiff : CrossRatioCocycle.Distinct (L x.rep) (L y.rep) (L z.rep) (L u.rep) ↔
      CrossRatioCocycle.Distinct x.rep y.rep z.rep u.rep := by
    simp [CrossRatioCocycle.Distinct, area_apply, hd]
  have he : CrossRatioCocycle.ratio (L x.rep) (L y.rep) (L z.rep) (L u.rep) =
      CrossRatioCocycle.ratio x.rep y.rep z.rep u.rep := by
    simp only [CrossRatioCocycle.ratio, area_apply]
    rw [show areaFactor L * area x.rep u.rep * (areaFactor L * area y.rep z.rep) =
      areaFactor L * areaFactor L * (area x.rep u.rep * area y.rep z.rep) by ring,
      show areaFactor L * area y.rep u.rep * (areaFactor L * area x.rep z.rep) =
      areaFactor L * areaFactor L * (area y.rep u.rep * area x.rep z.rep) by ring,
      mul_div_mul_left _ _ (mul_ne_zero hd hd)]
  simp only [RogersCochain.value, he]
  classical exact if_congr hiff rfl rfl

/-- **Invariance**: a map over a projective transformation that multiplies the height by the sign
of its factor keeps the cochain. -/
theorem cochain_map (κ : ℝ) (ξ : Line) (L : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ) (g : Line × ℝ → Line × ℝ)
    (hg : ∀ p, (g p).1 = L • p.1)
    (hτ : ∀ p q, tau κ ξ (g p) (g q) = sgn (areaFactor L) * tau κ ξ p q)
    (a b c d : Line × ℝ) :
    cochain κ ξ (g a) (g b) (g c) (g d) = cochain κ ξ a b c d := by
  have h1 := sgn_mul_self (areaFactor_ne_zero L)
  rw [sgn_mul] at h1
  simp only [cochain, hg, hτ, orientation_smul, value_smul]
  linear_combination (2 * (orientation a.1 b.1 c.1 * (tau κ ξ a d + tau κ ξ b d + tau κ ξ c d) -
      orientation a.1 b.1 d.1 * (tau κ ξ a c + tau κ ξ b c + tau κ ξ d c) +
      orientation a.1 c.1 d.1 * (tau κ ξ a b + tau κ ξ c b + tau κ ξ d b) -
      orientation b.1 c.1 d.1 * (tau κ ξ b a + tau κ ξ c a + tau κ ξ d a))) * h1

end FibredBoundary

end
