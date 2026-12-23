/-
The continuations of the legs of a coupon in its chart, as functions of the column of the tail.
-/
import Canon.Lemmas.RibbonGraph.Tail.Chart

/-!
# The continuations of the legs of a coupon, for a given column

The continuation of a leg of a coupon in the chart of the coupon (a turn or a shift,
`RibbonGraphB.Diagram.TailSystem.legCurve`) depends on the tail only through the column down which
it runs. This file studies it as a function `RibbonGraphB.Diagram.legCurveAt` of that column:

* until the time `legTimeAt` it stays in the unit square, and then it runs straight down the
  column;
* it moves by at most the distance by which the column is moved.

It also contains the facts on the positions of the legs that the existence of tails needs: a
ribbon meets the bottom base of a coupon only at the positions of its legs, and the column
`RibbonGraphB.Diagram.tailColumn` of the tails of a coupon lies on the right of them.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

namespace Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
variable {A B : Boundary C} (D : Diagram A B)

/-! ### The positions of the legs -/

/-- A ribbon meets the bottom base of a coupon only at the positions of the legs of that base. -/
theorem strand_ne_plaque_bottom (c : Fin D.graph.coupons) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hx' : x ∉ D.legPos c false) (r : Fin D.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    D.strand r s ≠ D.plaque c (x, 0) := by
  intro h
  obtain ⟨ℓ, rfl, -, -, hq⟩ := D.exists_leg_of_strand_eq_plaque hs (q := (x, 0)) ⟨hx, by simp⟩ h
  have h1 : x = D.legX ℓ := congrArg Prod.fst hq
  have h2 : (0 : ℝ) = level ℓ.top := congrArg Prod.snd hq
  have htop : ℓ.top = false := by
    cases hℓ : ℓ.top
    · rfl
    · rw [hℓ] at h2
      simp [level] at h2
  have hmem := D.legX_mem_legPos ℓ
  rw [htop, ← h1] at hmem
  exact hx' hmem

/-! ### The column of the tails of a coupon -/

/-- The column of the tails of the coupon `c`: the middle between the last leg of the bottom base
of the coupon, or the left side of the square if there is none, and the right side of the
square. -/
def tailColumn (c : Fin D.graph.coupons) : ℝ :=
  (1 + (D.legPos c false).getLastD 0) / 2

/-- A gap between the legs of the bottom base of the coupon `c` and the column `tailColumn c`,
and between that column and the right side of the square. -/
def tailGap (c : Fin D.graph.coupons) : ℝ :=
  (1 - (D.legPos c false).getLastD 0) / 4

theorem getLastD_legPos_mem (c : Fin D.graph.coupons) :
    (D.legPos c false).getLastD 0 ∈ Ico (0 : ℝ) 1 := by
  rcases List.mem_cons.1 (List.getLastD_mem_cons (l := D.legPos c false) (a := (0 : ℝ))) with h | h
  · rw [h]
    exact ⟨le_rfl, one_pos⟩
  · exact ⟨(D.legPos_mem_Ioo c false h).1.le, (D.legPos_mem_Ioo c false h).2⟩

/-- The legs of the bottom base of a coupon are at most at the position of the last of them. -/
theorem le_getLastD_legPos (c : Fin D.graph.coupons) {x : ℝ} (hx : x ∈ D.legPos c false) :
    x ≤ (D.legPos c false).getLastD 0 := by
  have hne := List.ne_nil_of_mem hx
  have hp : (D.legPos c false).Pairwise (· ≤ ·) :=
    (D.legPos_sortedLT c false).pairwise.imp le_of_lt
  have hl : (D.legPos c false).getLastD 0 = (D.legPos c false).getLast hne := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some]
  rw [hl]
  exact hp.rel_getLast hx

/-- The column of the tails of a coupon leaves a gap to the legs of the bottom base on its left
and to the right side of the square. -/
theorem tailColumn_spec (c : Fin D.graph.coupons) :
    0 < D.tailGap c ∧ D.tailGap c < D.tailColumn c ∧ D.tailColumn c + D.tailGap c < 1 ∧
      ∀ x ∈ D.legPos c false, x + D.tailGap c < D.tailColumn c := by
  have h := D.getLastD_legPos_mem c
  refine ⟨?_, ?_, ?_, fun x hx => ?_⟩
  · unfold tailGap
    linarith [h.2]
  · unfold tailGap tailColumn
    linarith [h.1]
  · unfold tailGap tailColumn
    linarith [h.2]
  · have := D.le_getLastD_legPos c hx
    unfold tailGap tailColumn
    linarith [h.2]

/-! ### The continuation of a leg for a given column -/

/-- The size of the turns in the chart of the coupon `c`. -/
def turnSizeOf (c : Fin D.graph.coupons) : ℝ :=
  1 / (6 * ((D.graph.legs c false).length + 1))

/-- The height of the turn of the continuation of a leg of the bottom base. -/
def turnHeightOf (ℓ : D.graph.Leg) : ℝ :=
  2 * D.turnSizeOf ℓ.coupon * ((D.graph.legs ℓ.coupon false).length - ℓ.idx)

/-- The continuation of a leg in the chart of its coupon, for the column `p`. -/
def legCurveAt (ℓ : D.graph.Leg) (p s : ℝ) : ℝ × ℝ :=
  if ℓ.top then shiftCurve (D.legX ℓ) p s
  else turnCurve (D.turnSizeOf ℓ.coupon) (D.legX ℓ) p (D.turnHeightOf ℓ) s

/-- The time at which the continuation of a leg reaches the bottom base of the unit square. -/
def legTimeAt (ℓ : D.graph.Leg) : ℝ :=
  if ℓ.top then 1 else 2 * D.turnHeightOf ℓ

theorem turnSizeOf_pos (c : Fin D.graph.coupons) : 0 < D.turnSizeOf c := by
  unfold turnSizeOf
  positivity

/-- The turn of a leg of the bottom base is at least twice the size of the turns high, and lower
than a third of the square. -/
theorem turnHeightOf_mem (ℓ : D.graph.Leg) (hℓ : ℓ.top = false) :
    2 * D.turnSizeOf ℓ.coupon ≤ D.turnHeightOf ℓ ∧ D.turnHeightOf ℓ < 1 / 3 := by
  obtain ⟨c, top, i⟩ := ℓ
  simp only at hℓ
  subst hℓ
  have hi : ((i : ℕ) : ℝ) + 1 ≤ ((D.graph.legs c false).length : ℝ) := by
    exact_mod_cast i.isLt
  have hi0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hd := D.turnSizeOf_pos c
  simp only [turnHeightOf]
  constructor
  · nlinarith
  · have hval : D.turnSizeOf c * (6 * (((D.graph.legs c false).length : ℝ) + 1)) = 1 := by
      unfold turnSizeOf
      field_simp
    nlinarith

theorem contDiff_legCurveAt (ℓ : D.graph.Leg) (p : ℝ) : ContDiff ℝ ∞ (D.legCurveAt ℓ p) := by
  unfold legCurveAt
  split_ifs
  · exact contDiff_shiftCurve contDiff_const contDiff_const contDiff_id
  · exact contDiff_turnCurve _ _ contDiff_const contDiff_const contDiff_id

/-- Until the time `legTimeAt` the continuation of a leg stays in the unit square, if its column
meets the unit interval on the right of the legs of the bottom base. -/
theorem legCurveAt_mem_unitSquare (ℓ : D.graph.Leg) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hpx : ℓ.top = false → D.legX ℓ ≤ p) {s : ℝ} (hs : s ∈ Icc 0 (D.legTimeAt ℓ)) :
    D.legCurveAt ℓ p s ∈ unitSquare := by
  have hx := D.legX_mem_Ioo ℓ
  unfold legCurveAt
  unfold legTimeAt at hs
  split_ifs at hs ⊢ with htop
  · have h0 := smoothStep_nonneg (1 / 3) (2 / 3) (1 - s)
    have h1 := smoothStep_le_one (1 / 3) (2 / 3) (1 - s)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · simp only [shiftCurve]
      nlinarith [hx.1, hp.1]
    · simp only [shiftCurve]
      nlinarith [hx.2, hp.2]
    · rw [shiftCurve_snd]
      linarith [hs.2]
    · rw [shiftCurve_snd]
      linarith [hs.1]
  · have hd := D.turnSizeOf_pos ℓ.coupon
    have hH := D.turnHeightOf_mem ℓ (by simpa using htop)
    have hfst := turnCurve_fst_mem (d := D.turnSizeOf ℓ.coupon) (h := D.turnHeightOf ℓ) (τ := s)
      (hpx (by simpa using htop))
    have hle := turnCurve_snd_le (x := D.legX ℓ) (p := p) (h := D.turnHeightOf ℓ) (τ := s) hd
    have hge := le_turnCurve_snd (x := D.legX ℓ) (p := p) (h := D.turnHeightOf ℓ) (τ := s) hd
    have habs : |s - D.turnHeightOf ℓ| ≤ D.turnHeightOf ℓ :=
      abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact ⟨⟨by linarith [hfst.1, hx.1], by linarith [hfst.2, hp.2]⟩, by linarith, by linarith⟩

/-- The continuation of a leg reaches the bottom base of the unit square at a time that is not
negative. -/
theorem legTimeAt_nonneg (ℓ : D.graph.Leg) : 0 ≤ D.legTimeAt ℓ := by
  unfold legTimeAt
  split_ifs with htop
  · exact zero_le_one
  · have h1 := D.turnSizeOf_pos ℓ.coupon
    have h2 := (D.turnHeightOf_mem ℓ (by simpa using htop)).1
    linarith

/-- From the time `legTimeAt` on the continuation of a leg runs straight down its column. -/
theorem legCurveAt_of_ge (ℓ : D.graph.Leg) (p : ℝ) {s : ℝ} (hs : D.legTimeAt ℓ ≤ s) :
    D.legCurveAt ℓ p s = (p, D.legTimeAt ℓ - s) := by
  unfold legCurveAt
  unfold legTimeAt at hs ⊢
  split_ifs at hs ⊢ with htop
  · rw [shiftCurve_of_ge (by linarith)]
  · have hd := D.turnSizeOf_pos ℓ.coupon
    have hH := D.turnHeightOf_mem ℓ (by simpa using htop)
    rw [turnCurve_of_ge hd (by linarith)]

/-- The continuation of a leg moves by at most the distance by which its column is moved. -/
theorem dist_legCurveAt_le (ℓ : D.graph.Leg) (p p' s : ℝ) :
    dist (D.legCurveAt ℓ p s) (D.legCurveAt ℓ p' s) ≤ |p - p'| := by
  unfold legCurveAt
  split_ifs
  · have h0 := smoothStep_nonneg (1 / 3) (2 / 3) (1 - s)
    have h1 := smoothStep_le_one (1 / 3) (2 / 3) (1 - s)
    simp only [shiftCurve, Prod.dist_eq, Real.dist_eq, sub_self, abs_zero]
    refine max_le ?_ (abs_nonneg _)
    have : D.legX ℓ + (p - D.legX ℓ) * (1 - smoothStep (1 / 3) (2 / 3) (1 - s)) -
        (D.legX ℓ + (p' - D.legX ℓ) * (1 - smoothStep (1 / 3) (2 / 3) (1 - s))) =
          (p - p') * (1 - smoothStep (1 / 3) (2 / 3) (1 - s)) := by ring
    rw [this, abs_mul, abs_of_nonneg (sub_nonneg.2 h1)]
    exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)
  · have h0 := smoothStep_nonneg (-D.turnSizeOf ℓ.coupon) (D.turnSizeOf ℓ.coupon)
      (s - D.turnHeightOf ℓ)
    have h1 := smoothStep_le_one (-D.turnSizeOf ℓ.coupon) (D.turnSizeOf ℓ.coupon)
      (s - D.turnHeightOf ℓ)
    simp only [turnCurve, Prod.dist_eq, Real.dist_eq, sub_self, abs_zero]
    refine max_le ?_ (abs_nonneg _)
    have : D.legX ℓ + (p - D.legX ℓ) *
          smoothStep (-D.turnSizeOf ℓ.coupon) (D.turnSizeOf ℓ.coupon) (s - D.turnHeightOf ℓ) -
        (D.legX ℓ + (p' - D.legX ℓ) *
          smoothStep (-D.turnSizeOf ℓ.coupon) (D.turnSizeOf ℓ.coupon) (s - D.turnHeightOf ℓ)) =
        (p - p') *
          smoothStep (-D.turnSizeOf ℓ.coupon) (D.turnSizeOf ℓ.coupon) (s - D.turnHeightOf ℓ) := by
      ring
    rw [this, abs_mul, abs_of_nonneg h0]
    exact mul_le_of_le_one_right (abs_nonneg _) h1

end Diagram

end RibbonGraphB

end
