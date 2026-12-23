/-
A truncated cut of the pair of pants.
-/
import Canon.Lemmas.Bordism.PlanarModel
import Canon.Lemmas.Skein.FiniteGeneration.Blocks
import Canon.Lemmas.Skein.FiniteGeneration.CollarBand
import Canon.Lemmas.Skein.FiniteGeneration.PlanarPiece
import Canon.Lemmas.Skein.FiniteGeneration.TruncCutTransport

/-!
# A truncated cut of the pair of pants

The pair of pants is one of the pieces from which every two-dimensional bordism is generated, so
the construction of a cut system of a surface by induction over the generation needs a truncated
cut (`BordismB.TruncCut`) of it.  The standard model of the pair of pants is the closed unit disc
of the complex plane without the open discs of radius `1 / 12` about `-1 / 4` and `1 / 4`, with
radial collars.  Truncated at depth `1` of the three collars it becomes the planar piece

  `‖z‖ ≤ 3 / 4`, `5 / 48 ≤ ‖z + 1 / 4‖`, `5 / 48 ≤ ‖z - 1 / 4‖`.

The four vertical lines `re z = ±1 / 4 ± 5 / 48`, tangent to the circles of truncation of the two
holes, cut the open planar piece into seven cells, each the region between the graphs of two
smooth functions over an open interval, and eight open segments, each running from a point of
tangency on the real axis to the outer circle of truncation.  The three circles of truncation are
cut into arcs at feet which include the end points of the segments.

## Main results

* `BordismB.IsStandardPants.nonempty_truncCut`: a bordism with the standard pair of pants model
  has a truncated cut.
* `BordismB.nonempty_truncCut_pants`, `BordismB.nonempty_truncCut_copants`: the pair of pants
  and the reversed pair of pants have truncated cuts.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismB

/-! ### The chart of a box around a vertical segment -/

/-- The chart of a box around a vertical segment of the complex plane: the point `(u, v)` goes
to `X v + i Y u`, so that the first coordinate runs along the vertical lines. -/
def boxChart (X Y : ℝ → ℝ) (p : ℝ × ℝ) : ℂ :=
  ⟨X p.2, Y p.1⟩

/-- The chart of a box is injective when its two coordinate functions are. -/
theorem injective_boxChart {X Y : ℝ → ℝ} (hX : Injective X) (hY : Injective Y) :
    Injective (boxChart X Y) := by
  rintro ⟨u, v⟩ ⟨u', v'⟩ h
  have h1 : X v = X v' := congrArg Complex.re h
  have h2 : Y u = Y u' := congrArg Complex.im h
  rw [hX h1, hY h2]

/-- The chart of a box is a local diffeomorphism when its two coordinate functions are. -/
theorem isLocalDiffeomorph_boxChart {X Y : ℝ → ℝ}
    (hX : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ X) (hY : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ Y) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (boxChart X Y) := by
  have h1 : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (Prod.map Y X) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hY.prodMap hX
  let L : (ℝ × ℝ) ≃L[ℝ] ℂ :=
    (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans Complex.equivRealProdCLM.symm
  have h2 : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ L := L.toDiffeomorph.isLocalDiffeomorph
  have h3 : boxChart X Y = L ∘ Prod.map Y X := by
    funext p
    apply Complex.ext <;> simp [boxChart, L]
  rw [h3]
  intro p
  exact IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) ℂ (h1 p) (h2 _)

namespace PantsCut

/-- The height of the outer circle of truncation over `x`. -/
def top (x : ℝ) : ℝ :=
  √(9 / 16 - x ^ 2)

/-- The height over `x` of the circle of truncation of the left hole. -/
def arcL (x : ℝ) : ℝ :=
  √(25 / 2304 - (x + 1 / 4) ^ 2)

/-- The height over `x` of the circle of truncation of the right hole. -/
def arcR (x : ℝ) : ℝ :=
  √(25 / 2304 - (x - 1 / 4) ^ 2)

/-- The height of the outer circle of truncation is nonnegative. -/
theorem top_nonneg (x : ℝ) : 0 ≤ top x :=
  Real.sqrt_nonneg _

/-- The height of the circle of truncation of the left hole is nonnegative. -/
theorem arcL_nonneg (x : ℝ) : 0 ≤ arcL x :=
  Real.sqrt_nonneg _

/-- The height of the circle of truncation of the right hole is nonnegative. -/
theorem arcR_nonneg (x : ℝ) : 0 ≤ arcR x :=
  Real.sqrt_nonneg _

/-- A point lies strictly below the outer circle of truncation and above its mirror image exactly
when it lies inside the circle. -/
theorem abs_lt_top_iff {x y : ℝ} : |y| < top x ↔ x ^ 2 + y ^ 2 < 9 / 16 := by
  rw [top, Real.lt_sqrt (abs_nonneg y), sq_abs]
  constructor <;> intro h <;> linarith

/-- A point over the diameter lies between the outer circle of truncation and its mirror image
exactly when it lies inside or on the circle. -/
theorem abs_le_top_iff {x y : ℝ} (hx : x ^ 2 ≤ 9 / 16) :
    |y| ≤ top x ↔ x ^ 2 + y ^ 2 ≤ 9 / 16 := by
  rw [top, Real.le_sqrt (abs_nonneg y) (by linarith), sq_abs]
  constructor <;> intro h <;> linarith

/-- A point of the upper half-plane lies above the circle of truncation of the left hole exactly
when it lies outside the circle. -/
theorem arcL_lt_iff {x y : ℝ} (hy : 0 < y) :
    arcL x < y ↔ 25 / 2304 < (x + 1 / 4) ^ 2 + y ^ 2 := by
  rw [arcL, Real.sqrt_lt' hy]
  constructor <;> intro h <;> linarith

/-- A point of the upper half-plane lies above the circle of truncation of the right hole exactly
when it lies outside the circle. -/
theorem arcR_lt_iff {x y : ℝ} (hy : 0 < y) :
    arcR x < y ↔ 25 / 2304 < (x - 1 / 4) ^ 2 + y ^ 2 := by
  rw [arcR, Real.sqrt_lt' hy]
  constructor <;> intro h <;> linarith

/-- The height of the outer circle of truncation is positive over the open diameter. -/
theorem top_pos {x : ℝ} (hx : x ^ 2 < 9 / 16) : 0 < top x :=
  Real.sqrt_pos.2 (by linarith)

/-- The height of the outer circle of truncation is at most its radius. -/
theorem top_le (x : ℝ) : top x ≤ 3 / 4 := by
  rw [top, Real.sqrt_le_left (by norm_num)]
  nlinarith [sq_nonneg x]

/-- The height of the outer circle of truncation is smooth over the open diameter. -/
theorem contDiffOn_top : ContDiffOn ℝ ∞ top (Ioo (-3 / 4) (3 / 4)) := by
  refine ContDiffOn.sqrt (by fun_prop) fun x hx => ?_
  have : x ^ 2 < 9 / 16 := by nlinarith [hx.1, hx.2]
  linarith

/-- The height of the circle of truncation of the left hole is smooth over its open diameter. -/
theorem contDiffOn_arcL : ContDiffOn ℝ ∞ arcL (Ioo (-17 / 48) (-7 / 48)) := by
  refine ContDiffOn.sqrt (by fun_prop) fun x hx => ?_
  have : (x + 1 / 4) ^ 2 < 25 / 2304 := by nlinarith [hx.1, hx.2]
  linarith

/-- The height of the circle of truncation of the right hole is smooth over its open diameter. -/
theorem contDiffOn_arcR : ContDiffOn ℝ ∞ arcR (Ioo (7 / 48) (17 / 48)) := by
  refine ContDiffOn.sqrt (by fun_prop) fun x hx => ?_
  have : (x - 1 / 4) ^ 2 < 25 / 2304 := by nlinarith [hx.1, hx.2]
  linarith

/-- A complex number of norm less than `c`, in coordinates. -/
theorem norm_lt_iff (z : ℂ) {c : ℝ} (hc : 0 ≤ c) : ‖z‖ < c ↔ z.re ^ 2 + z.im ^ 2 < c ^ 2 := by
  rw [← sq_lt_sq₀ (norm_nonneg z) hc, Complex.sq_norm, Complex.normSq_apply]
  constructor <;> intro h <;> linarith

/-- A complex number of norm at most `c`, in coordinates. -/
theorem norm_le_iff (z : ℂ) {c : ℝ} (hc : 0 ≤ c) : ‖z‖ ≤ c ↔ z.re ^ 2 + z.im ^ 2 ≤ c ^ 2 := by
  rw [← sq_le_sq₀ (norm_nonneg z) hc, Complex.sq_norm, Complex.normSq_apply]
  constructor <;> intro h <;> linarith

/-- A complex number of norm greater than `c`, in coordinates. -/
theorem lt_norm_iff (z : ℂ) {c : ℝ} (hc : 0 ≤ c) : c < ‖z‖ ↔ c ^ 2 < z.re ^ 2 + z.im ^ 2 := by
  rw [← not_le, norm_le_iff z hc, not_le]

/-- A complex number of norm at least `c`, in coordinates. -/
theorem le_norm_iff (z : ℂ) {c : ℝ} (hc : 0 ≤ c) : c ≤ ‖z‖ ↔ c ^ 2 ≤ z.re ^ 2 + z.im ^ 2 := by
  rw [← not_lt, norm_lt_iff z hc, not_lt]

/-- The seven cells of the planar piece of the pair of pants. -/
inductive Cell
  | left
  | leftUp
  | leftDown
  | mid
  | rightUp
  | rightDown
  | right
  deriving DecidableEq

/-- There are finitely many cells. -/
instance : Finite Cell :=
  Finite.of_injective (fun j : Cell => (match j with
    | .left => 0 | .leftUp => 1 | .leftDown => 2 | .mid => 3 | .rightUp => 4 | .rightDown => 5
    | .right => 6 : Fin 7)) (by
      intro a b h
      cases a <;> cases b <;> first | rfl | exact absurd h (by decide))

/-- The left ends of the intervals over which the seven cells lie. -/
def cellLeft : Cell → ℝ
  | .left => -3 / 4
  | .leftUp => -17 / 48
  | .leftDown => -17 / 48
  | .mid => -7 / 48
  | .rightUp => 7 / 48
  | .rightDown => 7 / 48
  | .right => 17 / 48

/-- The right ends of the intervals over which the seven cells lie. -/
def cellRight : Cell → ℝ
  | .left => -17 / 48
  | .leftUp => -7 / 48
  | .leftDown => -7 / 48
  | .mid => 7 / 48
  | .rightUp => 17 / 48
  | .rightDown => 17 / 48
  | .right => 3 / 4

/-- The lower graphs of the seven cells. -/
def cellLower : Cell → ℝ → ℝ
  | .left => fun x => -top x
  | .leftUp => arcL
  | .leftDown => fun x => -top x
  | .mid => fun x => -top x
  | .rightUp => arcR
  | .rightDown => fun x => -top x
  | .right => fun x => -top x

/-- The upper graphs of the seven cells. -/
def cellUpper : Cell → ℝ → ℝ
  | .left => top
  | .leftUp => top
  | .leftDown => fun x => -arcL x
  | .mid => top
  | .rightUp => top
  | .rightDown => fun x => -arcR x
  | .right => top

/-- The seven cells: the regions between two graphs over the intervals between the vertical
lines. -/
def cellSet (j : Cell) : Set ℂ :=
  {z | z.re ∈ Ioo (cellLeft j) (cellRight j) ∧ z.im ∈ Ioo (cellLower j z.re) (cellUpper j z.re)}

/-- The open planar piece: inside the outer circle of truncation, outside those of the holes. -/
def region : Set ℂ :=
  {z | z.re ^ 2 + z.im ^ 2 < 9 / 16 ∧ 25 / 2304 < (z.re + 1 / 4) ^ 2 + z.im ^ 2 ∧
    25 / 2304 < (z.re - 1 / 4) ^ 2 + z.im ^ 2}

/-- The interval over which a cell lies is not empty. -/
theorem cellLeft_lt_cellRight (j : Cell) : cellLeft j < cellRight j := by
  cases j <;> norm_num [cellLeft, cellRight]

/-- The cells lie in the open planar piece. -/
theorem cellSet_subset_region (j : Cell) : cellSet j ⊆ region := by
  rintro z ⟨⟨h1, h2⟩, h3, h4⟩
  have ht := top_nonneg z.re
  have ha := arcL_nonneg z.re
  have hb := arcR_nonneg z.re
  have hy := sq_nonneg z.im
  cases j <;> simp only [cellLeft, cellRight, cellLower, cellUpper] at h1 h2 h3 h4
  · exact ⟨abs_lt_top_iff.1 (abs_lt.2 ⟨h3, h4⟩), by nlinarith, by nlinarith⟩
  · exact ⟨abs_lt_top_iff.1 (abs_lt.2 ⟨by linarith, h4⟩),
      (arcL_lt_iff (by linarith)).1 h3, by nlinarith⟩
  · refine ⟨abs_lt_top_iff.1 (abs_lt.2 ⟨h3, by linarith⟩), ?_, by nlinarith⟩
    have := (arcL_lt_iff (y := -z.im) (by linarith)).1 (by linarith)
    linarith
  · exact ⟨abs_lt_top_iff.1 (abs_lt.2 ⟨h3, h4⟩), by nlinarith, by nlinarith⟩
  · exact ⟨abs_lt_top_iff.1 (abs_lt.2 ⟨by linarith, h4⟩), by nlinarith,
      (arcR_lt_iff (by linarith)).1 h3⟩
  · refine ⟨abs_lt_top_iff.1 (abs_lt.2 ⟨h3, by linarith⟩), by nlinarith, ?_⟩
    have := (arcR_lt_iff (y := -z.im) (by linarith)).1 (by linarith)
    linarith
  · exact ⟨abs_lt_top_iff.1 (abs_lt.2 ⟨h3, h4⟩), by nlinarith, by nlinarith⟩

/-- The four vertical lines, tangent to the circles of truncation of the two holes. -/
def segX : Fin 4 → ℝ
  | 0 => -17 / 48
  | 1 => -7 / 48
  | 2 => 7 / 48
  | 3 => 17 / 48

/-- The sign of a side of the real axis: `1` for the upper side, `-1` for the lower side. -/
def sgn (s : Bool) : ℝ :=
  bif s then 1 else -1

/-- The eight vertical segments: on each of the four lines, the segment from the real axis to the
outer circle of truncation, on either side of the axis. -/
def segSet (e : Fin 4 × Bool) : Set ℂ :=
  {z | z.re = segX e.1 ∧ 0 ≤ sgn e.2 * z.im ∧ sgn e.2 * z.im ≤ top (segX e.1)}

/-- The closed planar piece. -/
def closedRegion : Set ℂ :=
  {z | z.re ^ 2 + z.im ^ 2 ≤ 9 / 16 ∧ 25 / 2304 ≤ (z.re + 1 / 4) ^ 2 + z.im ^ 2 ∧
    25 / 2304 ≤ (z.re - 1 / 4) ^ 2 + z.im ^ 2}

/-- The square of a sign is `1`. -/
theorem sgn_mul_sgn (s : Bool) : sgn s * sgn s = 1 := by
  cases s <;> simp [sgn]

/-- The absolute value of a number on a given side of the origin. -/
theorem abs_eq_sgn_mul {s : Bool} {y : ℝ} (h : 0 ≤ sgn s * y) : |y| = sgn s * y := by
  cases s
  · simp only [sgn, cond_false] at h ⊢
    rw [abs_of_nonpos (by linarith)]
    ring
  · simp only [sgn, cond_true] at h ⊢
    rw [abs_of_nonneg (by linarith)]
    ring

/-- The four vertical lines meet the open disc inside the outer circle of truncation. -/
theorem segX_sq_lt (k : Fin 4) : segX k ^ 2 < 9 / 16 := by
  fin_cases k <;> norm_num [segX]

/-- The four vertical lines do not enter the disc inside the circle of truncation of the left
hole. -/
theorem le_segX_add_sq (k : Fin 4) : 25 / 2304 ≤ (segX k + 1 / 4) ^ 2 := by
  fin_cases k <;> norm_num [segX]

/-- The four vertical lines do not enter the disc inside the circle of truncation of the right
hole. -/
theorem le_segX_sub_sq (k : Fin 4) : 25 / 2304 ≤ (segX k - 1 / 4) ^ 2 := by
  fin_cases k <;> norm_num [segX]

/-- The four vertical lines are different. -/
theorem injective_segX : Injective segX := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | (norm_num [segX] at h)

/-- The open planar piece is covered by the cells and the segments. -/
theorem region_subset : region ⊆ (⋃ j, cellSet j) ∪ ⋃ e, segSet e := by
  rintro z ⟨h1, h2, h3⟩
  have hy := sq_nonneg z.im
  have habs := abs_lt.1 (abs_lt_top_iff.2 h1)
  have hx1 : -3 / 4 < z.re := by nlinarith
  have hx2 : z.re < 3 / 4 := by nlinarith
  have hseg : ∀ k : Fin 4, z.re = segX k → z ∈ ⋃ e, segSet e := by
    intro k hk
    rcases le_total 0 z.im with h | h
    · refine mem_iUnion.2 ⟨(k, true), hk, ?_, ?_⟩
      · simpa [sgn] using h
      · rw [← hk]
        simpa [sgn] using habs.2.le
    · refine mem_iUnion.2 ⟨(k, false), hk, ?_, ?_⟩
      · simpa [sgn] using h
      · rw [← hk]
        simp only [sgn, cond_false]
        linarith
  rcases lt_trichotomy z.re (-17 / 48) with c1 | c1 | c1
  · exact Or.inl (mem_iUnion.2 ⟨.left, ⟨hx1, c1⟩, habs.1, habs.2⟩)
  · exact Or.inr (hseg 0 (by rw [c1]; rfl))
  rcases lt_trichotomy z.re (-7 / 48) with c2 | c2 | c2
  · have hne : z.im ≠ 0 := by
      intro h0
      rw [h0] at h2
      nlinarith
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · refine Or.inl (mem_iUnion.2 ⟨.leftDown, ⟨c1, c2⟩, habs.1, ?_⟩)
      have := (arcL_lt_iff (x := z.re) (y := -z.im) (by linarith)).2 (by linarith)
      change z.im < -arcL z.re
      linarith
    · exact Or.inl (mem_iUnion.2 ⟨.leftUp, ⟨c1, c2⟩, (arcL_lt_iff hpos).2 h2, habs.2⟩)
  · exact Or.inr (hseg 1 (by rw [c2]; rfl))
  rcases lt_trichotomy z.re (7 / 48) with c3 | c3 | c3
  · exact Or.inl (mem_iUnion.2 ⟨.mid, ⟨c2, c3⟩, habs.1, habs.2⟩)
  · exact Or.inr (hseg 2 (by rw [c3]; rfl))
  rcases lt_trichotomy z.re (17 / 48) with c4 | c4 | c4
  · have hne : z.im ≠ 0 := by
      intro h0
      rw [h0] at h3
      nlinarith
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · refine Or.inl (mem_iUnion.2 ⟨.rightDown, ⟨c3, c4⟩, habs.1, ?_⟩)
      have := (arcR_lt_iff (x := z.re) (y := -z.im) (by linarith)).2 (by linarith)
      change z.im < -arcR z.re
      linarith
    · exact Or.inl (mem_iUnion.2 ⟨.rightUp, ⟨c3, c4⟩, (arcR_lt_iff hpos).2 h3, habs.2⟩)
  · exact Or.inr (hseg 3 (by rw [c4]; rfl))
  · exact Or.inl (mem_iUnion.2 ⟨.right, ⟨c4, hx2⟩, habs.1, habs.2⟩)

/-- The open planar piece lies in the closed one. -/
theorem region_subset_closedRegion : region ⊆ closedRegion :=
  fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.le⟩

/-- The segments lie in the closed planar piece. -/
theorem segSet_subset_closedRegion (e : Fin 4 × Bool) : segSet e ⊆ closedRegion := by
  rintro z ⟨h1, h2, h3⟩
  have hy := sq_nonneg z.im
  have h4 : |z.im| ≤ top z.re := by rw [abs_eq_sgn_mul h2, h1]; exact h3
  have h5 := segX_sq_lt e.1
  have h6 := le_segX_add_sq e.1
  have h7 := le_segX_sub_sq e.1
  rw [← h1] at h5 h6 h7
  exact ⟨(abs_le_top_iff h5.le).1 h4, by linarith, by linarith⟩

/-- A point of a segment which is not in the open planar piece is an end point of the
segment. -/
theorem im_eq_zero_or_eq_top {e : Fin 4 × Bool} {z : ℂ} (hz : z ∈ segSet e) (hz' : z ∉ region) :
    z.im = 0 ∨ sgn e.2 * z.im = top (segX e.1) := by
  obtain ⟨h1, h2, h3⟩ := hz
  by_contra hcon
  rw [not_or] at hcon
  have h4 : |z.im| < top z.re := by
    rw [abs_eq_sgn_mul h2, h1]
    exact lt_of_le_of_ne h3 hcon.2
  have hy : 0 < z.im ^ 2 := by
    have := hcon.1
    positivity
  have h6 := le_segX_add_sq e.1
  have h7 := le_segX_sub_sq e.1
  rw [← h1] at h6 h7
  exact hz' ⟨abs_lt_top_iff.1 h4, by linarith, by linarith⟩

/-- Different cells are disjoint. -/
theorem disjoint_cellSet {i j : Cell} (h : i ≠ j) : Disjoint (cellSet i) (cellSet j) := by
  rw [Set.disjoint_left]
  rintro z ⟨⟨a1, a2⟩, a3, a4⟩ ⟨⟨b1, b2⟩, b3, b4⟩
  have ht := top_nonneg z.re
  have ha := arcL_nonneg z.re
  have hb := arcR_nonneg z.re
  cases i <;> cases j <;> first
    | exact h rfl
    | (simp only [cellLeft, cellRight, cellLower, cellUpper] at a1 a2 a3 a4 b1 b2 b3 b4
       linarith)

/-- The cells are disjoint from the segments. -/
theorem disjoint_cellSet_segSet (j : Cell) (e : Fin 4 × Bool) :
    Disjoint (cellSet j) (segSet e) := by
  rw [Set.disjoint_left]
  rintro z ⟨⟨a1, a2⟩, -, -⟩ ⟨b1, -, -⟩
  obtain ⟨k, s⟩ := e
  rw [b1] at a1 a2
  fin_cases k <;> cases j <;> simp only [cellLeft, cellRight, segX] at a1 a2 <;> linarith

/-! ### The charts of the cells and of the segments in the plane -/

/-- Over the open interval over which a cell lies, its lower graph is strictly below its upper
graph. -/
theorem cellLower_lt_cellUpper (j : Cell) :
    ∀ x ∈ Ioo (cellLeft j) (cellRight j), cellLower j x < cellUpper j x := by
  intro x hx
  have hx1 := hx.1
  have hx2 := hx.2
  cases j <;> simp only [cellLeft, cellRight, cellLower, cellUpper] at hx1 hx2 ⊢
  · have := top_pos (x := x) (by nlinarith)
    linarith
  · exact Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
  · have : arcL x < top x := Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
    linarith
  · have := top_pos (x := x) (by nlinarith)
    linarith
  · exact Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
  · have : arcR x < top x := Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
    linarith
  · have := top_pos (x := x) (by nlinarith)
    linarith

/-- The lower graph of a cell is smooth. -/
theorem contDiffOn_cellLower (j : Cell) :
    ContDiffOn ℝ ∞ (cellLower j) (Ioo (cellLeft j) (cellRight j)) := by
  cases j <;> simp only [cellLeft, cellRight, cellLower]
  · exact (contDiffOn_top.mono (Ioo_subset_Ioo (by norm_num) (by norm_num))).neg
  · exact contDiffOn_arcL
  · exact (contDiffOn_top.mono (Ioo_subset_Ioo (by norm_num) (by norm_num))).neg
  · exact (contDiffOn_top.mono (Ioo_subset_Ioo (by norm_num) (by norm_num))).neg
  · exact contDiffOn_arcR
  · exact (contDiffOn_top.mono (Ioo_subset_Ioo (by norm_num) (by norm_num))).neg
  · exact (contDiffOn_top.mono (Ioo_subset_Ioo (by norm_num) (by norm_num))).neg

/-- The upper graph of a cell is smooth. -/
theorem contDiffOn_cellUpper (j : Cell) :
    ContDiffOn ℝ ∞ (cellUpper j) (Ioo (cellLeft j) (cellRight j)) := by
  cases j <;> simp only [cellLeft, cellRight, cellUpper]
  · exact contDiffOn_top.mono (Ioo_subset_Ioo (by norm_num) (by norm_num))
  · exact contDiffOn_top.mono (Ioo_subset_Ioo (by norm_num) (by norm_num))
  · exact contDiffOn_arcL.neg
  · exact contDiffOn_top.mono (Ioo_subset_Ioo (by norm_num) (by norm_num))
  · exact contDiffOn_top.mono (Ioo_subset_Ioo (by norm_num) (by norm_num))
  · exact contDiffOn_arcR.neg
  · exact contDiffOn_top.mono (Ioo_subset_Ioo (by norm_num) (by norm_num))

/-- The chart of a cell: the chart of the region between its two graphs. -/
def cellChart (j : Cell) : ℝ × ℝ → ℂ :=
  graphChart (cellLeft j) (cellRight j) (cellLower j) (cellUpper j)

/-- The chart of a cell is injective. -/
theorem injective_cellChart (j : Cell) : Injective (cellChart j) :=
  injective_graphChart (cellLeft_lt_cellRight j) (cellLower_lt_cellUpper j)

/-- The chart of a cell is a local diffeomorphism. -/
theorem isLocalDiffeomorph_cellChart (j : Cell) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (cellChart j) :=
  isLocalDiffeomorph_graphChart (cellLeft_lt_cellRight j) (contDiffOn_cellLower j)
    (contDiffOn_cellUpper j) (cellLower_lt_cellUpper j)

/-- The image of the chart of a cell is the cell. -/
theorem range_cellChart (j : Cell) : range (cellChart j) = cellSet j :=
  range_graphChart (cellLeft_lt_cellRight j) (cellLower_lt_cellUpper j)

/-- The two coordinate functions of the chart around the segments on a vertical line: the first
is a chart of the line into the interval of half-width `1 / 96` about the abscissa of the line,
which is its value at `0`; the second is an increasing chart of the line into the interval
`(-1 / 8, 7 / 8)` which maps `[-1, 1]` onto the interval from `0` to the height of the outer
circle of truncation. -/
theorem exists_segFun (k : Fin 4) : ∃ X Y : ℝ → ℝ,
    Skein.IsLineChart X (Ioo (segX k - 1 / 96) (segX k + 1 / 96)) ∧ X 0 = segX k ∧
    Skein.IsLineChart Y (Ioo (-1 / 8) (7 / 8)) ∧ StrictMono Y ∧ Y (-1) = 0 ∧
    Y 1 = top (segX k) ∧ Y '' Icc (-1) 1 = Icc 0 (top (segX k)) := by
  have ht := top_pos (segX_sq_lt k)
  have ht' := top_le (segX k)
  obtain ⟨X, hX, hX0⟩ := Skein.exists_isLineChart_apply_zero
    (isOpen_Ioo (a := segX k - 1 / 96) (b := segX k + 1 / 96)) (m := segX k)
    ⟨by linarith, by linarith⟩
  obtain ⟨Y, hY, hmono, hY0, hY1, hYi⟩ := Skein.exists_isLineChart_image_Icc
    (isOpen_Ioo (a := (-1 / 8 : ℝ)) (b := 7 / 8)) ht
    (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  exact ⟨X, Y, hX, hX0, hY, hmono, hY0, hY1, hYi⟩

/-- The first coordinate function of the chart around the segments on a vertical line. -/
def segFunX (k : Fin 4) : ℝ → ℝ :=
  Classical.choose (exists_segFun k)

/-- The second coordinate function of the chart around the segments on a vertical line. -/
def segFunY (k : Fin 4) : ℝ → ℝ :=
  Classical.choose (Classical.choose_spec (exists_segFun k))

/-- The properties of the two coordinate functions of the chart around the segments on a vertical
line. -/
theorem segFun_spec (k : Fin 4) :
    Skein.IsLineChart (segFunX k) (Ioo (segX k - 1 / 96) (segX k + 1 / 96)) ∧
    segFunX k 0 = segX k ∧ Skein.IsLineChart (segFunY k) (Ioo (-1 / 8) (7 / 8)) ∧
    StrictMono (segFunY k) ∧ segFunY k (-1) = 0 ∧ segFunY k 1 = top (segX k) ∧
    segFunY k '' Icc (-1) 1 = Icc 0 (top (segX k)) :=
  Classical.choose_spec (Classical.choose_spec (exists_segFun k))

/-- The second coordinate function of the chart around a segment is increasing. -/
theorem strictMono_segFunY (k : Fin 4) : StrictMono (segFunY k) :=
  (segFun_spec k).2.2.2.1

/-- The second coordinate function of the chart around a segment starts on the real axis. -/
theorem segFunY_neg_one (k : Fin 4) : segFunY k (-1) = 0 :=
  (segFun_spec k).2.2.2.2.1

/-- The second coordinate function of the chart around a segment ends on the outer circle of
truncation. -/
theorem segFunY_one (k : Fin 4) : segFunY k 1 = top (segX k) :=
  (segFun_spec k).2.2.2.2.2.1

/-- The chart around a segment. -/
def segChart (e : Fin 4 × Bool) : ℝ × ℝ → ℂ :=
  boxChart (segFunX e.1) fun u => sgn e.2 * segFunY e.1 u

/-- A sign is not zero. -/
theorem sgn_ne_zero (s : Bool) : sgn s ≠ 0 := by
  cases s <;> simp [sgn]

/-- The chart around a segment is injective. -/
theorem injective_segChart (e : Fin 4 × Bool) : Injective (segChart e) :=
  injective_boxChart (segFun_spec e.1).1.injective
    fun _ _ h => (strictMono_segFunY e.1).injective (mul_left_cancel₀ (sgn_ne_zero e.2) h)

/-- The chart around a segment is a local diffeomorphism. -/
theorem isLocalDiffeomorph_segChart (e : Fin 4 × Bool) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (segChart e) := by
  refine isLocalDiffeomorph_boxChart (segFun_spec e.1).1.isLocalDiffeomorph fun u => ?_
  have hmul : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun y : ℝ => sgn e.2 * y :=
    Manifold.isLocalDiffeomorph_of_deriv_ne_zero (contDiff_const.mul contDiff_id) fun t => by
      rw [deriv_const_mul_field, deriv_id'', mul_one]
      exact sgn_ne_zero e.2
  exact ((segFun_spec e.1).2.2.1.isLocalDiffeomorph u).comp 𝓘(ℝ, ℝ) ℝ (hmul _)

/-- The points of a segment, through the chart around it. -/
theorem segChart_apply (e : Fin 4 × Bool) (u : ℝ) :
    segChart e (u, 0) = ⟨segX e.1, sgn e.2 * segFunY e.1 u⟩ := by
  rw [segChart, boxChart, (segFun_spec e.1).2.1]

/-- The chart around a segment maps `[-1, 1] × {0}` onto the segment. -/
theorem image_segChart (e : Fin 4 × Bool) :
    segChart e '' (Icc (-1) 1 ×ˢ {0}) = segSet e := by
  have hYi := (segFun_spec e.1).2.2.2.2.2.2
  ext z
  constructor
  · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    rw [mem_singleton_iff] at hv
    subst hv
    rw [segChart_apply]
    have hmem : segFunY e.1 u ∈ Icc 0 (top (segX e.1)) := hYi ▸ mem_image_of_mem _ hu
    refine ⟨rfl, ?_, ?_⟩
    · change 0 ≤ sgn e.2 * (sgn e.2 * segFunY e.1 u)
      rw [← mul_assoc, sgn_mul_sgn, one_mul]
      exact hmem.1
    · change sgn e.2 * (sgn e.2 * segFunY e.1 u) ≤ _
      rw [← mul_assoc, sgn_mul_sgn, one_mul]
      exact hmem.2
  · rintro ⟨h1, h2, h3⟩
    have hmem : sgn e.2 * z.im ∈ segFunY e.1 '' Icc (-1) 1 := by
      rw [hYi]
      exact ⟨h2, h3⟩
    obtain ⟨u, hu, huz⟩ := hmem
    refine ⟨(u, 0), ⟨hu, rfl⟩, ?_⟩
    rw [segChart_apply, huz, ← mul_assoc, sgn_mul_sgn, one_mul]
    exact Complex.ext h1.symm rfl

/-- The closed unit disc without the two holes of the pair of pants, in coordinates. -/
theorem mem_pantsSet_iff (z : ℂ) :
    z ∈ {z : ℂ | ‖z‖ ≤ 1 ∧ 1 / 12 ≤ ‖z + 1 / 4‖ ∧ 1 / 12 ≤ ‖z - 1 / 4‖} ↔
      z.re ^ 2 + z.im ^ 2 ≤ 1 ∧ 1 / 144 ≤ (z.re + 1 / 4) ^ 2 + z.im ^ 2 ∧
        1 / 144 ≤ (z.re - 1 / 4) ^ 2 + z.im ^ 2 := by
  rw [mem_ofPred_eq, norm_le_iff z zero_le_one, le_norm_iff _ (by norm_num : (0 : ℝ) ≤ 1 / 12),
    le_norm_iff _ (by norm_num : (0 : ℝ) ≤ 1 / 12)]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  norm_num

/-- The open planar piece, through norms. -/
theorem mem_region_iff (z : ℂ) :
    z ∈ region ↔ ‖z‖ < 3 / 4 ∧ 5 / 48 < ‖z + 1 / 4‖ ∧ 5 / 48 < ‖z - 1 / 4‖ := by
  rw [norm_lt_iff z (by norm_num : (0 : ℝ) ≤ 3 / 4), lt_norm_iff _ (by norm_num : (0 : ℝ) ≤ 5 / 48),
    lt_norm_iff _ (by norm_num : (0 : ℝ) ≤ 5 / 48)]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  norm_num [region]

/-- The closed planar piece, through norms. -/
theorem mem_closedRegion_iff (z : ℂ) :
    z ∈ closedRegion ↔ ‖z‖ ≤ 3 / 4 ∧ 5 / 48 ≤ ‖z + 1 / 4‖ ∧ 5 / 48 ≤ ‖z - 1 / 4‖ := by
  rw [norm_le_iff z (by norm_num : (0 : ℝ) ≤ 3 / 4), le_norm_iff _ (by norm_num : (0 : ℝ) ≤ 5 / 48),
    le_norm_iff _ (by norm_num : (0 : ℝ) ≤ 5 / 48)]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  norm_num [closedRegion]

/-- The closed planar piece lies in the closed unit disc, outside the two holes of the pair of
pants. -/
theorem closedRegion_subset :
    closedRegion ⊆ {z : ℂ | ‖z‖ ≤ 1 ∧ 1 / 12 ≤ ‖z + 1 / 4‖ ∧ 1 / 12 ≤ ‖z - 1 / 4‖} := by
  intro z hz
  rw [mem_closedRegion_iff] at hz
  exact ⟨hz.1.trans (by norm_num), le_trans (by norm_num) hz.2.1, le_trans (by norm_num) hz.2.2⟩

/-- The charts around the segments stay inside the closed unit disc and outside the two holes of
the pair of pants. -/
theorem range_segChart_subset (e : Fin 4 × Bool) :
    range (segChart e) ⊆ {z : ℂ | ‖z‖ ≤ 1 ∧ 1 / 12 ≤ ‖z + 1 / 4‖ ∧ 1 / 12 ≤ ‖z - 1 / 4‖} := by
  obtain ⟨k, s⟩ := e
  rintro z ⟨⟨u, v⟩, rfl⟩
  have hx : segFunX k v ∈ Ioo (segX k - 1 / 96) (segX k + 1 / 96) := (segFun_spec k).1.mem v
  have hy : segFunY k u ∈ Ioo (-1 / 8 : ℝ) (7 / 8) := (segFun_spec k).2.2.1.mem u
  have hy2 : (sgn s * segFunY k u) ^ 2 ≤ (7 / 8) ^ 2 := by
    rw [mul_pow, pow_two (sgn s), sgn_mul_sgn, one_mul]
    nlinarith [hy.1, hy.2]
  have hy0 := sq_nonneg (sgn s * segFunY k u)
  rw [mem_pantsSet_iff]
  change segFunX k v ^ 2 + (sgn s * segFunY k u) ^ 2 ≤ 1 ∧
    1 / 144 ≤ (segFunX k v + 1 / 4) ^ 2 + (sgn s * segFunY k u) ^ 2 ∧
    1 / 144 ≤ (segFunX k v - 1 / 4) ^ 2 + (sgn s * segFunY k u) ^ 2
  obtain ⟨hx1, hx2⟩ := hx
  fin_cases k <;> simp only [segX] at hx1 hx2 <;> refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- Two different segments meet at most in their common end point on the real axis. -/
theorem eq_neg_one_of_segChart_eq {a b : Fin 4 × Bool} (hab : a ≠ b) {x x' : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) (hx' : x' ∈ Icc (-1 : ℝ) 1)
    (h : segChart a (x, 0) = segChart b (x', 0)) : x = -1 ∧ x' = -1 := by
  rw [segChart_apply, segChart_apply] at h
  have h1 : segX a.1 = segX b.1 := congrArg Complex.re h
  have h2 : sgn a.2 * segFunY a.1 x = sgn b.2 * segFunY b.1 x' := congrArg Complex.im h
  have hk : a.1 = b.1 := injective_segX h1
  have hs : a.2 ≠ b.2 := fun hs => hab (Prod.ext hk hs)
  rw [← hk] at h2
  have hY0 := segFunY_neg_one a.1
  have hmono := strictMono_segFunY a.1
  have h3 : 0 ≤ segFunY a.1 x := hY0 ▸ hmono.monotone hx.1
  have h4 : 0 ≤ segFunY a.1 x' := hY0 ▸ hmono.monotone hx'.1
  have h5 : segFunY a.1 x = 0 ∧ segFunY a.1 x' = 0 := by
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    cases a2 <;> cases b2 <;> simp only [sgn, cond_true, cond_false, ne_eq, not_true_eq_false,
      reduceCtorEq, not_false_eq_true] at hs h2 <;> constructor <;> linarith
  exact ⟨hmono.injective (h5.1.trans hY0.symm), hmono.injective (h5.2.trans hY0.symm)⟩

/-- A point of a segment which is not in the open planar piece is an end point of the
segment. -/
theorem eq_neg_one_or_eq_one_of_notMem_region {e : Fin 4 × Bool} {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) (h : segChart e (x, 0) ∉ region) : x = -1 ∨ x = 1 := by
  have hmem : segChart e (x, 0) ∈ segSet e := by
    rw [← image_segChart]
    exact ⟨(x, 0), ⟨hx, rfl⟩, rfl⟩
  have hY0 := segFunY_neg_one e.1
  have hY1 := segFunY_one e.1
  have hmono := strictMono_segFunY e.1
  rcases im_eq_zero_or_eq_top hmem h with h0 | h1
  · left
    rw [segChart_apply] at h0
    have h2 : sgn e.2 * segFunY e.1 x = 0 := h0
    have h3 : segFunY e.1 x = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exact absurd h (sgn_ne_zero e.2)
      · exact h
    exact hmono.injective (h3.trans hY0.symm)
  · right
    rw [segChart_apply] at h1
    have h2 : sgn e.2 * (sgn e.2 * segFunY e.1 x) = top (segX e.1) := h1
    rw [← mul_assoc, sgn_mul_sgn, one_mul] at h2
    exact hmono.injective (h2.trans hY1.symm)

/-! ### The collars of the standard pair of pants and the circles of truncation -/

open PlanarDomain in
/-- The radial profile of the collars at depth `1`. -/
theorem kappa_one : kappa 1 = 5 / 4 := by
  have hpi := Real.pi_pos
  rw [kappa, Real.arctan_one]
  field_simp
  norm_num

open PlanarDomain in
/-- The radial profile of the collars is below its value at depth `1` exactly at the depths
below `1`. -/
theorem kappa_lt_iff {t : ℝ} : kappa t < 5 / 4 ↔ t < 1 := by
  rw [← kappa_one]
  exact kappa_strictMono.lt_iff_lt

open PlanarDomain in
/-- The radial profile of the collars takes its value at depth `1` only there. -/
theorem kappa_eq_iff {t : ℝ} : kappa t = 5 / 4 ↔ t = 1 := by
  rw [← kappa_one]
  exact kappa_injective.eq_iff

section Collars

variable {W : BordismB (circle.sum circle) circle} {ι : W.carrier → ℂ}

/-- The distance to the centre of the first hole of a point of the collar of the first incoming
circle. -/
theorem norm_inCollar_inl (h : IsStandardPants W ι) (p : EuclideanHalfSpace 1 × Circle) :
    ‖ι (W.inCollar (p.1, Sum.inl p.2)) + 1 / 4‖ = PlanarDomain.kappa (p.1.1 0) / 12 := by
  have h1 := PlanarDomain.norm_polar_sub (-1 / 4) (by norm_num : (0 : ℝ) < 1 / 12)
    (Manifold.halfLineCoord p.1, p.2)
  have e : ι (W.inCollar (p.1, Sum.inl p.2)) + 1 / 4 =
      PlanarDomain.polar (-1 / 4) (1 / 12) (Manifold.halfLineCoord p.1, p.2) - -1 / 4 := by
    rw [h.inCollar_inl_eq_polar]
    ring
  rw [e, h1]
  change 1 / 12 * PlanarDomain.kappa (p.1.1 0) = _
  ring

/-- The distance to the centre of the second hole of a point of the collar of the second
incoming circle. -/
theorem norm_inCollar_inr (h : IsStandardPants W ι) (p : EuclideanHalfSpace 1 × Circle) :
    ‖ι (W.inCollar (p.1, Sum.inr p.2)) - 1 / 4‖ = PlanarDomain.kappa (p.1.1 0) / 12 := by
  have h1 := PlanarDomain.norm_polar_sub (1 / 4) (by norm_num : (0 : ℝ) < 1 / 12)
    (Manifold.halfLineCoord p.1, p.2)
  rw [h.inCollar_inr_eq_polar, h1]
  change 1 / 12 * PlanarDomain.kappa (p.1.1 0) = _
  ring

/-- The distance to the origin of a point of the collar of the outgoing circle. -/
theorem norm_outCollar (h : IsStandardPants W ι) (p : EuclideanHalfSpace 1 × Circle) :
    ‖ι (W.outCollar p)‖ = 2 - PlanarDomain.kappa (p.1.1 0) := by
  rw [h.outCollar_eq_polar, PlanarDomain.norm_polar_zero_one, PlanarDomain.kappa_neg]
  rfl

/-- A point of the pair of pants near the first hole lies on the collar of the first incoming
circle. -/
theorem exists_inCollar_inl_eq (h : IsStandardPants W ι) {z : W.carrier}
    (hz : ‖ι z + 1 / 4‖ < 1 / 8) :
    ∃ p : EuclideanHalfSpace 1 × Circle, W.inCollar (p.1, Sum.inl p.2) = z := by
  have hmem : ι z ∈ {z : ℂ | ‖z‖ ≤ 1 ∧ 1 / 12 ≤ ‖z + 1 / 4‖ ∧ 1 / 12 ≤ ‖z - 1 / 4‖} :=
    h.2.1 ▸ mem_range_self z
  have h1 : 1 / 12 ≤ ‖ι z + 1 / 4‖ := hmem.2.1
  have e : ι z - -1 / 4 = ι z + 1 / 4 := by ring
  set q := PlanarDomain.polarInv (-1 / 4) (1 / 12) (ι z) with hq
  have hpol : PlanarDomain.polar (-1 / 4) (1 / 12) q = ι z :=
    PlanarDomain.polar_polarInv (-1 / 4) (by norm_num) (by rw [e]; linarith)
      (by rw [e]; linarith)
  have hk : 1 / 12 * PlanarDomain.kappa q.1 = ‖ι z + 1 / 4‖ := by
    rw [← PlanarDomain.norm_polar_sub (-1 / 4) (by norm_num : (0 : ℝ) < 1 / 12) q, hpol, e]
  have hq0 : 0 ≤ q.1 := PlanarDomain.one_le_kappa_iff.1 (by linarith)
  refine ⟨(Manifold.halfLineMk q.1, q.2), h.1.1 ?_⟩
  rw [h.inCollar_inl_eq_polar (Manifold.halfLineMk q.1, q.2),
    Manifold.halfLineCoord_mk_of_nonneg hq0]
  exact hpol

/-- A point of the pair of pants near the second hole lies on the collar of the second incoming
circle. -/
theorem exists_inCollar_inr_eq (h : IsStandardPants W ι) {z : W.carrier}
    (hz : ‖ι z - 1 / 4‖ < 1 / 8) :
    ∃ p : EuclideanHalfSpace 1 × Circle, W.inCollar (p.1, Sum.inr p.2) = z := by
  have hmem : ι z ∈ {z : ℂ | ‖z‖ ≤ 1 ∧ 1 / 12 ≤ ‖z + 1 / 4‖ ∧ 1 / 12 ≤ ‖z - 1 / 4‖} :=
    h.2.1 ▸ mem_range_self z
  have h1 : 1 / 12 ≤ ‖ι z - 1 / 4‖ := hmem.2.2
  set q := PlanarDomain.polarInv (1 / 4) (1 / 12) (ι z) with hq
  have hpol : PlanarDomain.polar (1 / 4) (1 / 12) q = ι z :=
    PlanarDomain.polar_polarInv (1 / 4) (by norm_num) (by linarith) (by linarith)
  have hk : 1 / 12 * PlanarDomain.kappa q.1 = ‖ι z - 1 / 4‖ := by
    rw [← PlanarDomain.norm_polar_sub (1 / 4) (by norm_num : (0 : ℝ) < 1 / 12) q, hpol]
  have hq0 : 0 ≤ q.1 := PlanarDomain.one_le_kappa_iff.1 (by linarith)
  refine ⟨(Manifold.halfLineMk q.1, q.2), h.1.1 ?_⟩
  rw [h.inCollar_inr_eq_polar (Manifold.halfLineMk q.1, q.2),
    Manifold.halfLineCoord_mk_of_nonneg hq0]
  exact hpol

/-- A point of the pair of pants far from the origin lies on the collar of the outgoing
circle. -/
theorem exists_outCollar_eq (h : IsStandardPants W ι) {z : W.carrier} (hz : 1 / 2 < ‖ι z‖) :
    ∃ p : EuclideanHalfSpace 1 × Circle, W.outCollar p = z := by
  have hmem : ι z ∈ {z : ℂ | ‖z‖ ≤ 1 ∧ 1 / 12 ≤ ‖z + 1 / 4‖ ∧ 1 / 12 ≤ ‖z - 1 / 4‖} :=
    h.2.1 ▸ mem_range_self z
  have h1 : ‖ι z‖ ≤ 1 := hmem.1
  set q := PlanarDomain.polarInv 0 1 (ι z) with hq
  have hpol : PlanarDomain.polar 0 1 q = ι z :=
    PlanarDomain.polar_polarInv 0 one_pos (by rw [sub_zero]; linarith)
      (by rw [sub_zero]; linarith)
  have hk : PlanarDomain.kappa q.1 = ‖ι z‖ := by
    rw [← PlanarDomain.norm_polar_zero_one, hpol]
  have hq0 : q.1 ≤ 0 := PlanarDomain.kappa_le_one_iff.1 (by linarith)
  refine ⟨(Manifold.halfLineMk (-q.1), q.2), h.1.1 ?_⟩
  rw [h.outCollar_eq_polar (Manifold.halfLineMk (-q.1), q.2),
    Manifold.halfLineCoord_mk_of_nonneg (by linarith), neg_neg]
  exact hpol

/-- The coordinate of the point of the half line at depth `1`. -/
theorem halfLineMk_one_apply : (Manifold.halfLineMk 1).1 0 = 1 :=
  Manifold.halfLineCoord_mk_of_nonneg zero_le_one

/-- The open collars of depth `1` of the incoming circles do not meet the closed planar
piece. -/
theorem inCollar_notMem_closedRegion (h : IsStandardPants W ι)
    (p : EuclideanHalfSpace 1 × (circle.sum circle).carrier) (hp : p.1.1 0 < 1) :
    ι (W.inCollar p) ∉ closedRegion := by
  intro hz
  rw [mem_closedRegion_iff] at hz
  have hk := kappa_lt_iff.2 hp
  obtain ⟨t, w | w⟩ := p
  · have := norm_inCollar_inl h (t, w)
    linarith [hz.2.1]
  · have := norm_inCollar_inr h (t, w)
    linarith [hz.2.2]

/-- The open collar of depth `1` of the outgoing circle does not meet the closed planar
piece. -/
theorem outCollar_notMem_closedRegion (h : IsStandardPants W ι)
    (p : EuclideanHalfSpace 1 × circle.carrier) (hp : p.1.1 0 < 1) :
    ι (W.outCollar p) ∉ closedRegion := by
  intro hz
  rw [mem_closedRegion_iff] at hz
  have hk := kappa_lt_iff.2 hp
  have := norm_outCollar h p
  linarith [hz.1]

/-- The incoming circles of truncation do not meet the open planar piece. -/
theorem inCollar_one_notMem_region (h : IsStandardPants W ι) (q : (circle.sum circle).carrier) :
    ι (W.inCollar (Manifold.halfLineMk 1, q)) ∉ region := by
  intro hz
  rw [mem_region_iff] at hz
  have hk : PlanarDomain.kappa ((Manifold.halfLineMk 1).1 0) = 5 / 4 :=
    kappa_eq_iff.2 halfLineMk_one_apply
  obtain w | w := q
  · have := norm_inCollar_inl h (Manifold.halfLineMk 1, w)
    linarith [hz.2.1]
  · have := norm_inCollar_inr h (Manifold.halfLineMk 1, w)
    linarith [hz.2.2]

/-- The outgoing circle of truncation does not meet the open planar piece. -/
theorem outCollar_one_notMem_region (h : IsStandardPants W ι) (q : circle.carrier) :
    ι (W.outCollar (Manifold.halfLineMk 1, q)) ∉ region := by
  intro hz
  rw [mem_region_iff] at hz
  have hk : PlanarDomain.kappa ((Manifold.halfLineMk 1).1 0) = 5 / 4 :=
    kappa_eq_iff.2 halfLineMk_one_apply
  have h2 : ‖ι (W.outCollar (Manifold.halfLineMk 1, q))‖ =
      2 - PlanarDomain.kappa ((Manifold.halfLineMk 1).1 0) :=
    norm_outCollar h (Manifold.halfLineMk 1, q)
  linarith [hz.1]

/-- A point of the pair of pants outside the closed planar piece lies on an open collar of
depth `1`. -/
theorem mem_collars_of_notMem_closedRegion (h : IsStandardPants W ι) {z : W.carrier}
    (hz : ι z ∉ closedRegion) :
    z ∈ W.inCollar '' {p | p.1.1 0 < 1} ∪ W.outCollar '' {p | p.1.1 0 < 1} := by
  rw [mem_closedRegion_iff, not_and_or, not_and_or, not_le, not_le, not_le] at hz
  rcases hz with hz | hz | hz
  · obtain ⟨p, hp⟩ := exists_outCollar_eq h (z := z) (by linarith)
    have := norm_outCollar h p
    rw [hp] at this
    exact Or.inr ⟨p, kappa_lt_iff.1 (by linarith), hp⟩
  · obtain ⟨p, hp⟩ := exists_inCollar_inl_eq h (z := z) (by linarith)
    have := norm_inCollar_inl h p
    rw [hp] at this
    exact Or.inl ⟨(p.1, Sum.inl p.2), kappa_lt_iff.1 (by linarith), hp⟩
  · obtain ⟨p, hp⟩ := exists_inCollar_inr_eq h (z := z) (by linarith)
    have := norm_inCollar_inr h p
    rw [hp] at this
    exact Or.inl ⟨(p.1, Sum.inr p.2), kappa_lt_iff.1 (by linarith), hp⟩

/-- A point of the closed planar piece outside the open planar piece lies on a circle of
truncation. -/
theorem mem_levels_of_notMem_region (h : IsStandardPants W ι) {z : W.carrier}
    (hz : ι z ∈ closedRegion) (hz' : ι z ∉ region) :
    (∃ q, W.inCollar (Manifold.halfLineMk 1, q) = z) ∨
      ∃ q, W.outCollar (Manifold.halfLineMk 1, q) = z := by
  rw [mem_closedRegion_iff] at hz
  rw [mem_region_iff, not_and_or, not_and_or, not_lt, not_lt, not_lt] at hz'
  have hone : ∀ p : EuclideanHalfSpace 1, PlanarDomain.kappa (p.1 0) = 5 / 4 →
      p = Manifold.halfLineMk 1 := fun p hp =>
    Manifold.halfLine_ext ((kappa_eq_iff.1 hp).trans halfLineMk_one_apply.symm)
  rcases hz' with hz' | hz' | hz'
  · obtain ⟨p, hp⟩ := exists_outCollar_eq h (z := z) (by linarith [hz.1])
    have := norm_outCollar h p
    rw [hp] at this
    refine Or.inr ⟨p.2, ?_⟩
    rw [← hone p.1 (by linarith [hz.1])]
    exact hp
  · obtain ⟨p, hp⟩ := exists_inCollar_inl_eq h (z := z) (by linarith)
    have := norm_inCollar_inl h p
    rw [hp] at this
    refine Or.inl ⟨Sum.inl p.2, ?_⟩
    rw [← hone p.1 (by linarith [hz.2.1])]
    exact hp
  · obtain ⟨p, hp⟩ := exists_inCollar_inr_eq h (z := z) (by linarith)
    have := norm_inCollar_inr h p
    rw [hp] at this
    refine Or.inl ⟨Sum.inr p.2, ?_⟩
    rw [← hone p.1 (by linarith [hz.2.2])]
    exact hp

end Collars

/-! ### The truncated cut -/

/-- The end points of the segments: the points where they meet the circles of truncation. -/
def endpoints : Set ℂ :=
  range (fun k : Fin 4 => (⟨segX k, 0⟩ : ℂ)) ∪
    range fun e : Fin 4 × Bool => (⟨segX e.1, sgn e.2 * top (segX e.1)⟩ : ℂ)

/-- The segments have finitely many end points. -/
theorem finite_endpoints : endpoints.Finite :=
  (finite_range _).union (finite_range _)

/-- A point of a cell or of a segment which is not in the open planar piece is an end point of a
segment. -/
theorem mem_endpoints {z : ℂ} (hz : z ∈ (⋃ j, cellSet j) ∪ ⋃ e, segSet e) (hz' : z ∉ region) :
    z ∈ endpoints := by
  rcases hz with hz | hz
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hz
    exact absurd (cellSet_subset_region j hj) hz'
  · obtain ⟨e, he⟩ := mem_iUnion.1 hz
    rcases im_eq_zero_or_eq_top he hz' with h0 | h1
    · exact Or.inl ⟨e.1, Complex.ext he.1.symm h0.symm⟩
    · refine Or.inr ⟨e, Complex.ext he.1.symm ?_⟩
      change sgn e.2 * top (segX e.1) = z.im
      rw [← h1, ← mul_assoc, sgn_mul_sgn, one_mul]

section Piece

variable {W : BordismB (circle.sum circle) circle} {ι : W.carrier → ℂ}

/-- The planar piece of the truncated cut of a standard pair of pants: seven cells and eight
segments, which cover the open planar piece and the end points of the segments; every point
outside the open planar piece is a vertex. -/
theorem exists_planarPiece (h : IsStandardPants W ι) :
    ∃ P : Skein.CutPiece (𝓡∂ 2) W.carrier, (∀ a, P.ray a = false) ∧
      P.carrier = ι ⁻¹' ((⋃ j, cellSet j) ∪ ⋃ e, segSet e) ∧
      (∀ j, range (P.cell j) ⊆ ι ⁻¹' region) ∧ ∀ z, ι z ∉ region → P.IsVertex z := by
  have hr : closedRegion ⊆ range ι := by
    rw [h.2.1]
    exact closedRegion_subset
  choose cε hcε1 hcε2 hcε3 using fun j => h.1.exists_isPlaneChart (injective_cellChart j)
    (isLocalDiffeomorph_cellChart j) (by
      rw [range_cellChart]
      exact (cellSet_subset_region j).trans (region_subset_closedRegion.trans hr))
  choose sε hsε1 hsε2 hsε3 using fun e => h.1.exists_isPlaneChart (injective_segChart e)
    (isLocalDiffeomorph_segChart e) (by
      rw [h.2.1]
      exact range_segChart_subset e)
  have hcr : ∀ j, range (cε j) = ι ⁻¹' cellSet j := fun j => by rw [hcε3, range_cellChart]
  have hseg : ∀ (e : Fin 4 × Bool) (x : ℝ), x ∈ Icc (-1 : ℝ) 1 → ι (sε e (x, 0)) ∈ segSet e := by
    intro e x hx
    rw [hsε2, ← image_segChart]
    exact ⟨(x, 0), ⟨hx, rfl⟩, rfl⟩
  let P : Skein.CutPiece (𝓡∂ 2) W.carrier :=
    { Cell := Cell
      Edge := Fin 4 × Bool
      cell := cε
      edge := sε
      ray := fun _ => false
      isPlaneChart_cell := hcε1
      isPlaneChart_edge := hsε1
      disjoint_cell := fun i j hij => by
        rw [hcr, hcr]
        exact (disjoint_cellSet hij).preimage ι
      disjoint_cell_edge := fun j a => by
        rw [Set.disjoint_left]
        rintro z hz ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
        rw [mem_singleton_iff] at hy
        subst hy
        rw [hcr] at hz
        exact Set.disjoint_left.1 (disjoint_cellSet_segSet j a) hz (hseg a x hx)
      mem_edgeEnds_of_edge_eq := fun a b hab x hx x' hx' heq => by
        have h1 := congrArg ι heq
        rw [hsε2, hsε2] at h1
        obtain ⟨h2, h3⟩ := eq_neg_one_of_segChart_eq hab hx hx' h1
        exact ⟨Or.inl h2, Or.inl h3⟩ }
  refine ⟨P, fun _ => rfl, ?_, fun j => ?_, fun z hz a x hx hxz => ?_⟩
  · ext z
    constructor
    · rintro (hz | hz)
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hz
        exact Or.inl (mem_iUnion.2 ⟨j, (hcr j ▸ hj : z ∈ ι ⁻¹' cellSet j)⟩)
      · obtain ⟨a, ha⟩ := mem_iUnion.1 hz
        obtain ⟨x, hx, rfl⟩ := (P.mem_edgeSet_iff).1 ha
        exact Or.inr (mem_iUnion.2 ⟨a, hseg a x hx⟩)
    · rintro (hz | hz)
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hz
        exact Or.inl (mem_iUnion.2 ⟨j, (hcr j ▸ hj : z ∈ range (cε j))⟩)
      · obtain ⟨a, ha⟩ := mem_iUnion.1 hz
        rw [← image_segChart] at ha
        obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hxz⟩ := ha
        rw [mem_singleton_iff] at hy
        subst hy
        refine Or.inr (mem_iUnion.2 ⟨a, (P.mem_edgeSet_iff).2 ⟨x, hx, h.1.1 ?_⟩⟩)
        exact (hsε2 a (x, 0)).trans hxz
  · change range (cε j) ⊆ _
    rw [hcr]
    exact preimage_mono (cellSet_subset_region j)
  · have h1 : segChart a (x, 0) ∉ region := by
      rw [← hsε2 a (x, 0)]
      change ι (P.edge a (x, 0)) ∉ region
      rw [hxz]
      exact hz
    rcases eq_neg_one_or_eq_one_of_notMem_region hx h1 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr h2

end Piece

end PantsCut

open PantsCut

variable {W : BordismB (circle.sum circle) circle} {ι : W.carrier → ℂ}

/-- **A bordism with the standard pair of pants model has a truncated cut**, at depth `1` of
its three collars: the planar piece between the circles of truncation is cut by the four
vertical lines tangent to the circles of the holes, and the three circles of truncation are cut
into arcs at feet which include the end points of the vertical segments. -/
theorem IsStandardPants.nonempty_truncCut (h : IsStandardPants W ι) : Nonempty (TruncCut W) := by
  obtain ⟨P, hPray, hPcar, hPcell, hPvert⟩ := exists_planarPiece h
  have hbin := isBand_collarBand_inCollar W
  have hbout := isBand_collarBand_outCollar W
  -- the feet: the points of the end circles over the end points of the segments
  have hfin : ∀ {X : Type} (f : X → W.carrier), Injective f → (∀ x, ι (f x) ∉ region) →
      {x | f x ∈ P.carrier}.Finite := by
    intro X f hf hfr
    refine (finite_endpoints.preimage ((h.1.1.comp hf).injOn)).subset fun x hx => ?_
    have hx' : f x ∈ P.carrier := hx
    rw [hPcar] at hx'
    exact mem_endpoints hx' (hfr x)
  have hVin : {q | W.inCollar (Manifold.halfLineMk 1, q) ∈ P.carrier}.Finite :=
    hfin (fun q => W.inCollar (Manifold.halfLineMk 1, q))
      (fun q q' hq => (Prod.mk.inj (W.injective_inCollar hq)).2) (inCollar_one_notMem_region h)
  have hVout : {q | W.outCollar (Manifold.halfLineMk 1, q) ∈ P.carrier}.Finite :=
    hfin (fun q => W.outCollar (Manifold.halfLineMk 1, q))
      (fun q q' hq => (Prod.mk.inj (W.injective_outCollar hq)).2) (outCollar_one_notMem_region h)
  obtain ⟨Qin, ⟨Ain₀⟩⟩ := ClosedOrientedManifold.exists_arcSystem (circle.sum circle)
  obtain ⟨Ain⟩ := Ain₀.exists_refine hVin
  obtain ⟨Qout, ⟨Aout₀⟩⟩ := ClosedOrientedManifold.exists_arcSystem circle
  obtain ⟨Aout⟩ := Aout₀.exists_refine hVout
  -- the circles of truncation
  obtain ⟨Lin, hLinc, hLinr, hLincar, hLinv⟩ :=
    hbin.exists_levelPiece (m := 1) (mem_Ioi.2 one_pos) Ain
  obtain ⟨Lout, hLoutc, hLoutr, hLoutcar, hLoutv⟩ :=
    hbout.exists_levelPiece (m := 1) (mem_Ioi.2 one_pos) Aout
  have hLin : ∀ z, z ∈ Lin.carrier ↔ ∃ q, W.inCollar (Manifold.halfLineMk 1, q) = z := by
    intro z
    rw [hLincar]
    constructor
    · rintro ⟨⟨s, q⟩, ⟨hs, -⟩, rfl⟩
      rw [mem_singleton_iff] at hs
      subst hs
      exact ⟨q, rfl⟩
    · rintro ⟨q, rfl⟩
      exact ⟨(1, q), ⟨rfl, mem_univ _⟩, rfl⟩
  have hLout : ∀ z, z ∈ Lout.carrier ↔ ∃ q, W.outCollar (Manifold.halfLineMk 1, q) = z := by
    intro z
    rw [hLoutcar]
    constructor
    · rintro ⟨⟨s, q⟩, ⟨hs, -⟩, rfl⟩
      rw [mem_singleton_iff] at hs
      subst hs
      exact ⟨q, rfl⟩
    · rintro ⟨q, rfl⟩
      exact ⟨(1, q), ⟨rfl, mem_univ _⟩, rfl⟩
  have hdisj : ∀ p p', W.inCollar p ≠ W.outCollar p' := fun p p' hpp =>
    Set.disjoint_left.1 W.disjoint_range ⟨p, rfl⟩ ⟨p', hpp.symm⟩
  have hnotin : ∀ q, W.outCollar (Manifold.halfLineMk 1, q) ∉ Lin.carrier := by
    intro q hq
    obtain ⟨q', hq'⟩ := (hLin _).1 hq
    exact hdisj _ _ hq'
  have hnotout : ∀ q, W.inCollar (Manifold.halfLineMk 1, q) ∉ Lout.carrier := by
    intro q hq
    obtain ⟨q', hq'⟩ := (hLout _).1 hq
    exact hdisj _ _ hq'.symm
  -- the pieces fit
  have hfit₁ : P.Fits Lin := by
    rintro z ⟨hzP, hzL⟩
    obtain ⟨q, rfl⟩ := (hLin z).1 hzL
    have hr := inCollar_one_notMem_region h q
    exact ⟨fun j hj => hr (hPcell j hj), fun j => (hLinc.false j).elim, hPvert _ hr,
      hLinv q (Or.inr hzP)⟩
  have hfit₂ : (P.union Lin hfit₁).Fits Lout := by
    rintro z ⟨hzP, hzL⟩
    obtain ⟨q, rfl⟩ := (hLout z).1 hzL
    have hr := outCollar_one_notMem_region h q
    rw [Skein.CutPiece.carrier_union] at hzP
    have hzP' : W.outCollar (Manifold.halfLineMk 1, q) ∈ P.carrier := hzP.resolve_right (hnotin q)
    refine ⟨?_, fun j => (hLoutc.false j).elim, ?_, hLoutv q (Or.inr hzP')⟩
    · rintro (j | j) hj
      · exact hr (hPcell j hj)
      · exact (hLinc.false j).elim
    · exact (Skein.CutPiece.isVertex_union_iff hfit₁ _).2
        ⟨hPvert _ hr, Skein.CutPiece.isVertex_of_notMem_carrier (hnotin q)⟩
  refine ⟨{
    depthIn := 1
    depthOut := 1
    depthIn_pos := one_pos
    depthOut_pos := one_pos
    feetIn := Qin ∪ {q | W.inCollar (Manifold.halfLineMk 1, q) ∈ P.carrier}
    feetOut := Qout ∪ {q | W.outCollar (Manifold.halfLineMk 1, q) ∈ P.carrier}
    arcsIn := Ain
    arcsOut := Aout
    piece := (P.union Lin hfit₁).union Lout hfit₂
    ray_eq_false := ?_
    carrier_eq := ?_
    isVertex_inCollar := ?_
    isVertex_outCollar := ?_ }⟩
  · rintro ((a | a) | a)
    · exact hPray a
    · exact hLinr a
    · exact hLoutr a
  · rw [Skein.CutPiece.carrier_union, Skein.CutPiece.carrier_union]
    ext z
    constructor
    · rintro ((hz | hz) | hz)
      · have hzc : ι z ∈ closedRegion := by
          rw [hPcar] at hz
          rcases hz with hz | hz
          · obtain ⟨j, hj⟩ := mem_iUnion.1 hz
            exact region_subset_closedRegion (cellSet_subset_region j hj)
          · obtain ⟨e, he⟩ := mem_iUnion.1 hz
            exact segSet_subset_closedRegion e he
        rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
        · exact inCollar_notMem_closedRegion h p hp hzc
        · exact outCollar_notMem_closedRegion h p hp hzc
      · obtain ⟨q, rfl⟩ := (hLin z).1 hz
        rintro (⟨p, hp, hpq⟩ | ⟨p, hp, hpq⟩)
        · have hp1 : p.1.1 0 < 1 := hp
          rw [W.injective_inCollar hpq, halfLineMk_one_apply] at hp1
          exact lt_irrefl _ hp1
        · exact hdisj _ _ hpq.symm
      · obtain ⟨q, rfl⟩ := (hLout z).1 hz
        rintro (⟨p, hp, hpq⟩ | ⟨p, hp, hpq⟩)
        · exact hdisj _ _ hpq
        · have hp1 : p.1.1 0 < 1 := hp
          rw [W.injective_outCollar hpq, halfLineMk_one_apply] at hp1
          exact lt_irrefl _ hp1
    · intro hz
      by_cases hc : ι z ∈ closedRegion
      · by_cases hr : ι z ∈ region
        · refine Or.inl (Or.inl ?_)
          rw [hPcar]
          exact region_subset hr
        · rcases mem_levels_of_notMem_region h hc hr with ⟨q, rfl⟩ | ⟨q, rfl⟩
          · exact Or.inl (Or.inr ((hLin _).2 ⟨q, rfl⟩))
          · exact Or.inr ((hLout _).2 ⟨q, rfl⟩)
      · exact absurd (mem_collars_of_notMem_closedRegion h hc) hz
  · intro q hq
    rw [Skein.CutPiece.isVertex_union_iff, Skein.CutPiece.isVertex_union_iff]
    exact ⟨⟨hPvert _ (inCollar_one_notMem_region h q), hLinv q hq⟩,
      Skein.CutPiece.isVertex_of_notMem_carrier (hnotout q)⟩
  · intro q hq
    rw [Skein.CutPiece.isVertex_union_iff, Skein.CutPiece.isVertex_union_iff]
    exact ⟨⟨hPvert _ (outCollar_one_notMem_region h q),
      Skein.CutPiece.isVertex_of_notMem_carrier (hnotin q)⟩, hLoutv q hq⟩

/-- **The pair of pants has a truncated cut.** -/
theorem nonempty_truncCut_pants : Nonempty (TruncCut pants) := by
  obtain ⟨ι, h⟩ := pants_spec
  exact h.nonempty_truncCut

/-- **The reversed pair of pants has a truncated cut**: that of the pair of pants, with the two
ends exchanged. -/
theorem nonempty_truncCut_copants : Nonempty (TruncCut copants) := by
  obtain ⟨T⟩ := nonempty_truncCut_pants
  exact nonempty_truncCut_reverse T

end BordismB
