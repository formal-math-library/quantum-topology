/-
The model pictures of a bigon and of a kink in a plane chart.
-/
import Canon.Lemmas.SurfaceDiagram.Pictures
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# The model pictures of a bigon and of a kink

The second Reidemeister move and the removal of a kink are proved for link diagrams on a surface
in an explicit model.  This file contains the functions of the model.

The two strands of the model bigon are the graphs of `bigonGap` and of `-bigonGap`, where
`bigonGap x = softAbs x - 6` and `softAbs` is the absolute value with its corner rounded by a
parabola: a rounded V with vertex `(0, -6)` and a rounded Λ with vertex `(0, 6)`, which cross at
`(-6, 0)` and at `(6, 0)`.  Within distance `4` of the crossings the strands are straight lines
of slope `1` and `-1`.  Near a crossing a picture is in one of three states: the cross
`|y| = |bigonGap x|`, the cut `|bigonGap x| = roundedAbs y`, which separates left from right, and
the pass `|y| = roundedAbs (bigonGap x)`, which separates top from bottom.  Away from the two
crossings the three states are the same set.

## Main definitions

* `Skein.SurfaceDiagram.softAbs`, `Skein.SurfaceDiagram.bigonGap`: the functions of the model.
* `Skein.SurfaceDiagram.bigonWindow`: the rectangle `|x| < 23`, `|y| < 34` in which the model
  lives.
* `Skein.SurfaceDiagram.bigonCross`, `Skein.SurfaceDiagram.bigonCut`,
  `Skein.SurfaceDiagram.bigonPass`: the three states.
* `Skein.SurfaceDiagram.bigonMixed L R`: the picture with the state `L` on the left half-plane
  and the state `R` on the right half-plane.
* `Skein.SurfaceDiagram.bigonCaps`, `Skein.SurfaceDiagram.bigonLoop`: the two caps and the loop
  of which the cut consists.
* `Skein.SurfaceDiagram.IsGraphAt P z`: near `z` the set `P` is the graph of a smooth function
  over one of the two coordinates.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

namespace SurfaceDiagram

/-! ### The rounded absolute value with a parabola -/

/-- A smooth even function equal to `x² / 4` for `|x| ≤ 1` and to `|x|` for `|x| ≥ 2`, strictly
increasing on the positive half-line: the graph of `|x|` with its corner rounded by a
parabola. -/
def softAbs (x : ℝ) : ℝ :=
  (1 - Real.smoothTransition ((x * x - 1) / 3)) * (x * x / 4) +
    Real.smoothTransition ((x * x - 1) / 3) * |x|

/-- Near the origin `softAbs` is a parabola. -/
theorem softAbs_of_abs_le_one {x : ℝ} (h : |x| ≤ 1) : softAbs x = x * x / 4 := by
  have h1 : x * x ≤ 1 := by nlinarith [abs_le.1 h]
  unfold softAbs
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- Away from the origin `softAbs` is the absolute value. -/
theorem softAbs_of_two_le_abs {x : ℝ} (h : 2 ≤ |x|) : softAbs x = |x| := by
  have h1 : 4 ≤ x * x := by
    rcases le_abs'.1 h with h2 | h2 <;> nlinarith
  unfold softAbs
  rw [Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- `softAbs` is an even function. -/
theorem softAbs_neg (x : ℝ) : softAbs (-x) = softAbs x := by
  unfold softAbs
  rw [neg_mul_neg, abs_neg]

/-- `softAbs` is the same at `x` and at `|x|`. -/
theorem softAbs_abs (x : ℝ) : softAbs |x| = softAbs x := by
  rcases abs_choice x with h | h
  · rw [h]
  · rw [h, softAbs_neg]

/-- `softAbs` is a smooth function. -/
theorem contDiff_softAbs : ContDiff ℝ ∞ softAbs := by
  have hS : ContDiff ℝ ∞ fun x : ℝ => Real.smoothTransition ((x * x - 1) / 3) :=
    Real.smoothTransition.contDiff.comp
      (((contDiff_id.mul contDiff_id).sub contDiff_const).div_const 3)
  have hq : ContDiff ℝ ∞ fun x : ℝ => x * x / 4 := (contDiff_id.mul contDiff_id).div_const 4
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    have h1 : softAbs =ᶠ[𝓝 (0 : ℝ)] fun x => x * x / 4 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with y hy
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
      exact softAbs_of_abs_le_one hy.le
    exact hq.contDiffAt.congr_of_eventuallyEq h1
  · exact ((contDiffAt_const.sub hS.contDiffAt).mul hq.contDiffAt).add
      (hS.contDiffAt.mul (contDiffAt_abs hx))

/-- `softAbs` is strictly increasing on the non-negative half-line. -/
theorem softAbs_strictMonoOn : StrictMonoOn softAbs (Ici 0) := by
  intro x hx y hy hxy
  have hx0 : (0 : ℝ) ≤ x := hx
  have hy0 : (0 : ℝ) ≤ y := hy
  have hl : Real.smoothTransition ((x * x - 1) / 3) ≤ Real.smoothTransition ((y * y - 1) / 3) :=
    Real.smoothTransition.monotone (by nlinarith)
  have hl0 := Real.smoothTransition.nonneg ((x * x - 1) / 3)
  have hl1 := Real.smoothTransition.le_one ((y * y - 1) / 3)
  have hm0 := Real.smoothTransition.nonneg ((y * y - 1) / 3)
  unfold softAbs
  rw [abs_of_nonneg hx0, abs_of_nonneg hy0]
  set l := Real.smoothTransition ((x * x - 1) / 3) with hl_def
  set m := Real.smoothTransition ((y * y - 1) / 3) with hm_def
  -- the difference is `(1 - m) (y² - x²) / 4 + m (y - x) + (m - l) (x - x² / 4)`
  have h3 : 0 ≤ (m - l) * (x - x * x / 4) := by
    by_cases h4 : x ≤ 4
    · exact mul_nonneg (by linarith) (by nlinarith)
    · have hl' : l = 1 := Real.smoothTransition.one_of_one_le (by nlinarith)
      have hm' : m = 1 := le_antisymm hl1 (hl' ▸ hl)
      rw [hl', hm', sub_self, zero_mul]
  have h5 : 0 < (1 - m) * ((y * y - x * x) / 4) + m * (y - x) := by
    have h6 : 0 < (y * y - x * x) / 4 := by nlinarith
    have h7 : 0 < y - x := by linarith
    by_cases h8 : m = 0
    · rw [h8]; linarith
    · have h9 : 0 < m := lt_of_le_of_ne hm0 (Ne.symm h8)
      have h10 : 0 ≤ (1 - m) * ((y * y - x * x) / 4) := mul_nonneg (by linarith) h6.le
      have h11 : 0 < m * (y - x) := mul_pos h9 h7
      linarith
  nlinarith

/-- `softAbs` is non-negative. -/
theorem softAbs_nonneg (x : ℝ) : 0 ≤ softAbs x := by
  rw [← softAbs_abs]
  have h0 : softAbs 0 = 0 := by rw [softAbs_of_abs_le_one (by simp)]; ring
  rw [← h0]
  exact softAbs_strictMonoOn.monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 (abs_nonneg x))
    (abs_nonneg x)

/-- `softAbs` is monotone in the absolute value of its argument. -/
theorem softAbs_le_softAbs {x y : ℝ} (h : |x| ≤ |y|) : softAbs x ≤ softAbs y := by
  rw [← softAbs_abs x, ← softAbs_abs y]
  exact softAbs_strictMonoOn.monotoneOn (mem_Ici.2 (abs_nonneg x)) (mem_Ici.2 (abs_nonneg y)) h

/-- `softAbs` is at most `2` on `[-2, 2]`. -/
theorem softAbs_le_two {x : ℝ} (h : |x| ≤ 2) : softAbs x ≤ 2 := by
  have h2 : |(2 : ℝ)| = 2 := abs_of_pos (by norm_num)
  have h1 : softAbs x ≤ softAbs 2 := softAbs_le_softAbs (by rwa [h2])
  rwa [softAbs_of_two_le_abs (x := 2) (by rw [h2]), h2] at h1

/-! ### The gap function of the model -/

/-- The gap function of the model bigon: the two strands of the model are the graphs of
`bigonGap`, a rounded V with its vertex at `(0, -6)`, and of `-bigonGap`, a rounded Λ; they
cross at `(-6, 0)` and at `(6, 0)`, and `bigonGap x = |x| - 6` for `|x| ≥ 2`. -/
def bigonGap (x : ℝ) : ℝ :=
  softAbs x - 6

/-- The gap function is smooth. -/
theorem contDiff_bigonGap : ContDiff ℝ ∞ bigonGap :=
  contDiff_softAbs.sub contDiff_const

/-- The gap function is even. -/
theorem bigonGap_neg (x : ℝ) : bigonGap (-x) = bigonGap x := by
  unfold bigonGap
  rw [softAbs_neg]

/-- Away from the origin the gap function is `|x| - 6`. -/
theorem bigonGap_of_two_le_abs {x : ℝ} (h : 2 ≤ |x|) : bigonGap x = |x| - 6 := by
  unfold bigonGap
  rw [softAbs_of_two_le_abs h]

/-- On the left, the gap function is `-x - 6`. -/
theorem bigonGap_of_le {x : ℝ} (h : x ≤ -2) : bigonGap x = -x - 6 := by
  rw [bigonGap_of_two_le_abs (by rw [abs_of_nonpos (by linarith)]; linarith),
    abs_of_nonpos (by linarith)]

/-- On the right, the gap function is `x - 6`. -/
theorem bigonGap_of_ge {x : ℝ} (h : 2 ≤ x) : bigonGap x = x - 6 := by
  rw [bigonGap_of_two_le_abs (by rw [abs_of_nonneg (by linarith)]; linarith),
    abs_of_nonneg (by linarith)]

/-- Near the origin the gap function is at most `-4`. -/
theorem bigonGap_le_of_abs_le {x : ℝ} (h : |x| ≤ 2) : bigonGap x ≤ -4 := by
  unfold bigonGap
  linarith [softAbs_le_two h]

/-- The three states of a picture agree where the gap function is large: there the cut is the
cross. -/
theorem abs_bigonGap_eq_roundedAbs_iff {x y : ℝ} (h : 3 ≤ bigonGap x ^ 2) :
    |bigonGap x| = roundedAbs y ↔ |y| = |bigonGap x| := by
  constructor
  · intro h1
    have h2 : 2 ≤ y * y := by
      by_contra h3
      have h4 := roundedAbs_sq_le y
      rw [← h1, sq_abs] at h4
      linarith
    rw [h1, roundedAbs_eq_abs h2]
  · intro h1
    have h2 : 2 ≤ y * y := by
      have h3 : y * y = bigonGap x ^ 2 := by rw [← sq_abs (bigonGap x), ← h1, sq_abs]; ring
      linarith
    rw [roundedAbs_eq_abs h2, h1]

/-- The three states of a picture agree where the gap function is large: there the pass is the
cross. -/
theorem abs_eq_roundedAbs_bigonGap_iff {x y : ℝ} (h : 2 ≤ bigonGap x ^ 2) :
    |y| = roundedAbs (bigonGap x) ↔ |y| = |bigonGap x| := by
  rw [roundedAbs_eq_abs (by nlinarith)]

/-- The gap function vanishes exactly at `-6` and at `6`. -/
theorem bigonGap_eq_zero_iff {x : ℝ} : bigonGap x = 0 ↔ |x| = 6 := by
  have h6 : softAbs 6 = 6 := by
    rw [softAbs_of_two_le_abs (by rw [abs_of_pos] <;> norm_num), abs_of_pos (by norm_num)]
  have h66 : |(6 : ℝ)| = 6 := abs_of_pos (by norm_num)
  unfold bigonGap
  rw [sub_eq_zero]
  constructor
  · intro h
    rcases lt_trichotomy |x| 6 with h1 | h1 | h1
    · have h2 := softAbs_strictMonoOn (mem_Ici.2 (abs_nonneg x)) (mem_Ici.2 (by norm_num)) h1
      rw [softAbs_abs, h, h6] at h2
      exact absurd h2 (lt_irrefl _)
    · exact h1
    · have h2 := softAbs_strictMonoOn (mem_Ici.2 (by norm_num)) (mem_Ici.2 (abs_nonneg x)) h1
      rw [softAbs_abs, h, h6] at h2
      exact absurd h2 (lt_irrefl _)
  · intro h
    rw [← softAbs_abs, h, h6]

/-! ### The states of a picture -/

/-- The cross: the union of the graphs of `bigonGap` and of `-bigonGap`, two strands that cross
at `(-6, 0)` and at `(6, 0)`. -/
def bigonCross : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | |z 1| = |bigonGap (z 0)|}

/-- The cut: the two crossings of the cross are smoothed so that the left is separated from the
right.  The set consists of the cap `x = -6 - roundedAbs y` on the left, the cap
`x = 6 + roundedAbs y` on the right, and a loop between them. -/
def bigonCut : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | |bigonGap (z 0)| = roundedAbs (z 1)}

/-- The pass: the two crossings of the cross are smoothed so that the top is separated from the
bottom.  The set is the union of the graphs of `roundedAbs ∘ bigonGap` and of its negative. -/
def bigonPass : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | |z 1| = roundedAbs (bigonGap (z 0))}

/-- The picture which is `L` on the open left half-plane and `R` on the closed right
half-plane. -/
def bigonMixed (L R : Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | (z 0 < 0 ∧ z ∈ L) ∨ (0 ≤ z 0 ∧ z ∈ R)}

/-- The two caps of the cut: the cut without its loop. -/
def bigonCaps : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | 6 < |z 0| ∧ |z 0| - 6 = roundedAbs (z 1)}

/-- The loop of the cut. -/
def bigonLoop : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | |z 0| < 6 ∧ 6 - softAbs (z 0) = roundedAbs (z 1)}

/-- A picture with the same state on both halves is that state. -/
theorem bigonMixed_self (P : Set (EuclideanSpace ℝ (Fin 2))) : bigonMixed P P = P := by
  ext z
  rcases lt_or_ge (z 0) 0 with h | h
  · simp [bigonMixed, h]
  · simp [bigonMixed, h, not_lt.2 h]

/-- The cut is the disjoint union of its caps and its loop. -/
theorem bigonCut_eq : bigonCut = bigonCaps ∪ bigonLoop := by
  ext z
  simp only [bigonCut, bigonCaps, bigonLoop, mem_ofPred_eq, mem_union]
  have h1 := roundedAbs_pos (z 1)
  rcases lt_trichotomy |z 0| 6 with h | h | h
  · have h2 : bigonGap (z 0) < 0 := by
      have h3 := softAbs_strictMonoOn (mem_Ici.2 (abs_nonneg (z 0)))
        (mem_Ici.2 (by norm_num : (0 : ℝ) ≤ 6)) h
      rw [softAbs_abs, softAbs_of_two_le_abs (x := 6) (by rw [abs_of_pos] <;> norm_num),
        abs_of_pos (by norm_num : (0 : ℝ) < 6)] at h3
      unfold bigonGap
      linarith
    rw [abs_of_neg h2]
    unfold bigonGap
    constructor
    · intro h3
      exact Or.inr ⟨h, by linarith⟩
    · rintro (⟨h3, -⟩ | ⟨-, h3⟩)
      · exact absurd h3 (not_lt.2 h.le)
      · linarith
  · have h2 : bigonGap (z 0) = 0 := bigonGap_eq_zero_iff.2 h
    rw [h2, abs_zero]
    constructor
    · intro h3
      linarith
    · rintro (⟨h3, -⟩ | ⟨h3, -⟩)
      · exact absurd h3 (by rw [h]; exact lt_irrefl _)
      · exact absurd h3 (by rw [h]; exact lt_irrefl _)
  · have h2 : bigonGap (z 0) = |z 0| - 6 := bigonGap_of_two_le_abs (by linarith)
    rw [h2, abs_of_pos (by linarith)]
    constructor
    · intro h3
      exact Or.inl ⟨h, h3⟩
    · rintro (⟨-, h3⟩ | ⟨h3, -⟩)
      · exact h3
      · exact absurd h3 (not_lt.2 h.le)

/-- The caps and the loop of the cut are disjoint. -/
theorem disjoint_bigonCaps_bigonLoop : Disjoint bigonCaps bigonLoop :=
  Set.disjoint_left.2 fun _ h1 h2 => absurd h2.1 (not_lt.2 h1.1.le)

/-- The squared distance from a point of the plane to a point of the first coordinate axis. -/
theorem dist_sq_plane (z : EuclideanSpace ℝ (Fin 2)) (a : ℝ) :
    dist z !₂[a, 0] ^ 2 = (z 0 - a) ^ 2 + z 1 ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- A point of the plane outside the open disc of radius `r` about a point of the first
coordinate axis. -/
theorem notMem_ball_plane_iff {z : EuclideanSpace ℝ (Fin 2)} {a r : ℝ} (hr : 0 ≤ r) :
    z ∉ Metric.ball (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) r ↔
      r ^ 2 ≤ (z 0 - a) ^ 2 + z 1 ^ 2 := by
  rw [Metric.mem_ball, not_lt, ← dist_sq_plane, sq_le_sq₀ hr dist_nonneg]

/-- A point of the plane in the open disc of radius `r` about a point of the first coordinate
axis. -/
theorem mem_ball_plane_iff {z : EuclideanSpace ℝ (Fin 2)} {a r : ℝ} (hr : 0 ≤ r) :
    z ∈ Metric.ball (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) r ↔
      (z 0 - a) ^ 2 + z 1 ^ 2 < r ^ 2 := by
  rw [← not_iff_not, notMem_ball_plane_iff hr, not_lt]

/-- Within distance `4` of the crossing `(6 s, 0)`, for a sign `s`, the gap function is
`s (x - 6 s)`. -/
theorem bigonGap_of_abs_sub_lt {s x : ℝ} (hs : s * s = 1) (h : |x - 6 * s| < 4) :
    bigonGap x = s * (x - 6 * s) := by
  rcases mul_self_eq_one_iff.1 hs with rfl | rfl
  · rw [bigonGap_of_ge (by linarith [(abs_lt.1 h).1])]
    ring
  · rw [bigonGap_of_le (by linarith [(abs_lt.1 h).2])]
    ring

/-- Away from the two crossings the cut is the cross and the pass is the cross. -/
theorem mem_bigonCut_iff_of_notMem_ball {z : EuclideanSpace ℝ (Fin 2)}
    (h₁ : z ∉ Metric.ball (!₂[-6, 0] : EuclideanSpace ℝ (Fin 2)) 3)
    (h₂ : z ∉ Metric.ball (!₂[6, 0] : EuclideanSpace ℝ (Fin 2)) 3) :
    (z ∈ bigonCut ↔ z ∈ bigonCross) ∧ (z ∈ bigonPass ↔ z ∈ bigonCross) := by
  rw [notMem_ball_plane_iff (by norm_num)] at h₁ h₂
  by_cases h : 3 ≤ bigonGap (z 0) ^ 2
  · exact ⟨abs_bigonGap_eq_roundedAbs_iff h, abs_eq_roundedAbs_bigonGap_iff (by linarith)⟩
  · rw [not_le] at h
    -- then `z 0` is close to `-6` or to `6` and `z 1` is large: no state has such a point
    have h3 : 2 ≤ |z 0| := by
      by_contra h4
      have h5 := bigonGap_le_of_abs_le (not_le.1 h4).le
      nlinarith
    have h4 : bigonGap (z 0) = |z 0| - 6 := bigonGap_of_two_le_abs h3
    have h5 : 6 < z 1 ^ 2 := by
      rcases abs_cases (z 0) with ⟨h6, -⟩ | ⟨h6, -⟩
      · rw [h4, h6] at h
        nlinarith
      · rw [h4, h6] at h
        nlinarith
    have hc : z ∉ bigonCross := by
      intro hz
      have h6 : z 1 ^ 2 = bigonGap (z 0) ^ 2 := by
        rw [← sq_abs (z 1), ← sq_abs (bigonGap (z 0))]
        exact congrArg (· ^ 2) hz
      linarith
    refine ⟨iff_of_false (fun hz => ?_) hc, iff_of_false (fun hz => ?_) hc⟩
    · have h6 : bigonGap (z 0) ^ 2 = roundedAbs (z 1) ^ 2 := by
        rw [← sq_abs (bigonGap (z 0))]
        exact congrArg (· ^ 2) hz
      have h7 := abs_le_roundedAbs (z 1)
      have h8 : z 1 ^ 2 ≤ roundedAbs (z 1) ^ 2 := by
        rw [← sq_abs (z 1)]
        exact pow_le_pow_left₀ (abs_nonneg _) h7 2
      linarith
    · have h6 : z 1 ^ 2 = roundedAbs (bigonGap (z 0)) ^ 2 := by
        rw [← sq_abs (z 1)]
        exact congrArg (· ^ 2) hz
      have h7 := roundedAbs_sq_le (bigonGap (z 0))
      nlinarith

/-- In the strip `|x| < 3` the cut is the cross. -/
theorem mem_bigonCut_iff_of_abs_lt {z : EuclideanSpace ℝ (Fin 2)} (h : |z 0| < 3) :
    z ∈ bigonCut ↔ z ∈ bigonCross := by
  have h1 : softAbs (z 0) ≤ softAbs 3 :=
    softAbs_le_softAbs (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)]; exact h.le)
  rw [softAbs_of_two_le_abs (x := 3) (by rw [abs_of_pos] <;> norm_num),
    abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h1
  have h2 := softAbs_nonneg (z 0)
  exact abs_bigonGap_eq_roundedAbs_iff (by unfold bigonGap; nlinarith)

/-- In the strip `|x| < 3` the pass is the cross. -/
theorem mem_bigonPass_iff_of_abs_lt {z : EuclideanSpace ℝ (Fin 2)} (h : |z 0| < 3) :
    z ∈ bigonPass ↔ z ∈ bigonCross := by
  have h1 : softAbs (z 0) ≤ softAbs 3 :=
    softAbs_le_softAbs (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)]; exact h.le)
  rw [softAbs_of_two_le_abs (x := 3) (by rw [abs_of_pos] <;> norm_num),
    abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h1
  have h2 := softAbs_nonneg (z 0)
  exact abs_eq_roundedAbs_bigonGap_iff (by unfold bigonGap; nlinarith)

/-! ### Local graphs -/

/-- Near the point `z` the subset `P` of the plane is the graph of a smooth function over one of
the two coordinates. -/
def IsGraphAt (P : Set (EuclideanSpace ℝ (Fin 2))) (z : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ (c : Fin 2) (g : ℝ → ℝ) (V : Set (EuclideanSpace ℝ (Fin 2))), ContDiff ℝ ∞ g ∧ IsOpen V ∧
    z ∈ V ∧ ∀ w ∈ V, (w ∈ P ↔ w (1 - c) = g (w c))

/-- Being a graph near a point depends only on the germ of the set at the point. -/
theorem IsGraphAt.congr {P P' U : Set (EuclideanSpace ℝ (Fin 2))} {z : EuclideanSpace ℝ (Fin 2)}
    (h : IsGraphAt P z) (hU : IsOpen U) (hz : z ∈ U) (hPP' : ∀ w ∈ U, (w ∈ P' ↔ w ∈ P)) :
    IsGraphAt P' z := by
  obtain ⟨c, g, V, hg, hV, hzV, hPV⟩ := h
  exact ⟨c, g, V ∩ U, hg, hV.inter hU, ⟨hzV, hz⟩, fun w hw => (hPP' w hw.2).trans (hPV w hw.1)⟩

/-! ### The window -/

/-- The window of the models: the open rectangle `|x| < 23`, `|y| < 34`. -/
def bigonWindow : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | |z 0| < 23 ∧ |z 1| < 34}

/-- The window is open. -/
theorem isOpen_bigonWindow : IsOpen bigonWindow :=
  (isOpen_lt (continuous_abs.comp (continuous_plane_apply 0)) continuous_const).inter
    (isOpen_lt (continuous_abs.comp (continuous_plane_apply 1)) continuous_const)

end SurfaceDiagram

end Skein
