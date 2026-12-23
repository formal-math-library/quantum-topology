/-
Plane graphs on which the third Reidemeister move and the moves at a vertex are seen.
-/
import Canon.Lemmas.Skein.Web.ArcModel

/-!
# Models of the bigon, triangle, fork and slide moves

Four pairs of plane graphs, the two of each pair agreeing off the disc of radius `5/2`:

* `triangle σ`: the lines of slope `3/4` and `-3/4` through the origin and a strand that is at
  height `7/10` outside `[-2, 2]` and, over `[-1, 1]`, at height `7/10` for `σ = true` and
  `-7/10` for `σ = false`;
* `forkCrossed` and `fork`: a vertex with three edges, of which two first cross each other, or
  do not;
* `twoArcsCrossed` and `twoArcsApart`: the parabola `(x² - 1)/2` and a strand along the axis
  that meets it twice, or the same with that strand bent down below the parabola;
* `slideNear` and `slideFar`: a univalent vertex whose edge is crossed by a horizontal strand, and
  the same with the strand pushed across the vertex.

The crossings are listed points of these graphs; which strand is over is not part of the data.
-/

open Set Metric Filter Topology
open scoped Manifold ContDiff

namespace ManifoldGraph.MoveModels

open KinkModel (graphPt)

/-! ### The curves -/

/-- A smooth function equal to `1` on `[-1, 1]` and to `0` off `(-2, 2)`. -/
noncomputable def plateau (x : ℝ) : ℝ := Real.smoothTransition ((4 - x ^ 2) / 3)

/-- The height of the moving strand: `7/10` for `σ = true`; for `σ = false` it dips to `-7/10`
over `[-1, 1]` and is `7/10` off `(-2, 2)`. -/
noncomputable def bar (σ : Bool) (x : ℝ) : ℝ :=
  if σ then 7 / 10 else 7 / 10 - 7 / 5 * plateau x

/-- The height of the lines through the origin: slope `3/4` or `-3/4`. -/
noncomputable def line (σ : Bool) (x : ℝ) : ℝ := (if σ then 3 / 4 else -(3 / 4)) * x

/-- The height of an edge that rises from `(-1/2, 0)` and is `x - 1/2` from `6/5` on. -/
noncomputable def lift (x : ℝ) : ℝ := x - 1 / 2 + Real.smoothTransition (2 * (6 / 5 - x))

/-- The height of the arch over `[-1/2, 1/2]`. -/
noncomputable def arch (x : ℝ) : ℝ := 1 / 4 - x ^ 2

/-- The moving strand is smooth. -/
theorem contDiff_bar (σ : Bool) : ContDiff ℝ ∞ (bar σ) := by
  cases σ
  · exact contDiff_const.sub (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_id.pow 2)).div_const 3)))
  · exact contDiff_const

/-- The lines are smooth. -/
theorem contDiff_line (σ : Bool) : ContDiff ℝ ∞ (line σ) := contDiff_const.mul contDiff_id

/-- The rising edge is smooth. -/
theorem contDiff_lift : ContDiff ℝ ∞ lift :=
  (contDiff_id.sub contDiff_const).add
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

/-- The arch is smooth. -/
theorem contDiff_arch : ContDiff ℝ ∞ arch := contDiff_const.sub (contDiff_id.pow 2)

/-- The moving strand stays within height `7/10`. -/
theorem abs_bar_le (σ : Bool) (x : ℝ) : |bar σ x| ≤ 7 / 10 := by
  cases σ
  · have h₀ := Real.smoothTransition.nonneg ((4 - x ^ 2) / 3)
    have h₁ := Real.smoothTransition.le_one ((4 - x ^ 2) / 3)
    simp only [bar, plateau, Bool.false_eq_true, ↓reduceIte, abs_le]
    constructor <;> linarith
  · norm_num [bar]

/-- Outside `(-2, 2)` the moving strand has height `7/10`. -/
theorem bar_of_two_le {x : ℝ} (h : 2 ≤ |x|) (σ : Bool) : bar σ x = 7 / 10 := by
  have h0 : plateau x = 0 :=
    Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs x])
  cases σ <;> simp [bar, h0]

/-- Over `[-1, 1]` the moving strand has height `±7/10`. -/
theorem bar_of_abs_le_one {x : ℝ} (h : |x| ≤ 1) (σ : Bool) :
    bar σ x = if σ then 7 / 10 else -(7 / 10) := by
  have h1 : plateau x = 1 :=
    Real.smoothTransition.one_of_one_le (by nlinarith [sq_abs x, abs_nonneg x])
  cases σ <;> norm_num [bar, h1]

/-- The moving strand meets each line once. -/
theorem bar_eq_line {σ ρ : Bool} {x : ℝ} (h : bar σ x = line ρ x) :
    x = if σ = ρ then 14 / 15 else -(14 / 15) := by
  have hb := abs_le.1 (abs_bar_le σ x)
  rcases le_or_gt |x| 1 with h1 | h1
  · rw [bar_of_abs_le_one h1] at h
    cases σ <;> cases ρ <;> simp [line] at h ⊢ <;> linarith
  · exfalso
    rw [h] at hb
    rcases lt_abs.1 h1 with hx | hx <;> cases ρ <;> simp [line] at hb <;> linarith [hb.1, hb.2]

/-- The two lines meet at the origin only. -/
theorem line_eq_line {x : ℝ} (h : line true x = line false x) : x = 0 := by
  simp [line] at h; linarith

/-- Near a point of `[-1, 1]` other than its ends the moving strand is level. -/
theorem hasDerivAt_bar {x : ℝ} (h : |x| < 1) (σ : Bool) : HasDerivAt (bar σ) 0 x := by
  refine (hasDerivAt_const x (if σ then (7 / 10 : ℝ) else -(7 / 10))).congr_of_eventuallyEq ?_
  filter_upwards [(continuous_abs.tendsto x).eventually (gt_mem_nhds h)] with y hy
  exact bar_of_abs_le_one hy.le σ

/-- The slope of a line. -/
theorem hasDerivAt_line (σ : Bool) (x : ℝ) :
    HasDerivAt (line σ) (if σ then 3 / 4 else -(3 / 4)) x := by
  have h := (hasDerivAt_id x).const_mul (if σ then (3 / 4 : ℝ) else -(3 / 4))
  rw [mul_one] at h
  exact h

/-- From `6/5` on the rising edge is the line `x - 1/2`. -/
theorem lift_of_le {x : ℝ} (h : 6 / 5 ≤ x) : lift x = x - 1 / 2 := by
  simp [lift, Real.smoothTransition.zero_of_nonpos (show 2 * (6 / 5 - x) ≤ 0 by linarith)]

/-- Up to `7/10` the rising edge is the line `x + 1/2`. -/
theorem lift_of_ge {x : ℝ} (h : x ≤ 7 / 10) : lift x = x + 1 / 2 := by
  rw [lift, Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * (6 / 5 - x) by linarith)]
  ring

/-- The rising edge is above the axis right of its start. -/
theorem lift_pos {x : ℝ} (h : -(1 / 2) < x) : 0 < lift x := by
  rcases le_or_gt x (7 / 10) with h1 | h1
  · rw [lift_of_ge h1]; linarith
  · have := Real.smoothTransition.nonneg (2 * (6 / 5 - x))
    simp only [lift]; linarith

/-- The rising edge is between the lines `x - 1/2` and `x + 1/2`. -/
theorem lift_bounds (x : ℝ) : x - 1 / 2 ≤ lift x ∧ lift x ≤ x + 1 / 2 := by
  have := Real.smoothTransition.nonneg (2 * (6 / 5 - x))
  have := Real.smoothTransition.le_one (2 * (6 / 5 - x))
  simp only [lift]
  constructor <;> linarith

/-! ### The disc -/

/-- The coordinates `z ↦ 5/2 z` of the disc of radius `5/2`. -/
noncomputable def movePhi (z : ℂ) : ℂ := (5 / 2 : ℝ) • z

/-- The coordinates as a homeomorphism, read backwards. -/
noncomputable def movePhiInv : ℂ ≃ₜ ℂ :=
  Homeomorph.smulOfNeZero (2 / 5 : ℝ) (by norm_num)

/-- Reading backwards is a chart. -/
theorem movePhiInv_mem_maximalAtlas :
    movePhiInv.toOpenPartialHomeomorph ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ ℂ := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn <;>
    rw [contMDiffOn_iff_contDiffOn]
  · exact ((contDiff_id (E := ℂ)).const_smul (2 / 5 : ℝ)).contDiffOn
  · exact ((contDiff_id (E := ℂ)).const_smul ((2 / 5 : ℝ))⁻¹).contDiffOn

/-- The coordinates are a smooth embedding. -/
theorem isSmoothEmbedding_movePhi :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ movePhi := by
  have hs : movePhi = Homeomorph.smulOfNeZero (5 / 2 : ℝ) (α := ℂ) (by norm_num) := rfl
  refine ⟨Manifold.IsImmersionOfComplement.isImmersion (F := Unit) fun x => ?_,
    hs ▸ (Homeomorph.smulOfNeZero (5 / 2 : ℝ) (α := ℂ) (by norm_num)).isEmbedding⟩
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt
    (hs ▸ (Homeomorph.smulOfNeZero (5 / 2 : ℝ) (α := ℂ) (by norm_num)).continuous.continuousAt)
    (.prodUnique ℝ ℂ Unit) (chartAt ℂ x) movePhiInv.toOpenPartialHomeomorph (mem_chart_source ℂ x)
    (by simp) (IsManifold.chart_mem_maximalAtlas x) movePhiInv_mem_maximalAtlas ?_
  intro y _
  simp [chartAt_self_eq, movePhiInv, movePhi]; ring

/-- An image in the coordinates. -/
theorem mem_movePhi_image (y : ℂ) (S : Set ℂ) : y ∈ movePhi '' S ↔ (2 / 5 : ℝ) • y ∈ S := by
  have key : ∀ z : ℂ, (2 / 5 : ℝ) • (5 / 2 : ℝ) • z = z ∧ (5 / 2 : ℝ) • (2 / 5 : ℝ) • z = z :=
    fun z => ⟨by rw [smul_smul]; norm_num, by rw [smul_smul]; norm_num⟩
  constructor
  · rintro ⟨z, hz, rfl⟩
    rwa [movePhi, (key z).1]
  · exact fun h => ⟨_, h, (key y).2⟩

/-- The open disc. -/
theorem mem_movePhi_ball (y : ℂ) : y ∈ movePhi '' ball 0 1 ↔ ‖y‖ < 5 / 2 := by
  rw [mem_movePhi_image, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
    abs_of_pos (show (0 : ℝ) < 2 / 5 by norm_num)]
  constructor <;> intro h <;> linarith

/-- The closed disc. -/
theorem mem_movePhi_closedBall (y : ℂ) : y ∈ movePhi '' closedBall 0 1 ↔ ‖y‖ ≤ 5 / 2 := by
  rw [mem_movePhi_image, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
    abs_of_pos (show (0 : ℝ) < 2 / 5 by norm_num)]
  constructor <;> intro h <;> linarith

/-- The rim. -/
theorem mem_movePhi_sphere (y : ℂ) : y ∈ movePhi '' sphere 0 1 ↔ ‖y‖ = 5 / 2 := by
  rw [mem_movePhi_image, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
    abs_of_pos (show (0 : ℝ) < 2 / 5 by norm_num)]
  constructor <;> intro h <;> linarith

/-- The norm of a point on a graph against `5/2`, from the square of its two coordinates. -/
theorem norm_graphPt_cmp (f : ℝ → ℝ) (x : ℝ) :
    (‖graphPt f x‖ < 5 / 2 ↔ x ^ 2 + f x ^ 2 < 25 / 4) ∧
      (‖graphPt f x‖ ≤ 5 / 2 ↔ x ^ 2 + f x ^ 2 ≤ 25 / 4) ∧
      (‖graphPt f x‖ = 5 / 2 ↔ x ^ 2 + f x ^ 2 = 25 / 4) := by
  have h := KinkModel.sq_norm_graphPt f x
  have h0 := norm_nonneg (graphPt f x)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> intro <;> nlinarith

/-- A line is in the disc, on its rim or outside as `|x|` is below, at or above `2`. -/
theorem norm_line_cmp (ρ : Bool) (x : ℝ) :
    (‖graphPt (line ρ) x‖ < 5 / 2 ↔ |x| < 2) ∧ (‖graphPt (line ρ) x‖ ≤ 5 / 2 ↔ |x| ≤ 2) ∧
      (‖graphPt (line ρ) x‖ = 5 / 2 ↔ |x| = 2) := by
  obtain ⟨h₁, h₂, h₃⟩ := norm_graphPt_cmp (line ρ) x
  have hl : line ρ x ^ 2 = 9 / 16 * x ^ 2 := by cases ρ <;> simp [line] <;> ring
  have := abs_nonneg x
  rw [h₁, h₂, h₃, hl, ← sq_abs x]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> intro <;> nlinarith

/-- The moving strand is in the disc, on its rim or outside as `|x|` is below, at or above
`12/5`. -/
theorem norm_bar_cmp (σ : Bool) (x : ℝ) :
    (‖graphPt (bar σ) x‖ < 5 / 2 ↔ |x| < 12 / 5) ∧
      (‖graphPt (bar σ) x‖ ≤ 5 / 2 ↔ |x| ≤ 12 / 5) ∧
      (‖graphPt (bar σ) x‖ = 5 / 2 ↔ |x| = 12 / 5) := by
  obtain ⟨h₁, h₂, h₃⟩ := norm_graphPt_cmp (bar σ) x
  have := abs_nonneg x
  rw [h₁, h₂, h₃, ← sq_abs x]
  rcases le_or_gt 2 |x| with h | h
  · rw [bar_of_two_le h]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> intro <;> nlinarith
  · have hb := abs_bar_le σ x
    have hb2 : bar σ x ^ 2 ≤ 49 / 100 := by
      nlinarith [sq_abs (bar σ x), abs_nonneg (bar σ x)]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> intro <;> nlinarith

/-! ### The triangle -/

/-- The nine points of the triangle: six far ends, then the meetings of the first two strands,
of the first and third, and of the second and third. -/
noncomputable def triVtx (σ : Bool) : Fin 9 → ℂ :=
  ![⟨-3, -(9 / 4)⟩, ⟨3, 9 / 4⟩, ⟨-3, 9 / 4⟩, ⟨3, -(9 / 4)⟩, ⟨-3, 7 / 10⟩, ⟨3, 7 / 10⟩, ⟨0, 0⟩,
    if σ then ⟨14 / 15, 7 / 10⟩ else ⟨-(14 / 15), -(7 / 10)⟩,
    if σ then ⟨-(14 / 15), 7 / 10⟩ else ⟨14 / 15, -(7 / 10)⟩]

/-- The points at which the nine edges begin and end, three edges to a strand. -/
def triEndIdx (σ : Bool) (p : Fin 9 × Bool) : Fin 9 :=
  if σ then
    (if p.2 then ![6, 7, 1, 8, 6, 3, 8, 7, 5] p.1 else ![0, 6, 7, 2, 8, 6, 4, 8, 7] p.1)
  else
    (if p.2 then ![7, 6, 1, 6, 8, 3, 7, 8, 5] p.1 else ![0, 7, 6, 2, 6, 8, 4, 7, 8] p.1)

/-- The strand of an edge of the triangle. -/
def triStrand (i : Fin 9) : Fin 3 := ![0, 0, 0, 1, 1, 1, 2, 2, 2] i

/-- The heights of the three strands. -/
noncomputable def triHeight (σ : Bool) : Fin 3 → ℝ → ℝ := ![line true, line false, bar σ]

/-- Two strands of the triangle meet only at the listed abscissa. -/
theorem triHeight_eq {σ : Bool} {k k' : Fin 3} (hk : k ≠ k') {x : ℝ}
    (h : triHeight σ k x = triHeight σ k' x) :
    x = if k ≠ 2 ∧ k' ≠ 2 then 0
      else if (k = 0 ∨ k' = 0) = (σ = true) then 14 / 15 else -(14 / 15) := by
  fin_cases k <;> fin_cases k' <;> simp [triHeight] at h hk ⊢
  · exact line_eq_line h
  · have := bar_eq_line h.symm; cases σ <;> simpa using this
  · exact line_eq_line h.symm
  · have := bar_eq_line h.symm; cases σ <;> simpa using this
  · have := bar_eq_line h; cases σ <;> simpa using this
  · have := bar_eq_line h; cases σ <;> simpa using this

/-- The values of the moving strand at the abscissae of the listed points. -/
theorem bar_values (σ : Bool) : bar σ (-3) = 7 / 10 ∧ bar σ 3 = 7 / 10 ∧
    bar σ 0 = (if σ then 7 / 10 else -(7 / 10)) ∧
    bar σ (14 / 15) = (if σ then 7 / 10 else -(7 / 10)) ∧
    bar σ (-(14 / 15)) = (if σ then 7 / 10 else -(7 / 10)) :=
  ⟨bar_of_two_le (by norm_num) σ, bar_of_two_le (by norm_num) σ,
    bar_of_abs_le_one (by norm_num) σ, bar_of_abs_le_one (by norm_num [abs_of_pos]) σ,
    bar_of_abs_le_one (by norm_num [abs_of_pos]) σ⟩

set_option maxHeartbeats 1000000 in
-- there are 162 pairs of an edge and a point, each decided by `simp`
/-- Inside its interval no edge of the triangle goes through a listed point. -/
theorem triangle_off_vtx (σ : Bool) (i k : Fin 9)
    (hl : (triVtx σ (triEndIdx σ (i, false))).re < (triVtx σ k).re)
    (hr : (triVtx σ k).re < (triVtx σ (triEndIdx σ (i, true))).re) :
    triHeight σ (triStrand i) (triVtx σ k).re ≠ (triVtx σ k).im := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := bar_values σ
  cases σ <;> fin_cases i <;> fin_cases k <;> simp [triVtx, triEndIdx] at hl hr ⊢ <;>
    (try norm_num at hl hr) <;> simp_all [triHeight, triStrand, line] <;> norm_num at *

set_option maxHeartbeats 1000000 in
-- there are 162 pairs of edges, each decided by `simp`
/-- Inside their intervals two edges of the triangle do not meet. -/
theorem triangle_disjoint (σ : Bool) (i j : Fin 9) (x : ℝ)
    (hi : x ∈ Ioo (triVtx σ (triEndIdx σ (i, false))).re (triVtx σ (triEndIdx σ (i, true))).re)
    (hj : x ∈ Ioo (triVtx σ (triEndIdx σ (j, false))).re (triVtx σ (triEndIdx σ (j, true))).re)
    (h : triHeight σ (triStrand i) x = triHeight σ (triStrand j) x) : i = j := by
  by_cases hs : triStrand i = triStrand j
  · clear h
    revert hs
    cases σ <;> fin_cases i <;> fin_cases j <;>
      simp [triVtx, triEndIdx, triStrand] at hi hj ⊢ <;> linarith [hi.1, hi.2, hj.1, hj.2]
  · exfalso
    have hx := triHeight_eq hs h
    subst hx
    revert hs
    cases σ <;> fin_cases i <;> fin_cases j <;>
      simp [triVtx, triEndIdx, triStrand] at hi hj ⊢ <;>
        (try norm_num at hi)

/-- The triangle, with the moving strand above the meeting of the others or below it. -/
noncomputable def triangle (σ : Bool) : ArcModel 9 9 where
  vtx := triVtx σ
  endIdx := triEndIdx σ
  height i := triHeight σ (triStrand i)
  vtx_injective := by
    intro a b h
    fin_cases a <;> fin_cases b <;> first
      | rfl
      | (exfalso; cases σ <;> simp [triVtx, Complex.ext_iff] at h <;> norm_num at h)
  contDiff_height i := by
    fin_cases i <;> simp [triHeight, triStrand, contDiff_line, contDiff_bar]
  re_lt i := by
    cases σ <;> fin_cases i <;> simp [triVtx, triEndIdx] <;> norm_num
  height_end := by
    rintro ⟨i, b⟩
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := bar_values σ
    cases σ <;> cases b <;> fin_cases i <;>
      simp_all [triVtx, triEndIdx, triHeight, triStrand, line] <;> norm_num
  off_vtx := triangle_off_vtx σ
  disjoint := triangle_disjoint σ
  card_ne_two k := by cases σ <;> fin_cases k <;> decide

/-! ### The fork -/

/-- The points of the crossed fork: the vertex, the three far ends, the crossing. -/
noncomputable def forkVtx : Fin 5 → ℂ :=
  ![⟨-(1 / 2), 0⟩, ⟨-3, 0⟩, ⟨3, 5 / 2⟩, ⟨3, -(5 / 2)⟩, ⟨1 / 2, 0⟩]

/-- The fork whose two right edges cross once after leaving the vertex. -/
noncomputable def forkCrossed : ArcModel 5 5 where
  vtx := forkVtx
  endIdx p := if p.2 then ![0, 4, 4, 2, 3] p.1 else ![1, 0, 0, 4, 4] p.1
  height := ![fun _ => 0, arch, fun x => -arch x, fun x => x - 1 / 2, fun x => -(x - 1 / 2)]
  vtx_injective a b h := by
    fin_cases a <;> fin_cases b <;> first
      | rfl
      | (exfalso; simp [forkVtx, Complex.ext_iff] at h <;> norm_num at h)
  contDiff_height i := by
    fin_cases i
    · exact contDiff_const
    · exact contDiff_arch
    · exact contDiff_arch.neg
    · exact contDiff_id.sub contDiff_const
    · exact (contDiff_id.sub contDiff_const).neg
  re_lt i := by fin_cases i <;> simp [forkVtx] <;> norm_num
  height_end := by
    rintro ⟨i, b⟩
    cases b <;> fin_cases i <;> simp [forkVtx, arch] <;> norm_num
  off_vtx i k hl hr := by
    fin_cases i <;> fin_cases k <;> simp [forkVtx, arch] at * <;> norm_num at *
  disjoint i j x hi hj h := by
    fin_cases i <;> fin_cases j <;> simp [forkVtx, arch] at hi hj h ⊢ <;>
      nlinarith [hi.1, hi.2, hj.1, hj.2]
  card_ne_two k := by fin_cases k <;> decide

/-- The fork whose edges go straight out. -/
noncomputable def fork : ArcModel 4 3 where
  vtx := ![⟨-(1 / 2), 0⟩, ⟨-3, 0⟩, ⟨3, 5 / 2⟩, ⟨3, -(5 / 2)⟩]
  endIdx p := if p.2 then ![0, 2, 3] p.1 else ![1, 0, 0] p.1
  height := ![fun _ => 0, lift, fun x => -lift x]
  vtx_injective a b h := by
    fin_cases a <;> fin_cases b <;> first
      | rfl
      | (exfalso; simp [Complex.ext_iff] at h <;> norm_num at h)
  contDiff_height i := by
    fin_cases i
    · exact contDiff_const
    · exact contDiff_lift
    · exact contDiff_lift.neg
  re_lt i := by fin_cases i <;> simp <;> norm_num
  height_end := by
    rintro ⟨i, b⟩
    have h₁ : lift 3 = 5 / 2 := by rw [lift_of_le (by norm_num)]; norm_num
    have h₂ : lift (-(1 / 2)) = 0 := by rw [lift_of_ge (by norm_num)]; norm_num
    cases b <;> fin_cases i <;> simp_all
  off_vtx i k hl hr := by
    fin_cases i <;> fin_cases k <;> simp at * <;> norm_num at *
  disjoint i j x hi hj h := by
    have hl : -(1 / 2) < x → 0 < lift x := lift_pos
    fin_cases i <;> fin_cases j <;> simp at hi hj h ⊢ <;> first
      | linarith [hi.1, hi.2, hj.1, hj.2]
      | linarith [hl (by linarith [hi.1])]
  card_ne_two k := by fin_cases k <;> decide

/-! ### The slide -/

/-- The univalent vertex with its edge crossed by the horizontal strand. -/
noncomputable def slideNear : ArcModel 5 4 where
  vtx := ![⟨0, 0⟩, ⟨3, 9 / 4⟩, ⟨-3, 7 / 10⟩, ⟨3, 7 / 10⟩, ⟨14 / 15, 7 / 10⟩]
  endIdx p := if p.2 then ![4, 1, 4, 3] p.1 else ![0, 4, 2, 4] p.1
  height := ![line true, line true, bar true, bar true]
  vtx_injective a b h := by
    fin_cases a <;> fin_cases b <;> first
      | rfl
      | (exfalso; simp [Complex.ext_iff] at h <;> norm_num at h)
  contDiff_height i := by fin_cases i <;> simp [contDiff_line, contDiff_bar]
  re_lt i := by fin_cases i <;> simp <;> norm_num
  height_end := by
    rintro ⟨i, b⟩
    cases b <;> fin_cases i <;> simp [line, bar] <;> norm_num
  off_vtx i k hl hr := by
    fin_cases i <;> fin_cases k <;> simp [line, bar] at * <;> norm_num at *
  disjoint i j x hi hj h := by
    fin_cases i <;> fin_cases j <;> simp [line, bar] at hi hj h ⊢ <;>
      linarith [hi.1, hi.2, hj.1, hj.2]
  card_ne_two k := by fin_cases k <;> decide

/-- The univalent vertex after the strand has been pushed across it. -/
noncomputable def slideFar : ArcModel 4 2 where
  vtx := ![⟨0, 0⟩, ⟨3, 9 / 4⟩, ⟨-3, 7 / 10⟩, ⟨3, 7 / 10⟩]
  endIdx p := if p.2 then ![1, 3] p.1 else ![0, 2] p.1
  height := ![line true, bar false]
  vtx_injective a b h := by
    fin_cases a <;> fin_cases b <;> first
      | rfl
      | (exfalso; simp [Complex.ext_iff] at h <;> norm_num at h)
  contDiff_height i := by fin_cases i <;> simp [contDiff_line, contDiff_bar]
  re_lt i := by fin_cases i <;> simp
  height_end := by
    rintro ⟨i, b⟩
    obtain ⟨h₁, h₂, -⟩ := bar_values false
    cases b <;> fin_cases i <;> simp_all [line]; norm_num
  off_vtx i k hl hr := by
    obtain ⟨h₁, h₂, h₃, h₄, -⟩ := bar_values false
    fin_cases i <;> fin_cases k <;> simp_all [line]; norm_num at *
  disjoint i j x hi hj h := by
    fin_cases i <;> fin_cases j <;> simp at hi hj h ⊢
    · have := bar_eq_line h.symm; norm_num at this; linarith [hi.1]
    · have := bar_eq_line h; norm_num at this; linarith [hj.1]
  card_ne_two k := by fin_cases k <;> decide

/-! ### The two arcs -/

/-- The height of the parabola. -/
noncomputable def bowl (x : ℝ) : ℝ := (x ^ 2 - 1) / 2

/-- The parabola is smooth. -/
theorem contDiff_bowl : ContDiff ℝ ∞ bowl :=
  ((contDiff_id.pow 2).sub contDiff_const).div_const 2

/-- The slope of the parabola. -/
theorem hasDerivAt_bowl (x : ℝ) : HasDerivAt bowl x x := by
  have h := ((hasDerivAt_pow 2 x).sub_const 1).div_const 2
  exact h.congr_deriv (by norm_num)

/-- The strand bent down: it is at height `-1` over `[-1, 1]`. -/
noncomputable def bent (x : ℝ) : ℝ := -plateau x

/-- The bent strand is smooth. -/
theorem contDiff_bent : ContDiff ℝ ∞ bent :=
  (Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.pow 2)).div_const 3)).neg

/-- The bent strand stays between heights `-1` and `0`. -/
theorem bent_bounds (x : ℝ) : -1 ≤ bent x ∧ bent x ≤ 0 :=
  ⟨neg_le_neg (Real.smoothTransition.le_one _), neg_nonpos.2 (Real.smoothTransition.nonneg _)⟩

/-- Outside `(-2, 2)` the bent strand is on the axis. -/
theorem bent_of_two_le {x : ℝ} (h : 2 ≤ |x|) : bent x = 0 :=
  neg_eq_zero.2 (Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs x]))

/-- The bent strand is below the parabola. -/
theorem bent_lt_bowl (x : ℝ) : bent x < bowl x := by
  rcases le_or_gt |x| 1 with h | h
  · have hx : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
    have : bent x = -1 :=
      congrArg Neg.neg (Real.smoothTransition.one_of_one_le (by linarith))
    rw [this, bowl]; nlinarith [sq_nonneg x]
  · have hx : 1 < x ^ 2 := by nlinarith [sq_abs x]
    have := (bent_bounds x).2
    rw [bowl]; linarith

/-- The points of the two arcs: four far ends and the two meetings. -/
noncomputable def twoArcsVtx : Fin 6 → ℂ := ![⟨-3, 0⟩, ⟨3, 0⟩, ⟨-3, 4⟩, ⟨3, 4⟩, ⟨-1, 0⟩, ⟨1, 0⟩]

/-- The axis and the parabola crossing it twice. -/
noncomputable def twoArcsCrossed : ArcModel 6 6 where
  vtx := twoArcsVtx
  endIdx p := if p.2 then ![4, 5, 1, 4, 5, 3] p.1 else ![0, 4, 5, 2, 4, 5] p.1
  height i := if (i : ℕ) < 3 then fun _ => 0 else bowl
  vtx_injective a b h := by
    fin_cases a <;> fin_cases b <;> first
      | rfl
      | (exfalso; simp [twoArcsVtx, Complex.ext_iff] at h <;> norm_num at h)
  contDiff_height i := by
    split_ifs
    exacts [contDiff_const, contDiff_bowl]
  re_lt i := by fin_cases i <;> simp [twoArcsVtx]
  height_end := by
    rintro ⟨i, b⟩
    cases b <;> fin_cases i <;> simp [twoArcsVtx, bowl] <;> norm_num
  off_vtx i k hl hr := by
    fin_cases i <;> fin_cases k <;> simp [twoArcsVtx, bowl] at * <;> norm_num at *
  disjoint i j x hi hj h := by
    fin_cases i <;> fin_cases j <;> simp [twoArcsVtx, bowl] at hi hj h ⊢ <;>
      nlinarith [hi.1, hi.2, hj.1, hj.2]
  card_ne_two k := by fin_cases k <;> decide

/-- The parabola and the strand bent down below it. -/
noncomputable def twoArcsApart : ArcModel 4 2 where
  vtx k := twoArcsVtx (k.castLE (by norm_num))
  endIdx p := if p.2 then ![1, 3] p.1 else ![0, 2] p.1
  height := ![bent, bowl]
  vtx_injective := twoArcsCrossed.vtx_injective.comp (Fin.castLE_injective (show 4 ≤ 6 by norm_num))
  contDiff_height i := by fin_cases i <;> simp [contDiff_bent, contDiff_bowl]
  re_lt i := by fin_cases i <;> simp [twoArcsVtx]
  height_end := by
    rintro ⟨i, b⟩
    have h₁ : bent 3 = 0 := bent_of_two_le (by norm_num)
    have h₂ : bent (-3) = 0 := bent_of_two_le (by norm_num)
    cases b <;> fin_cases i <;> simp [twoArcsVtx, bowl, h₁, h₂] <;> norm_num
  off_vtx i k hl hr := by
    fin_cases i <;> fin_cases k <;> simp [twoArcsVtx] at *
  disjoint i j x hi hj h := by
    have := bent_lt_bowl x
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> linarith
  card_ne_two k := by fin_cases k <;> decide

/-! ### Four edges to one side -/

/-- Four edges leaving the origin to the right, two with slope `0` and two with slope `2`. -/
noncomputable def pencil : ArcModel 5 4 where
  vtx := ![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 2⟩, ⟨1, 3⟩]
  endIdx p := if p.2 then ![1, 2, 3, 4] p.1 else 0
  height := ![fun _ => 0, fun x => x ^ 2, fun x => 2 * x, fun x => 2 * x + x ^ 2]
  vtx_injective a b h := by
    fin_cases a <;> fin_cases b <;> first
      | rfl
      | (exfalso; simp [Complex.ext_iff] at h)
  contDiff_height i := by
    fin_cases i
    · exact contDiff_const
    · exact contDiff_id.pow 2
    · exact contDiff_const.mul contDiff_id
    · exact (contDiff_const.mul contDiff_id).add (contDiff_id.pow 2)
  re_lt i := by fin_cases i <;> simp
  height_end := by
    rintro ⟨i, b⟩
    cases b <;> fin_cases i <;> simp; norm_num
  off_vtx i k hl hr := by
    fin_cases i <;> fin_cases k <;> simp at *
  disjoint i j x hi hj h := by
    fin_cases i <;> fin_cases j <;> simp at hi hj h ⊢ <;> nlinarith [hi.1, hi.2, hj.1, hj.2]
  card_ne_two k := by fin_cases k <;> decide

/-- The slopes of the pencil at the origin. -/
theorem pencil_hasDerivAt (p : Fin 4 × Bool) (h : pencil.endIdx p = 0) :
    HasDerivAt (pencil.height p.1) ((![0, 0, 2, 2] : Fin 4 → ℝ) p.1)
      (pencil.vtx (pencil.endIdx p)).re := by
  rw [h]
  obtain ⟨i, b⟩ := p
  fin_cases i <;> simp [pencil] <;>
    first
      | exact hasDerivAt_const _ _
      | simpa using hasDerivAt_pow 2 (0 : ℝ)
      | simpa using (hasDerivAt_id' (0 : ℝ)).const_mul 2
      | exact (((hasDerivAt_id' (0 : ℝ)).const_mul 2).add (hasDerivAt_pow 2 (0 : ℝ))).congr_deriv
          (by norm_num)

/-! ### Two curves that touch -/

/-- The axis and a parabola touching it at the origin, in four edges. -/
noncomputable def touch : ArcModel 5 4 where
  vtx := ![⟨0, 0⟩, ⟨-3, 0⟩, ⟨3, 0⟩, ⟨-1, 1⟩, ⟨1, 1⟩]
  endIdx p := if p.2 then ![0, 2, 0, 4] p.1 else ![1, 0, 3, 0] p.1
  height := ![fun _ => 0, fun _ => 0, fun x => x ^ 2, fun x => x ^ 2]
  vtx_injective a b h := by
    fin_cases a <;> fin_cases b <;> first
      | rfl
      | (exfalso; simp [Complex.ext_iff] at h <;> norm_num at h)
  contDiff_height i := by
    fin_cases i
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_id.pow 2
    · exact contDiff_id.pow 2
  re_lt i := by fin_cases i <;> simp
  height_end := by
    rintro ⟨i, b⟩
    cases b <;> fin_cases i <;> simp
  off_vtx i k hl hr := by
    fin_cases i <;> fin_cases k <;> simp at * <;> norm_num at *
  disjoint i j x hi hj h := by
    fin_cases i <;> fin_cases j <;> simp at hi hj h ⊢ <;> nlinarith [hi.1, hi.2, hj.1, hj.2]
  card_ne_two k := by fin_cases k <;> decide

/-- The outward tangents of the axis and of the parabola at the origin are positive multiples of
one another on either side. -/
theorem touch_tangents :
    KinkModel.outTangent (touch.curve 0) true = (-3 : ℝ) • (⟨1, 0⟩ : ℂ) ∧
      KinkModel.outTangent (touch.curve 2) true = (-1 : ℝ) • (⟨1, 0⟩ : ℂ) := by
  have h₀ : HasDerivAt (touch.height 0) 0 (touch.vtx (touch.endIdx ((0 : Fin 4), true))).re :=
    hasDerivAt_const _ _
  have h₂ : HasDerivAt (touch.height 2) 0 (touch.vtx (touch.endIdx ((2 : Fin 4), true))).re := by
    simpa [touch] using hasDerivAt_pow 2 (0 : ℝ)
  refine ⟨?_, ?_⟩
  · rw [touch.outTangent_curve ((0 : Fin 4), true) h₀]
    simp [touch, ArcModel.lo, ArcModel.hi]
  · rw [touch.outTangent_curve ((2 : Fin 4), true) h₂]
    simp [touch, ArcModel.lo, ArcModel.hi]

end ManifoldGraph.MoveModels
