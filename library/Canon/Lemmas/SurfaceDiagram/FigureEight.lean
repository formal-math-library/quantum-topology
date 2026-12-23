/-
The figure-eight curve of the closed half-plane as a link diagram with one crossing.
-/
import Canon.Lemmas.SurfaceDiagram.Chart
import Canon.Lemmas.SurfaceDiagram.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The figure-eight diagram

A closed curve with one double point, in the closed half-plane `EuclideanHalfSpace 2` with
coordinates `x₀ ≥ 0` and `x₁`.  With `ξ = x₀ - 7` and `η = x₁` the curve is `η² = profile ξ`: it
is the cross `η = ± ξ` for `|ξ| ≤ 5` and it is closed on both sides by arcs of the circle of
radius `6`, so that it has a lobe on the right and a lobe on the left of its double point
`(7, 0)`.  Marking one of the two pairs of opposite corners at the double point makes it a link
diagram with one crossing; there are two cases, the marked corners inside the two lobes
(`inner`) or outside the lobes, above and below the double point (`outer`).

The curve is connected, and it is not a simple closed curve: without its double point it falls
into two pieces.

## Main definitions and results

* `Skein.SurfaceDiagram.FigureEight.curve`, `node`: the curve and its double point;
  `isArcAt_curve`: the curve is an arc away from the double point.
* `Skein.SurfaceDiagram.FigureEight.nodeChart`: the chart at the double point.
* `Skein.SurfaceDiagram.FigureEight.inner`, `outer`: the two link diagrams; `mark_inner`,
  `mark_outer`: their marked pairs of corners; `crossings_figureEight`: their only crossing.
* `Skein.SurfaceDiagram.FigureEight.isPreconnected_curve`,
  `Skein.SurfaceDiagram.FigureEight.not_isSimpleClosedCurve_curve`: the curve is connected and is
  not a simple closed curve.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.SurfaceDiagram.FigureEight

/-! ### The profile of the figure-eight -/

/-- The profile of the figure-eight curve `η² = profile ξ`: it is `ξ²` for `ξ² ≤ 25`, so that
the curve is the cross `η = ± ξ` there, and `36 - ξ²` for `ξ² ≥ 26`, so that the curve is closed
by two arcs of the circle of radius `6`. -/
def profile (ξ : ℝ) : ℝ :=
  (1 - Real.smoothTransition (ξ ^ 2 - 25)) * ξ ^ 2 +
    Real.smoothTransition (ξ ^ 2 - 25) * (36 - ξ ^ 2)

/-- The profile is smooth. -/
theorem contDiff_profile : ContDiff ℝ ∞ profile := by
  have h : ContDiff ℝ ∞ fun ξ : ℝ => Real.smoothTransition (ξ ^ 2 - 25) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  unfold profile
  fun_prop

/-- Near the crossing the profile is `ξ²`. -/
theorem profile_of_le {ξ : ℝ} (h : ξ ^ 2 ≤ 25) : profile ξ = ξ ^ 2 := by
  unfold profile
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- Far from the crossing the profile is `36 - ξ²`. -/
theorem profile_of_ge {ξ : ℝ} (h : 26 ≤ ξ ^ 2) : profile ξ = 36 - ξ ^ 2 := by
  unfold profile
  rw [Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The profile is positive strictly between `0` and `6`. -/
theorem profile_pos {ξ : ℝ} (h0 : ξ ≠ 0) (h : ξ ^ 2 < 36) : 0 < profile ξ := by
  have hs0 := Real.smoothTransition.nonneg (ξ ^ 2 - 25)
  have hs1 := Real.smoothTransition.le_one (ξ ^ 2 - 25)
  have ha : 0 < ξ ^ 2 := by positivity
  unfold profile
  rcases le_or_gt (Real.smoothTransition (ξ ^ 2 - 25)) (1 / 2) with hs | hs
  · nlinarith [mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ 36 - ξ ^ 2)]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - Real.smoothTransition (ξ ^ 2 - 25)) ha.le]

/-- The profile is negative beyond `6`. -/
theorem profile_neg {ξ : ℝ} (h : 36 < ξ ^ 2) : profile ξ < 0 := by
  rw [profile_of_ge (by linarith)]
  linarith

/-- The profile vanishes at `0` and at `± 6` only. -/
theorem profile_eq_zero_iff {ξ : ℝ} : profile ξ = 0 ↔ ξ = 0 ∨ ξ ^ 2 = 36 := by
  constructor
  · intro h
    by_contra hne
    rw [not_or] at hne
    rcases lt_or_gt_of_ne hne.2 with h36 | h36
    · exact (profile_pos hne.1 h36).ne' h
    · exact (profile_neg h36).ne h
  · rintro (rfl | h)
    · rw [profile_of_le (by norm_num)]
      norm_num
    · rw [profile_of_ge (by linarith), h, sub_self]

/-- Where the profile is nonnegative, `ξ² ≤ 36`. -/
theorem sq_le_of_profile_nonneg {ξ : ℝ} (h : 0 ≤ profile ξ) : ξ ^ 2 ≤ 36 := by
  by_contra hlt
  exact absurd (profile_neg (not_le.1 hlt)) (not_lt.2 h)

/-- The profile is at most `36` where it is nonnegative. -/
theorem profile_le {ξ : ℝ} (h : 0 ≤ profile ξ) : profile ξ ≤ 36 := by
  have h36 := sq_le_of_profile_nonneg h
  have hs0 := Real.smoothTransition.nonneg (ξ ^ 2 - 25)
  have hs1 := Real.smoothTransition.le_one (ξ ^ 2 - 25)
  unfold profile
  nlinarith [mul_nonneg hs0 (sq_nonneg ξ), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 h36),
    sq_nonneg ξ]

/-- The profile is nonnegative between `-6` and `6`. -/
theorem profile_nonneg {ξ : ℝ} (h : ξ ^ 2 ≤ 36) : 0 ≤ profile ξ := by
  by_cases h0 : ξ = 0
  · exact (profile_eq_zero_iff.2 (Or.inl h0)).ge
  · rcases h.lt_or_eq with h' | h'
    · exact (profile_pos h0 h').le
    · exact (profile_eq_zero_iff.2 (Or.inr h')).ge

/-- The profile is an even function. -/
theorem profile_neg_eq (ξ : ℝ) : profile (-ξ) = profile ξ := by
  unfold profile
  rw [neg_sq]

/-! ### Compact subsets of the half-plane -/

/-- The points of the half-plane that lie in a compact subset of the plane form a compact
set. -/
theorem isCompact_preimage_val {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsCompact S) :
    IsCompact (Subtype.val ⁻¹' S : Set (EuclideanHalfSpace 2)) :=
  (IsClosed.isClosedEmbedding_subtypeVal
    (isClosed_le continuous_const (by fun_prop :
      Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 0))).isCompact_preimage hS

/-- A point of the plane with coordinates bounded by `13` lies in the closed disc of radius
`20`. -/
theorem mem_closedBall_of_sq_le {x : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 ^ 2 ≤ 169)
    (h1 : x 1 ^ 2 ≤ 169) : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 20 := by
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  linarith

/-- A closed set of points of the half-plane with coordinates bounded by `13` is compact. -/
theorem isCompact_of_isClosed_of_sq_le {K : Set (EuclideanHalfSpace 2)} (hK : IsClosed K)
    (h : ∀ x ∈ K, x.1 0 ^ 2 ≤ 169 ∧ x.1 1 ^ 2 ≤ 169) : IsCompact K :=
  (isCompact_preimage_val
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 20)).of_isClosed_subset hK
    fun x hx => mem_closedBall_of_sq_le (h x hx).1 (h x hx).2

/-! ### The figure-eight curve -/

/-- The figure-eight curve in the closed half-plane: with `ξ = x₀ - 7` and `η = x₁`, the curve
`η² = profile ξ`. -/
def curve : Set (EuclideanHalfSpace 2) :=
  {x | x.1 1 ^ 2 = profile (x.1 0 - 7)}

/-- The double point `(7, 0)` of the figure-eight curve. -/
def node : EuclideanHalfSpace 2 :=
  ⟨!₂[7, 0], by simp⟩

/-- The equation of the figure-eight curve. -/
theorem mem_curve_iff {x : EuclideanHalfSpace 2} :
    x ∈ curve ↔ x.1 1 ^ 2 = profile (x.1 0 - 7) :=
  Iff.rfl

/-- The double point lies on the curve. -/
theorem node_mem_curve : node ∈ curve := by
  rw [mem_curve_iff, profile_of_le (by simp [node])]
  simp [node]

/-- A point of the half-plane is the double point when its coordinates are `7` and `0`. -/
theorem eq_node_iff {x : EuclideanHalfSpace 2} : x = node ↔ x.1 0 = 7 ∧ x.1 1 = 0 := by
  constructor
  · rintro rfl
    simp [node]
  · rintro ⟨h0, h1⟩
    apply Subtype.ext
    ext i
    fin_cases i
    · simpa [node] using h0
    · simpa [node] using h1

/-- The curve `η² = f ξ` is closed in the half-plane when `f` is continuous. -/
theorem isClosed_setOf_sq_eq {f : ℝ → ℝ} (hf : Continuous f) :
    IsClosed {x : EuclideanHalfSpace 2 | x.1 1 ^ 2 = f (x.1 0 - 7)} :=
  isClosed_eq (by fun_prop) (hf.comp (by fun_prop))

/-- The figure-eight curve is compact. -/
theorem isCompact_curve : IsCompact curve := by
  refine isCompact_of_isClosed_of_sq_le (isClosed_setOf_sq_eq contDiff_profile.continuous)
    fun x hx => ?_
  have hx' := mem_curve_iff.1 hx
  have h0 : 0 ≤ profile (x.1 0 - 7) := hx' ▸ sq_nonneg _
  have h1 := sq_le_of_profile_nonneg h0
  have h2 := profile_le h0
  constructor
  · nlinarith [abs_le_of_sq_le_sq' (by linarith : (x.1 0 - 7) ^ 2 ≤ 6 ^ 2) (by norm_num)]
  · linarith

/-- The figure-eight curve stays at distance at least `1` from the boundary of the half-plane. -/
theorem one_le_of_sq_le {t : ℝ} (h : (t - 7) ^ 2 ≤ 36) : 1 ≤ t := by
  nlinarith [abs_le_of_sq_le_sq' (by linarith : (t - 7) ^ 2 ≤ 6 ^ 2) (by norm_num)]

/-- The figure-eight curve stays at distance at least `1` from the boundary of the half-plane. -/
theorem one_le_of_mem_curve {x : EuclideanHalfSpace 2} (hx : x ∈ curve) : 1 ≤ x.1 0 :=
  one_le_of_sq_le (sq_le_of_profile_nonneg (mem_curve_iff.1 hx ▸ sq_nonneg _))

/-! ### The curve is an arc away from its double point -/

/-- Near a point off the axis `η = 0` the curve is a graph over the first coordinate, hence an
arc. -/
theorem isArcAt_curve_branch {p : EuclideanHalfSpace 2} (hp : p ∈ curve) (ς : ℝ)
    (hς : ς = 1 ∨ ς = -1) (h1 : 0 < ς * p.1 1) : IsArcAt curve p := by
  have hne : p.1 1 ≠ 0 := fun h => by rw [h, mul_zero] at h1; exact lt_irrefl _ h1
  have hP : 0 < profile (p.1 0 - 7) := by
    rw [← mem_curve_iff.1 hp]
    positivity
  refine isArcAt_of_graph 0 (fun t => ς * √(profile (t - 7))) (W := {t | 0 < profile (t - 7)})
    (isOpen_lt continuous_const (contDiff_profile.continuous.comp (by fun_prop)))
    (contDiffOn_const.mul ((contDiff_profile.comp (by fun_prop)).contDiffOn.sqrt
      fun t ht => ne_of_gt ht))
    (U := {x | 0 < x 0 ∧ 0 < ς * x 1 ∧ 0 < profile (x 0 - 7)})
    ((isOpen_lt continuous_const (by fun_prop)).and ((isOpen_lt continuous_const
      (by fun_prop)).and (isOpen_lt continuous_const
        (contDiff_profile.continuous.comp (by fun_prop)))))
    (fun x hx => hx.1) (fun x hx => hx.2.2)
    ⟨lt_of_lt_of_le one_pos (one_le_of_mem_curve hp), h1, hP⟩ (fun x hx => ?_) hp
  obtain ⟨-, hx1, hxP⟩ := hx
  rw [sub_zero, mem_curve_iff]
  constructor
  · intro h
    rw [← h, Real.sqrt_sq_eq_abs]
    rcases hς with rfl | rfl
    · rw [one_mul, abs_of_pos (by linarith)]
    · rw [abs_of_neg (by linarith)]
      ring
  · intro h
    rw [h, mul_pow, Real.sq_sqrt hxP.le]
    rcases hς with rfl | rfl <;> norm_num

/-- Near its two points on the axis `η = 0` other than the double point the curve is a graph
over the second coordinate, hence an arc. -/
theorem isArcAt_curve_tip {p : EuclideanHalfSpace 2} (hp : p ∈ curve) (ς : ℝ)
    (hς : ς = 1 ∨ ς = -1) (h1 : p.1 1 = 0) (h0 : 0 < ς * (p.1 0 - 7)) : IsArcAt curve p := by
  have h36 : (p.1 0 - 7) ^ 2 = 36 := by
    refine (profile_eq_zero_iff.1 ?_).resolve_left fun h => ?_
    · rw [← mem_curve_iff.1 hp, h1]
      norm_num
    · rw [h, mul_zero] at h0
      exact lt_irrefl _ h0
  refine isArcAt_of_graph 1 (fun t => 7 + ς * √(36 - t ^ 2)) (W := {t | t ^ 2 < 36})
    (isOpen_lt (by fun_prop) continuous_const)
    (contDiffOn_const.add (contDiffOn_const.mul
      ((by fun_prop : ContDiff ℝ ∞ fun t : ℝ => 36 - t ^ 2).contDiffOn.sqrt
        fun t ht => ne_of_gt (sub_pos.2 ht))))
    (U := {x | 0 < x 0 ∧ 0 < ς * (x 0 - 7) ∧ 26 < (x 0 - 7) ^ 2 ∧ x 1 ^ 2 < 10})
    ((isOpen_lt continuous_const (by fun_prop)).and ((isOpen_lt continuous_const
      (by fun_prop)).and ((isOpen_lt continuous_const (by fun_prop)).and
        (isOpen_lt (by fun_prop) continuous_const))))
    (fun x hx => hx.1) (fun x hx => lt_trans hx.2.2.2 (by norm_num))
    ⟨lt_of_lt_of_le one_pos (one_le_of_mem_curve hp), h0, by rw [h36]; norm_num,
      by rw [h1]; norm_num⟩ (fun x hx => ?_) hp
  obtain ⟨-, hx0, hx26, hx10⟩ := hx
  rw [sub_self, mem_curve_iff, profile_of_ge hx26.le]
  constructor
  · intro h
    have h2 : (ς * (x.1 0 - 7)) ^ 2 = 36 - x.1 1 ^ 2 := by
      rcases hς with rfl | rfl <;> linarith
    have h3 : ς * (x.1 0 - 7) = √(36 - x.1 1 ^ 2) := by rw [← h2, Real.sqrt_sq hx0.le]
    rcases hς with rfl | rfl <;> linarith
  · intro h
    have h2 : x.1 0 - 7 = ς * √(36 - x.1 1 ^ 2) := by linarith
    rw [h2, mul_pow, Real.sq_sqrt (by linarith)]
    rcases hς with rfl | rfl <;> ring

/-- Away from its double point the figure-eight curve is an arc. -/
theorem isArcAt_curve {p : EuclideanHalfSpace 2} (hp : p ∈ curve) (hne : p ≠ node) :
    IsArcAt curve p := by
  rcases lt_trichotomy (p.1 1) 0 with h1 | h1 | h1
  · exact isArcAt_curve_branch hp (-1) (Or.inr rfl) (by linarith)
  · have h0 : p.1 0 - 7 ≠ 0 := fun h => hne (eq_node_iff.2 ⟨by linarith, h1⟩)
    rcases lt_or_gt_of_ne h0 with h0 | h0
    · exact isArcAt_curve_tip hp (-1) (Or.inr rfl) h1 (by linarith)
    · exact isArcAt_curve_tip hp 1 (Or.inl rfl) h1 (by linarith)
  · exact isArcAt_curve_branch hp 1 (Or.inl rfl) (by linarith)

/-! ### Coordinates at the double point -/

/-- Plane coordinates centred at the double point in which the figure-eight curve is the union
of the two coordinate axes: `(x, y) = (ε (ξ - η) / 2, (ξ + η) / 2)` on the strip `|ξ| < 5`, for a
sign `ε`.  For `ε = 1` the first quadrant is the corner `ξ > |η|`, inside the right lobe of the
curve, and the third is the corner inside the left lobe; for `ε = -1` the first quadrant is the
corner `η > |ξ|` above the double point and the third the corner below it, outside the two
lobes. -/
def crossChart (ε : ℝ) (hε : ε * ε = 1) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) where
  toFun x := !₂[ε * (x 0 - 7 - x 1) / 2, (x 0 - 7 + x 1) / 2]
  invFun y := !₂[ε * y 0 + y 1 + 7, y 1 - ε * y 0]
  source := {x | 2 < x 0 ∧ x 0 < 12}
  target := {y | -5 < ε * y 0 + y 1 ∧ ε * y 0 + y 1 < 5}
  map_source' x hx := by
    have h : ε * (ε * (x 0 - 7 - x 1) / 2) + (x 0 - 7 + x 1) / 2 = x 0 - 7 := by
      linear_combination ((x 0 - 7 - x 1) / 2) * hε
    simp only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [h]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  map_target' y hy := by
    simp only [mem_ofPred_eq, Matrix.cons_val_zero]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  left_inv' x _ := by
    ext i
    fin_cases i
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta]
      linear_combination ((x 0 - 7 - x 1) / 2) * hε
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.mk_one]
      linear_combination (-(x 0 - 7 - x 1) / 2) * hε
  right_inv' y _ := by
    ext i
    fin_cases i
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta]
      linear_combination (y 0) * hε
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.mk_one]
      ring
  open_source := (isOpen_lt continuous_const (by fun_prop)).and
    (isOpen_lt (by fun_prop) continuous_const)
  open_target := (isOpen_lt continuous_const (by fun_prop)).and
    (isOpen_lt (by fun_prop) continuous_const)
  continuousOn_toFun := Continuous.continuousOn (by fun_prop)
  continuousOn_invFun := Continuous.continuousOn (by fun_prop)

variable (ε : ℝ) (hε : ε * ε = 1)

/-- The coordinates at the double point are smooth. -/
theorem contDiff_crossChart : ContDiff ℝ ∞ (crossChart ε hε) := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  · show ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => ε * (x 0 - 7 - x 1) / 2
    fun_prop
  · show ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => (x 0 - 7 + x 1) / 2
    fun_prop

/-- The inverse of the coordinates at the double point is smooth. -/
theorem contDiff_crossChart_symm : ContDiff ℝ ∞ (crossChart ε hε).symm := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  · show ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) => ε * y 0 + y 1 + 7
    fun_prop
  · show ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) => y 1 - ε * y 0
    fun_prop

/-- The coordinates at the double point as a chart of the half-plane. -/
def nodeChart : OpenPartialHomeomorph (EuclideanHalfSpace 2) (EuclideanSpace ℝ (Fin 2)) :=
  halfPlaneChart (crossChart ε hε) fun _ hx => lt_trans (by norm_num) hx.1

/-- The coordinates of a point in the chart at the double point. -/
theorem nodeChart_apply (q : EuclideanHalfSpace 2) :
    nodeChart ε hε q = !₂[ε * (q.1 0 - 7 - q.1 1) / 2, (q.1 0 - 7 + q.1 1) / 2] :=
  rfl

/-- The domain of the chart at the double point is the strip `2 < x₀ < 12`. -/
theorem mem_nodeChart_source {q : EuclideanHalfSpace 2} :
    q ∈ (nodeChart ε hε).source ↔ 2 < q.1 0 ∧ q.1 0 < 12 :=
  Iff.rfl

/-- The image of the chart at the double point is a strip of the plane. -/
theorem mem_nodeChart_target {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ (nodeChart ε hε).target ↔ -5 < ε * y 0 + y 1 ∧ ε * y 0 + y 1 < 5 :=
  Iff.rfl

/-- The chart at the double point is a system of smooth local coordinates. -/
theorem isSmoothChart_nodeChart : IsSmoothChart (𝓡 2) (nodeChart ε hε) :=
  isSmoothChart_halfPlaneChart _ _ (contDiff_crossChart ε hε).contDiffOn
    (contDiff_crossChart_symm ε hε).contDiffOn

/-- The double point lies in the domain of its chart. -/
theorem node_mem_nodeChart_source : node ∈ (nodeChart ε hε).source := by
  rw [mem_nodeChart_source]
  simp only [node, Matrix.cons_val_zero]
  norm_num

/-- The chart at the double point is centred there. -/
theorem nodeChart_node : nodeChart ε hε node = 0 := by
  rw [nodeChart_apply]
  ext i
  fin_cases i <;> simp [node]

/-- The image of the chart at the double point contains the closed disc of radius `2`. -/
theorem closedBall_subset_nodeChart_target :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 ⊆ (nodeChart ε hε).target := by
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Real.sqrt_le_iff] at hy
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at hy
  have h1 : (ε * y 0 + y 1) ^ 2 ≤ 8 := by
    nlinarith [sq_nonneg (ε * y 0 - y 1), hy.2, mul_comm ε ε]
  rw [mem_nodeChart_target]
  constructor <;> nlinarith

/-- In the chart at the double point the figure-eight curve is the union of the two coordinate
axes. -/
theorem mem_curve_iff_nodeChart {q : EuclideanHalfSpace 2} (hq : q ∈ (nodeChart ε hε).source) :
    q ∈ curve ↔ nodeChart ε hε q 0 = 0 ∨ nodeChart ε hε q 1 = 0 := by
  rw [mem_nodeChart_source] at hq
  have hε0 : ε ≠ 0 := fun h => by rw [h, mul_zero] at hε; exact zero_ne_one hε
  rw [mem_curve_iff, profile_of_le (by nlinarith [hq.1, hq.2]), nodeChart_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · intro h
    have h' : (q.1 0 - 7 - q.1 1) * (q.1 0 - 7 + q.1 1) = 0 := by linarith
    rcases mul_eq_zero.1 h' with h1 | h1
    · left
      rw [h1, mul_zero, zero_div]
    · right
      rw [h1, zero_div]
  · rintro (h | h)
    · have h1 : q.1 0 - 7 - q.1 1 = 0 := by
        rcases mul_eq_zero.1 (by linarith : ε * (q.1 0 - 7 - q.1 1) = 0) with h2 | h2
        · exact absurd h2 hε0
        · exact h2
      nlinarith
    · have h1 : q.1 0 - 7 + q.1 1 = 0 := by linarith
      nlinarith

/-! ### The figure-eight diagram -/

/-- The first and the third quadrant of the chart at the double point, as a germ at the double
point. -/
theorem isCrossingAt_node :
    IsCrossingAt curve node ((fun q : EuclideanHalfSpace 2 =>
      node = node ∧ 0 < nodeChart ε hε q 0 * nodeChart ε hε q 1 :
        EuclideanHalfSpace 2 → Prop) : Filter.Germ (𝓝 node) Prop) :=
  isCrossingAt_iff.2 ⟨nodeChart ε hε, isSmoothChart_nodeChart ε hε, node_mem_nodeChart_source ε hε,
    nodeChart_node ε hε, fun _ hq => mem_curve_iff_nodeChart ε hε hq,
    congrArg _ (funext fun _ => propext (and_iff_right rfl))⟩

variable (B : Set (EuclideanHalfSpace 2))

/-- The figure-eight diagram on the half-plane: the figure-eight curve, with one crossing, at
which the first and the third quadrant of the chart `nodeChart ε` are marked.  For `ε = 1` the
marked corners lie in the two lobes of the curve, for `ε = -1` they lie outside the lobes. -/
def figureEight : SurfaceDiagram B where
  carrier := curve
  mark p := ((fun q : EuclideanHalfSpace 2 =>
    p = node ∧ 0 < nodeChart ε hε q 0 * nodeChart ε hε q 1 :
      EuclideanHalfSpace 2 → Prop) : Filter.Germ (𝓝 p) Prop)
  isCompact_carrier := isCompact_curve
  local_model p hp := by
    by_cases h : p = node
    · subst h
      exact Or.inr (Or.inl (isCrossingAt_node ε hε))
    · exact Or.inl (isArcAt_curve hp h)
  mark_eq p hn := by
    by_cases h : p = node
    · subst h
      exact absurd (isCrossingAt_node ε hε) hn
    · exact congrArg _ (funext fun q => by simp [h])
  end_mem p hp hb := by
    rw [isBoundaryPoint_halfSpace_iff] at hb
    have := one_le_of_mem_curve hp
    linarith

/-- The curve of the figure-eight diagram. -/
theorem figureEight_carrier : (figureEight ε hε B).carrier = curve :=
  rfl

/-- The chart at the double point is a crossing chart of the figure-eight diagram. -/
theorem isCrossingChart_nodeChart :
    IsCrossingChart (figureEight ε hε B) node (nodeChart ε hε) where
  isSmoothChart := isSmoothChart_nodeChart ε hε
  mem_source := node_mem_nodeChart_source ε hε
  map_eq_zero := nodeChart_node ε hε
  closedBall_subset := closedBall_subset_nodeChart_target ε hε
  mem_iff _ hq := mem_curve_iff_nodeChart ε hε hq
  mark_eq := congrArg _ (funext fun _ => propext (and_iff_right rfl))

/-- The double point is the only crossing of the figure-eight diagram. -/
theorem crossings_figureEight : (figureEight ε hε B).crossings = {node} := by
  ext p
  rw [mem_singleton_iff]
  constructor
  · intro hp
    by_contra hne
    exact not_isCrossingAt_of_isArcAt
      (isArcAt_curve ((figureEight ε hε B).crossings_subset hp) hne) _ hp
  · rintro rfl
    exact (isCrossingChart_nodeChart ε hε B).mem_crossings

/-- The figure-eight diagram whose marked corners lie inside the two lobes of the curve. -/
def inner : SurfaceDiagram B :=
  figureEight 1 (one_mul 1) B

/-- The figure-eight diagram whose marked corners lie above and below the double point, outside
the two lobes of the curve. -/
def outer : SurfaceDiagram B :=
  figureEight (-1) (by norm_num) B

/-- The curve of the diagram `inner` is the figure-eight curve. -/
theorem inner_carrier : (inner B).carrier = curve :=
  rfl

/-- The curve of the diagram `outer` is the figure-eight curve. -/
theorem outer_carrier : (outer B).carrier = curve :=
  rfl

/-- The marked pair of corners of the diagram `inner` is the pair `|η| < |ξ|` at the double
point. -/
theorem mark_inner :
    (inner B).mark node = ((fun q : EuclideanHalfSpace 2 => |q.1 1| < |q.1 0 - 7| :
      EuclideanHalfSpace 2 → Prop) : Filter.Germ (𝓝 node) Prop) := by
  refine congrArg _ (funext fun q => propext ?_)
  rw [nodeChart_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← sq_lt_sq]
  constructor
  · rintro ⟨-, h⟩
    nlinarith
  · intro h
    exact ⟨trivial, by nlinarith⟩

/-- The marked pair of corners of the diagram `outer` is the pair `|ξ| < |η|` at the double
point. -/
theorem mark_outer :
    (outer B).mark node = ((fun q : EuclideanHalfSpace 2 => |q.1 0 - 7| < |q.1 1| :
      EuclideanHalfSpace 2 → Prop) : Filter.Germ (𝓝 node) Prop) := by
  refine congrArg _ (funext fun q => propext ?_)
  rw [nodeChart_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← sq_lt_sq]
  constructor
  · rintro ⟨-, h⟩
    nlinarith
  · intro h
    exact ⟨trivial, by nlinarith⟩

/-- The corners `|η| < |ξ|` at the double point lie inside the two lobes: there
`η² < profile ξ`, while the corners `|ξ| < |η|` lie outside the lobes: there `profile ξ < η²`. -/
theorem sq_lt_profile_of_abs_lt {ξ η : ℝ} (h5 : ξ ^ 2 ≤ 25) :
    (|η| < |ξ| → η ^ 2 < profile ξ) ∧ (|ξ| < |η| → profile ξ < η ^ 2) := by
  rw [profile_of_le h5]
  exact ⟨fun h => sq_lt_sq.2 h, fun h => sq_lt_sq.2 h⟩

/-! ### The curve is connected and is not a simple closed curve -/

/-- A point of the figure-eight curve on the vertical line through the double point is the
double point. -/
theorem eq_node_of_mem_curve {x : EuclideanHalfSpace 2} (hx : x ∈ curve) (h : x.1 0 = 7) :
    x = node := by
  have h1 := mem_curve_iff.1 hx
  rw [h, sub_self, profile_of_le (by norm_num)] at h1
  exact eq_node_iff.2 ⟨h, by simpa using h1⟩

/-- The points of the figure-eight curve on the side `ς` of the axis `η = 0`, the axis
included, form a connected set that contains the double point: the image of the segment
`-6 ≤ ξ ≤ 6` under `ξ ↦ (7 + ξ, ς √(profile ξ))`. -/
theorem exists_isPreconnected_half (ς : ℝ) (hς : ς = 1 ∨ ς = -1) :
    ∃ S : Set (EuclideanHalfSpace 2), IsPreconnected S ∧ node ∈ S ∧ S ⊆ curve ∧
      ∀ x ∈ curve, 0 ≤ ς * x.1 1 → x ∈ S := by
  have hς2 : ς ^ 2 = 1 := by rcases hς with rfl | rfl <;> norm_num
  set f : Set.Icc (-6 : ℝ) 6 → EuclideanHalfSpace 2 := fun ξ =>
    ⟨!₂[7 + (ξ : ℝ), ς * √(profile ξ)], by
      have h := ξ.2.1
      simp only [Matrix.cons_val_zero]
      linarith⟩ with hf
  have hfc : Continuous f := by
    have h1 : Continuous fun ξ : Set.Icc (-6 : ℝ) 6 => √(profile (ξ : ℝ)) :=
      Real.continuous_sqrt.comp (contDiff_profile.continuous.comp continuous_subtype_val)
    exact Continuous.subtype_mk (by fun_prop) _
  have hsq : ∀ ξ : Set.Icc (-6 : ℝ) 6, (ξ : ℝ) ^ 2 ≤ 36 := fun ξ => by
    nlinarith [ξ.2.1, ξ.2.2]
  have hpre : PreconnectedSpace (Set.Icc (-6 : ℝ) 6) := Subtype.preconnectedSpace isPreconnected_Icc
  refine ⟨Set.range f, isPreconnected_range hfc, ⟨⟨0, by norm_num, by norm_num⟩, ?_⟩, ?_, ?_⟩
  · apply Subtype.ext
    ext i
    fin_cases i
    · simp [hf, node]
    · simp [hf, node, profile_of_le]
  · rintro _ ⟨ξ, rfl⟩
    rw [mem_curve_iff]
    show (ς * √(profile ξ)) ^ 2 = profile (7 + (ξ : ℝ) - 7)
    rw [mul_pow, hς2, one_mul, Real.sq_sqrt (profile_nonneg (hsq ξ)), add_sub_cancel_left]
  · intro x hx h0
    have hx' := mem_curve_iff.1 hx
    have hP : 0 ≤ profile (x.1 0 - 7) := hx' ▸ sq_nonneg _
    have h36 := sq_le_of_profile_nonneg hP
    have habs := abs_le_of_sq_le_sq' (by linarith : (x.1 0 - 7) ^ 2 ≤ 6 ^ 2) (by norm_num)
    refine ⟨⟨x.1 0 - 7, habs.1, habs.2⟩, Subtype.ext ?_⟩
    have h1 : ς * √(profile (x.1 0 - 7)) = x.1 1 := by
      rw [← hx', Real.sqrt_sq_eq_abs]
      rcases hς with rfl | rfl
      · rw [one_mul] at h0 ⊢
        exact abs_of_nonneg h0
      · rw [abs_of_nonpos (by linarith)]
        ring
    ext i
    fin_cases i
    · simp [hf]
    · simpa [hf] using h1

/-- The figure-eight curve is connected: its two halves on either side of the axis `η = 0` are
connected and share the double point. -/
theorem isPreconnected_curve : IsPreconnected curve := by
  obtain ⟨S, hS, hnS, hSc, hS'⟩ := exists_isPreconnected_half 1 (Or.inl rfl)
  obtain ⟨T, hT, hnT, hTc, hT'⟩ := exists_isPreconnected_half (-1) (Or.inr rfl)
  have h : curve = S ∪ T := by
    refine Set.Subset.antisymm (fun x hx => ?_) (Set.union_subset hSc hTc)
    rcases le_total 0 (x.1 1) with h0 | h0
    · exact Or.inl (hS' x hx (by linarith))
    · exact Or.inr (hT' x hx (by linarith))
  rw [h]
  exact IsPreconnected.union node hnS hnT hS hT

/-- The figure-eight curve is not a simple closed curve: without its double point it falls into
the pieces on the left and on the right of the double point, while a circle without a point is
connected. -/
theorem not_isSimpleClosedCurve_curve : ¬ Surface.IsSimpleClosedCurve curve := by
  rintro ⟨γ, hγ, hr⟩
  have hmem : ∀ x ∈ curve, ∃ z, γ z = x := fun x hx => by
    rw [← hr] at hx
    exact hx
  obtain ⟨z₀, hz₀⟩ := hmem node node_mem_curve
  have hpc : IsPreconnected (γ '' {z₀}ᶜ) :=
    (Circle.isPathConnected_compl_singleton z₀).isConnected.isPreconnected.image γ
      hγ.continuous.continuousOn
  have hcont : Continuous fun x : EuclideanHalfSpace 2 => x.1 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val
  have hU : IsOpen {x : EuclideanHalfSpace 2 | x.1 0 < 7} := isOpen_lt hcont continuous_const
  have hV : IsOpen {x : EuclideanHalfSpace 2 | 7 < x.1 0} := isOpen_lt continuous_const hcont
  have hsub : γ '' {z₀}ᶜ ⊆ {x : EuclideanHalfSpace 2 | x.1 0 < 7} ∪ {x | 7 < x.1 0} := by
    rintro _ ⟨z, hz, rfl⟩
    have hzc : γ z ∈ curve := hr ▸ Set.mem_range_self z
    rcases lt_trichotomy ((γ z).1 0) 7 with h | h | h
    · exact Or.inl h
    · exact absurd (hγ.injective ((eq_node_of_mem_curve hzc h).trans hz₀.symm)) hz
    · exact Or.inr h
  have hz₀7 : (γ z₀).1 0 = 7 := by
    rw [hz₀]
    simp [node]
  -- the two points of the curve on the axis `η = 0` other than the double point
  have htip : ∀ t : ℝ, t = 1 ∨ t = 13 → ∃ z, z ∈ ({z₀}ᶜ : Set Circle) ∧ (γ z).1 0 = t := by
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := by rcases ht with rfl | rfl <;> norm_num
    have hmemt : (⟨!₂[t, 0], by simpa using ht0⟩ : EuclideanHalfSpace 2) ∈ curve := by
      rw [mem_curve_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [profile_of_ge (by rcases ht with rfl | rfl <;> norm_num)]
      rcases ht with rfl | rfl <;> norm_num
    obtain ⟨z, hz⟩ := hmem _ hmemt
    have h1 : (γ z).1 0 = t := by
      rw [hz]
      simp
    refine ⟨z, fun h => ?_, h1⟩
    rw [Set.mem_singleton_iff.1 h, hz₀7] at h1
    rcases ht with rfl | rfl <;> norm_num at h1
  have hUne : (γ '' {z₀}ᶜ ∩ {x : EuclideanHalfSpace 2 | x.1 0 < 7}).Nonempty := by
    obtain ⟨z, hz, h1⟩ := htip 1 (Or.inl rfl)
    exact ⟨γ z, ⟨z, hz, rfl⟩, by show (γ z).1 0 < 7; rw [h1]; norm_num⟩
  have hVne : (γ '' {z₀}ᶜ ∩ {x : EuclideanHalfSpace 2 | 7 < x.1 0}).Nonempty := by
    obtain ⟨z, hz, h1⟩ := htip 13 (Or.inr rfl)
    exact ⟨γ z, ⟨z, hz, rfl⟩, by show 7 < (γ z).1 0; rw [h1]; norm_num⟩
  obtain ⟨x, -, hxU, hxV⟩ := hpc _ _ hU hV hsub hUne hVne
  exact lt_irrefl _ (lt_trans (show x.1 0 < 7 from hxU) (show 7 < x.1 0 from hxV))

/-- No connected component of the figure-eight curve is a contractible simple closed curve: the
curve is connected and is not a simple closed curve. -/
theorem not_isContractibleCurve_connectedComponentIn {p : EuclideanHalfSpace 2}
    (hp : p ∈ curve) : ¬ Surface.IsContractibleCurve (connectedComponentIn curve p) := by
  rw [isPreconnected_curve.connectedComponentIn hp]
  exact fun h => not_isSimpleClosedCurve_curve h.isSimpleClosedCurve

end Skein.SurfaceDiagram.FigureEight
