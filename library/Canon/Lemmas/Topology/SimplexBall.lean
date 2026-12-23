import Canon.Lemmas.Topology.SimplexBall.Basic
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Order.IntermediateValue

/-!
# The double of a truncated 3-simplex is a closed ball

That the standard `n`-simplex is a closed `n`-ball is proved in
`Canon.Lemmas.Topology.SimplexBall.Basic`.

This file treats the 3-simplex with one corner cut off, `x 0 ≤ 2 / 3`: two copies of it
glued along the four faces `x a = 0` of the simplex form a closed 3-ball, whose boundary sphere
is made of the two triangles left by the cut.  A point with coordinates `t = x 0` and
`wᵢ = xᵢ / (1 - t)` is sent to the point of `ℝ³` with horizontal part `(1 + t) (w - 1 / 3)` and
height `± 3 t min wᵢ`, the sign telling the two copies apart; the image is a double pyramid over
a triangle, which a radial rescaling carries to the unit ball.
-/

open Set Metric

namespace SimplexBall

/-! ### The double of a truncated tetrahedron -/

/-- The smallest of three real numbers. -/
def minThree (a b c : ℝ) : ℝ := min a (min b c)

theorem minThree_le_left (a b c : ℝ) : minThree a b c ≤ a := min_le_left _ _

theorem minThree_le_mid (a b c : ℝ) : minThree a b c ≤ b :=
  (min_le_right _ _).trans (min_le_left _ _)

theorem minThree_le_right (a b c : ℝ) : minThree a b c ≤ c :=
  (min_le_right _ _).trans (min_le_right _ _)

theorem le_minThree {a b c d : ℝ} (ha : d ≤ a) (hb : d ≤ b) (hc : d ≤ c) : d ≤ minThree a b c :=
  le_min ha (le_min hb hc)

theorem minThree_eq (a b c : ℝ) :
    minThree a b c = a ∨ minThree a b c = b ∨ minThree a b c = c := by
  unfold minThree
  rcases min_choice a (min b c) with h | h
  · exact Or.inl h
  · rcases min_choice b c with h' | h'
    · exact Or.inr (Or.inl (h.trans h'))
    · exact Or.inr (Or.inr (h.trans h'))

theorem continuous_minThree {X : Type*} [TopologicalSpace X] {f g h : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) : Continuous fun x => minThree (f x) (g x) (h x) :=
  hf.min (hg.min hh)

/-- The standard 3-simplex with the corner at the vertex `0` cut off along `x 0 = 2 / 3`. -/
def truncatedSimplex : Set (Fin 4 → ℝ) :=
  {x | x ∈ stdSimplex ℝ (Fin 4) ∧ x 0 ≤ 2 / 3}

/-- The horizontal coordinates of the folding map of the truncated simplex. -/
noncomputable def truncU (x : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  (1 + x 0) * (x i / (1 - x 0) - 1 / 3)

/-- The height of the folding map of the truncated simplex: it vanishes exactly on the faces of
the simplex. -/
noncomputable def truncZ (x : Fin 4 → ℝ) : ℝ :=
  3 * x 0 * minThree (x 1 / (1 - x 0)) (x 2 / (1 - x 0)) (x 3 / (1 - x 0))

/-- The sign attached to the two copies of the truncated simplex. -/
def truncSign (b : Bool) : ℝ := if b then -1 else 1

/-- The folding map of the doubled truncated simplex to `ℝ³`: the two copies go to the two sides
of the horizontal plane. -/
noncomputable def truncMap (x : Fin 4 → ℝ) (b : Bool) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![truncU x 1, truncU x 2, truncSign b * truncZ x]

theorem truncSign_eq (b : Bool) : truncSign b = 1 ∨ truncSign b = -1 := by
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem truncSign_inj {b b' : Bool} (h : truncSign b = truncSign b') : b = b' := by
  cases b <;> cases b' <;> simp [truncSign] at h ⊢ <;> linarith

theorem truncMap_eq_iff {x y : Fin 4 → ℝ} {b b' : Bool} :
    truncMap x b = truncMap y b' ↔ truncU x 1 = truncU y 1 ∧ truncU x 2 = truncU y 2 ∧
      truncSign b * truncZ x = truncSign b' * truncZ y := by
  constructor
  · intro h
    exact ⟨congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h,
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h,
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h⟩
  · rintro ⟨h1, h2, h3⟩
    unfold truncMap
    rw [h1, h2, h3]

/-- Coordinates of a point of the truncated simplex: the barycentric coordinates are
nonnegative of sum one and the first one is at most `2 / 3`. -/
theorem truncatedSimplex_coords {x : Fin 4 → ℝ} (hx : x ∈ truncatedSimplex) :
    0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ 0 ≤ x 3 ∧ x 0 + x 1 + x 2 + x 3 = 1 ∧ x 0 ≤ 2 / 3 := by
  have h := hx.1.2
  rw [Fin.sum_univ_four] at h
  exact ⟨hx.1.1 0, hx.1.1 1, hx.1.1 2, hx.1.1 3, h, hx.2⟩

/-- The algebra behind the injectivity of the folding map, in the coordinates `t = x 0` and
`w i = x i / (1 - x 0)`. -/
theorem trunc_core_inj {t t' a b c a' b' c' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t')
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ha' : 0 ≤ a') (hb' : 0 ≤ b') (hc' : 0 ≤ c')
    (hs : a + b + c = 1) (hs' : a' + b' + c' = 1)
    (h1 : (1 + t) * (a - 1 / 3) = (1 + t') * (a' - 1 / 3))
    (h2 : (1 + t) * (b - 1 / 3) = (1 + t') * (b' - 1 / 3))
    (hz : t * minThree a b c = t' * minThree a' b' c') :
    t = t' ∧ a = a' ∧ b = b' ∧ c = c' := by
  have h3 : (1 + t) * (c - 1 / 3) = (1 + t') * (c' - 1 / 3) := by
    have e : c = 1 - a - b := by linarith
    have e' : c' = 1 - a' - b' := by linarith
    rw [e, e']
    linear_combination -h1 - h2
  have hp : (0 : ℝ) < 1 + t := by linarith
  have hp' : (0 : ℝ) < 1 + t' := by linarith
  set m := minThree a b c with hm
  set m' := minThree a' b' c' with hm'
  have hm0 : 0 ≤ m := le_minThree ha hb hc
  have hm0' : 0 ≤ m' := le_minThree ha' hb' hc'
  have hle : (1 + t) * (m - 1 / 3) ≤ (1 + t') * (m' - 1 / 3) := by
    rcases minThree_eq a' b' c' with e | e | e
    · rw [← hm'] at e
      rw [e, ← h1]
      have := minThree_le_left a b c
      nlinarith
    · rw [← hm'] at e
      rw [e, ← h2]
      have := minThree_le_mid a b c
      nlinarith
    · rw [← hm'] at e
      rw [e, ← h3]
      have := minThree_le_right a b c
      nlinarith
  have hge : (1 + t') * (m' - 1 / 3) ≤ (1 + t) * (m - 1 / 3) := by
    rcases minThree_eq a b c with e | e | e
    · rw [← hm] at e
      rw [e, h1]
      have := minThree_le_left a' b' c'
      nlinarith
    · rw [← hm] at e
      rw [e, h2]
      have := minThree_le_mid a' b' c'
      nlinarith
    · rw [← hm] at e
      rw [e, h3]
      have := minThree_le_right a' b' c'
      nlinarith
  have hH : (1 + t) * (m - 1 / 3) = (1 + t') * (m' - 1 / 3) := le_antisymm hle hge
  have key : (t - t') * (3 * m + t') = 0 := by
    linear_combination (3 * (1 + t')) * hz - 3 * t' * hH
  have htt : t = t' := by
    rcases mul_eq_zero.1 key with h | h
    · linarith
    · have hm1 : m = 0 := by linarith
      have ht1 : t' = 0 := by linarith
      rw [hm1, ht1] at hH
      nlinarith
  subst htt
  refine ⟨rfl, ?_, ?_, ?_⟩
  · have := mul_left_cancel₀ hp.ne' h1
    linarith
  · have := mul_left_cancel₀ hp.ne' h2
    linarith
  · have := mul_left_cancel₀ hp.ne' h3
    linarith


/-- The double pyramid over a triangle onto which the folding map carries the doubled truncated
simplex. -/
def bipyramid : Set (EuclideanSpace ℝ (Fin 3)) :=
  {v | (-(9 / 5) * v 0 + 3 / 2 * v 2 ≤ 1 ∧ -(9 / 5) * v 0 - 3 / 2 * v 2 ≤ 1) ∧
    (-(9 / 5) * v 1 + 3 / 2 * v 2 ≤ 1 ∧ -(9 / 5) * v 1 - 3 / 2 * v 2 ≤ 1) ∧
    (9 / 5 * (v 0 + v 1) + 3 / 2 * v 2 ≤ 1 ∧ 9 / 5 * (v 0 + v 1) - 3 / 2 * v 2 ≤ 1)}

theorem convex_bipyramid : Convex ℝ bipyramid := by
  rintro y ⟨⟨y1, y2⟩, ⟨y3, y4⟩, y5, y6⟩ z ⟨⟨z1, z2⟩, ⟨z3, z4⟩, z5, z6⟩ a b ha hb hab
  simp only [bipyramid, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left y1 ha, mul_le_mul_of_nonneg_left z1 hb]
  · nlinarith [mul_le_mul_of_nonneg_left y2 ha, mul_le_mul_of_nonneg_left z2 hb]
  · nlinarith [mul_le_mul_of_nonneg_left y3 ha, mul_le_mul_of_nonneg_left z3 hb]
  · nlinarith [mul_le_mul_of_nonneg_left y4 ha, mul_le_mul_of_nonneg_left z4 hb]
  · nlinarith [mul_le_mul_of_nonneg_left y5 ha, mul_le_mul_of_nonneg_left z5 hb]
  · nlinarith [mul_le_mul_of_nonneg_left y6 ha, mul_le_mul_of_nonneg_left z6 hb]

theorem isClosed_bipyramid : IsClosed bipyramid := by
  have c : ∀ i : Fin 3, Continuous fun v : EuclideanSpace ℝ (Fin 3) => v i :=
    fun i => PiLp.continuous_apply 2 _ i
  have c0 := c 0
  have c1 := c 1
  have c2 := c 2
  refine IsClosed.and (IsClosed.and ?_ ?_) (IsClosed.and (IsClosed.and ?_ ?_) (IsClosed.and ?_ ?_))
  all_goals exact isClosed_le (by fun_prop) continuous_const

theorem isBounded_bipyramid : Bornology.IsBounded bipyramid := by
  refine (isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 3))).2 ⟨3, ?_⟩
  rintro v ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
  rw [mem_closedBall_zero_iff]
  have hn : ‖v‖ ^ 2 ≤ 3 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    nlinarith
  exact abs_le_of_sq_le_sq' hn (by norm_num) |>.2

/-- The open double pyramid, cut out by the strict inequalities. -/
def openBipyramid : Set (EuclideanSpace ℝ (Fin 3)) :=
  {v | (-(9 / 5) * v 0 + 3 / 2 * v 2 < 1 ∧ -(9 / 5) * v 0 - 3 / 2 * v 2 < 1) ∧
    (-(9 / 5) * v 1 + 3 / 2 * v 2 < 1 ∧ -(9 / 5) * v 1 - 3 / 2 * v 2 < 1) ∧
    (9 / 5 * (v 0 + v 1) + 3 / 2 * v 2 < 1 ∧ 9 / 5 * (v 0 + v 1) - 3 / 2 * v 2 < 1)}

theorem isOpen_openBipyramid : IsOpen openBipyramid := by
  have c : ∀ i : Fin 3, Continuous fun v : EuclideanSpace ℝ (Fin 3) => v i :=
    fun i => PiLp.continuous_apply 2 _ i
  have c0 := c 0
  have c1 := c 1
  have c2 := c 2
  refine IsOpen.and (IsOpen.and ?_ ?_) (IsOpen.and (IsOpen.and ?_ ?_) (IsOpen.and ?_ ?_))
  all_goals exact isOpen_lt (by fun_prop) continuous_const

/-- The interior of the double pyramid is cut out by the strict inequalities. -/
theorem interior_bipyramid : interior bipyramid = openBipyramid := by
  refine Subset.antisymm (fun v hv => ?_) (interior_maximal ?_ isOpen_openBipyramid)
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hv)
    have hmem : ∀ (i : Fin 3) (c : ℝ), |c| < ε → v + EuclideanSpace.single i c ∈ bipyramid := by
      intro i c hc
      refine hball ?_
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, EuclideanSpace.single, PiLp.norm_single]
      simpa using hc
    have hε2 : |ε / 2| < ε := by rw [abs_of_pos (by positivity)]; linarith
    have hε2' : |-(ε / 2)| < ε := by rw [abs_neg]; exact hε2
    obtain ⟨⟨a1, a2⟩, -, -⟩ := hmem 0 (-(ε / 2)) hε2'
    obtain ⟨-, ⟨b1, b2⟩, -⟩ := hmem 1 (-(ε / 2)) hε2'
    obtain ⟨-, -, c1, c2⟩ := hmem 0 (ε / 2) hε2
    simp only [PiLp.add_apply, EuclideanSpace.single, PiLp.single_apply, if_true,
      show ((2 : Fin 3) = 0) = False from by simp, show ((1 : Fin 3) = 0) = False from by simp,
      show ((2 : Fin 3) = 1) = False from by simp, if_false, add_zero] at a1 a2 b1 b2 c1 c2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro v ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
    exact ⟨⟨h1.le, h2.le⟩, ⟨h3.le, h4.le⟩, h5.le, h6.le⟩

theorem interior_bipyramid_nonempty : (interior bipyramid).Nonempty := by
  rw [interior_bipyramid]
  exact ⟨0, by simp [openBipyramid]⟩

/-- The rescaled coordinates of a point of the truncated simplex are nonnegative of sum one. -/
theorem truncatedSimplex_div {x : Fin 4 → ℝ} (hx : x ∈ truncatedSimplex) :
    0 ≤ x 1 / (1 - x 0) ∧ 0 ≤ x 2 / (1 - x 0) ∧ 0 ≤ x 3 / (1 - x 0) ∧
      x 1 / (1 - x 0) + x 2 / (1 - x 0) + x 3 / (1 - x 0) = 1 := by
  obtain ⟨h0, h1, h2, h3, hs, ht⟩ := truncatedSimplex_coords hx
  have hp : 0 < 1 - x 0 := by linarith
  refine ⟨div_nonneg h1 hp.le, div_nonneg h2 hp.le, div_nonneg h3 hp.le, ?_⟩
  rw [← add_div, ← add_div, div_eq_one_iff_eq hp.ne']
  linarith

theorem truncZ_nonneg {x : Fin 4 → ℝ} (hx : x ∈ truncatedSimplex) : 0 ≤ truncZ x := by
  obtain ⟨h0, -⟩ := truncatedSimplex_coords hx
  obtain ⟨w1, w2, w3, -⟩ := truncatedSimplex_div hx
  exact mul_nonneg (mul_nonneg (by norm_num) h0) (le_minThree w1 w2 w3)

/-- The height vanishes exactly on the faces of the simplex. -/
theorem truncZ_eq_zero_iff {x : Fin 4 → ℝ} (hx : x ∈ truncatedSimplex) :
    truncZ x = 0 ↔ ∃ a, x a = 0 := by
  obtain ⟨h0, h1, h2, h3, hs, ht⟩ := truncatedSimplex_coords hx
  obtain ⟨w1, w2, w3, -⟩ := truncatedSimplex_div hx
  have hp : 0 < 1 - x 0 := by linarith
  have hm := le_minThree w1 w2 w3
  unfold truncZ
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · exact ⟨0, by linarith⟩
    · rcases minThree_eq (x 1 / (1 - x 0)) (x 2 / (1 - x 0)) (x 3 / (1 - x 0)) with e | e | e
      · exact ⟨1, (div_eq_zero_iff.1 (e.symm.trans h)).resolve_right hp.ne'⟩
      · exact ⟨2, (div_eq_zero_iff.1 (e.symm.trans h)).resolve_right hp.ne'⟩
      · exact ⟨3, (div_eq_zero_iff.1 (e.symm.trans h)).resolve_right hp.ne'⟩
  · rintro ⟨a, ha⟩
    have key : x 0 = 0 ∨
        minThree (x 1 / (1 - x 0)) (x 2 / (1 - x 0)) (x 3 / (1 - x 0)) ≤ 0 := by
      fin_cases a
      · exact Or.inl ha
      · exact Or.inr ((minThree_le_left _ _ _).trans (by rw [show x 1 = 0 from ha, zero_div]))
      · exact Or.inr ((minThree_le_mid _ _ _).trans (by rw [show x 2 = 0 from ha, zero_div]))
      · exact Or.inr ((minThree_le_right _ _ _).trans (by rw [show x 3 = 0 from ha, zero_div]))
    rcases key with e | e
    · rw [e, mul_zero, zero_mul]
    · rw [le_antisymm e hm, mul_zero]

/-- The inequalities placing the image of the folding map in the double pyramid. -/
theorem trunc_core_le {t w m : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 2 / 3) (hm : 0 ≤ m) (hmw : m ≤ w) :
    -(9 / 5) * ((1 + t) * (w - 1 / 3)) + 3 / 2 * (3 * t * m) ≤ 1 ∧
      -(9 / 5) * ((1 + t) * (w - 1 / 3)) - 3 / 2 * (3 * t * m) ≤ 1 := by
  constructor
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + t) (sub_nonneg.2 hmw),
      mul_nonneg hm (by linarith : (0 : ℝ) ≤ 2 / 3 - t)]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + t) (hm.trans hmw), mul_nonneg ht hm]

theorem truncMap_mem_bipyramid {x : Fin 4 → ℝ} (hx : x ∈ truncatedSimplex) (b : Bool) :
    truncMap x b ∈ bipyramid := by
  obtain ⟨h0, -, -, -, -, ht⟩ := truncatedSimplex_coords hx
  obtain ⟨w1, w2, w3, ws⟩ := truncatedSimplex_div hx
  have hm := le_minThree w1 w2 w3
  obtain ⟨a1, a2⟩ := trunc_core_le h0 ht hm (minThree_le_left _ _ _)
  obtain ⟨b1, b2⟩ := trunc_core_le h0 ht hm (minThree_le_mid _ _ _)
  obtain ⟨c1, c2⟩ := trunc_core_le h0 ht hm (minThree_le_right _ _ _)
  have hU : truncU x 1 + truncU x 2 = -((1 + x 0) * (x 3 / (1 - x 0) - 1 / 3)) := by
    unfold truncU
    linear_combination (1 + x 0) * ws
  show (-(9 / 5) * truncU x 1 + 3 / 2 * (truncSign b * truncZ x) ≤ 1 ∧
      -(9 / 5) * truncU x 1 - 3 / 2 * (truncSign b * truncZ x) ≤ 1) ∧
    (-(9 / 5) * truncU x 2 + 3 / 2 * (truncSign b * truncZ x) ≤ 1 ∧
      -(9 / 5) * truncU x 2 - 3 / 2 * (truncSign b * truncZ x) ≤ 1) ∧
    (9 / 5 * (truncU x 1 + truncU x 2) + 3 / 2 * (truncSign b * truncZ x) ≤ 1 ∧
      9 / 5 * (truncU x 1 + truncU x 2) - 3 / 2 * (truncSign b * truncZ x) ≤ 1)
  rw [hU]
  unfold truncU truncZ
  rcases truncSign_eq b with e | e <;> rw [e] <;>
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The strict inequalities placing the image of a point below the cut in the open double
pyramid. -/
theorem trunc_core_lt {t w m : ℝ} (ht : 0 ≤ t) (ht' : t < 2 / 3) (hm : 0 ≤ m) (hmw : m ≤ w) :
    -(9 / 5) * ((1 + t) * (w - 1 / 3)) + 3 / 2 * (3 * t * m) < 1 ∧
      -(9 / 5) * ((1 + t) * (w - 1 / 3)) - 3 / 2 * (3 * t * m) < 1 := by
  constructor
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + t) (sub_nonneg.2 hmw),
      mul_nonneg hm (by linarith : (0 : ℝ) ≤ 2 / 3 - t)]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + t) (hm.trans hmw), mul_nonneg ht hm]

/-- The folding map sends a point of the doubled truncated simplex into the interior of the
double pyramid exactly when the point does not lie on the cut `x 0 = 2 / 3`. -/
theorem truncMap_mem_interior_bipyramid_iff {x : Fin 4 → ℝ} (hx : x ∈ truncatedSimplex)
    (b : Bool) : truncMap x b ∈ interior bipyramid ↔ x 0 < 2 / 3 := by
  obtain ⟨h0, -, -, -, -, ht⟩ := truncatedSimplex_coords hx
  obtain ⟨w1, w2, w3, ws⟩ := truncatedSimplex_div hx
  have hm := le_minThree w1 w2 w3
  have hU : truncU x 1 + truncU x 2 = -((1 + x 0) * (x 3 / (1 - x 0) - 1 / 3)) := by
    unfold truncU
    linear_combination (1 + x 0) * ws
  rw [interior_bipyramid]
  show ((-(9 / 5) * truncU x 1 + 3 / 2 * (truncSign b * truncZ x) < 1 ∧
      -(9 / 5) * truncU x 1 - 3 / 2 * (truncSign b * truncZ x) < 1) ∧
    (-(9 / 5) * truncU x 2 + 3 / 2 * (truncSign b * truncZ x) < 1 ∧
      -(9 / 5) * truncU x 2 - 3 / 2 * (truncSign b * truncZ x) < 1) ∧
    (9 / 5 * (truncU x 1 + truncU x 2) + 3 / 2 * (truncSign b * truncZ x) < 1 ∧
      9 / 5 * (truncU x 1 + truncU x 2) - 3 / 2 * (truncSign b * truncZ x) < 1)) ↔ x 0 < 2 / 3
  rw [hU]
  unfold truncU truncZ
  constructor
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c1, c2⟩
    by_contra hlt
    have e : x 0 = 2 / 3 := le_antisymm ht (not_lt.1 hlt)
    rw [e] at a1 a2 b1 b2 c1 c2
    rcases minThree_eq (x 1 / (1 - 2 / 3)) (x 2 / (1 - 2 / 3)) (x 3 / (1 - 2 / 3)) with e' | e' | e'
      <;> rw [e'] at a1 a2 b1 b2 c1 c2 <;> rcases truncSign_eq b with s | s <;>
      rw [s] at a1 a2 b1 b2 c1 c2 <;> linarith
  · intro hlt
    obtain ⟨a1, a2⟩ := trunc_core_lt h0 hlt hm (minThree_le_left _ _ _)
    obtain ⟨b1, b2⟩ := trunc_core_lt h0 hlt hm (minThree_le_mid _ _ _)
    obtain ⟨c1, c2⟩ := trunc_core_lt h0 hlt hm (minThree_le_right _ _ _)
    rcases truncSign_eq b with e | e <;> rw [e] <;>
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- Two points of the doubled truncated simplex have the same image under the folding map
exactly when they are the same point of the simplex, in the same copy or on a face. -/
theorem truncMap_eq_truncMap_iff {x y : Fin 4 → ℝ} (hx : x ∈ truncatedSimplex)
    (hy : y ∈ truncatedSimplex) (b b' : Bool) :
    truncMap x b = truncMap y b' ↔ x = y ∧ (b = b' ∨ ∃ a, x a = 0) := by
  rw [truncMap_eq_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hZx := truncZ_nonneg hx
    have hZy := truncZ_nonneg hy
    have hZ : truncZ x = truncZ y ∧ (b = b' ∨ truncZ x = 0) := by
      rcases truncSign_eq b with e | e <;> rcases truncSign_eq b' with e' | e' <;>
        rw [e, e'] at h3
      · exact ⟨by linarith, Or.inl (truncSign_inj (e.trans e'.symm))⟩
      · have : truncZ x = 0 := by linarith
        exact ⟨by linarith, Or.inr this⟩
      · have : truncZ x = 0 := by linarith
        exact ⟨by linarith, Or.inr this⟩
      · exact ⟨by linarith, Or.inl (truncSign_inj (e.trans e'.symm))⟩
    obtain ⟨x0, -, -, -, -, xt⟩ := truncatedSimplex_coords hx
    obtain ⟨y0, -, -, -, -, yt⟩ := truncatedSimplex_coords hy
    obtain ⟨wx1, wx2, wx3, wxs⟩ := truncatedSimplex_div hx
    obtain ⟨wy1, wy2, wy3, wys⟩ := truncatedSimplex_div hy
    have hyp : 0 < 1 - y 0 := by linarith
    have hz : x 0 * minThree (x 1 / (1 - x 0)) (x 2 / (1 - x 0)) (x 3 / (1 - x 0)) =
        y 0 * minThree (y 1 / (1 - y 0)) (y 2 / (1 - y 0)) (y 3 / (1 - y 0)) := by
      have := hZ.1
      unfold truncZ at this
      linarith
    obtain ⟨e0, e1, e2, e3⟩ := trunc_core_inj x0 y0 wx1 wx2 wx3 wy1 wy2 wy3 wxs wys h1 h2 hz
    rw [e0] at e1 e2 e3
    refine ⟨funext fun a => ?_, hZ.2.imp_right (truncZ_eq_zero_iff hx).1⟩
    fin_cases a
    · exact e0
    · exact (div_left_inj' hyp.ne').1 e1
    · exact (div_left_inj' hyp.ne').1 e2
    · exact (div_left_inj' hyp.ne').1 e3
  · rintro ⟨rfl, h | h⟩
    · rw [h]
      exact ⟨rfl, rfl, rfl⟩
    · rw [(truncZ_eq_zero_iff hx).2 h, mul_zero, mul_zero]
      exact ⟨rfl, rfl, rfl⟩

/-- The algebra behind the surjectivity of the folding map onto the double pyramid: the
parameter `t` is found by the intermediate value theorem. -/
theorem trunc_core_surj {u1 u2 z : ℝ} (hz : 0 ≤ z) (h1 : -(9 / 5) * u1 + 3 / 2 * z ≤ 1)
    (h2 : -(9 / 5) * u2 + 3 / 2 * z ≤ 1) (h3 : 9 / 5 * (u1 + u2) + 3 / 2 * z ≤ 1) :
    ∃ t a b c : ℝ, 0 ≤ t ∧ t ≤ 2 / 3 ∧ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
      (1 + t) * (a - 1 / 3) = u1 ∧ (1 + t) * (b - 1 / 3) = u2 ∧ 3 * t * minThree a b c = z := by
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = minThree u1 u2 (-u1 - u2) := ⟨_, rfl⟩
  have m1 : μ ≤ u1 := hμ ▸ minThree_le_left _ _ _
  have m2 : μ ≤ u2 := hμ ▸ minThree_le_mid _ _ _
  have m3 : μ ≤ -u1 - u2 := hμ ▸ minThree_le_right _ _ _
  have hμ0 : μ ≤ 0 := by linarith
  have hμz : -(9 / 5) * μ + 3 / 2 * z ≤ 1 := by
    rcases minThree_eq u1 u2 (-u1 - u2) with e | e | e <;> rw [← hμ] at e <;> rw [e] <;> linarith
  obtain ⟨t₀, ht₀0, ht₀μ, ht₀f, ht₀le⟩ : ∃ t₀ : ℝ, 0 ≤ t₀ ∧ 0 ≤ 1 + t₀ + 3 * μ ∧
      t₀ * (1 + t₀ + 3 * μ) - z * (1 + t₀) ≤ 0 ∧ t₀ ≤ 2 / 3 := by
    by_cases hc : 0 ≤ 1 + 3 * μ
    · exact ⟨0, le_rfl, by linarith, by nlinarith, by norm_num⟩
    · push Not at hc
      refine ⟨-(1 + 3 * μ), by linarith, by linarith, ?_, by linarith⟩
      nlinarith [mul_nonneg hz (neg_nonneg.2 hμ0)]
  have hcont : ContinuousOn (fun t : ℝ => t * (1 + t + 3 * μ) - z * (1 + t)) (Icc t₀ (2 / 3)) :=
    Continuous.continuousOn (by fun_prop)
  have hf1 : (0 : ℝ) ≤ 2 / 3 * (1 + 2 / 3 + 3 * μ) - z * (1 + 2 / 3) := by linarith
  obtain ⟨t, ⟨htl, htr⟩, hft⟩ := intermediate_value_Icc ht₀le hcont ⟨ht₀f, hf1⟩
  have hft' : t * (1 + t + 3 * μ) - z * (1 + t) = 0 := hft
  have ht0 : 0 ≤ t := ht₀0.trans htl
  have hp : 0 < 1 + t := by linarith
  have htμ : 0 ≤ 1 + t + 3 * μ := by linarith
  have hlow : ∀ u : ℝ, μ ≤ u → 0 ≤ 1 / 3 + u / (1 + t) := by
    intro u hu
    have : -(1 / 3) ≤ u / (1 + t) := by
      rw [le_div_iff₀ hp]
      linarith
    linarith
  refine ⟨t, 1 / 3 + u1 / (1 + t), 1 / 3 + u2 / (1 + t), 1 / 3 + (-u1 - u2) / (1 + t), ht0, htr,
    hlow _ m1, hlow _ m2, hlow _ m3, ?_, ?_, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring
  · have hmin : minThree (1 / 3 + u1 / (1 + t)) (1 / 3 + u2 / (1 + t))
        (1 / 3 + (-u1 - u2) / (1 + t)) = 1 / 3 + μ / (1 + t) := by
      apply le_antisymm
      · rcases minThree_eq u1 u2 (-u1 - u2) with e | e | e <;> rw [← hμ] at e <;> rw [e]
        · exact minThree_le_left _ _ _
        · exact minThree_le_mid _ _ _
        · exact minThree_le_right _ _ _
      · refine le_minThree ?_ ?_ ?_ <;> gcongr
    rw [hmin]
    field_simp
    linarith


/-- The folding map carries the doubled truncated simplex onto the double pyramid. -/
theorem exists_truncMap_eq {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ bipyramid) :
    ∃ x ∈ truncatedSimplex, ∃ b, truncMap x b = v := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := hv
  have hz : (0 : ℝ) ≤ |v 2| := abs_nonneg _
  obtain ⟨t, a, b, c, ht0, ht, ha, hb, hc, hs, e1, e2, e3⟩ :=
    trunc_core_surj (u1 := v 0) (u2 := v 1) hz
      (by rcases abs_cases (v 2) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith)
      (by rcases abs_cases (v 2) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith)
      (by rcases abs_cases (v 2) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith)
  have hp : (1 : ℝ) - t ≠ 0 := by linarith
  have hp' : (0 : ℝ) ≤ 1 - t := by linarith
  refine ⟨![t, (1 - t) * a, (1 - t) * b, (1 - t) * c], ⟨⟨fun i => ?_, ?_⟩, ht⟩,
    decide (v 2 < 0), ?_⟩
  · fin_cases i
    · exact ht0
    · exact mul_nonneg hp' ha
    · exact mul_nonneg hp' hb
    · exact mul_nonneg hp' hc
  · rw [Fin.sum_univ_four]
    show t + (1 - t) * a + (1 - t) * b + (1 - t) * c = 1
    linear_combination (1 - t) * hs
  · ext i
    fin_cases i
    · show (1 + t) * ((1 - t) * a / (1 - t) - 1 / 3) = v 0
      rw [mul_div_cancel_left₀ _ hp, e1]
    · show (1 + t) * ((1 - t) * b / (1 - t) - 1 / 3) = v 1
      rw [mul_div_cancel_left₀ _ hp, e2]
    · show truncSign (decide (v 2 < 0)) * (3 * t * minThree ((1 - t) * a / (1 - t))
        ((1 - t) * b / (1 - t)) ((1 - t) * c / (1 - t))) = v 2
      rw [mul_div_cancel_left₀ _ hp, mul_div_cancel_left₀ _ hp, mul_div_cancel_left₀ _ hp, e3]
      by_cases hneg : v 2 < 0
      · simp only [truncSign, hneg, decide_true, if_true]
        rw [abs_of_neg hneg]
        ring
      · simp only [truncSign, hneg, decide_false, Bool.false_eq_true, if_false]
        rw [abs_of_nonneg (not_lt.1 hneg), one_mul]

theorem continuous_truncMap (b : Bool) :
    Continuous fun x : truncatedSimplex => truncMap x.1 b := by
  have hc : ∀ i : Fin 4, Continuous fun x : truncatedSimplex => x.1 i :=
    fun i => (continuous_apply i).comp continuous_subtype_val
  have hd : ∀ i : Fin 4, Continuous fun x : truncatedSimplex => x.1 i / (1 - x.1 0) :=
    fun i => (hc i).div (continuous_const.sub (hc 0)) fun x => by
      have := x.2.2
      exact ne_of_gt (by linarith)
  have hU : ∀ i : Fin 4, Continuous fun x : truncatedSimplex => truncU x.1 i :=
    fun i => (continuous_const.add (hc 0)).mul ((hd i).sub continuous_const)
  have hZ : Continuous fun x : truncatedSimplex => truncZ x.1 :=
    (continuous_const.mul (hc 0)).mul (continuous_minThree (hd 1) (hd 2) (hd 3))
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact hU 1
  · exact hU 2
  · exact continuous_const.mul hZ

/-- The double of the truncated 3-simplex along its four faces is a closed 3-ball whose boundary
sphere consists of the two triangles left by the cut: there is a map from two copies of the
truncated simplex onto the closed unit ball of `ℝ³`, continuous on each copy, which identifies
exactly the two copies of each point lying on a face of the simplex, and which sends exactly the
points of the cut `x 0 = 2 / 3` to the unit sphere. -/
theorem exists_map_truncated_double :
    ∃ Φ : truncatedSimplex → Bool → EuclideanSpace ℝ (Fin 3),
      (∀ b, Continuous fun x => Φ x b) ∧
      (∀ v, v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔ ∃ x b, Φ x b = v) ∧
      (∀ x y b b', Φ x b = Φ y b' ↔ x = y ∧ (b = b' ∨ ∃ a, x.1 a = 0)) ∧
      ∀ x b, ‖Φ x b‖ = 1 ↔ x.1 0 = 2 / 3 := by
  obtain ⟨h, -, hcl, hfr⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    convex_bipyramid interior_bipyramid_nonempty isBounded_bipyramid
  rw [isClosed_bipyramid.closure_eq] at hcl
  refine ⟨fun x b => h (truncMap x.1 b), fun b => h.continuous.comp (continuous_truncMap b),
    fun v => ?_, fun x y b b' => ?_, fun x b => ?_⟩
  · rw [← hcl]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨x, hx, b, rfl⟩ := exists_truncMap_eq hp
      exact ⟨⟨x, hx⟩, b, rfl⟩
    · rintro ⟨x, b, rfl⟩
      exact ⟨truncMap x.1 b, truncMap_mem_bipyramid x.2 b, rfl⟩
  · rw [h.injective.eq_iff, truncMap_eq_truncMap_iff x.2 y.2, Subtype.ext_iff]
  · rw [← mem_sphere_zero_iff_norm, ← hfr, h.injective.mem_set_image, frontier,
      isClosed_bipyramid.closure_eq, mem_sdiff, truncMap_mem_interior_bipyramid_iff x.2 b,
      not_lt]
    exact ⟨fun hh => le_antisymm x.2.2 hh.2, fun hh => ⟨truncMap_mem_bipyramid x.2 b, hh.ge⟩⟩

end SimplexBall
