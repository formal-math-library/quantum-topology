/-
Barycentric coordinates on the closed unit disc.
-/
import Canon.Lemmas.Surface.IdealTriangulation
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# The closed triangle as the closed disc

The closed triangle of barycentric coordinates is read in the closed unit disc of the plane by
radial rescaling, the vertices going to the cube roots of unity.

## Main definitions

* `Surface.TriangleDisc.corner i`: the place of the vertex `i` on the unit circle.
* `Surface.TriangleDisc.coord z i`: the barycentric coordinate `i` of the point `z`.
* `Surface.TriangleDisc.sideArc k t`: the point of the circle at the parameter `t` of the side `k`,
  the segment from the vertex `k` to the vertex `k + 1`.
-/

open Set Metric Topology

namespace Surface.TriangleDisc

/-- The vertex `i` of the equilateral triangle inscribed in the unit circle. -/
noncomputable def corner : Fin 3 → ℂ :=
  ![1, ⟨-1 / 2, Real.sqrt 3 / 2⟩, ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩]

/-- The affine function which is `1` at the vertex `i` and `0` at the two other vertices. -/
noncomputable def bary (z : ℂ) (i : Fin 3) : ℝ :=
  (1 + 2 * (z.re * (corner i).re + z.im * (corner i).im)) / 3

/-- The three affine coordinates have sum `1`. -/
theorem bary_sum (z : ℂ) : bary z 0 + bary z 1 + bary z 2 = 1 := by
  simp [bary, corner]
  ring

/-- The affine coordinates of a corner. -/
theorem bary_corner (i j : Fin 3) : bary (corner i) j = if i = j then 1 else 0 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;> simp [bary, corner] <;> nlinarith

/-- A point is determined by its affine coordinates. -/
theorem eq_sum_bary (z : ℂ) :
    z = bary z 0 * corner 0 + bary z 1 * corner 1 + bary z 2 * corner 2 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;>
    simp [bary, corner, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] <;>
    ring_nf
  rw [pow_two, h3]
  ring

/-- The affine coordinates of a combination of the corners with coefficients of sum `1`. -/
theorem bary_sum_corner {x : Fin 3 → ℝ} (hx : x 0 + x 1 + x 2 = 1) :
    bary (x 0 * corner 0 + x 1 * corner 1 + x 2 * corner 2) = x := by
  funext i
  have h := fun j => bary_corner j i
  have e : bary (x 0 * corner 0 + x 1 * corner 1 + x 2 * corner 2) i =
      x 0 * bary (corner 0) i + x 1 * bary (corner 1) i + x 2 * bary (corner 2) i := by
    simp only [bary, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    linear_combination (-(1 : ℝ) / 3) * hx
  rw [e, h, h, h]
  fin_cases i <;> simp

/-- The affine coordinates are continuous. -/
theorem continuous_bary (i : Fin 3) : Continuous fun z => bary z i := by
  unfold bary
  fun_prop

/-- A corner lies on the unit circle. -/
theorem norm_corner (i : Fin 3) : ‖corner i‖ = 1 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [Complex.norm_def, Real.sqrt_eq_one]
  fin_cases i <;> simp [corner, Complex.normSq_apply] <;> nlinarith

/-- The closed equilateral triangle inscribed in the unit circle. -/
def triangle : Set ℂ :=
  {z | ∀ i, 0 ≤ bary z i}

/-- The triangle is convex. -/
theorem convex_triangle : Convex ℝ triangle := by
  intro z hz w hw a b ha hb hab i
  have e : bary (a • z + b • w) i = a * bary z i + b * bary w i := by
    simp only [bary, Complex.real_smul, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul]
    linear_combination (-(1 : ℝ) / 3) * hab
  rw [e]
  exact add_nonneg (mul_nonneg ha (hz i)) (mul_nonneg hb (hw i))

/-- The interior of the triangle is where the three coordinates are positive. -/
theorem interior_triangle : interior triangle = {z | ∀ i, 0 < bary z i} := by
  refine Subset.antisymm (fun z hz i => lt_of_le_of_ne (interior_subset hz i) fun h0 => ?_)
    (interior_maximal (fun z hz i => (hz i).le) ?_)
  · have hc : Continuous fun t : ℝ => z - (t : ℂ) * corner i := by fun_prop
    have hev : ∀ᶠ t : ℝ in 𝓝 0, z - (t : ℂ) * corner i ∈ triangle :=
      hc.continuousAt.preimage_mem_nhds (by simpa using mem_interior_iff_mem_nhds.1 hz)
    obtain ⟨t, ht, htpos⟩ :=
      ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    have hn : (corner i).re * (corner i).re + (corner i).im * (corner i).im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, norm_corner, one_pow]
    have h := ht i
    simp only [bary, Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul] at h h0
    have h' : (0 : ℝ) < t := htpos
    nlinarith
  · simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_bary i)

/-- The triangle is closed. -/
theorem isClosed_triangle : IsClosed triangle := by
  simp only [triangle, ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_bary i)

/-- The triangle lies in the closed unit disc. -/
theorem triangle_subset : triangle ⊆ closedBall 0 1 := by
  intro z hz
  rw [mem_closedBall_zero_iff, eq_sum_bary z]
  refine (norm_add₃_le).trans ?_
  simp only [norm_mul, norm_corner, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hz _)]
  exact (bary_sum z).le

/-- The origin is inside the triangle. -/
theorem triangle_mem_nhds : triangle ∈ 𝓝 (0 : ℂ) :=
  mem_interior_iff_mem_nhds.1 (by
    rw [interior_triangle]
    intro i
    simp [bary])

/-- The radial homeomorphism of the plane which carries the closed disc onto the triangle. -/
noncomputable def rescale : ℂ ≃ₜ ℂ :=
  gaugeRescaleHomeomorph (closedBall 0 1) triangle (convex_closedBall 0 1)
    (closedBall_mem_nhds 0 one_pos) (NormedSpace.isVonNBounded_closedBall ℝ ℂ 1) convex_triangle
    triangle_mem_nhds ((NormedSpace.isVonNBounded_closedBall ℝ ℂ 1).subset triangle_subset)

/-- Radial rescaling carries the closed disc onto the triangle. -/
theorem rescale_mem_triangle_iff {z : ℂ} : rescale z ∈ triangle ↔ z ∈ closedBall (0 : ℂ) 1 := by
  have h : rescale '' closure (closedBall (0 : ℂ) 1) = closure triangle :=
    image_gaugeRescaleHomeomorph_closure ..
  rw [isClosed_closedBall.closure_eq, isClosed_triangle.closure_eq] at h
  rw [← h, rescale.injective.mem_set_image]

/-- Radial rescaling carries the open disc onto the interior of the triangle. -/
theorem rescale_mem_interior_iff {z : ℂ} :
    rescale z ∈ interior triangle ↔ z ∈ ball (0 : ℂ) 1 := by
  have h : rescale '' interior (closedBall (0 : ℂ) 1) = interior triangle :=
    image_gaugeRescaleHomeomorph_interior ..
  rw [interior_closedBall _ one_ne_zero] at h
  rw [← h, rescale.injective.mem_set_image]

/-- The barycentric coordinates of a point of the disc. -/
noncomputable def coord (z : ℂ) (i : Fin 3) : ℝ :=
  bary (rescale z) i

/-- The barycentric coordinates are continuous. -/
theorem continuous_coord : Continuous coord :=
  continuous_pi fun i => (continuous_bary i).comp rescale.continuous

/-- The barycentric coordinates have sum `1`. -/
theorem coord_sum (z : ℂ) : coord z 0 + coord z 1 + coord z 2 = 1 :=
  bary_sum _

/-- The barycentric coordinates are nonnegative exactly on the closed disc. -/
theorem forall_coord_nonneg_iff {z : ℂ} :
    (∀ i, 0 ≤ coord z i) ↔ z ∈ closedBall (0 : ℂ) 1 :=
  rescale_mem_triangle_iff

/-- The barycentric coordinates are positive exactly on the open disc. -/
theorem forall_coord_pos_iff {z : ℂ} : (∀ i, 0 < coord z i) ↔ z ∈ ball (0 : ℂ) 1 := by
  rw [← rescale_mem_interior_iff, interior_triangle]
  rfl

/-- A point is determined by its barycentric coordinates. -/
theorem coord_injective : Function.Injective coord := by
  intro z w h
  refine rescale.injective ?_
  rw [eq_sum_bary (rescale z), eq_sum_bary (rescale w)]
  simp only [show ∀ i, bary (rescale z) i = bary (rescale w) i from congrFun h]

/-- The point with given barycentric coordinates. -/
noncomputable def point (x : Fin 3 → ℝ) : ℂ :=
  rescale.symm (x 0 * corner 0 + x 1 * corner 1 + x 2 * corner 2)

/-- The point with given barycentric coordinates of sum `1` has these coordinates. -/
theorem coord_point {x : Fin 3 → ℝ} (hx : x 0 + x 1 + x 2 = 1) : coord (point x) = x := by
  funext i
  rw [coord, point, Homeomorph.apply_symm_apply, bary_sum_corner hx]

/-- The point with given coordinates depends continuously on them. -/
theorem continuous_point : Continuous point := by
  unfold point
  fun_prop

/-- Radial rescaling fixes the corners. -/
theorem rescale_corner (i : Fin 3) : rescale (corner i) = corner i := by
  have h1 : gauge (closedBall (0 : ℂ) 1) (corner i) = 1 :=
    (gauge_eq_one_iff_mem_frontier (convex_closedBall 0 1) (closedBall_mem_nhds 0 one_pos)).2
      (by rw [frontier_closedBall _ one_ne_zero]; simp [norm_corner])
  have h2 : gauge triangle (corner i) = 1 := by
    refine (gauge_eq_one_iff_mem_frontier convex_triangle triangle_mem_nhds).2 ⟨?_, ?_⟩
    · refine subset_closure fun j => ?_
      rw [bary_corner]
      split <;> norm_num
    · rw [interior_triangle]
      intro h
      have h' := h (i + 1)
      rw [bary_corner, if_neg (by fin_cases i <;> decide)] at h'
      exact lt_irrefl _ h'
  show gaugeRescale (closedBall (0 : ℂ) 1) triangle (corner i) = corner i
  rw [gaugeRescale_def, h1, h2, div_one, one_smul]

/-- The barycentric coordinates of a corner. -/
theorem coord_corner (i j : Fin 3) : coord (corner i) j = if i = j then 1 else 0 := by
  rw [coord, rescale_corner, bary_corner]

/-- A point of the closed disc with a coordinate `1` is that corner. -/
theorem eq_corner {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) {i : Fin 3} (hi : coord z i = 1) :
    z = corner i := by
  refine coord_injective (funext fun j => ?_)
  have hs := coord_sum z
  have hn := forall_coord_nonneg_iff.2 hz
  have h0 := hn 0
  have h1 := hn 1
  have h2 := hn 2
  rw [coord_corner]
  fin_cases i <;> fin_cases j <;> simp at hi ⊢ <;> linarith

/-- The coordinates of a point of the closed disc other than the corners form a point of the ideal
triangle. -/
theorem coord_mem_idealTriangle {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (hne : z ∉ range corner) : coord z ∈ idealTriangle :=
  ⟨⟨forall_coord_nonneg_iff.2 hz, by rw [Fin.sum_univ_three]; exact coord_sum z⟩,
    fun i hi => hne ⟨i, (eq_corner hz hi).symm⟩⟩

/-- The point of a point of the ideal triangle lies in the closed disc and is no corner. -/
theorem point_mem {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) :
    point x ∈ closedBall (0 : ℂ) 1 ∧ point x ∉ range corner := by
  have hs : x 0 + x 1 + x 2 = 1 := by rw [← Fin.sum_univ_three]; exact hx.1.2
  refine ⟨forall_coord_nonneg_iff.1 fun i => by rw [coord_point hs]; exact hx.1.1 i, ?_⟩
  rintro ⟨i, hi⟩
  have h := coord_corner i i
  rw [hi, coord_point hs, if_pos rfl] at h
  exact hx.2 i h

/-- The point of the circle at the parameter `t` of the side `k`, which runs from the corner `k`
at `0` to the corner `k + 1` at `1`. -/
noncomputable def sideArc (k : Fin 3) (t : ℝ) : ℂ :=
  point (sideAt k t)

/-- The coordinates on a side. -/
theorem coord_sideArc (k : Fin 3) (t : ℝ) : coord (sideArc k t) = sideAt k t := by
  refine coord_point ?_
  have h0 := sideAt_self k t
  have h1 := sideAt_add_one k t
  have h2 := sideAt_add_two k t
  fin_cases k <;> simp at h0 h1 h2 ⊢ <;> linarith

/-- The parametrisation of a side is continuous. -/
theorem continuous_sideArc (k : Fin 3) : Continuous (sideArc k) := by
  refine continuous_point.comp (continuous_pi fun i => ?_)
  unfold sideAt
  split_ifs <;> fun_prop

/-- The parametrisation of a side is injective. -/
theorem sideArc_injective (k : Fin 3) : Function.Injective (sideArc k) := fun t s h => by
  simpa [coord_sideArc, sideAt_add_one] using congrFun (congrArg coord h) (k + 1)

/-- A side begins at its first corner. -/
theorem sideArc_zero (k : Fin 3) : sideArc k 0 = corner k := by
  refine coord_injective (funext fun j => ?_)
  rw [coord_sideArc, coord_corner]
  fin_cases k <;> fin_cases j <;> simp [sideAt]

/-- A side ends at its second corner. -/
theorem sideArc_one (k : Fin 3) : sideArc k 1 = corner (k + 1) := by
  refine coord_injective (funext fun j => ?_)
  rw [coord_sideArc, coord_corner]
  fin_cases k <;> fin_cases j <;> simp [sideAt]

/-- A point of a closed side lies on the circle. -/
theorem sideArc_mem_sphere (k : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    sideArc k t ∈ sphere (0 : ℂ) 1 := by
  have hcb : sideArc k t ∈ closedBall (0 : ℂ) 1 := forall_coord_nonneg_iff.1 fun i => by
    rw [coord_sideArc]
    unfold sideAt
    split_ifs <;> linarith [ht.1, ht.2]
  refine mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hcb)
    (not_lt.1 fun h => ?_))
  have h' := forall_coord_pos_iff.2 (mem_ball_zero_iff.2 h) (k + 2)
  rw [coord_sideArc, sideAt_add_two] at h'
  exact lt_irrefl _ h'

/-- A point of an open side is no corner. -/
theorem sideArc_notMem_range_corner (k : Fin 3) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    sideArc k t ∉ range corner :=
  (point_mem (sideAt_mem k h0 h1)).2

/-- An interior point of a side lies on no other closed side. -/
theorem sideArc_eq_sideArc {k l : Fin 3} {t s : ℝ} (h0 : 0 < t) (h1 : t < 1)
    (h : sideArc k t = sideArc l s) : k = l ∧ t = s := by
  have hc := congrArg coord h
  rw [coord_sideArc, coord_sideArc] at hc
  have hkl : k = l := by
    have h2 := congrFun hc (l + 2)
    rw [sideAt_add_two] at h2
    unfold sideAt at h2
    by_contra hne
    have h3 : ¬ (l + 2 = k + 2) := fun e => hne (add_right_cancel e).symm
    rw [if_neg h3] at h2
    split_ifs at h2 <;> linarith
  subst hkl
  exact ⟨rfl, sideArc_injective k h⟩

/-- The circle is covered by the closed sides. -/
theorem exists_eq_sideArc {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    ∃ k, ∃ t ∈ Icc (0 : ℝ) 1, z = sideArc k t := by
  have hn := forall_coord_nonneg_iff.2 (sphere_subset_closedBall hz)
  obtain ⟨i, hi⟩ : ∃ i, coord z i = 0 := by
    by_contra h
    push Not at h
    have hb := forall_coord_pos_iff.1 fun i => lt_of_le_of_ne (hn i) (h i).symm
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hz] at hb
    exact lt_irrefl _ hb
  have hs := coord_sum z
  have e1 : ∀ i : Fin 3, i + 1 + 2 = i := by decide
  refine ⟨i + 1, coord z (i + 2), ⟨hn _, ?_⟩, coord_injective (funext fun j => ?_)⟩
  · have h0 := hn i
    have h1 := hn (i + 1)
    fin_cases i <;> simp at h0 h1 hi ⊢ <;> linarith
  · rw [coord_sideArc]
    unfold sideAt
    fin_cases i <;> fin_cases j <;> simp at hi ⊢ <;> linarith

end Surface.TriangleDisc
