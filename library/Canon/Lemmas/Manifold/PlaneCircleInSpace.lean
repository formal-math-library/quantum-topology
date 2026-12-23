import Canon.Lemmas.Manifold.ImmersionCriterion
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Horizontal unit circles and round spheres in space

Near each of its points a unit circle of the plane `z = 0` is straightened by a rotation about its
centre followed by the shear of its graph. Round spheres are smoothly embedded, with tangent planes
orthogonal to the radius.

## Main results

* `PlaneCircle.chart`, `PlaneCircle.contDiffOn_chart`, `PlaneCircle.mem_circle_iff_chart`.
* `PlaneCircle.isSmoothEmbedding_roundSphere`, `PlaneCircle.inner_mfderiv_roundSphere`.
-/

open Set Metric Function
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace PlaneCircle

/-- Euclidean three-space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The point with three given coordinates. -/
def point (a b c : ℝ) : E3 := WithLp.toLp 2 ![a, b, c]

@[simp] theorem point_zero (a b c : ℝ) : point a b c 0 = a := rfl
@[simp] theorem point_one (a b c : ℝ) : point a b c 1 = b := rfl
@[simp] theorem point_two (a b c : ℝ) : point a b c 2 = c := rfl

theorem ext_coord {x y : E3} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i
  fin_cases i <;> assumption

theorem contDiffOn_coord (i : Fin 3) (s : Set E3) : ContDiffOn ℝ ∞ (fun x : E3 => x i) s :=
  (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => ℝ) (i := i)).contDiffOn

theorem contDiffOn_point {a b c : E3 → ℝ} {s : Set E3} (ha : ContDiffOn ℝ ∞ a s)
    (hb : ContDiffOn ℝ ∞ b s) (hc : ContDiffOn ℝ ∞ c s) :
    ContDiffOn ℝ ∞ (fun x => point (a x) (b x) (c x)) s := by
  refine contDiffOn_euclidean.2 fun i => ?_
  fin_cases i <;> assumption

variable (a c s : ℝ)

/-- The coordinate along the radius in the direction `(c, s)`. -/
def radial (x : E3) : ℝ := c * (x 0 - a) + s * x 1

/-- The coordinate across the radius in the direction `(c, s)`. -/
def across (x : E3) : ℝ := c * x 1 - s * (x 0 - a)

theorem contDiffOn_radial (u : Set E3) : ContDiffOn ℝ ∞ (radial a c s) u :=
  (contDiffOn_const.mul ((contDiffOn_coord 0 u).sub contDiffOn_const)).add
    (contDiffOn_const.mul (contDiffOn_coord 1 u))

theorem contDiffOn_across (u : Set E3) : ContDiffOn ℝ ∞ (across a c s) u :=
  (contDiffOn_const.mul (contDiffOn_coord 1 u)).sub
    (contDiffOn_const.mul ((contDiffOn_coord 0 u).sub contDiffOn_const))

theorem radial_sq_add_across_sq (h : c ^ 2 + s ^ 2 = 1) (x : E3) :
    radial a c s x ^ 2 + across a c s x ^ 2 = (x 0 - a) ^ 2 + x 1 ^ 2 := by
  simp only [radial, across]
  linear_combination ((x 0 - a) ^ 2 + x 1 ^ 2) * h

/-- The chart straightening the unit circle about `(a, 0, 0)` near its point in the direction
`(c, s)`. -/
def chart (h : c ^ 2 + s ^ 2 = 1) : OpenPartialHomeomorph E3 E3 where
  toFun x := point (across a c s x)
    (radial a c s x - Real.sqrt (1 - across a c s x ^ 2)) (x 2)
  invFun y := point (a + (c * (y 1 + Real.sqrt (1 - y 0 ^ 2)) - s * y 0))
    (s * (y 1 + Real.sqrt (1 - y 0 ^ 2)) + c * y 0) (y 2)
  source := {x | 0 < radial a c s x ∧ across a c s x ^ 2 < 1}
  target := {y | 0 < y 1 + Real.sqrt (1 - y 0 ^ 2) ∧ y 0 ^ 2 < 1}
  map_source' x hx := by
    simpa using hx
  map_target' y hy := by
    obtain ⟨h1, h2⟩ := hy
    simp only [mem_ofPred_eq, radial, across, point_zero, point_one]
    refine ⟨?_, ?_⟩
    · exact lt_of_lt_of_eq h1 (by linear_combination -(y 1 + Real.sqrt (1 - y 0 ^ 2)) * h)
    · exact lt_of_eq_of_lt (by linear_combination (y 0 ^ 2 * (c ^ 2 + s ^ 2 + 1)) * h) h2
  left_inv' x _ := by
    refine ext_coord ?_ ?_ (by simp) <;>
      simp only [point_zero, point_one, sub_add_cancel, radial, across]
    · linear_combination (x 0 - a) * h
    · linear_combination x 1 * h
  right_inv' y _ := by
    have e : across a c s (point (a + (c * (y 1 + Real.sqrt (1 - y 0 ^ 2)) - s * y 0))
        (s * (y 1 + Real.sqrt (1 - y 0 ^ 2)) + c * y 0) (y 2)) = y 0 := by
      simp only [across, point_zero, point_one]
      linear_combination y 0 * h
    refine ext_coord (by simp [e]) ?_ (by simp)
    simp only [point_one, e, radial, point_zero]
    linear_combination (y 1 + Real.sqrt (1 - y 0 ^ 2)) * h
  open_source := (isOpen_lt continuous_const
      (contDiffOn_univ.1 (contDiffOn_radial a c s univ)).continuous).inter
    (isOpen_lt (show Continuous fun x => across a c s x ^ 2 from
      (contDiffOn_univ.1 (contDiffOn_across a c s univ)).continuous.pow 2) continuous_const)
  open_target := (isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ (1 : Fin 3)).add
      ((continuous_const.sub ((PiLp.continuous_apply 2 _ (0 : Fin 3)).pow 2)).sqrt))).inter
    (isOpen_lt ((PiLp.continuous_apply 2 _ (0 : Fin 3)).pow 2) continuous_const)
  continuousOn_toFun := (contDiffOn_point (contDiffOn_across a c s _)
    ((contDiffOn_radial a c s _).sub ((contDiffOn_const.sub
      ((contDiffOn_across a c s _).pow 2)).sqrt fun x hx => (sub_pos.2 hx.2).ne'))
    (contDiffOn_coord 2 _)).continuousOn
  continuousOn_invFun := by
    have hq : ContDiffOn ℝ ∞ (fun y : E3 => y 1 + Real.sqrt (1 - y 0 ^ 2))
        {y | 0 < y 1 + Real.sqrt (1 - y 0 ^ 2) ∧ y 0 ^ 2 < 1} :=
      (contDiffOn_coord 1 _).add ((contDiffOn_const.sub ((contDiffOn_coord 0 _).pow 2)).sqrt
        fun y hy => (sub_pos.2 hy.2).ne')
    exact (contDiffOn_point (contDiffOn_const.add ((contDiffOn_const.mul hq).sub
      (contDiffOn_const.mul (contDiffOn_coord 0 _))))
      ((contDiffOn_const.mul hq).add (contDiffOn_const.mul (contDiffOn_coord 0 _)))
      (contDiffOn_coord 2 _)).continuousOn

variable {a c s}

/-- The chart is smooth in both directions. -/
theorem contDiffOn_chart (h : c ^ 2 + s ^ 2 = 1) {u v : Set E3}
    (hu : u ⊆ (chart a c s h).source) (hv : v ⊆ (chart a c s h).target) :
    ContDiffOn ℝ ∞ (chart a c s h) u ∧ ContDiffOn ℝ ∞ (chart a c s h).symm v := by
  have hq : ContDiffOn ℝ ∞ (fun y : E3 => y 1 + Real.sqrt (1 - y 0 ^ 2)) v :=
    (contDiffOn_coord 1 _).add ((contDiffOn_const.sub ((contDiffOn_coord 0 _).pow 2)).sqrt
      fun y hy => (sub_pos.2 (hv hy).2).ne')
  exact ⟨contDiffOn_point (contDiffOn_across a c s _)
      ((contDiffOn_radial a c s _).sub ((contDiffOn_const.sub
        ((contDiffOn_across a c s _).pow 2)).sqrt fun x hx => (sub_pos.2 (hu hx).2).ne'))
      (contDiffOn_coord 2 _),
    contDiffOn_point (contDiffOn_const.add ((contDiffOn_const.mul hq).sub
        (contDiffOn_const.mul (contDiffOn_coord 0 _))))
      ((contDiffOn_const.mul hq).add (contDiffOn_const.mul (contDiffOn_coord 0 _)))
      (contDiffOn_coord 2 _)⟩

/-- The chart at the direction `(c, s)` has that point of the circle at the origin. -/
theorem chart_center (h : c ^ 2 + s ^ 2 = 1) :
    point (a + c) s 0 ∈ (chart a c s h).source ∧ chart a c s h (point (a + c) s 0) = 0 := by
  have hr : radial a c s (point (a + c) s 0) = 1 := by
    simp only [radial, point_zero, point_one]
    linear_combination h
  have ha : across a c s (point (a + c) s 0) = 0 := by
    simp only [across, point_zero, point_one]
    ring
  refine ⟨⟨by rw [hr]; norm_num, by rw [ha]; norm_num⟩, ?_⟩
  change point (across a c s _) (radial a c s _ - Real.sqrt (1 - across a c s _ ^ 2)) _ = 0
  exact ext_coord (by simp [ha]) (by simp [hr, ha]) (by simp)

/-- In the chart the circle is the first axis. -/
theorem mem_circle_iff_chart (h : c ^ 2 + s ^ 2 = 1) {x : E3} (hx : x ∈ (chart a c s h).source) :
    (x 2 = 0 ∧ (x 0 - a) ^ 2 + x 1 ^ 2 = 1) ↔
      chart a c s h x 1 = 0 ∧ chart a c s h x 2 = 0 := by
  change _ ↔ radial a c s x - Real.sqrt (1 - across a c s x ^ 2) = 0 ∧ x 2 = 0
  rw [← radial_sq_add_across_sq a c s h, sub_eq_zero, and_comm]
  refine and_congr_left' ⟨fun he => ?_, fun he => ?_⟩
  · rw [← he, add_sub_cancel_right, Real.sqrt_sq hx.1.le]
  · rw [he, Real.sq_sqrt (sub_nonneg.2 hx.2.le), sub_add_cancel]

theorem isOpen_source (h : c ^ 2 + s ^ 2 = 1) : IsOpen (chart a c s h).source :=
  (chart a c s h).open_source

section Sphere

variable (z : E3) {r : ℝ}

theorem hasMFDerivAt_roundSphere (r : ℝ) (x : sphere (0 : E3) 1) :
    HasMFDerivAt (𝓡 2) (𝓡 3) (fun y : sphere (0 : E3) 1 => z + r • (y : E3)) x
      ((r • ContinuousLinearMap.id ℝ E3).comp (mfderiv (𝓡 2) (𝓡 3) ((↑) : sphere (0 : E3) 1 → E3) x)) := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact (((hasFDerivAt_id (x : E3)).const_smul r).const_add z).hasMFDerivAt.comp x
    ((contMDiff_coe_sphere (m := ∞) x).mdifferentiableAt (by decide)).hasMFDerivAt

/-- A round sphere is smoothly embedded. -/
theorem isSmoothEmbedding_roundSphere (hr : r ≠ 0) :
    Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (fun y : sphere (0 : E3) 1 => z + r • (y : E3)) := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine Manifold.isSmoothEmbedding_of_injective_mfderiv (by decide)
    ((contDiff_const.add (contDiff_const_smul r)).contMDiff.comp contMDiff_coe_sphere) ?_
    fun x => ?_
  · intro y y' h
    exact Subtype.ext (smul_right_injective E3 hr (add_left_cancel h))
  · rw [(hasMFDerivAt_roundSphere z r x).mfderiv]
    exact (smul_right_injective E3 hr).comp (injective_mvfderiv_subtypeVal_sphere x)

/-- The tangent plane of a round sphere is orthogonal to the radius. -/
theorem inner_mfderiv_roundSphere (r : ℝ) (x : sphere (0 : E3) 1) (w : TangentSpace (𝓡 2) x) :
    ⟪(x : E3), (mfderiv (𝓡 2) (𝓡 3) (fun y : sphere (0 : E3) 1 => z + r • (y : E3)) x w : E3)⟫ = 0 := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] E3 := mfderiv (𝓡 2) (𝓡 3) ((↑) : sphere (0 : E3) 1 → E3) x
  have hmem : D w ∈ (ℝ ∙ (x : E3))ᗮ :=
    range_mvfderiv_subtypeVal (n := 2) x ▸ LinearMap.mem_range_self _ w
  rw [(hasMFDerivAt_roundSphere z r x).mfderiv]
  change ⟪(x : E3), r • D w⟫ = 0
  rw [inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.1 hmem, mul_zero]

end Sphere

end PlaneCircle
