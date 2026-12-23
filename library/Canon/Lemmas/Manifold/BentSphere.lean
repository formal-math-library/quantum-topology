/-
The 3-sphere with an extra chart that is compatible with the others to first order only.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Geometry.Manifold.Instances.Sphere
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Manifold.Orientation.Sphere

/-!
# A `C¹` atlas on the 3-sphere that is not smooth

`Manifold.BentSphere` is the unit sphere of `ℝ⁴` with the stereographic charts, which stay the
preferred ones, and one more chart: a stereographic chart followed by the map that bends the first
coordinate by `t ↦ t + t |t|`.  The bending map and its inverse are continuously differentiable, so
`Manifold.BentSphere` is a `C¹` manifold, but the bending map is not twice differentiable on the
plane `t = 0`, so the atlas is not smooth.

Whatever is read in preferred charts alone cannot see the extra chart: the identity of the sphere,
as a map into `Manifold.BentSphere`, is smooth and preserves the standard orientation.
-/

open Set Metric Module Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- The unit sphere of `ℝ⁴`, to be given an atlas that is `C¹` and not smooth. -/
def BentSphere : Type :=
  sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace BentSphere

/-- The bending map `t ↦ t + t |t|` of the line, with inverse `y ↦ 2 y / (1 + √(1 + 4 |y|))`. -/
def bend : ℝ ≃ₜ ℝ where
  toFun t := t + t * |t|
  invFun y := 2 * y / (1 + √(1 + 4 * |y|))
  left_inv t := by
    have h : abs (t + t * |t|) = |t| + |t| ^ 2 := by
      rw [show t + t * |t| = t * (1 + |t|) by ring, abs_mul,
        abs_of_nonneg (add_nonneg zero_le_one (abs_nonneg t))]
      ring
    have hs : √(1 + 4 * abs (t + t * |t|)) = 1 + 2 * |t| := by
      rw [h, show 1 + 4 * (|t| + |t| ^ 2) = (1 + 2 * |t|) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    change 2 * (t + t * |t|) / (1 + √(1 + 4 * abs (t + t * |t|))) = t
    rw [hs, div_eq_iff (by positivity)]
    ring
  right_inv y := by
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + 4 * |y| by positivity)
    change 2 * y / (1 + √(1 + 4 * |y|)) +
      2 * y / (1 + √(1 + 4 * |y|)) * |2 * y / (1 + √(1 + 4 * |y|))| = y
    set s := √(1 + 4 * |y|)
    have hs0 : 0 < 1 + s := by positivity
    rw [abs_div, abs_mul, abs_two, abs_of_pos hs0]
    field_simp
    linear_combination (-y) * hs
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun y => ?_
    positivity

/-- The bending map sends `t` to `t + t |t|`. -/
theorem bend_apply (t : ℝ) : bend t = t + t * |t| :=
  rfl

/-- The derivative of the bending map at `t` is `1 + 2 |t|`. -/
theorem hasDerivAt_bend (t : ℝ) : HasDerivAt bend (1 + 2 * |t|) t := by
  change HasDerivAt (fun s : ℝ => s + s * |s|) _ t
  refine (hasDerivAt_id t).add ?_
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · refine ((hasDerivAt_id t).mul (hasDerivAt_abs_neg ht)).congr_deriv ?_
    rw [id_eq, abs_of_neg ht]
    ring
  · rw [abs_zero, mul_zero, hasDerivAt_iff_tendsto_slope]
    have h : Filter.Tendsto (fun s : ℝ => |s|) (𝓝[≠] 0) (𝓝 0) :=
      (continuous_abs.tendsto' 0 0 abs_zero).mono_left nhdsWithin_le_nhds
    refine h.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs => ?_)
    rw [slope_def_field, sub_zero, zero_mul, sub_zero, mul_div_cancel_left₀ _ hs]
  · refine ((hasDerivAt_id t).mul (hasDerivAt_abs_pos ht)).congr_deriv ?_
    rw [id_eq, abs_of_pos ht]
    ring

/-- The bending map is continuously differentiable. -/
theorem contDiff_bend : ContDiff ℝ 1 bend :=
  contDiff_one_iff_deriv.2 ⟨fun t => (hasDerivAt_bend t).differentiableAt, by
    rw [funext fun t => (hasDerivAt_bend t).deriv]
    fun_prop⟩

/-- The inverse of the bending map is continuously differentiable. -/
theorem contDiff_bend_symm : ContDiff ℝ 1 bend.symm :=
  bend.contDiff_symm_deriv (f' := fun t => 1 + 2 * |t|) (fun t => by positivity) hasDerivAt_bend
    contDiff_bend

/-- The bending map is not twice differentiable. -/
theorem not_contDiff_bend : ¬ ContDiff ℝ 2 bend := fun h => by
  have h2 : ContDiff ℝ (1 + 1) bend := by simpa only [one_add_one_eq_two] using h
  have h1 := ((contDiff_succ_iff_deriv.1 h2).2.2.differentiable one_ne_zero) (0 : ℝ)
  rw [funext fun t => (hasDerivAt_bend t).deriv] at h1
  refine not_differentiableAt_abs_zero ?_
  have h0 := (h1.sub_const 1).const_mul (2⁻¹ : ℝ)
  simpa using h0

/-- The homeomorphism of `ℝ³` that bends the first coordinate. -/
def bendFirst : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun v := v + (bend (v 0) - v 0) • EuclideanSpace.single 0 1
  invFun v := v + (bend.symm (v 0) - v 0) • EuclideanSpace.single 0 1
  left_inv v := by
    ext i
    fin_cases i <;> simp
  right_inv v := by
    ext i
    fin_cases i <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The first coordinate of a bent point is the bent first coordinate. -/
theorem bendFirst_apply_zero (v : EuclideanSpace ℝ (Fin 3)) : bendFirst v 0 = bend (v 0) := by
  simp [bendFirst]

/-- The bending of `ℝ³` and its inverse are continuously differentiable, so it is a change of
coordinates of class `C¹`. -/
theorem bendFirst_mem_contDiffGroupoid :
    bendFirst.toOpenPartialHomeomorph ∈ contDiffGroupoid 1 (𝓡 3) := by
  have hp : ContDiff ℝ 1 fun v : EuclideanSpace ℝ (Fin 3) => v 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have h : ContDiff ℝ 1 bendFirst :=
    contDiff_id.add (((contDiff_bend.comp hp).sub hp).smul contDiff_const)
  have h' : ContDiff ℝ 1 bendFirst.symm :=
    contDiff_id.add (((contDiff_bend_symm.comp hp).sub hp).smul contDiff_const)
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  simp only [contDiffPregroupoid, mfld_simps]
  exact ⟨h.contDiffOn, h'.contDiffOn⟩

/-- The bending of `ℝ³` is not a smooth change of coordinates. -/
theorem bendFirst_notMem_contDiffGroupoid :
    bendFirst.toOpenPartialHomeomorph ∉ contDiffGroupoid ∞ (𝓡 3) := by
  intro h
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
  simp only [contDiffPregroupoid, mfld_simps, contDiffOn_univ] at h
  have hp : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => v 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have hline : ContDiff ℝ ∞
      fun t : ℝ => (t • EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) :=
    contDiff_id.smul contDiff_const
  have hb : ContDiff ℝ ∞ bend := by
    have e : (bend : ℝ → ℝ) = fun t =>
        bendFirst (t • EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) 0 :=
      funext fun t => by simp [bendFirst_apply_zero]
    rw [e]
    exact hp.comp (h.1.comp hline)
  exact not_contDiff_bend (hb.of_le (WithTop.coe_le_coe.2 le_top))

instance : TopologicalSpace BentSphere :=
  inferInstanceAs (TopologicalSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))

/-- A point of the sphere, at whose chart the extra chart is bent. -/
def base : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The extra chart: the preferred chart at `base` followed by the bending of `ℝ³`. -/
def bentChart :
    OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (EuclideanSpace ℝ (Fin 3)) :=
  chartAt (EuclideanSpace ℝ (Fin 3)) base ≫ₕ bendFirst.toOpenPartialHomeomorph

/-- A point of the bent sphere as a point of the sphere. -/
def toSphere (x : BentSphere) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := x

/-- The identity from the sphere to the bent sphere, which has the same preferred charts. -/
def ofSphere (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : BentSphere := x

/-- The stereographic charts of the sphere together with the bent chart. -/
def bentAtlas :
    Set (OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (EuclideanSpace ℝ (Fin 3))) :=
  insert bentChart (atlas (EuclideanSpace ℝ (Fin 3)) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))

/-- The stereographic charts, preferred, together with the bent chart. -/
instance : ChartedSpace (EuclideanSpace ℝ (Fin 3)) BentSphere where
  atlas := bentAtlas
  chartAt x := (chartAt (EuclideanSpace ℝ (Fin 3)) (toSphere x) :
    OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (EuclideanSpace ℝ (Fin 3)))
  mem_chart_source x := mem_chart_source (H := EuclideanSpace ℝ (Fin 3))
    (M := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (toSphere x)
  chart_mem_atlas x := Or.inr (chart_mem_atlas (H := EuclideanSpace ℝ (Fin 3))
    (M := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (toSphere x))

/-- The bent chart is a chart of class `C¹` of the sphere. -/
theorem bentChart_mem_maximalAtlas :
    bentChart ∈ IsManifold.maximalAtlas (𝓡 3) 1 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓡 3) (n := 1) base
  intro e he
  have he' := IsManifold.subset_maximalAtlas (I := 𝓡 3) (n := 1) he
  constructor
  · rw [bentChart, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.trans_assoc]
    exact (contDiffGroupoid 1 (𝓡 3)).trans
      ((contDiffGroupoid 1 (𝓡 3)).symm bendFirst_mem_contDiffGroupoid)
      (IsManifold.compatible_of_mem_maximalAtlas hc he')
  · rw [bentChart, ← OpenPartialHomeomorph.trans_assoc]
    exact (contDiffGroupoid 1 (𝓡 3)).trans (IsManifold.compatible_of_mem_maximalAtlas he' hc)
      bendFirst_mem_contDiffGroupoid

instance : IsManifold (𝓡 3) 1 BentSphere where
  compatible {e e'} he he' := by
    have he : e ∈ bentAtlas := he
    have he' : e' ∈ bentAtlas := he'
    refine IsManifold.compatible_of_mem_maximalAtlas
      (M := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ?_ ?_
    · rcases he with rfl | he
      · exact bentChart_mem_maximalAtlas
      · exact IsManifold.subset_maximalAtlas he
    · rcases he' with rfl | he'
      · exact bentChart_mem_maximalAtlas
      · exact IsManifold.subset_maximalAtlas he'

/-- The bent sphere is not a smooth manifold. -/
theorem not_isManifold : ¬ IsManifold (𝓡 3) ∞ BentSphere := by
  intro h
  have hc : (chartAt (EuclideanSpace ℝ (Fin 3)) base).target = univ :=
    have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3 + 1))
    stereographic'_target (E := EuclideanSpace ℝ (Fin (3 + 1))) _
  have h1 : (chartAt (EuclideanSpace ℝ (Fin 3)) base).symm ≫ₕ bentChart ∈
      contDiffGroupoid ∞ (𝓡 3) :=
    h.compatible (show chartAt (EuclideanSpace ℝ (Fin 3)) base ∈ bentAtlas from
      mem_insert_of_mem _ (chart_mem_atlas _ base)) (show bentChart ∈ bentAtlas from mem_insert _ _)
  refine bendFirst_notMem_contDiffGroupoid
    ((contDiffGroupoid ∞ (𝓡 3)).mem_of_eqOnSource h1 ?_)
  refine ⟨?_, fun v _ => ?_⟩
  · ext v
    simp [bentChart, hc]
  · simp [bentChart, hc]

/-- The standard orientation of the sphere, read on the bent sphere. -/
def orientation : Manifold.Orientation (𝓡 3) BentSphere where
  toFun x := (sphereOrientation 3).toFun (toSphere x)
  locally_const x := (sphereOrientation 3).locally_const (toSphere x)

/-- The identity from the sphere to the bent sphere, as a homeomorphism. -/
def homeomorph : BentSphere ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Homeomorph.refl _

/-- The identity from the sphere to the bent sphere is smooth in preferred charts. -/
theorem contMDiff_ofSphere : ContMDiff (𝓡 3) (𝓡 3) ∞ ofSphere := by
  intro x
  have h := contMDiffAt_iff.1
    (contMDiff_id (I := 𝓡 3) (n := ∞) (M := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x)
  rw [contMDiffAt_iff]
  exact h

/-- The identity from the sphere to the bent sphere preserves the standard orientation. -/
theorem preservesAt_ofSphere (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (sphereOrientation 3).PreservesAt orientation ofSphere x := by
  have hd : HasMFDerivAt (𝓡 3) (𝓡 3) ofSphere x
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) :=
    ⟨contMDiff_ofSphere.continuous.continuousAt, (hasMFDerivAt_id (I := 𝓡 3) x).2⟩
  refine ⟨LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)), fun v => ?_, ?_⟩
  · rw [hd.mfderiv]
    rfl
  · obtain ⟨A, hA, hAo⟩ := Orientation.preservesAt_id (sphereOrientation 3) x
    have hA1 : A = LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)) :=
      LinearEquiv.ext fun v => by rw [hA, mfderiv_id]; rfl
    rw [hA1] at hAo
    exact hAo

end BentSphere

end Manifold

end
