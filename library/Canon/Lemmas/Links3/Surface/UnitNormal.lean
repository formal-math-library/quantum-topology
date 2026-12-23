/-
Unit normal fields of the unit sphere and of flat surfaces.
-/
import Canon.Published3.Surface.NormalPush
import Mathlib.Analysis.InnerProductSpace.Continuous

/-!
# Unit normal fields: examples

* `Published3.unitSphereNormal V`: the outward unit normal field of the unit sphere.
* `Published3.flatNormal F a ha hF`: the constant field `a` on a subset of the hyperplane orthogonal
  to the unit vector `a`.
-/

open Filter Metric Topology

namespace Published3

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The outward unit normal field of the unit sphere. -/
def unitSphereNormal (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    UnitNormalField (sphere (0 : V) 1) where
  toFun b := b
  continuous_toFun := continuous_subtype_val
  norm_eq_one b := by simp
  inner_eq_zero b v hv := by
    obtain ⟨α, l, hl, c, d, hd, hmem, hcd⟩ := exists_fun_of_mem_tangentConeAt hv
    have h1 : Tendsto (fun n => inner ℝ (b : V) (c n • d n)) l (𝓝 (inner ℝ (b : V) v)) :=
      tendsto_const_nhds.inner hcd
    have h2 : Tendsto (fun n => -(1 / 2) * inner ℝ (d n) (c n • d n)) l
        (𝓝 (-(1 / 2) * inner ℝ (0 : V) v)) := (hd.inner hcd).const_mul _
    rw [inner_zero_left, mul_zero] at h2
    refine tendsto_nhds_unique (h1.congr' ?_) h2
    filter_upwards [hmem] with n hn
    rw [mem_sphere_zero_iff_norm] at hn
    have h3 := norm_add_sq_real (b : V) (d n)
    rw [hn, norm_eq_of_mem_sphere b] at h3
    rw [inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
    linear_combination (-c n / 2) * h3

/-- A unit vector `a` as a unit normal field of a subset of the hyperplane orthogonal to it. -/
def flatNormal (F : Set V) (a : V) (ha : ‖a‖ = 1) (hF : ∀ b ∈ F, inner ℝ a b = 0) :
    UnitNormalField F where
  toFun _ := a
  continuous_toFun := continuous_const
  norm_eq_one _ := ha
  inner_eq_zero b v hv := by
    obtain ⟨α, l, hl, c, d, hd, hmem, hcd⟩ := exists_fun_of_mem_tangentConeAt hv
    refine tendsto_nhds_unique ((tendsto_const_nhds (x := a)).inner hcd)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [hmem] with n hn
    have h := hF _ hn
    rw [inner_add_right, hF b b.2, zero_add] at h
    rw [inner_smul_right, h, mul_zero]

end Published3
