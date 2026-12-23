/-
The radial retraction of the solid torus without its core onto its boundary torus.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The radial retraction of the solid torus onto its boundary

The solid torus is `D² × S¹`, that is `Metric.closedBall (0 : ℂ) 1 × Circle`. Away from the core
`{0} × S¹` the map `(z, v) ↦ (z / |z|, v)` retracts it onto the boundary torus `∂D² × S¹`.

* `Complex.solidTorusRadial`: the retraction.
* `Complex.continuous_solidTorusRadial`: it is continuous.
* `Complex.solidTorusRadial_of_norm_eq_one`: it fixes the boundary torus.
* `Complex.solidTorusCollar`: the radial collar `(s, (u, v)) ↦ (u / (1 + s), v)` of the boundary
  torus, for `s ≥ 0`; `Complex.isOpenEmbedding_solidTorusCollar`: it is an open embedding.
-/

open Metric Set Topology
open scoped NNReal

namespace Complex

/-- The radial retraction `(z, v) ↦ (z / |z|, v)` of the solid torus `D² × S¹` without its core
`{0} × S¹` onto the boundary torus `∂D² × S¹`. -/
noncomputable def solidTorusRadial
    (x : {x : closedBall (0 : ℂ) 1 × Circle // (x.1 : ℂ) ≠ 0}) :
    {x : closedBall (0 : ℂ) 1 × Circle | ‖(x.1 : ℂ)‖ = 1} :=
  ⟨(⟨(x.1.1 : ℂ) / ((‖(x.1.1 : ℂ)‖ : ℝ) : ℂ), by
      rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, norm_norm,
        div_self (norm_ne_zero_iff.mpr x.2)]⟩, x.1.2), by
    change ‖(x.1.1 : ℂ) / ((‖(x.1.1 : ℂ)‖ : ℝ) : ℂ)‖ = 1
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr x.2)]⟩

/-- The radial retraction is continuous. -/
theorem continuous_solidTorusRadial : Continuous solidTorusRadial := by
  refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk ?_ _) (by fun_prop)) _
  refine Continuous.div (by fun_prop) (by fun_prop) fun x => ?_
  rw [Ne, Complex.ofReal_eq_zero]
  exact norm_ne_zero_iff.mpr x.2

/-- The radial retraction fixes the points of the boundary torus. -/
theorem solidTorusRadial_of_norm_eq_one
    (x : {x : closedBall (0 : ℂ) 1 × Circle // (x.1 : ℂ) ≠ 0}) (hx : ‖(x.1.1 : ℂ)‖ = 1) :
    (solidTorusRadial x : closedBall (0 : ℂ) 1 × Circle) = x.1 := by
  refine Prod.ext (Subtype.ext ?_) rfl
  change (x.1.1 : ℂ) / ((‖(x.1.1 : ℂ)‖ : ℝ) : ℂ) = (x.1.1 : ℂ)
  rw [hx, Complex.ofReal_one, div_one]

/-- The point `u / (1 + s)` of the closed unit disc, for `u` on the unit circle and `s ≥ 0`. -/
theorem div_one_add_mem_closedBall (u : Circle) (s : ℝ≥0) :
    (u : ℂ) / ((1 + (s : ℝ) : ℝ) : ℂ) ∈ closedBall (0 : ℂ) 1 := by
  have hs : (0 : ℝ) < 1 + s := by positivity
  rw [mem_closedBall_zero_iff, norm_div, Circle.norm_coe, Complex.norm_real,
    Real.norm_of_nonneg hs.le, div_le_one hs]
  exact le_add_of_nonneg_right s.coe_nonneg

/-- The radial collar of the boundary torus in the solid torus `D² × S¹`:
`(s, (u, v)) ↦ (u / (1 + s), v)`. At `s = 0` it is the boundary torus, and it sweeps out the
solid torus without its core `{0} × S¹`. -/
noncomputable def solidTorusCollar (p : ℝ≥0 × (Circle × Circle)) :
    closedBall (0 : ℂ) 1 × Circle :=
  (⟨(p.2.1 : ℂ) / ((1 + (p.1 : ℝ) : ℝ) : ℂ), div_one_add_mem_closedBall p.2.1 p.1⟩, p.2.2)

/-- At time zero the radial collar is the inclusion of the boundary torus. -/
theorem solidTorusCollar_zero (y : Circle × Circle) :
    solidTorusCollar (0, y) =
      (⟨(y.1 : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe y.1).le⟩, y.2) := by
  refine Prod.ext (Subtype.ext ?_) rfl
  simp [solidTorusCollar]

/-- The radial collar is an open embedding. -/
theorem isOpenEmbedding_solidTorusCollar : IsOpenEmbedding solidTorusCollar := by
  have hnorm : ∀ p : ℝ≥0 × (Circle × Circle),
      ‖(p.2.1 : ℂ) / ((1 + (p.1 : ℝ) : ℝ) : ℂ)‖ = 1 / (1 + (p.1 : ℝ)) := by
    intro p
    have hs : (0 : ℝ) < 1 + p.1 := by positivity
    rw [norm_div, Circle.norm_coe, Complex.norm_real, Real.norm_of_nonneg hs.le]
  have hne : ∀ p : ℝ≥0 × (Circle × Circle), (p.2.1 : ℂ) / ((1 + (p.1 : ℝ) : ℝ) : ℂ) ≠ 0 := by
    intro p
    rw [← norm_ne_zero_iff, hnorm]
    positivity
  -- the collar is a homeomorphism onto the solid torus without its core
  let e : ℝ≥0 × (Circle × Circle) ≃ₜ {x : closedBall (0 : ℂ) 1 × Circle // (x.1 : ℂ) ≠ 0} :=
    { toFun := fun p => ⟨solidTorusCollar p, hne p⟩
      invFun := fun x => (⟨1 / ‖(x.1.1 : ℂ)‖ - 1, by
          have h1 : 0 < ‖(x.1.1 : ℂ)‖ := norm_pos_iff.mpr x.2
          have h2 : ‖(x.1.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp x.1.1.2
          rw [sub_nonneg, le_div_iff₀ h1]
          exact mul_le_of_le_one_right zero_le_one h2⟩,
        (⟨(x.1.1 : ℂ) / ((‖(x.1.1 : ℂ)‖ : ℝ) : ℂ), by
          rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk,
            mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm,
            div_self (norm_ne_zero_iff.mpr x.2)]⟩, x.1.2))
      left_inv := by
        intro p
        have hs : (0 : ℝ) < 1 + p.1 := by positivity
        have h1 : ‖(p.2.1 : ℂ) / ((1 + (p.1 : ℝ) : ℝ) : ℂ)‖ = 1 / (1 + (p.1 : ℝ)) := hnorm p
        refine Prod.ext (NNReal.eq ?_) (Prod.ext (Circle.ext ?_) rfl)
        · change 1 / ‖(p.2.1 : ℂ) / ((1 + (p.1 : ℝ) : ℝ) : ℂ)‖ - 1 = (p.1 : ℝ)
          rw [h1]
          field_simp
          exact add_sub_cancel_left _ _
        · change (p.2.1 : ℂ) / ((1 + (p.1 : ℝ) : ℝ) : ℂ) /
            ((‖(p.2.1 : ℂ) / ((1 + (p.1 : ℝ) : ℝ) : ℂ)‖ : ℝ) : ℂ) = (p.2.1 : ℂ)
          rw [h1]
          have h2 : ((1 + (p.1 : ℝ) : ℝ) : ℂ) ≠ 0 := by
            rw [Ne, Complex.ofReal_eq_zero]; exact hs.ne'
          rw [Complex.ofReal_div, Complex.ofReal_one, div_div, mul_one_div, div_self h2, div_one]
      right_inv := by
        intro x
        have h1 : 0 < ‖(x.1.1 : ℂ)‖ := norm_pos_iff.mpr x.2
        refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
        change (x.1.1 : ℂ) / ((‖(x.1.1 : ℂ)‖ : ℝ) : ℂ) /
          ((1 + (1 / ‖(x.1.1 : ℂ)‖ - 1) : ℝ) : ℂ) = (x.1.1 : ℂ)
        have h2 : ((‖(x.1.1 : ℂ)‖ : ℝ) : ℂ) ≠ 0 := by
          rw [Ne, Complex.ofReal_eq_zero]; exact h1.ne'
        rw [show (1 + (1 / ‖(x.1.1 : ℂ)‖ - 1) : ℝ) = 1 / ‖(x.1.1 : ℂ)‖ from add_sub_cancel _ _,
          Complex.ofReal_div, Complex.ofReal_one, div_div, mul_one_div, div_self h2, div_one]
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk ?_ _)
          (by fun_prop)) _
        refine Continuous.div (by fun_prop) (by fun_prop) fun p => ?_
        have hs : (0 : ℝ) < 1 + p.1 := by positivity
        rw [Ne, Complex.ofReal_eq_zero]
        exact hs.ne'
      continuous_invFun := by
        have hc : Continuous fun x : {x : closedBall (0 : ℂ) 1 × Circle // (x.1 : ℂ) ≠ 0} =>
            ‖(x.1.1 : ℂ)‖ := by fun_prop
        refine Continuous.prodMk (Continuous.subtype_mk ?_ _)
          (Continuous.prodMk (Continuous.subtype_mk ?_ _) (by fun_prop))
        · exact (continuous_const.div hc fun x => norm_ne_zero_iff.mpr x.2).sub continuous_const
        · refine Continuous.div (by fun_prop) (Complex.continuous_ofReal.comp hc) fun x => ?_
          rw [Ne, Complex.ofReal_eq_zero]
          exact norm_ne_zero_iff.mpr x.2 }
  have ho : IsOpen {x : closedBall (0 : ℂ) 1 × Circle | (x.1 : ℂ) ≠ 0} :=
    isOpen_ne_fun (by fun_prop) continuous_const
  exact ho.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

end Complex
