import Canon.Manifold3.OrientedRegluing
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt

/-!
# Two-sided splittings of space and of the 3-sphere

The unit sphere splits space, and a unit vector splits the 3-sphere into two hemispheres.
-/

open Set Topology
open scoped RealInnerProductSpace

namespace Manifold3

/-- The unit sphere splits a space into ball and outside. -/
theorem isTwoSidedSplitting_ball :
    IsTwoSidedSplitting {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ ≤ 1} {x | 1 ≤ ‖x‖} := by
  have hE : ({x : EuclideanSpace ℝ (Fin 3) | ‖x‖ ≤ 1} ∩ {x | 1 ≤ ‖x‖}) = Metric.sphere 0 1 := by
    ext x
    simp [le_antisymm_iff]
  refine ⟨isClosed_le (by fun_prop) continuous_const, isClosed_le continuous_const (by fun_prop),
    eq_univ_of_forall fun x => le_total ‖x‖ 1, hE ▸ isCompact_sphere 0 1,
    fun p => Real.exp p.2 • (p.1 : EuclideanSpace ℝ (Fin 3)), ?_, fun x => ⟨by simp, fun t => ?_⟩⟩
  · exact isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp
      (((Homeomorph.setCongr hE).prodCongr Real.expOrderIso.toHomeomorph).trans
        (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3))).symm).isOpenEmbedding
  · have hx : ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 := le_antisymm x.2.1 x.2.2
    simp [norm_smul, hx]

/-- A unit vector cuts the 3-sphere into two hemispheres, the splitting of genus `0`. -/
theorem isTwoSidedSplitting_hemispheres {v : EuclideanSpace ℝ (Fin 4)} (hv : ‖v‖ = 1) :
    IsTwoSidedSplitting
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        0 ≤ ⟪(x : EuclideanSpace ℝ (Fin 4)), v⟫}
      {x | ⟪(x : EuclideanSpace ℝ (Fin 4)), v⟫ ≤ 0} := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  let f : S → ℝ := fun x => ⟪(x : EuclideanSpace ℝ (Fin 4)), v⟫
  have hf : Continuous f := by fun_prop
  let A : Set S := {x | 0 ≤ f x}
  let B : Set S := {x | f x ≤ 0}
  have hA : IsClosed A := isClosed_le continuous_const hf
  have hB : IsClosed B := isClosed_le hf continuous_const
  have h0 : ∀ x : ↥(A ∩ B), f x = 0 := fun x => le_antisymm x.2.2 x.2.1
  have hn : ∀ x : S, ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 := fun x => by simp
  let U : Set S := {x | 0 < 1 - f x ^ 2}
  have hs : ∀ t : ℝ, (0 : ℝ) < √(1 + t ^ 2) := fun t => Real.sqrt_pos.2 (by positivity)
  have hq : ∀ (x : ↥(A ∩ B)) (t : ℝ),
      ‖(√(1 + t ^ 2))⁻¹ • ((x : S).1 - t • v)‖ = 1 := fun x t => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hs t)),
      inv_mul_eq_one₀ (hs t).ne', Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _),
      norm_sub_sq_real, hn, norm_smul, hv, inner_smul_right]
    have := h0 x
    simp only [f] at this
    simp [this]
  let c : ↥(A ∩ B) × ℝ → S := fun p =>
    ⟨(√(1 + p.2 ^ 2))⁻¹ • ((p.1 : S).1 - p.2 • v), mem_sphere_zero_iff_norm.2 (hq p.1 p.2)⟩
  have hfc : ∀ p, f (c p) = -p.2 / √(1 + p.2 ^ 2) := fun p => by
    have := h0 p.1
    simp only [f] at this
    simp [c, f, inner_smul_left, inner_sub_left, this, hv]
    ring
  have hcU : ∀ p, c p ∈ U := fun p => by
    show 0 < 1 - f (c p) ^ 2
    rw [hfc, div_pow, Real.sq_sqrt (by positivity), neg_sq, sub_pos,
      div_lt_one (by positivity)]
    linarith
  have hin : ∀ x : U, (√(1 - f x.1 ^ 2))⁻¹ • ((x.1 : S).1 - f x.1 • v) ∈ S := fun x => by
    have hx : (0 : ℝ) < √(1 - f x.1 ^ 2) := Real.sqrt_pos.2 x.2
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hx),
      inv_mul_eq_one₀ hx.ne', Real.sqrt_eq_iff_eq_sq x.2.le (norm_nonneg _), norm_sub_sq_real,
      hn, norm_smul, hv, inner_smul_right]
    simp [f]
    ring
  have hin0 : ∀ x : U, (⟨_, hin x⟩ : S) ∈ A ∩ B := fun x => by
    have : f ⟨_, hin x⟩ = 0 := by simp [f, inner_smul_left, inner_sub_left, hv]
    exact ⟨this.ge, this.le⟩
  let e : ↥(A ∩ B) × ℝ ≃ₜ U :=
    { toFun := fun p => ⟨c p, hcU p⟩
      invFun := fun x => (⟨⟨_, hin x⟩, hin0 x⟩, -f x.1 / √(1 - f x.1 ^ 2))
      left_inv := fun p => by
        have hr : √(1 - f (c p) ^ 2) = (√(1 + p.2 ^ 2))⁻¹ := by
          rw [hfc, div_pow, neg_sq, Real.sq_sqrt (by positivity), ← Real.sqrt_inv]
          congr 1
          field_simp
          ring
        ext i
        · simp only [hr, inv_inv]
          simp only [hfc, c]
          simp
          field_simp [(hs p.2).ne']
          ring
        · show -f (c p) / √(1 - f (c p) ^ 2) = p.2
          rw [hr, hfc]
          have := (hs p.2).ne'
          field_simp
      right_inv := fun x => by
        have hx : (0 : ℝ) < √(1 - f x.1 ^ 2) := Real.sqrt_pos.2 x.2
        have hr : √(1 + (-f x.1 / √(1 - f x.1 ^ 2)) ^ 2) = (√(1 - f x.1 ^ 2))⁻¹ := by
          rw [div_pow, neg_sq, Real.sq_sqrt x.2.le, ← Real.sqrt_inv]
          congr 1
          have := (show (0 : ℝ) < 1 - f x.1 ^ 2 from x.2).ne'
          field_simp
          ring
        ext i
        simp [c, hr]
        field_simp [hx.ne']
        ring
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact ((by fun_prop : Continuous fun p : ↥(A ∩ B) × ℝ => √(1 + p.2 ^ 2)).inv₀
          fun p => (hs p.2).ne').smul (by fun_prop)
      continuous_invFun := by
        have hc : Continuous fun x : U => √(1 - f x.1 ^ 2) := by fun_prop
        have hne : ∀ x : U, √(1 - f x.1 ^ 2) ≠ 0 := fun x => (Real.sqrt_pos.2 x.2).ne'
        refine Continuous.prodMk (Continuous.subtype_mk (Continuous.subtype_mk
          ((hc.inv₀ hne).smul (by fun_prop)) _) _) ?_
        exact Continuous.div (by fun_prop) hc hne }
  refine ⟨hA, hB, eq_univ_of_forall fun x => le_total 0 (f x), (hA.inter hB).isCompact, c,
    (isOpen_lt continuous_const (by fun_prop)).isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding,
    fun x => ⟨Subtype.ext (by simp [c]), fun t => ⟨?_, ?_⟩⟩⟩
  · show 0 ≤ f (c (x, t)) ↔ t ≤ 0
    rw [hfc, le_div_iff₀ (hs _), zero_mul, neg_nonneg]
  · show f (c (x, t)) ≤ 0 ↔ 0 ≤ t
    rw [hfc, div_le_iff₀ (hs _), zero_mul, neg_nonpos]

end Manifold3
