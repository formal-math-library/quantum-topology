import Canon.Lemmas.AndersenKashaev.Decay
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Functor.Basic
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Functor.FiveTermContinuation

/-!
# A criterion for absolute convergence

The modulus of the integrand decays exponentially in each difference `x(∂₃t) - x(∂₂t)`, so the
partition function converges absolutely once these differences separate the common zero set of
the forms of the delta factors.

## Main results

* `QuantumTeichmuller.OrderedTriangulation.Shape.isAbsolutelyConvergent_of_forall_shearVar`
-/

noncomputable section

open MeasureTheory
open scoped Real SchwartzMap

namespace QuantumTeichmuller.OrderedTriangulation

variable {X : OrderedTriangulation} {b : ℂ} {Q : ℝ}

/-- The rate of a shaped tetrahedron is negative off the origin. -/
theorem Shape.weightRate_neg (hQ : 0 < Q) (α : X.Shape) (t : X.Tet) {u : ℝ} (hu : u ≠ 0) :
    weightRate Q (α.angle t 0 / π) (α.angle t 2 / π) u < 0 := by
  have h := α.sum_angle t
  rw [Fin.sum_univ_three] at h
  have h2 : 0 < α.angle t 2 / π := div_pos (α.angle_pos t 2) Real.pi_pos
  have h02 : α.angle t 0 / π + α.angle t 2 / π < 1 := by
    rw [← add_div, div_lt_one Real.pi_pos]
    linarith [α.angle_pos t 1]
  refine mul_neg_of_pos_of_neg (by positivity) ?_
  rcases lt_or_gt_of_ne hu with hu | hu
  · rw [max_eq_right hu.le]
    nlinarith
  · rw [max_eq_left hu.le]
    nlinarith

/-- If the forms of the delta factors are independent and only the origin of their common zero set
has all differences `x(∂₃t) - x(∂₂t)` zero, the partition function converges absolutely, whatever
the angles are. -/
theorem Shape.isAbsolutelyConvergent_of_forall_shearVar (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (α : X.Shape) (hX : Function.Surjective X.faceForms)
    (hsep : ∀ x, X.faceForms x = 0 → (∀ t, X.shearVar x t = 0) → x = 0) :
    α.IsAbsolutelyConvergent b := by
  refine ⟨hX, fun φ => ?_, (AndersenKashaev.parameter_cases hQ hb).1, by simp [hb]⟩
  obtain ⟨ν, hν, hmap⟩ := exists_map_subtype_eq_constraintMeasure hX
  obtain ⟨C, hC⟩ := α.exists_norm_integrand_bounds hQ hb
  obtain ⟨κ, hκ, hdec⟩ := AndersenKashaev.exists_mul_norm_le
    (E := LinearMap.ker X.faceForms) (Φ := fun x => -α.totalRate Q x)
    (by
      unfold Shape.totalRate weightRate shearVar
      have he : ∀ f, Continuous fun x : LinearMap.ker X.faceForms => (x : X.Face → ℝ) f :=
        fun f => (continuous_apply f).comp continuous_subtype_val
      exact (continuous_finsetSum _ fun t _ => continuous_const.mul
        ((continuous_const.mul ((he _).sub (he _))).sub
          (continuous_const.mul (((he _).sub (he _)).max continuous_const)))).neg)
    (fun r hr x => by
      simp only [Shape.totalRate, Submodule.coe_smul, shearVar, Pi.smul_apply, smul_eq_mul,
        ← mul_sub, weightRate_mul hr, ← Finset.mul_sum, mul_neg])
    (fun x hx => by
      obtain ⟨t, ht⟩ : ∃ t, X.shearVar (x : X.Face → ℝ) t ≠ 0 := by
        by_contra! h
        exact hx (Subtype.ext (hsep _ x.2 h))
      exact neg_pos.2 (Finset.sum_neg' (fun t _ => α.weightRate_nonpos hQ t _)
        ⟨t, Finset.mem_univ t, α.weightRate_neg hQ t ht⟩))
  have hc : Continuous fun x => α.integrand b x * φ (X.boundaryValues x) :=
    (α.continuous_integrand hQ hb).mul (φ.continuous.comp continuous_boundaryValues)
  rw [← hmap, integrable_map_measure hc.aestronglyMeasurable measurable_subtype_coe.aemeasurable]
  refine AndersenKashaev.integrable_of_norm_le_exp ν (hc.comp continuous_subtype_val)
    (K := Real.exp C * SchwartzMap.seminorm ℂ 0 0 φ) hκ fun x => ?_
  rw [Function.comp_apply, norm_mul, mul_right_comm, ← Real.exp_add]
  refine mul_le_mul ((hC _).2.trans (Real.exp_le_exp.2 ?_))
    (SchwartzMap.norm_le_seminorm ℂ φ _) (norm_nonneg _) (Real.exp_pos _).le
  linarith [hdec x]

end QuantumTeichmuller.OrderedTriangulation

end
