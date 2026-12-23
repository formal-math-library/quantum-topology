/-
Solutions of the reversed moving equation are orthogonal to the values on strong paths.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.AdjointPairing
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.MovingEnd
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The pairing of a moving equation with the reversed one

A weak solution may be tested against test vectors which move differentiably.  So a decaying
solution of the homogeneous equation reversed in time, with the adjoint term, pairs to zero with
the value of the moving equation on every bounded differentiable path of test vectors.

## Main results

* `FarTopology.InstantonClosed.Cylinder.IsWeakPath.hasDerivAt_inner`: moving test vectors.
* `FarTopology.InstantonClosed.Cylinder.integral_inner_eq_zero_of_reversed`: orthogonality.
-/

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {i : S →ₗ[ℝ] H} {A : ℝ → S →ₗ[ℝ] H}

/-- A weak solution against test vectors that move differentiably. -/
theorem IsWeakPath.hasDerivAt_inner {B : ℝ → H →L[ℝ] H} {f v : ℝ → H}
    (h : IsWeakPath i A B f v) (hv : Continuous v) {w : ℝ → S} {w' : H} {t : ℝ}
    (hw : HasDerivAt (fun s => i (w s)) w' t) :
    HasDerivAt (fun s => ⟪v s, i (w s)⟫)
      (⟪f t, i (w t)⟫ - ⟪v t, A t (w t)⟫ - ⟪B t (v t), i (w t)⟫ + ⟪v t, w'⟫) t := by
  have hsplit : (fun s => ⟪v s, i (w s)⟫) =
      (fun s => ⟪v s, i (w t)⟫) + fun s => ⟪v s, i (w s) - i (w t)⟫ := funext fun s => by
    simp [inner_sub_right]
  rw [hsplit]
  refine (h (w t) t).add (hasDerivAt_iff_tendsto_slope.2 ?_)
  refine (((hv.tendsto t).mono_left nhdsWithin_le_nhds).inner hw.tendsto_slope).congr'
    (.of_forall fun s => ?_)
  simp [slope_def_module, real_inner_smul_right]

/-- **Orthogonality.**  A decaying solution of the reversed homogeneous equation, with the adjoint
term, pairs to zero with the value of the equation on a bounded path of test vectors. -/
theorem integral_inner_eq_zero_of_reversed {B B' : ℝ → H →L[ℝ] H}
    (hadj : ∀ t p q, ⟪B' t p, q⟫ = ⟪p, B (-t) q⟫) {x : ℝ →ᵇ H} {κ : ℝ} (hκ : 0 < κ)
    (hxd : IsDecayingPath κ x) (hx : IsWeakPath i (fun t => A (-t)) B' 0 x) {w : ℝ → S}
    {w' : ℝ → H} (hw : ∀ t, HasDerivAt (fun s => i (w s)) (w' t) t) {C : ℝ}
    (hC : ∀ t, ‖i (w t)‖ ≤ C) (f : ℝ → H)
    (hf : ∀ t, w' t + A t (w t) + B t (i (w t)) = f t) : ∫ t, ⟪f t, x (-t)⟫ = 0 := by
  have hd : ∀ t, HasDerivAt (fun s => ⟪x (-s), i (w s)⟫) ⟪f t, x (-t)⟫ t := fun t => by
    have hwr : HasDerivAt (fun s => i (w (-s))) (-(w' t)) (-t) := by
      have h := (hw (-(-t))).scomp (-t) (hasDerivAt_neg (-t))
      simpa [Function.comp_def] using h
    have h := (hx.hasDerivAt_inner x.continuous (w := fun s => w (-s)) hwr).comp t
      (hasDerivAt_neg t)
    simp only [Function.comp_def, neg_neg] at h
    refine h.congr_deriv ?_
    rw [hadj, neg_neg, ← hf, Pi.zero_apply, inner_zero_left, inner_add_left, inner_add_left,
      inner_neg_right, real_inner_comm (x (-t)) (w' t), real_inner_comm (x (-t)) (A t (w t)),
      real_inner_comm (x (-t)) (B t (i (w t)))]
    ring
  have hxr := hxd.reverse
  have hlim : ∀ {l : Filter ℝ}, Tendsto (fun t => |t|) l atTop →
      Tendsto (fun t => ⟪x (-t), i (w t)⟫) l (𝓝 0) := fun {l} hl => by
    obtain ⟨D, hD⟩ := hxr
    refine squeeze_zero_norm (a := fun t => D * Real.exp (-κ * |t|) * C) (fun t => ?_) ?_
    · exact (norm_inner_le_norm _ _).trans
        (mul_le_mul (hD t) (hC t) (norm_nonneg _) ((norm_nonneg _).trans (hD t)))
    · simpa using (((Real.tendsto_exp_atBot.comp
        (hl.const_mul_atTop_of_neg (neg_neg_iff_pos.2 hκ))).const_mul D).mul_const C)
  by_cases hint : Integrable fun t => ⟪f t, x (-t)⟫
  · rw [integral_of_hasDerivAt_of_tendsto hd hint (hlim tendsto_abs_atBot_atTop)
      (hlim tendsto_abs_atTop_atTop), sub_zero]
  · exact integral_undef hint

end FarTopology.InstantonClosed.Cylinder
