/-
Functions whose derivatives along lines are given by a smooth linear equation.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Solutions of a linear equation along lines

Let `f` be a bounded function on an open set with values in a normed algebra which along each line
solves the equation `f' = f a - b f` with smooth one-forms `a` and `b`.  Then `f` is smooth, and the
equation gives its derivative.

## Main results

* `WebFoams.hasFDerivAt_of_hasLineDerivAt`: continuous derivatives along lines give a derivative.
* `WebFoams.contDiffOn_of_hasLineDerivAt`: the solutions are smooth.
-/

open scoped ContDiff Topology
open Set Filter Metric

noncomputable section

namespace WebFoams

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {U : Set V} {x : V}

private theorem hasDerivAt_line {f : V → W} {f' : W} {v : V} {t : ℝ}
    (h : HasLineDerivAt ℝ f f' (x + t • v) v) : HasDerivAt (fun s => f (x + s • v)) f' t := by
  have h' : HasDerivAt (fun r => f (x + t • v + r • v)) f' (t - t) := by rwa [sub_self]
  refine (h'.comp_sub_const t t).congr_of_eventuallyEq (.of_forall fun s => ?_)
  simp only [add_assoc, ← add_smul, add_sub_cancel]

/-- A function with derivatives along lines that are linear in the direction and continuous is
differentiable. -/
theorem hasFDerivAt_of_hasLineDerivAt (hU : U ∈ 𝓝 x) {f : V → W} {L : V → V →L[ℝ] W}
    (hL : ContinuousAt L x) (h : ∀ z ∈ U, ∀ v, HasLineDerivAt ℝ f (L z v) z v) :
    HasFDerivAt f (L x) x := by
  refine hasFDerivAt_iff_isLittleO_nhds_zero.2 (Asymptotics.isLittleO_iff.2 fun ε hε => ?_)
  obtain ⟨δ, hδ, hball⟩ := nhds_basis_ball.mem_iff.1
    (inter_mem hU (hL (closedBall_mem_nhds (L x) hε)))
  filter_upwards [ball_mem_nhds (0 : V) hδ] with v hv
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • v ∈ U ∧ ‖L (x + t • v) - L x‖ ≤ ε := fun t ht => by
    have : x + t • v ∈ ball x δ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans_lt (mem_ball_zero_iff.1 hv)
    exact ⟨(hball this).1, mem_closedBall_iff_norm.1 (hball this).2⟩
  have := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun t => f (x + t • v) - t • L x v)
    (f' := fun t => L (x + t • v) v - L x v) (C := ε * ‖v‖)
    (fun t ht => ((hasDerivAt_line (h _ (hseg t ht).1 v)).fun_sub
      (by simpa using (hasDerivAt_id t).smul_const (L x v))).hasDerivWithinAt)
    fun t ht => (L (x + t • v) - L x).le_of_opNorm_le (hseg t (Ico_subset_Icc_self ht)).2 v
  convert this using 2
  simp
  abel

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {f : V → 𝔸} {a b : V → V →L[ℝ] 𝔸}

/-- The derivative in the equation. -/
private def derivativeOf (f : V → 𝔸) (a b : V → V →L[ℝ] 𝔸) (z : V) : V →L[ℝ] 𝔸 :=
  (ContinuousLinearMap.mul ℝ 𝔸 (f z)).comp (a z) -
    ((ContinuousLinearMap.mul ℝ 𝔸).flip (f z)).comp (b z)

/-- **Smoothness of solutions along lines.** -/
theorem contDiffOn_of_hasLineDerivAt (hU : IsOpen U) (ha : ContDiffOn ℝ ∞ a U)
    (hb : ContDiffOn ℝ ∞ b U) {C : ℝ} (hf : ∀ z ∈ U, ‖f z‖ ≤ C)
    (h : ∀ z ∈ U, ∀ v, HasLineDerivAt ℝ f (f z * a z v - b z v * f z) z v) :
    ContDiffOn ℝ ∞ f U ∧ ∀ z ∈ U, ∀ v, fderiv ℝ f z v = f z * a z v - b z v * f z := by
  have hlip : ContinuousOn f U := fun x hx => by
    -- the equation bounds the derivatives along lines near a point
    obtain ⟨r, hr, hball⟩ := nhds_basis_ball.mem_iff.1 (inter_mem (hU.mem_nhds hx)
      (((ha.continuousOn.continuousAt (hU.mem_nhds hx)).norm.add
        (hb.continuousOn.continuousAt (hU.mem_nhds hx)).norm).preimage_mem_nhds
          (Iio_mem_nhds (lt_add_one _))))
    set K := ‖a x‖ + ‖b x‖ + 1
    have hC : 0 ≤ C := (norm_nonneg _).trans (hf x hx)
    refine ContinuousAt.continuousWithinAt (continuousAt_of_locally_lipschitz hr (C * K)
      fun y hy => ?_)
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ ball x r := fun t ht => by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (by rwa [← dist_eq_norm])
    have := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun t => f (x + t • (y - x)))
      (C := C * K * ‖y - x‖)
      (fun t ht => (hasDerivAt_line (h _ (hball (hseg t ht)).1 _)).hasDerivWithinAt) fun t ht => ?_
    · simpa [dist_eq_norm] using this
    · obtain ⟨hz, hK⟩ := hball (hseg t (Ico_subset_Icc_self ht))
      have hK' : ‖a (x + t • (y - x))‖ + ‖b (x + t • (y - x))‖ ≤ K := le_of_lt hK
      set z := x + t • (y - x)
      calc ‖f z * a z (y - x) - b z (y - x) * f z‖
          ≤ ‖f z‖ * ‖a z (y - x)‖ + ‖b z (y - x)‖ * ‖f z‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ ≤ C * (‖a z‖ * ‖y - x‖) + ‖b z‖ * ‖y - x‖ * C := by
            gcongr
            exacts [hf z hz, (a z).le_opNorm _, (b z).le_opNorm _, hf z hz]
        _ = C * (‖a z‖ + ‖b z‖) * ‖y - x‖ := by ring
        _ ≤ C * K * ‖y - x‖ := by gcongr
  have hd : ∀ z ∈ U, HasFDerivAt f (derivativeOf f a b z) z := fun z hz =>
    hasFDerivAt_of_hasLineDerivAt (hU.mem_nhds hz) (by
      have h1 := ha.continuousOn.continuousAt (hU.mem_nhds hz)
      have h2 := hb.continuousOn.continuousAt (hU.mem_nhds hz)
      have h3 := hlip.continuousAt (hU.mem_nhds hz)
      unfold derivativeOf
      fun_prop) h
  refine ⟨contDiffOn_infty.2 fun k => ?_, fun z hz v => by rw [(hd z hz).fderiv]; rfl⟩
  induction k with
  | zero => exact contDiffOn_zero.2 hlip
  | succ k ih =>
    refine (contDiffOn_succ_iff_fderiv_of_isOpen hU).2
      ⟨fun z hz => (hd z hz).differentiableAt.differentiableWithinAt,
        fun h => absurd h (WithTop.natCast_ne_top k),
        ContDiffOn.congr ?_ fun z hz => (hd z hz).fderiv⟩
    have hk : (k : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    exact (((ContinuousLinearMap.mul ℝ 𝔸).contDiff.comp_contDiffOn ih).clm_comp (ha.of_le hk)).sub
      (((ContinuousLinearMap.mul ℝ 𝔸).flip.contDiff.comp_contDiffOn ih).clm_comp (hb.of_le hk))

end WebFoams
