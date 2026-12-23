import Canon.Other.Proofs.Lemmas.Manifold.ImmersionDifferential
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Knot.Basic
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The height along a knot carried by a flow

When a gradient-like flow carries a smoothly embedded circle, the height along the circle has
nonzero derivative off its two zeros, so it increases on the upper arc and decreases on the lower.

## Main results

* `LinearZeroFlow.CarriesKnot.deriv_height_ne_zero`;
* `LinearZeroFlow.CarriesKnot.deriv_height_pos`, `deriv_height_neg`.
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology Real

namespace Canon.LinearZeroFlow.CarriesKnot

local instance : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩

variable {M : ClosedOrientedManifold 3} {H : LinearZeroFlow M} {K : Circle → M.carrier}
  (h : H.CarriesKnot K) (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K) {f : M.carrier → ℝ}
  (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hg : IsGradientLike f H.field)
include h hK

omit h in
/-- The curve in the angle has nonzero velocity. -/
theorem curveVelocity_ne_zero (θ : ℝ) :
    curveVelocity (𝓡 3) (fun s => K (Circle.exp s)) θ ≠ 0 := fun h0 => by
  have hc := mfderiv_comp θ (hK.isImmersion.contMDiff.mdifferentiableAt (by simp))
    (contMDiff_circleExp.mdifferentiableAt (n := ∞) (by simp))
  have h1 : mfderiv (𝓡 1) (𝓡 3) K (Circle.exp θ)
      (mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp θ (1 : ℝ)) = 0 :=
    (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1) hc).symm.trans h0
  have h2 : mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp θ (1 : ℝ) = 0 :=
    Manifold.injective_mfderiv_of_isImmersionAt (hK.isImmersion.isImmersionAt _) (by simp)
      (h1.trans (map_zero _).symm)
  let v : Circle → ℂ := Subtype.val
  have hv : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ v := contMDiff_coe_sphere
  have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (v ∘ Circle.exp) θ (1 : ℝ) = 0 := by
    rw [mfderiv_comp θ (hv.mdifferentiableAt (by simp))
      (contMDiff_circleExp.mdifferentiableAt (n := ∞) (by simp))]
    exact (congrArg (fun w => mfderiv (𝓡 1) 𝓘(ℝ, ℂ) v _ w) h2).trans
      (ContinuousLinearMap.map_zero _)
  rw [mfderiv_eq_fderiv] at h3
  have he : HasDerivAt (fun u : ℝ => (Circle.exp u : ℂ))
      ((Circle.exp θ : ℂ) * Complex.I) θ := by
    simpa [Circle.coe_exp] using ((hasDerivAt_id θ).ofReal_comp.mul_const Complex.I).cexp
  have h4 : deriv (fun u : ℝ => (Circle.exp u : ℂ)) θ = 0 := by
    rw [← fderiv_apply_one_eq_deriv]
    exact h3
  rw [he.deriv] at h4
  simp at h4

include hf

omit h in
/-- The height along the curve is differentiable in the angle. -/
theorem differentiable_height : Differentiable ℝ fun s => f (K (Circle.exp s)) :=
  (contMDiff_iff_contDiff.1 (hf.comp (hK.isImmersion.contMDiff.comp contMDiff_circleExp)))
    |>.differentiable (by simp)

include hg

/-- Off the critical points the height along the curve has nonzero derivative. -/
theorem deriv_height_ne_zero {θ : ℝ} (hx : ¬ IsCriticalPoint (𝓡 3) f (K (Circle.exp θ))) :
    deriv (fun s => f (K (Circle.exp s))) θ ≠ 0 := fun h0 => by
  set c := fun s => K (Circle.exp s)
  have hc : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ c := hK.isImmersion.contMDiff.comp contMDiff_circleExp
  obtain ⟨ψ, hψ, hleft⟩ := exists_contMDiffAt_leftInverse hc (curveVelocity_ne_zero hK θ)
  have hmap : map c (𝓝 θ) = 𝓝[range K] c θ := by
    show map (K ∘ Circle.exp) (𝓝 θ) = _
    rw [← map_map, isLocalHomeomorph_circleExp.map_nhds_eq, hK.isEmbedding.map_nhds_eq]
  have hev : ∀ᶠ y in 𝓝[range K] c θ, c (ψ y) = y := by
    rw [← hmap, eventually_map]
    exact hleft.mono fun u hu => congrArg c hu
  have hfl : Tendsto (fun t => H.flow t (c θ)) (𝓝 0) (𝓝[range K] c θ) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => h.flow_mem t _⟩
    have := (H.isFlow.continuous.comp
      (continuous_id.prodMk (continuous_const (y := c θ)))).tendsto (0 : ℝ)
    simpa [Function.comp_def, H.isFlow.map_zero] using this
  set u := fun t => ψ (H.flow t (c θ))
  have hu0 : u 0 = θ := by
    show ψ (H.flow 0 (c θ)) = θ
    rw [H.isFlow.map_zero]
    exact hleft.self_of_nhds
  have hu : DifferentiableAt ℝ u 0 := by
    have h1 : ContMDiffAt 𝓘(ℝ) (𝓡 3) ∞ (fun t => H.flow t (c θ)) 0 :=
      (H.isFlow.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).contMDiffAt
    exact (contMDiffAt_iff_contDiffAt.1
      (ContMDiffAt.comp_of_eq (f := fun t => H.flow t (c θ)) hψ h1 (H.isFlow.map_zero _)))
      |>.differentiableAt (by simp)
  have hd : HasDerivAt (fun t => f (c (u t))) 0 0 := by
    have hg' : HasDerivAt (fun s => f (c s)) 0 (u 0) := by
      rw [hu0, ← h0]
      exact (differentiable_height hK hf θ).hasDerivAt
    have := hg'.comp 0 hu.hasDerivAt
    rwa [zero_mul] at this
  have hd' : HasDerivAt (fun t => f (H.flow t (c θ))) 0 0 :=
    hd.congr_of_eventuallyEq ((hfl.eventually hev).mono fun t ht => (congrArg f ht).symm)
  have hpos := hg.2.1 _ hx
  have hd'' := H.isFlow.hasDerivAt_comp (hf.mdifferentiable (by simp)) (c θ) 0
  rw [H.isFlow.map_zero] at hd''
  rw [hd''.unique hd'] at hpos
  exact lt_irrefl 0 hpos

omit h hK hf hg in
/-- A function without critical points inside an interval which takes a larger value at the
right end increases. -/
private theorem deriv_pos_of_ne_zero {g : ℝ → ℝ} (hg : Differentiable ℝ g) {a b : ℝ}
    (hne : ∀ s ∈ Ioo a b, deriv g s ≠ 0) (hab : a < b) (hlt : g a < g b) :
    ∀ s ∈ Ioo a b, 0 < deriv g s := by
  refine (hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioo a b)
    (fun s _ => (hg s).hasDerivAt.hasDerivWithinAt) hne).resolve_left fun hneg => ?_
  exact (strictAntiOn_of_deriv_neg (convex_Icc a b) hg.continuous.continuousOn
    (by rwa [interior_Icc]) (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab).asymm hlt

omit h hK hf hg in
/-- The derivative of the height at an angle is that at the argument of its point. -/
private theorem deriv_periodic_eq (K : Circle → M.carrier) (f : M.carrier → ℝ) (θ : ℝ) :
    deriv (fun s => f (K (Circle.exp s))) θ =
      deriv (fun s => f (K (Circle.exp s))) (Complex.arg (Circle.exp θ : ℂ)) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp θ)).symm
  conv_lhs => rw [hm]
  rw [← deriv_comp_add_const]
  refine congrArg (fun F => deriv F _) (funext fun s => ?_)
  simp [Circle.exp_add]

omit h hK hf hg in
/-- The angle `π` is the point `-1`. -/
private theorem circleExp_pi : Circle.exp π = -1 :=
  Circle.ext (by simp [Circle.coe_exp])

variable (hcrit : ∀ p, IsCriticalPoint (𝓡 3) f p → ∃ i, p ∈ H.zeros i) (h0 : f (K 1) = 0)
  (h3 : f (K (-1)) = 3)
include hcrit h0 h3

/-- Where the curve is in its upper arc the height increases along it. -/
theorem deriv_height_pos {θ : ℝ} (hθ : 0 < (Circle.exp θ : ℂ).im) :
    0 < deriv (fun s => f (K (Circle.exp s))) θ := by
  set g := fun s => f (K (Circle.exp s))
  have hne : ∀ s ∈ Ioo 0 π, deriv g s ≠ 0 := fun s hs => h.deriv_height_ne_zero hK hf hg
    fun hc => by
      obtain ⟨i, hi⟩ := hcrit _ hc
      have him : 0 < (Circle.exp s : ℂ).im := by
        simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] using
          Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2
      rcases h.eq_or_eq_of_mem_zeros hi with e | e <;> simp [e] at him
  have key := deriv_pos_of_ne_zero (differentiable_height hK hf) hne Real.pi_pos
    (by simp [h0, h3, circleExp_pi])
  set a := Complex.arg (Circle.exp θ : ℂ)
  rw [show deriv g θ = deriv g a from deriv_periodic_eq K f θ]
  refine key a ⟨?_, Complex.arg_lt_pi_iff.2 (Or.inr hθ.ne')⟩
  refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hθ.le) fun e => ?_
  have := Complex.arg_eq_zero_iff.1 e.symm
  exact hθ.ne' this.2

/-- Where the curve is in its lower arc the height decreases along it. -/
theorem deriv_height_neg {θ : ℝ} (hθ : (Circle.exp θ : ℂ).im < 0) :
    deriv (fun s => f (K (Circle.exp s))) θ < 0 := by
  set g := fun s => f (K (Circle.exp s))
  have hne : ∀ s ∈ Ioo (-π) 0, deriv (fun u => -g u) s ≠ 0 := fun s hs => by
    rw [deriv.fun_neg, neg_ne_zero]
    refine h.deriv_height_ne_zero hK hf hg fun hc => ?_
    obtain ⟨i, hi⟩ := hcrit _ hc
    have him : (Circle.exp s : ℂ).im < 0 := by
      simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] using
        Real.sin_neg_of_neg_of_neg_pi_lt hs.2 hs.1
    rcases h.eq_or_eq_of_mem_zeros hi with e | e <;> simp [e] at him
  have key := deriv_pos_of_ne_zero (differentiable_height hK hf).neg hne
    (neg_lt_zero.2 Real.pi_pos) (by simp [h0, h3, Circle.exp_neg, circleExp_pi])
  set a := Complex.arg (Circle.exp θ : ℂ)
  rw [show deriv g θ = deriv g a from deriv_periodic_eq K f θ]
  have := key a ⟨Complex.neg_pi_lt_arg _, Complex.arg_neg_iff.2 hθ⟩
  rwa [deriv.neg, neg_pos] at this

end Canon.LinearZeroFlow.CarriesKnot

end
