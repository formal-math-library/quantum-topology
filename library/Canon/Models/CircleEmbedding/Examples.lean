import Canon.Models.CircleEmbedding.Assembly
import Canon.Models.CircleEmbedding.Tests
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

namespace KnotEmbedding

open Function Set Real Topology Manifold
open scoped ContDiff Manifold

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Two knots with disjoint images make a link of two components. -/
theorem isLinkMap_pair {f g : Circle → ℝ³} (hf : IsKnotMap f) (hg : IsKnotMap g)
    (h : ∀ z w, f z ≠ g w) : IsLinkMap fun p : Fin 2 × Circle => ![f, g] p.1 p.2 := by
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · rintro ⟨i, z⟩ ⟨j, w⟩ hzw
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hzw
    · exact Prod.ext rfl (hf.1 hzw)
    · exact absurd hzw (h z w)
    · exact absurd hzw.symm (h w z)
    · exact Prod.ext rfl (hg.1 hzw)
  · fin_cases i
    exacts [hf.2.1, hg.2.1]
  · fin_cases i
    exacts [hf.2.2, hg.2.2]

/-- The circle `t ↦ (1 + cos t, 0, sin t)` in the plane `y = 0`, through the centre of the plane
circle. -/
noncomputable def hopfCircleMap (z : Circle) : ℝ³ := !₂[1 + (z : ℂ).re, 0, (z : ℂ).im]

/-- The circle `t ↦ (1 + cos t, 0, sin t)` carries the fields of a knot. -/
theorem isKnotMap_hopfCircleMap : IsKnotMap hopfCircleMap := by
  refine ⟨fun z w h => ?_, ?_, fun t => ?_⟩
  · have h0 := congrArg (· 0) h
    have h2 := congrArg (· 2) h
    simp only [hopfCircleMap, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, add_right_inj] at h0 h2
    exact Circle.ext (Complex.ext h0 h2)
  · simp only [hopfCircleMap, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    exact contDiff_euclidean.2 fun i => by
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop
  · simp only [hopfCircleMap, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    have hd : HasDerivAt (fun t => ![1 + cos t, 0, sin t]) ![-sin t, 0, cos t] t :=
      hasDerivAt_pi.2 fun i => by
        fin_cases i
        exacts [(hasDerivAt_cos t).const_add 1, hasDerivAt_const t (0 : ℝ), hasDerivAt_sin t]
    have hd' : HasDerivAt (fun t => !₂[1 + cos t, 0, sin t]) !₂[-sin t, 0, cos t] t :=
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t hd
    rw [hd'.deriv]
    intro h
    have h0 := congrArg (· 0) h
    have h2 := congrArg (· 2) h
    simp only [PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, neg_eq_zero] at h0 h2
    simpa [h0, h2] using sin_sq_add_cos_sq t

/-- The Hopf link as a bare map: the plane circle `(cos t, sin t, 0)` and the circle
`(1 + cos t, 0, sin t)`, which passes once through the disc bounded by the first. -/
noncomputable def hopfLinkMap (p : Fin 2 × Circle) : ℝ³ := ![planeCircle, hopfCircleMap] p.1 p.2

/-- The Hopf link carries the fields of a link: its two circles do not meet. -/
theorem isLinkMap_hopfLinkMap : IsLinkMap hopfLinkMap :=
  isLinkMap_pair isKnotMap_planeCircle_of_embedding isKnotMap_hopfCircleMap fun z w h => by
    have h0 : (z : ℂ).re = 1 + (w : ℂ).re := congrArg (· 0) h
    have h1 : (z : ℂ).im = 0 := congrArg (· 1) h
    have h2 : (0 : ℝ) = (w : ℂ).im := congrArg (· 2) h
    have hz := Complex.sq_norm (z : ℂ)
    have hw := Complex.sq_norm (w : ℂ)
    rw [Circle.norm_coe, one_pow, Complex.normSq_apply, h0, h1] at hz
    rw [Circle.norm_coe, one_pow, Complex.normSq_apply, ← h2] at hw
    nlinarith

/-- The Hopf link is accepted: it is a smooth link embedding. -/
theorem isSmoothLinkEmbedding_hopfLinkMap : IsSmoothLinkEmbedding hopfLinkMap :=
  (linkIffSmoothEmbedding 2 hopfLinkMap).1 isLinkMap_hopfLinkMap

/-- The doubled plane circle is rejected by the fields side: it is not injective. -/
theorem not_isLinkMap_doubled : ¬ IsLinkMap (fun p : Fin 2 × Circle => planeCircle p.2) :=
  fun h => absurd (congrArg Prod.fst (h.1 (show planeCircle (((0 : Fin 2), (1 : Circle))).2 =
    planeCircle (((1 : Fin 2), (1 : Circle))).2 from rfl))) (by decide)

/-- The figure eight is `t ↦ (sin t, sin t cos t, 0)`. -/
theorem eight_exp (t : ℝ) : eight (Circle.exp t) = !₂[sin t, sin t * cos t, 0] := by
  simp only [eight, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The figure eight is a smooth immersion: its velocity `(cos t, cos 2t, 0)` never vanishes. -/
theorem isImmersion_eight : IsImmersion (𝓡 1) 𝓘(ℝ, ℝ³) ∞ eight := by
  have e : (fun t => eight (Circle.exp t)) = fun t => !₂[sin t, sin t * cos t, 0] :=
    funext eight_exp
  refine isImmersion_of_lift ?_ fun t => ?_ <;> rw [e]
  · exact contDiff_euclidean.2 fun i => by
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop
  · have hd : HasDerivAt (fun t => ![sin t, sin t * cos t, 0])
        ![cos t, cos t * cos t + sin t * -sin t, 0] t := hasDerivAt_pi.2 fun i => by
      fin_cases i
      exacts [hasDerivAt_sin t, (hasDerivAt_sin t).mul (hasDerivAt_cos t), hasDerivAt_const _ _]
    have hd' : HasDerivAt (fun t => !₂[sin t, sin t * cos t, 0])
        !₂[cos t, cos t * cos t + sin t * -sin t, 0] t :=
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t hd
    rw [hd'.deriv]
    intro h
    have h0 : cos t = 0 := congrArg (· 0) h
    have h1 : cos t * cos t + sin t * -sin t = 0 := congrArg (· 1) h
    nlinarith [sin_sq_add_cos_sq t]

/-- The two clauses of a smooth embedding are independent: the figure eight is an immersion and
not a topological embedding; the cusp is a topological embedding and not an immersion. -/
theorem immersion_embedding_independent :
    (IsImmersion (𝓡 1) 𝓘(ℝ, ℝ³) ∞ eight ∧ ¬ IsEmbedding eight) ∧
      (IsEmbedding cusp ∧ ¬ IsImmersion (𝓡 1) 𝓘(ℝ, ℝ³) ∞ cusp) :=
  ⟨⟨isImmersion_eight, fun h => Circle.neg_ne_self 1 (h.injective eight_one_eq).symm⟩,
    ⟨isEmbedding_cusp, not_isImmersion_cusp⟩⟩

/-- The curve `t ↦ (cos t, sin t, g (sin t))`, `g = expNegInvGlue`: smooth, not analytic (not
proved here: it is flat on the lower half circle without being flat everywhere). -/
noncomputable def glueCircle (z : Circle) : ℝ³ :=
  !₂[(z : ℂ).re, (z : ℂ).im, expNegInvGlue (z : ℂ).im]

/-- The curve `(cos t, sin t, g (sin t))` carries the fields of a knot. -/
theorem isKnotMap_glueCircle : IsKnotMap glueCircle := by
  refine ⟨fun z w h => ?_, ?_, fun t => ?_⟩
  · have h0 := congrArg (· 0) h; have h1 := congrArg (· 1) h
    simp only [glueCircle, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact Circle.ext (Complex.ext h0 h1)
  · simp only [glueCircle, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    exact contDiff_euclidean.2 fun i => by
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exacts [contDiff_cos, contDiff_sin, (expNegInvGlue.contDiff (n := ⊤)).comp contDiff_sin]
  · simp only [glueCircle, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    have hg : HasDerivAt (fun t => expNegInvGlue (sin t))
        (deriv expNegInvGlue (sin t) * cos t) t :=
      ((expNegInvGlue.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp t
        (hasDerivAt_sin t)
    have hd : HasDerivAt (fun t => ![cos t, sin t, expNegInvGlue (sin t)])
        ![-sin t, cos t, deriv expNegInvGlue (sin t) * cos t] t :=
      hasDerivAt_pi.2 fun i => by
        fin_cases i
        exacts [hasDerivAt_cos t, hasDerivAt_sin t, hg]
    have hd' : HasDerivAt (fun t => !₂[cos t, sin t, expNegInvGlue (sin t)])
        !₂[-sin t, cos t, deriv expNegInvGlue (sin t) * cos t] t :=
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t hd
    rw [hd'.deriv]
    intro h; have h0 := congrArg (· 0) h; have h1 := congrArg (· 1) h
    simp only [PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, neg_eq_zero] at h0 h1
    simpa [h0, h1] using sin_sq_add_cos_sq t

/-- The smooth, non-analytic (not proved here) curve `(cos t, sin t, g (sin t))` is a smooth
embedding (smoothness `∞`, not `ω`). -/
theorem isSmoothEmbedding_glueCircle : IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℝ³) ∞ glueCircle :=
  (knotIffSmoothEmbedding glueCircle).1 isKnotMap_glueCircle

end KnotEmbedding
