/-
A closed curve with continuous velocity that is not smooth.
-/
import Mathlib.Analysis.Calculus.Deriv.Abs
import Canon.Lemmas.Manifold.FlatCircle

/-!
# A closed curve that is differentiable but not smooth

The curve `t ↦ (cos t, sin t, sin t |sin t|)` is an embedded circle in `ℝ³` with a velocity that is
continuous and never zero.  The curvature jumps at `(1, 0, 0)`, so its image is no smoothly embedded
circle: every smooth map from the circle into it stands still where it passes this point.

## Main definitions and results

* `Manifold.creasedCircle`: the curve as a continuous map from the circle.
* `Manifold.mfderiv_creasedCircle_ne_zero`: its velocity.
* `Manifold.isSmoothEmbedding_one_creasedCircle`: it is an embedding of class one.
* `Manifold.exists_mfderiv_eq_zero_of_range_creasedCircle`: its image is no union of smoothly
  immersed circles.
* `Manifold.iUnion_range_ne_range_creasedCircle`: in particular it is no union of smoothly embedded
  circles.
-/

open Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- The curve `t ↦ (cos t, sin t, sin t |sin t|)` as a map from the circle to `ℝ³`. -/
def creasedCircle : C(Circle, EuclideanSpace ℝ (Fin 3)) where
  toFun z := !₂[(z : ℂ).re, (z : ℂ).im, (z : ℂ).im * |(z : ℂ).im|]
  continuous_toFun := by fun_prop

theorem creasedCircle_exp (t : ℝ) : creasedCircle (Circle.exp t) =
    !₂[Real.cos t, Real.sin t, Real.sin t * |Real.sin t|] := by
  show !₂[(Circle.exp t : ℂ).re, (Circle.exp t : ℂ).im,
    (Circle.exp t : ℂ).im * |(Circle.exp t : ℂ).im|] = _
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The curve is an embedded circle. -/
theorem isEmbedding_creasedCircle : IsEmbedding creasedCircle := by
  refine (creasedCircle.continuous.isClosedEmbedding fun z w h => ?_).isEmbedding
  exact Circle.ext (Complex.ext (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h)
    (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h))

/-- The derivative of `x |x|` is `2 |x|`. -/
theorem hasDerivAt_mul_abs (x : ℝ) : HasDerivAt (fun y : ℝ => y * |y|) (2 * |x|) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · refine hasDerivAt_iff_isLittleO.2 ?_
    simp only [abs_zero, mul_zero, sub_zero, smul_zero]
    have h := (Asymptotics.isLittleO_one_iff ℝ).2 (continuous_abs.tendsto' (0 : ℝ) 0 abs_zero)
    exact ((Asymptotics.isBigO_refl (fun y : ℝ => y) (𝓝 0)).mul_isLittleO h).congr_right mul_one
  · have h := (hasDerivAt_id x).mul (hasDerivAt_abs hx)
    rwa [one_mul, id_eq, self_mul_sign, ← two_mul] at h

/-- The velocity of a curve in space from those of its coordinates. -/
theorem hasDerivAt_of_coord {c : ℝ → EuclideanSpace ℝ (Fin 3)} {v : EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} (h : ∀ i, HasDerivAt (fun s => c s i) (v i) t) : HasDerivAt c v t := by
  refine hasDerivAt_iff_hasFDerivAt.2 (hasFDerivWithinAt_univ.1
    (hasFDerivWithinAt_euclidean.2 fun i => ?_))
  refine (h i).hasFDerivAt.hasFDerivWithinAt.congr_fderiv ?_
  ext
  simp

/-- The velocity of the curve. -/
theorem hasDerivAt_creasedCircle (t : ℝ) : HasDerivAt (fun s => creasedCircle (Circle.exp s))
    !₂[-Real.sin t, Real.cos t, 2 * |Real.sin t| * Real.cos t] t := by
  have h : (fun s => creasedCircle (Circle.exp s)) =
      fun s => !₂[Real.cos s, Real.sin s, Real.sin s * |Real.sin s|] := funext creasedCircle_exp
  rw [h]
  refine hasDerivAt_of_coord fun i => ?_
  fin_cases i
  · exact Real.hasDerivAt_cos t
  · exact Real.hasDerivAt_sin t
  · exact (hasDerivAt_mul_abs (Real.sin t)).comp t (Real.hasDerivAt_sin t)

/-- The velocity of the curve is never zero. -/
theorem mfderiv_creasedCircle_ne_zero (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => creasedCircle (Circle.exp s)) t (1 : ℝ) ≠ 0 := fun h => by
  rw [mfderiv_eq_fderiv] at h
  have h' := (hasDerivAt_creasedCircle t).deriv.symm.trans h
  have h0 : -Real.sin t = 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h'
  have h1 : Real.cos t = 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h'
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- The curve is an embedding of class one. -/
theorem isSmoothEmbedding_one_creasedCircle :
    IsSmoothEmbedding (𝓡 1) (𝓡 3) 1 creasedCircle := by
  have hm : ContDiff ℝ 1 fun x : ℝ => x * |x| := by
    refine contDiff_one_iff_deriv.2 ⟨fun x => (hasDerivAt_mul_abs x).differentiableAt, ?_⟩
    rw [show deriv (fun x : ℝ => x * |x|) = fun x => 2 * |x| from
      funext fun x => (hasDerivAt_mul_abs x).deriv]
    fun_prop
  have hc : ContDiff ℝ 1 fun w : ℂ =>
      (!₂[w.re, w.im, w.im * |w.im|] : EuclideanSpace ℝ (Fin 3)) := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact Complex.reCLM.contDiff
    · exact Complex.imCLM.contDiff
    · exact hm.comp Complex.imCLM.contDiff
  have hs : ContMDiff (𝓡 1) (𝓡 3) 1 creasedCircle := hc.contMDiff.comp contMDiff_circle_coe
  refine isSmoothEmbedding_of_injective_mfderiv one_ne_zero hs
    isEmbedding_creasedCircle.injective fun z => ?_
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  exact injective_mfderiv_of_comp_circleExp (hs.mdifferentiableAt one_ne_zero) fun h =>
    mfderiv_creasedCircle_ne_zero t (DFunLike.congr_fun h (1 : ℝ))

/-- If `y` and `y |y|` are smooth functions of a real variable, then `y` has velocity zero at its
zeros. -/
theorem deriv_eq_zero_of_mul_abs {y z : ℝ → ℝ} (hy : ContDiff ℝ ∞ y) (hz : ContDiff ℝ ∞ z)
    (h : ∀ s, z s = y s * |y s|) {t : ℝ} (ht : y t = 0) : deriv y t = 0 := by
  by_contra hv
  have hyd := fun s => (hy.differentiable (by simp) s).hasDerivAt
  have hz' : deriv z = fun s => 2 * |y s| * deriv y s := funext fun s => by
    rw [show z = fun s => y s * |y s| from funext h]
    exact ((hasDerivAt_mul_abs (y s)).comp s (hyd s)).deriv
  have hzd : DifferentiableAt ℝ (deriv z) t := (contDiff_infty.1 hz 2).differentiable_deriv_two t
  have hyd' : DifferentiableAt ℝ (deriv y) t := (contDiff_infty.1 hy 2).differentiable_deriv_two t
  have habs : DifferentiableAt ℝ (fun s => |y s|) t := by
    refine (hzd.div (hyd'.const_mul 2) (mul_ne_zero two_ne_zero hv)).congr_of_eventuallyEq ?_
    filter_upwards [hyd'.continuousAt.eventually_ne hv] with s hs
    show |y s| = deriv z s / (2 * deriv y s)
    rw [hz']
    field_simp
  have hmin : IsLocalMin (fun s => |y s|) t := Eventually.of_forall fun s => by simp [ht]
  have h0 : HasDerivAt (fun s => |y s|) 0 t := hmin.deriv_eq_zero ▸ habs.hasDerivAt
  refine hv (HasDerivAt.deriv (hasDerivAt_iff_isLittleO.2 ?_))
  have h1 := hasDerivAt_iff_isLittleO.1 h0
  simp only [ht, abs_zero, sub_zero, smul_zero] at h1 ⊢
  exact Asymptotics.isLittleO_abs_left.1 h1

/-- A smooth closed curve in the image of the creased circle stands still at the point
`(1, 0, 0)`. -/
theorem mfderiv_eq_zero_of_mem_creasedCircle
    {c : C^∞⟮𝓡 1, Circle; 𝓡 3, EuclideanSpace ℝ (Fin 3)⟯} (hr : range c ⊆ range creasedCircle)
    {t : ℝ} (ht : c (Circle.exp t) = !₂[1, 0, 0]) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => c (Circle.exp s)) t (1 : ℝ) = 0 := by
  have hc : ContDiff ℝ ∞ fun s : ℝ => c (Circle.exp s) :=
    (c.contMDiff.comp contMDiff_circleExp).contDiff
  have hmem : ∀ s, c (Circle.exp s) 0 ≤ 1 ∧
      c (Circle.exp s) 2 = c (Circle.exp s) 1 * |c (Circle.exp s) 1| := fun s => by
    obtain ⟨z, hz⟩ := hr (mem_range_self (Circle.exp s))
    obtain ⟨a, rfl⟩ := Circle.exp_surjective z
    rw [← hz, creasedCircle_exp]
    exact ⟨Real.cos_le_one a, rfl⟩
  have h0 : c (Circle.exp t) 0 = 1 := by rw [ht]; rfl
  have h1 : c (Circle.exp t) 1 = 0 := by rw [ht]; rfl
  have v1 := deriv_eq_zero_of_mul_abs (contDiff_euclidean.1 hc 1) (contDiff_euclidean.1 hc 2)
    (fun s => (hmem s).2) h1
  rw [(hasDerivAt_coord c t 1).deriv] at v1
  have hmax : IsLocalMax (fun s => c (Circle.exp s) 0) t :=
    Eventually.of_forall fun s => (hmem s).1.trans h0.ge
  have v0 := hmax.hasDerivAt_eq_zero (hasDerivAt_coord c t 0)
  have v2 := (hasDerivAt_coord c t 2).unique
    (((hasDerivAt_mul_abs _).comp t (hasDerivAt_coord c t 1)).congr_of_eventuallyEq
      (Eventually.of_forall fun s => (hmem s).2))
  rw [h1, abs_zero, mul_zero, zero_mul] at v2
  refine PiLp.ext fun i => ?_
  fin_cases i
  exacts [v0, v1, v2]

/-- The image of the creased circle is no union of immersed circles: if smooth maps from the circle
cover exactly this image, then one of them stands still somewhere. -/
theorem exists_mfderiv_eq_zero_of_range_creasedCircle {ι : Type*}
    {c : ι → C^∞⟮𝓡 1, Circle; 𝓡 3, EuclideanSpace ℝ (Fin 3)⟯}
    (h : range creasedCircle = ⋃ k, range (c k)) :
    ∃ (k : ι) (t : ℝ),
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => c k (Circle.exp s)) t (1 : ℝ) = 0 := by
  have h1 : (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ range creasedCircle :=
    ⟨Circle.exp 0, by rw [creasedCircle_exp]; simp⟩
  obtain ⟨k, z, hz⟩ := mem_iUnion.1 (h ▸ h1)
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  exact ⟨k, t, mfderiv_eq_zero_of_mem_creasedCircle (h ▸ subset_iUnion (fun k => range (c k)) k) hz⟩

/-- The image of the creased circle is no union of smoothly embedded circles. -/
theorem iUnion_range_ne_range_creasedCircle {ι : Type*} {e : ι → Circle → EuclideanSpace ℝ (Fin 3)}
    (he : ∀ i, IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (e i)) :
    ⋃ i, range (e i) ≠ range creasedCircle := fun h => by
  obtain ⟨k, t, h0⟩ := exists_mfderiv_eq_zero_of_range_creasedCircle
    (c := fun i => ⟨e i, (he i).contMDiff⟩) h.symm
  exact ((he k).comp_circleExp (by simp)).2.2.1 t (ContinuousLinearMap.ext_ring h0)

end Manifold
