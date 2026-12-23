/-
The reference solid torus as the closed tube of a circle.
-/
import Canon.Knot.Tube
import Canon.Lemmas.Manifold3.TunnelFilling.Basic
import Canon.Lemmas.Manifold3.TunnelFilling.ReferenceFunction
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The tube of the reference solid torus

The reference solid torus `z² ≤ torusFn t x y²` is the closed tube of a round circle: in the
half-plane at the angle `θ` the disc coordinate `W`, bent into a ball, is `(x² + y², z)` up to a
translation and a scaling.

## Main definitions and results

* `Manifold3.TunnelFilling.refKnot`, `Manifold3.TunnelFilling.refTube`: the circle and its tube.
* `Manifold3.TunnelFilling.mem_closedTube_refTube`: the closed tube is the solid torus.
-/

open scoped Manifold ContDiff Topology
open Set Real

noncomputable section

namespace Manifold3.TunnelFilling

variable {t : ℕ}

/-- The squared radius of the ball into which the discs of the tube are bent. -/
def tubeBound (t : ℕ) : ℝ := (1 + inner t ^ 2) / margin t

/-- The bound of the bend exceeds one. -/
theorem one_lt_tubeBound (t : ℕ) : 1 < tubeBound t := by
  rw [tubeBound, one_lt_div (margin_pos t), margin]
  nlinarith [pow_pos (inner_pos t) 2]

/-- The squared distance from the axis at the bent disc coordinate `b`. -/
def tubeSq (t : ℕ) (b : ℂ) : ℝ := (1 + inner t ^ 2) / 2 + margin t / 2 * b.re

/-- Inside the ball of the bend the squared distance from the axis is positive. -/
theorem tubeSq_pos {b : ℂ} (hb : ‖b‖ ^ 2 < tubeBound t) : 0 < tubeSq t b := by
  have hK := one_lt_tubeBound t
  have hm := margin_pos t
  have hre : |b.re| < tubeBound t := by
    refine abs_lt_of_sq_lt_sq ?_ (by linarith)
    nlinarith [Complex.abs_re_le_norm b, abs_nonneg b.re, sq_abs b.re]
  have h : -(1 + inner t ^ 2) < margin t * b.re := by
    have h1 : margin t * -(tubeBound t) < margin t * b.re :=
      mul_lt_mul_of_pos_left (abs_lt.1 hre).1 hm
    rwa [mul_neg, tubeBound, mul_div_cancel₀ _ hm.ne'] at h1
  unfold tubeSq
  linarith

/-- The point of space with angle `θ` and disc coordinate `W`, for `p = (θ, W)`. -/
def tubePoint (t : ℕ) (p : ℝ × ℂ) : E3 :=
  !₂[√(tubeSq t (bend (tubeBound t) p.2)) * cos p.1,
    √(tubeSq t (bend (tubeBound t) p.2)) * sin p.1,
    margin t / 2 * (bend (tubeBound t) p.2).im]

/-- The bent disc coordinate of a point of space. -/
def tubeDisc (t : ℕ) (q : E3) : ℂ :=
  Complex.equivRealProdCLM.symm
    ((q 0 ^ 2 + q 1 ^ 2 - (1 + inner t ^ 2) / 2) / (margin t / 2), q 2 / (margin t / 2))

/-- The bent disc coordinate of a point of the tube. -/
theorem tubeDisc_tubePoint (t : ℕ) (p : ℝ × ℂ) :
    tubeDisc t (tubePoint t p) = bend (tubeBound t) p.2 := by
  have hm := (margin_pos t).ne'
  have h := tubeSq_pos (norm_bend_sq_lt (one_lt_tubeBound t) p.2)
  apply Complex.ext <;>
    simp only [tubeDisc, tubePoint, Complex.equivRealProdCLM_symm_apply_re,
      Complex.equivRealProdCLM_symm_apply_im, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
  · rw [mul_pow, mul_pow, Real.sq_sqrt h.le, ← mul_add, cos_sq_add_sin_sq, mul_one, tubeSq]
    field_simp
    ring
  · field_simp

/-- The parametrisation of the tube is smooth. -/
theorem contDiff_tubePoint (t : ℕ) : ContDiff ℝ ∞ (tubePoint t) := by
  have hb : ContDiff ℝ ∞ fun p : ℝ × ℂ => bend (tubeBound t) p.2 :=
    (contDiff_bend (one_lt_tubeBound t)).comp contDiff_snd
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℂ => √(tubeSq t (bend (tubeBound t) p.2)) :=
    (contDiff_const.add (contDiff_const.mul (Complex.reCLM.contDiff.comp hb))).sqrt fun p =>
      (tubeSq_pos (norm_bend_sq_lt (one_lt_tubeBound t) p.2)).ne'
  rw [contDiff_piLp]
  intro i
  fin_cases i <;> simp only [tubePoint, PiLp.toLp_apply, Matrix.cons_val, Fin.reduceFinMk]
  exacts [hs.mul contDiff_fst.cos, hs.mul contDiff_fst.sin,
    contDiff_const.mul (Complex.imCLM.contDiff.comp hb)]

/-- Two parameters of one point have one disc coordinate and differ by periods. -/
theorem tubePoint_injective {p q : ℝ × ℂ} (h : tubePoint t p = tubePoint t q) :
    p.2 = q.2 ∧ ∃ k : ℤ, p.1 - q.1 = k * (2 * π) := by
  have hK := one_lt_tubeBound t
  have h1 := congrArg (tubeDisc t) h
  rw [tubeDisc_tubePoint, tubeDisc_tubePoint] at h1
  have hW : p.2 = q.2 := by rw [← unbend_bend hK p.2, h1, unbend_bend hK]
  have hs := Real.sqrt_pos.2 (tubeSq_pos (norm_bend_sq_lt hK q.2))
  have hc := congrArg (· 0) h
  have hn := congrArg (· 1) h
  simp only [tubePoint, PiLp.toLp_apply, Matrix.cons_val, hW] at hc hn
  refine ⟨hW, ?_⟩
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj
    (mul_left_cancel₀ hs.ne' hc) (mul_left_cancel₀ hs.ne' hn))
  exact ⟨k, by rw [hk]; ring⟩

/-- The differential of the parametrisation is injective. -/
theorem fderiv_tubePoint_injective (t : ℕ) (p : ℝ × ℂ) :
    Function.Injective (fderiv ℝ (tubePoint t) p) := by
  have hK := one_lt_tubeBound t
  rw [injective_iff_map_eq_zero]
  rintro ⟨a, W⟩ hv
  have hT : HasFDerivAt (tubePoint t) (fderiv ℝ (tubePoint t) p) p :=
    ((contDiff_tubePoint t).differentiable (by simp) p).hasFDerivAt
  have hD : ContDiff ℝ ∞ (tubeDisc t) := by
    have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : E3 => q i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    exact Complex.equivRealProdCLM.symm.contDiff.comp
      ((((((hc 0).pow 2).add ((hc 1).pow 2)).sub contDiff_const).div_const _).prodMk
        ((hc 2).div_const _))
  have hG : ContDiffAt ℝ ∞ (unbend (tubeBound t) ∘ tubeDisc t) (tubePoint t p) := by
    refine ContDiffAt.comp _ ?_ hD.contDiffAt
    rw [tubeDisc_tubePoint]
    exact contDiffAt_unbend hK (norm_bend_sq_lt hK p.2)
  have hcomp : HasFDerivAt (Prod.snd : ℝ × ℂ → ℂ)
      ((fderiv ℝ (unbend (tubeBound t) ∘ tubeDisc t) (tubePoint t p)).comp
        (fderiv ℝ (tubePoint t) p)) p := by
    refine ((hG.differentiableAt (by simp)).hasFDerivAt.comp p hT).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => ?_)
    simp only [Function.comp_apply, tubeDisc_tubePoint, unbend_bend hK]
  have hW : W = 0 := by
    have := DFunLike.congr_fun (hasFDerivAt_snd.unique hcomp) (a, W)
    simpa [hv] using this
  subst hW
  have hline : HasDerivAt (fun s => tubePoint t (s, p.2)) (fderiv ℝ (tubePoint t) p (1, 0)) p.1 :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, p.2)) p.1 hT
      (HasDerivAt.prodMk (hasDerivAt_id' p.1) (hasDerivAt_const p.1 p.2))
  have h0 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt p.1
    hline).unique (((hasDerivAt_cos p.1).const_mul (√(tubeSq t (bend (tubeBound t) p.2)))))
  have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt p.1
    hline).unique (((hasDerivAt_sin p.1).const_mul (√(tubeSq t (bend (tubeBound t) p.2)))))
  have hs := Real.sqrt_pos.2 (tubeSq_pos (norm_bend_sq_lt hK p.2))
  have ha : fderiv ℝ (tubePoint t) p (a, 0) = a • fderiv ℝ (tubePoint t) p (1, 0) := by
    rw [← map_smul, Prod.smul_mk, smul_eq_mul, mul_one, smul_zero]
  rw [ha] at hv
  rcases smul_eq_zero.1 hv with h | h
  · rw [h]
    rfl
  · rw [h, map_zero, eq_comm, mul_eq_zero, or_iff_right hs.ne'] at h0 h1
    have := sin_sq_add_cos_sq p.1
    rw [neg_eq_zero.1 h0, h1] at this
    norm_num at this

/-- The core circle of the reference solid torus. -/
def refKnot (t : ℕ) : Knot.Link (𝓡 3) E3 1 where
  toFun _ θ := tubePoint t (θ, 0)
  contMDiff' _ :=
    contMDiff_iff_contDiff.2 ((contDiff_tubePoint t).comp (contDiff_id.prodMk contDiff_const))
  periodic' _ θ := by simp [tubePoint]
  mfderiv_ne_zero' _ θ h := by
    rw [mfderiv_eq_fderiv] at h
    have h1 : fderiv ℝ (tubePoint t) (θ, 0) (1, 0) = 0 := by
      have h2 : HasDerivAt (fun s => tubePoint t (s, 0)) (fderiv ℝ (tubePoint t) (θ, 0) (1, 0)) θ :=
        ((contDiff_tubePoint t).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ
          (HasDerivAt.prodMk (hasDerivAt_id' θ) (hasDerivAt_const θ (0 : ℂ)))
      rw [← h2.deriv]
      exact congrArg (fun L : ℝ →L[ℝ] E3 => L 1) h
    simpa using fderiv_tubePoint_injective t (θ, 0) (h1.trans (map_zero _).symm)
  injective' _ _ _ _ h := ⟨Subsingleton.elim _ _, (tubePoint_injective h).2⟩

/-- The tube of the core circle. -/
def refTube (t : ℕ) : Knot.Tube (refKnot t) where
  toFun _ := tubePoint t
  contMDiff' _ := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contMDiff_iff_contDiff.2 (contDiff_tubePoint t)
  periodic' _ θ W := by simp [tubePoint]
  mfderiv_injective' _ p := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
    exact fderiv_tubePoint_injective t p
  injective' _ _ s θ W W' h := ⟨Subsingleton.elim _ _, tubePoint_injective h⟩
  core' _ θ := rfl

/-- **The closed tube is the reference solid torus.** -/
theorem mem_closedTube_refTube {q : E3} :
    q ∈ (refTube t).closedTube ↔ q 2 ^ 2 ≤ torusFn t (q 0) (q 1 ^ 2) := by
  have hK := one_lt_tubeBound t
  have hm := margin_pos t
  have hkey : ‖tubeDisc t q‖ ^ 2 ≤ 1 ↔ q 2 ^ 2 ≤ torusFn t (q 0) (q 1 ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, tubeDisc,
      Complex.equivRealProdCLM_symm_apply_re, Complex.equivRealProdCLM_symm_apply_im, torusFn]
    rw [div_mul_div_comm (q 2) (margin t / 2), div_mul_div_comm, ← add_div,
      div_le_one (by positivity)]
    unfold margin
    constructor <;> intro h <;> nlinarith
  simp only [Knot.Tube.closedTube, mem_iUnion, mem_image, mem_prod, mem_univ, true_and,
    mem_closedBall_zero_iff]
  constructor
  · rintro ⟨_, p, hp, rfl⟩
    refine hkey.1 ?_
    show ‖tubeDisc t (tubePoint t p)‖ ^ 2 ≤ 1
    rw [tubeDisc_tubePoint, norm_bend_sq hK, ← not_lt, ← bendSq_one hK,
      (strictMono_bendSq hK).lt_iff_lt]
    nlinarith [norm_nonneg p.2]
  · intro hq
    set b := tubeDisc t q
    have hb : ‖b‖ ^ 2 ≤ 1 := hkey.2 hq
    have hbK : ‖b‖ ^ 2 < tubeBound t := hb.trans_lt hK
    refine ⟨0, (Complex.arg ⟨q 0, q 1⟩, unbend (tubeBound t) b), ?_, ?_⟩
    · have h1 : ‖unbend (tubeBound t) b‖ ^ 2 ≤ 1 := by
        rw [← (strictMono_bendSq hK).le_iff_le, bendSq_one hK, ← norm_bend_sq hK,
          bend_unbend hK hbK]
        exact hb
      exact (sq_le_one_iff₀ (norm_nonneg _)).1 h1
    · show tubePoint t _ = q
      have hsq : tubeSq t b = q 0 ^ 2 + q 1 ^ 2 := by
        simp only [b, tubeSq, tubeDisc, Complex.equivRealProdCLM_symm_apply_re]
        field_simp
        ring
      have hnorm : √(tubeSq t b) = ‖(⟨q 0, q 1⟩ : ℂ)‖ := by
        rw [hsq, Complex.norm_eq_sqrt_sq_add_sq]
      ext i
      fin_cases i <;> simp only [tubePoint, bend_unbend hK hbK, PiLp.toLp_apply, Matrix.cons_val,
        Fin.reduceFinMk, hnorm]
      · exact Complex.norm_mul_cos_arg _
      · exact Complex.norm_mul_sin_arg _
      · simp only [b, tubeDisc, Complex.equivRealProdCLM_symm_apply_im]
        field_simp

end Manifold3.TunnelFilling
