/-
Local behaviour of holomorphic curves into the plane for a varying almost complex structure.
-/
import Canon.Lemmas.RiemannSurface.Similarity.Principle
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Holomorphic curves into the plane

A map `f` of planar domains with `∂f/∂y = j (z, f z) ∂f/∂x`, for complex structures `j` that
depend on the point of the domain and of the target, behaves like a holomorphic function: after
the frame that carries `j` to `i` both `f - f z₀` and `∂f/∂x` satisfy a scalar Cauchy–Riemann
inequality, so they vanish identically or at an isolated point with a finite order.  So a
non-constant curve has isolated critical points, discrete fibres and is open.

## Main results

* `CauchyTransform.eventually_eq_zero_or_exists_pow_of_field`: the order of a solution.
* `CauchyTransform.eventually_eq_or_eventually_ne`: discrete fibres.
* `CauchyTransform.eventually_regular`: isolated critical points.
* `CauchyTransform.image_mem_nhds`: a non-constant curve is open.
-/

open Set Filter Complex Metric Function
open scoped Topology ContDiff ComplexConjugate

noncomputable section

namespace CauchyTransform

/-- The frame `v ↦ (v - i T v) / 2`, which carries a complex structure `T` to `i`. -/
def frame (T : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ ℂ - (ContinuousLinearMap.mul ℝ ℂ I).comp T)

/-- The value of the frame. -/
theorem frame_apply (T : ℂ →L[ℝ] ℂ) (a : ℂ) : frame T a = (a - I * T a) / 2 := by
  simp [frame, Complex.real_smul]
  ring

/-- The frame intertwines `T` with `i`. -/
theorem frame_comm {T : ℂ →L[ℝ] ℂ} (hT : ∀ a, T (T a) = -a) (a : ℂ) :
    frame T (T a) = I * frame T a := by
  rw [frame_apply, frame_apply, hT]
  ring_nf
  rw [I_sq]
  ring

/-- The frame of a positively oriented structure is injective. -/
theorem frame_injective {T : ℂ →L[ℝ] ℂ} (hpos : ∀ a ≠ 0, 0 < (conj a * T a).im) :
    Injective (frame T) := by
  refine (injective_iff_map_eq_zero (frame T)).2 fun a ha => ?_
  by_contra hne
  have h1 : I * T a = a := by
    rw [frame_apply] at ha
    linear_combination -2 * ha
  have h2 : T a = -I * a := by
    have := congrArg (fun x => -I * x) h1
    simpa [← mul_assoc] using this
  have h3 := hpos a hne
  rw [h2] at h3
  have : conj a * (-I * a) = -I * (normSq a : ℂ) := by
    rw [normSq_eq_conj_mul_self]; exact mul_left_comm _ _ _
  rw [this] at h3
  simp at h3
  exact (normSq_nonneg a).not_gt h3

variable {v : ℂ → ℂ} {j : ℂ → ℂ →L[ℝ] ℂ} {z₀ : ℂ} {c : ℝ}

/-- Near a point where the structure is positively oriented the frame is bounded below. -/
theorem exists_le_norm_frame (hj : ContinuousAt j z₀)
    (hpos : ∀ a ≠ 0, 0 < (conj a * j z₀ a).im) :
    ∃ K, 0 < K ∧ ∀ᶠ z in 𝓝 z₀, ∀ a, ‖a‖ ≤ K * ‖frame (j z) a‖ := by
  obtain ⟨κ, hκ, hanti⟩ := (frame (j z₀)).toLinearMap.exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 (frame_injective hpos))
  have hκ' : (0 : ℝ) < κ := hκ
  have hcont : ContinuousAt (fun z => frame (j z)) z₀ := by
    unfold frame
    exact ((continuousAt_const (y := ContinuousLinearMap.id ℝ ℂ)).sub
      ((continuousAt_const (y := ContinuousLinearMap.mul ℝ ℂ I)).clm_comp hj)).const_smul
      (1 / 2 : ℝ)
  refine ⟨2 * κ, by positivity, ?_⟩
  filter_upwards [Metric.continuousAt_iff'.1 hcont (1 / (2 * κ)) (by positivity)] with z hz a
  have h1 : ‖a‖ ≤ κ * ‖frame (j z₀) a‖ := by simpa using hanti.le_mul_norm (map_zero _) a
  have h2 : ‖frame (j z₀) a‖ ≤ ‖frame (j z) a‖ + ‖frame (j z) - frame (j z₀)‖ * ‖a‖ := by
    have := (frame (j z) - frame (j z₀)).le_opNorm a
    rw [FunLike.coe_sub, Pi.sub_apply] at this
    linarith [norm_le_norm_add_norm_sub' (frame (j z₀) a) (frame (j z) a),
      norm_sub_rev (frame (j z₀) a) (frame (j z) a)]
  rw [dist_eq_norm] at hz
  have h3 : κ * (‖frame (j z) - frame (j z₀)‖ * ‖a‖) ≤ ‖a‖ / 2 := by
    calc κ * (‖frame (j z) - frame (j z₀)‖ * ‖a‖) ≤ κ * (1 / (2 * κ) * ‖a‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hz.le (norm_nonneg a)) hκ'.le
      _ = ‖a‖ / 2 := by field_simp
  nlinarith [norm_nonneg a]

/-- **The order of a solution of an equation with variable structure.**  If
`∂v/∂y = j ∂v/∂x + O(|v|)` near a point, then `v` vanishes near it or, in the frame of `j`, is a
power times a continuous factor without zeros. -/
theorem eventually_eq_zero_or_exists_pow_of_field (hj : ContDiffAt ℝ 2 j z₀)
    (hj2 : ∀ᶠ z in 𝓝 z₀, ∀ a, j z (j z a) = -a)
    (hpos : ∀ a ≠ 0, 0 < (conj a * j z₀ a).im) (hv : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ 2 v z)
    (heq : ∀ᶠ z in 𝓝 z₀, ‖fderiv ℝ v z I - j z (fderiv ℝ v z 1)‖ ≤ c * ‖v z‖) :
    (∀ᶠ z in 𝓝 z₀, v z = 0) ∨ ∃ (m : ℕ) (q : ℂ → ℂ), q z₀ ≠ 0 ∧
      (∀ᶠ z in 𝓝 z₀, ContinuousAt q z) ∧
        ∀ᶠ z in 𝓝 z₀, frame (j z) (v z) = (z - z₀) ^ m * q z := by
  obtain ⟨K, hK, hKev⟩ := exists_le_norm_frame hj.continuousAt hpos
  have hje : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ 2 j z := hj.eventually (by simp)
  set P : ℂ → ℂ →L[ℝ] ℂ := fun z => frame (j z) with hP
  have hPd : ∀ {z}, ContDiffAt ℝ 2 j z → ContDiffAt ℝ 2 P z := fun h => by
    simp only [hP, frame]
    exact (contDiffAt_const.sub (contDiffAt_const.clm_comp h)).const_smul _
  set w : ℂ → ℂ := fun z => P z (v z) with hw
  have hwd : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ 2 w z := by
    filter_upwards [hje, hv] with z h1 h2 using (hPd h1).clm_apply h2
  have hPb : ∀ᶠ z in 𝓝 z₀, ‖P z‖ ≤ ‖P z₀‖ + 1 :=
    ((hPd hj).continuousAt.norm.eventually_lt continuousAt_const (lt_add_one _)).mono
      fun z hz => hz.le
  have hDb : ∀ᶠ z in 𝓝 z₀, ‖fderiv ℝ P z‖ ≤ ‖fderiv ℝ P z₀‖ + 1 :=
    (((hPd hj).fderiv_right (m := 1) le_rfl).continuousAt.norm.eventually_lt continuousAt_const
      (lt_add_one _)).mono fun z hz => hz.le
  set a := ‖P z₀‖ + 1
  set b := ‖fderiv ℝ P z₀‖ + 1
  have hle : ∀ᶠ z in 𝓝 z₀, ‖dbar w z‖ ≤ ((a * |c| + 2 * b) * K) * ‖w z‖ := by
    filter_upwards [hje, hv, hj2, heq, hPb, hDb, hKev] with z h1 h2 h3 h4 h5 h6 h7
    have hd : ∀ e, fderiv ℝ w z e = P z (fderiv ℝ v z e) + fderiv ℝ P z e (v z) := fun e => by
      have := ((hPd h1).differentiableAt two_ne_zero).hasFDerivAt.clm_apply
        (h2.differentiableAt two_ne_zero).hasFDerivAt
      rw [hw, this.fderiv]
      simp
    set E := fderiv ℝ v z I - j z (fderiv ℝ v z 1)
    have hsum : dbar w z =
        I * P z E + fderiv ℝ P z 1 (v z) + I * fderiv ℝ P z I (v z) := by
      have hI : fderiv ℝ v z I = j z (fderiv ℝ v z 1) + E := by simp [E]
      rw [dbar, hd, hd, hI, map_add]
      simp only [hP, frame_comm h3]
      ring_nf
      rw [I_sq]
      ring
    have he : ∀ e : ℂ, ‖e‖ = 1 → ‖fderiv ℝ P z e (v z)‖ ≤ b * ‖v z‖ := fun e he => by
      refine ((fderiv ℝ P z e).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have := (fderiv ℝ P z).le_opNorm e
      rw [he, mul_one] at this
      exact this.trans h6
    have hE : ‖P z E‖ ≤ a * (|c| * ‖v z‖) := ((P z).le_opNorm _).trans (mul_le_mul h5
      (h4.trans (mul_le_mul_of_nonneg_right (le_abs_self c) (norm_nonneg _)))
      (norm_nonneg _) (by positivity))
    calc ‖dbar w z‖ ≤ a * (|c| * ‖v z‖) + b * ‖v z‖ + b * ‖v z‖ := by
          rw [hsum]
          refine norm_add₃_le.trans (add_le_add (add_le_add ?_ (he 1 norm_one)) ?_)
          · rwa [norm_mul, norm_I, one_mul]
          · rw [norm_mul, norm_I, one_mul]; exact he I norm_I
      _ = (a * |c| + 2 * b) * ‖v z‖ := by ring
      _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (h7 (v z)) (by positivity)
  refine (eventually_eq_zero_or_exists_pow hwd hle).imp_left fun h => ?_
  filter_upwards [h, hKev] with z hz hK'
  have := hK' (v z)
  rw [show frame (j z) (v z) = w z from rfl, hz, norm_zero, mul_zero] at this
  exact norm_le_zero_iff.1 this

/-- A solution vanishes near the point or has no zero near it other than the point. -/
theorem eventually_eq_zero_or_ne_zero_of_field (hj : ContDiffAt ℝ 2 j z₀)
    (hj2 : ∀ᶠ z in 𝓝 z₀, ∀ a, j z (j z a) = -a)
    (hpos : ∀ a ≠ 0, 0 < (conj a * j z₀ a).im) (hv : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ 2 v z)
    (heq : ∀ᶠ z in 𝓝 z₀, ‖fderiv ℝ v z I - j z (fderiv ℝ v z 1)‖ ≤ c * ‖v z‖) :
    (∀ᶠ z in 𝓝 z₀, v z = 0) ∨ ∀ᶠ z in 𝓝[≠] z₀, v z ≠ 0 := by
  refine (eventually_eq_zero_or_exists_pow_of_field hj hj2 hpos hv heq).imp_right
    fun ⟨m, q, hq, hqc, hqm⟩ => ?_
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hqm, hqc.self_of_nhds.eventually_ne hq] with z hz hqz hne h0
  rw [h0, map_zero] at hz
  exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 hne)) hqz hz.symm

/-! ### Curves -/

variable {f : ℂ → ℂ} {J : ℂ × ℂ → ℂ →L[ℝ] ℂ}

/-- The hypotheses on a curve near a point: it is smooth and solves the equation of a twice
differentiable field of positively oriented complex structures. -/
structure IsCurveAt (J : ℂ × ℂ → ℂ →L[ℝ] ℂ) (f : ℂ → ℂ) (z₀ : ℂ) : Prop where
  /-- The curve is three times differentiable. -/
  smooth : ContDiffAt ℝ 3 f z₀
  /-- The field is twice differentiable. -/
  field : ContDiffAt ℝ 2 J (z₀, f z₀)
  /-- It consists of complex structures. -/
  sq : ∀ᶠ p in 𝓝 (z₀, f z₀), ∀ a, J p (J p a) = -a
  /-- The structure at the point is positively oriented. -/
  positive : ∀ a ≠ 0, 0 < (conj a * J (z₀, f z₀) a).im
  /-- The equation. -/
  equation : ∀ᶠ z in 𝓝 z₀, fderiv ℝ f z I = J (z, f z) (fderiv ℝ f z 1)

variable (h : IsCurveAt J f z₀)
include h

/-- The field along the curve. -/
theorem IsCurveAt.contDiffAt_field : ContDiffAt ℝ 2 (fun z => J (z, f z)) z₀ :=
  ContDiffAt.comp z₀ h.field (contDiffAt_id.prodMk (h.smooth.of_le (by norm_num)))

/-- Along the curve the field consists of complex structures. -/
theorem IsCurveAt.sq_field : ∀ᶠ z in 𝓝 z₀, ∀ a, J (z, f z) (J (z, f z) a) = -a :=
  (continuousAt_id.prodMk h.smooth.continuousAt).eventually h.sq

/-- **Fibres are discrete**: a curve is constant near a point or takes the value there at no other
point nearby. -/
theorem eventually_eq_or_eventually_ne :
    (∀ᶠ z in 𝓝 z₀, f z = f z₀) ∨ ∀ᶠ z in 𝓝[≠] z₀, f z ≠ f z₀ := by
  have hv : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ 2 (fun z => f z - f z₀) z := by
    filter_upwards [h.smooth.eventually (by simp)] with z hz
    exact (hz.of_le (by norm_num)).sub contDiffAt_const
  have heq : ∀ᶠ z in 𝓝 z₀, ‖fderiv ℝ (fun z => f z - f z₀) z I -
      J (z, f z) (fderiv ℝ (fun z => f z - f z₀) z 1)‖ ≤ 0 * ‖f z - f z₀‖ := by
    filter_upwards [h.equation] with z hz
    simp only [fderiv_sub_const, hz, sub_self, norm_zero, zero_mul, le_refl]
  refine (eventually_eq_zero_or_ne_zero_of_field h.contDiffAt_field h.sq_field h.positive hv
    heq).imp (fun h0 => h0.mono fun z hz => sub_eq_zero.1 hz) fun h0 => h0.mono fun z hz e =>
      hz (sub_eq_zero.2 e)

/-- Where the derivative along the real axis is not zero, so is the whole derivative. -/
theorem eventually_bijective_of_ne :
    ∀ᶠ z in 𝓝 z₀, fderiv ℝ f z 1 ≠ 0 → Bijective (fderiv ℝ f z) := by
  filter_upwards [h.equation, h.sq_field] with z hz hsq hne
  have hinj : Injective (fderiv ℝ f z) := by
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    have hsplit : a = a.re • (1 : ℂ) + a.im • I := by
      simp [Complex.real_smul, Complex.re_add_im]
    rw [hsplit, map_add, map_smul, map_smul, hz] at ha
    set A := fderiv ℝ f z 1
    have hb := congrArg (J (z, f z)) ha
    rw [map_add, map_smul, map_smul, hsq, map_zero] at hb
    have hc : (a.re ^ 2 + a.im ^ 2) • A = 0 :=
      calc (a.re ^ 2 + a.im ^ 2) • A =
            a.re • (a.re • A + a.im • J (z, f z) A) - a.im • (a.re • J (z, f z) A + a.im • -A) := by
              module
        _ = 0 := by rw [ha, hb, smul_zero, smul_zero, sub_zero]
    have h0 := (smul_eq_zero.1 hc).resolve_right hne
    exact Complex.ext (by simp; nlinarith) (by simp; nlinarith)
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := (fderiv ℝ f z).toLinearMap)).1 hinj⟩

/-- The derivative along the real axis solves the linearised equation. -/
theorem exists_equation_fderiv : ∃ c : ℝ, ∀ᶠ z in 𝓝 z₀,
    ‖fderiv ℝ (fun z => fderiv ℝ f z 1) z I -
      J (z, f z) (fderiv ℝ (fun z => fderiv ℝ f z 1) z 1)‖ ≤ c * ‖fderiv ℝ f z 1‖ := by
  set G : ℂ → ℂ →L[ℝ] ℂ := fun z => J (z, f z) with hG
  have hGd : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ 2 G z := h.contDiffAt_field.eventually (by simp)
  have hb : ∀ᶠ z in 𝓝 z₀, ‖fderiv ℝ G z‖ ≤ ‖fderiv ℝ G z₀‖ + 1 :=
    ((h.contDiffAt_field.fderiv_right (m := 1) le_rfl).continuousAt.norm.eventually_lt
      continuousAt_const (lt_add_one _)).mono fun z hz => hz.le
  refine ⟨‖fderiv ℝ G z₀‖ + 1, ?_⟩
  filter_upwards [h.equation.eventually_nhds, h.smooth.eventually (by simp), hGd, hb]
    with z hz hfd hGz hbz
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hfd.fderiv_right (m := 2) le_rfl).differentiableAt two_ne_zero
  have hsymm : IsSymmSndFDerivAt ℝ f z :=
    hfd.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]; norm_num)
  have hd : ∀ e a, fderiv ℝ (fun z => fderiv ℝ f z a) z e = fderiv ℝ (fderiv ℝ f) z e a :=
    fun e a => by
      have := hf'.hasFDerivAt.clm_apply (hasFDerivAt_const a z)
      rw [this.fderiv]
      simp
  have hcongr : fderiv ℝ (fun z => fderiv ℝ f z I) z =
      fderiv ℝ (fun z => G z (fderiv ℝ f z 1)) z := Filter.EventuallyEq.fderiv_eq hz
  have hrhs : fderiv ℝ (fun z => G z (fderiv ℝ f z 1)) z 1 =
      G z (fderiv ℝ (fun z => fderiv ℝ f z 1) z 1) + fderiv ℝ G z 1 (fderiv ℝ f z 1) := by
    have := (hGz.differentiableAt two_ne_zero).hasFDerivAt.clm_apply
      ((hf'.clm_apply (differentiableAt_const (1 : ℂ))).hasFDerivAt)
    rw [this.fderiv]
    simp
  have key : fderiv ℝ (fun z => fderiv ℝ f z 1) z I =
      G z (fderiv ℝ (fun z => fderiv ℝ f z 1) z 1) + fderiv ℝ G z 1 (fderiv ℝ f z 1) := by
    rw [hd, hsymm, ← hd, hcongr, hrhs]
  rw [key, add_sub_cancel_left]
  refine ((fderiv ℝ G z 1).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (((fderiv ℝ G z).le_opNorm 1).trans (by simp)).trans hbz

/-- **Critical points are isolated** for a curve that is not constant near the point. -/
theorem eventually_regular (hne : ¬∀ᶠ z in 𝓝 z₀, f z = f z₀) :
    ∀ᶠ z in 𝓝[≠] z₀, Bijective (fderiv ℝ f z) := by
  obtain ⟨c, hc⟩ := exists_equation_fderiv h
  have hv : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ 2 (fun z => fderiv ℝ f z 1) z := by
    filter_upwards [h.smooth.eventually (by simp)] with z hz
    exact (hz.fderiv_right (m := 2) le_rfl).clm_apply contDiffAt_const
  rcases eventually_eq_zero_or_ne_zero_of_field h.contDiffAt_field h.sq_field h.positive hv hc
    with h0 | h0
  · refine absurd ?_ hne
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
      (h0.and (h.equation.and (h.smooth.eventually (by simp))))
    have hzero : ∀ z ∈ ball z₀ r, fderiv ℝ f z = 0 := fun z hz => by
      obtain ⟨h1, hI, -⟩ := hball z hz
      ext a
      have hsplit : a = a.re • (1 : ℂ) + a.im • I := by
        simp [Complex.real_smul, Complex.re_add_im]
      rw [hsplit, map_add, map_smul, map_smul, hI, h1, map_zero]
      simp
    filter_upwards [ball_mem_nhds z₀ hr] with z hz
    exact isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball z₀ r).isPreconnected
      (fun x hx => ((hball x hx).2.2.differentiableAt (by norm_num)).differentiableWithinAt)
      (fun x hx => hzero x hx) hz (mem_ball_self hr)
  · filter_upwards [h0, nhdsWithin_le_nhds (eventually_bijective_of_ne h)] with z hz hz'
      using hz' hz

omit h in
/-- A punctured disc is connected. -/
theorem isPreconnected_ball_diff_center (p : ℂ) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (ball p r \ {p}) := by
  set e : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univBall p r with he
  have himg : e '' {0}ᶜ = ball p r \ {p} := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨OpenPartialHomeomorph.univBall_target p hr ▸ e.map_source (by simp [he]),
        fun hx => ?_⟩
      exact hu (e.injOn (by simp [he]) (by simp [he])
        ((show e u = p from hx).trans (OpenPartialHomeomorph.univBall_apply_zero p r).symm))
    · rintro ⟨hx, hxp⟩
      rw [← OpenPartialHomeomorph.univBall_target p hr] at hx
      refine ⟨e.symm x, fun h0 => hxp ?_, e.right_inv hx⟩
      rw [mem_singleton_iff, ← e.right_inv hx, show e.symm x = 0 from h0]
      exact OpenPartialHomeomorph.univBall_apply_zero p r
  rw [← himg]
  refine ((countable_singleton (0 : ℂ)).isConnected_compl_of_one_lt_rank
    (by simp)).isPreconnected.image _ ?_
  exact e.continuousOn.mono (by simp [he])

/-- **A curve that is not constant is open**: the image of a neighbourhood of the point is a
neighbourhood of its value. -/
theorem image_mem_nhds (hne : ¬∀ᶠ z in 𝓝 z₀, f z = f z₀) {U : Set ℂ} (hU : U ∈ 𝓝 z₀) :
    f '' U ∈ 𝓝 (f z₀) := by
  have hf0 := (eventually_eq_or_eventually_ne h).resolve_left hne
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((eventually_nhdsWithin_iff.1 (hf0.and (eventually_regular h hne))).and
      (h.smooth.eventually (by simp) |>.and (eventually_mem_set.2 hU)))
  set B := closedBall z₀ (r / 2) with hB
  have hBr : B ⊆ ball z₀ r := closedBall_subset_ball (half_lt_self hr)
  have hfc : ContinuousOn f B := fun z hz => (hball z (hBr hz)).2.1.continuousAt.continuousWithinAt
  have hsne : (sphere z₀ (r / 2)).Nonempty := NormedSpace.sphere_nonempty.2 (half_pos hr).le
  obtain ⟨q, hq, hqmin⟩ := (isCompact_sphere z₀ (r / 2)).exists_isMinOn hsne
    ((hfc.mono sphere_subset_closedBall).sub continuousOn_const).norm
  set δ := ‖f q - f z₀‖
  have hδ : 0 < δ := norm_pos_iff.2 (sub_ne_zero.2 ((hball q (hBr (sphere_subset_closedBall hq))).1
    (ne_of_mem_sphere hq (half_pos hr).ne')).1)
  have hK : IsCompact (f '' B) := (isCompact_closedBall _ _).image_of_continuousOn hfc
  -- every value near `f z₀` other than it is taken at an interior regular point
  have hinterior : (ball (f z₀) δ \ {f z₀}) ∩ f '' B ⊆ interior (f '' B) := by
    rintro _ ⟨⟨hy, hy0⟩, z, hz, rfl⟩
    have hzs : z ∉ sphere z₀ (r / 2) := fun hzs => by
      have h2 : δ ≤ ‖f z - f z₀‖ := hqmin hzs
      rw [mem_ball, dist_eq_norm] at hy
      exact hy.not_ge h2
    have hzb : z ∈ ball z₀ (r / 2) := by
      refine lt_of_le_of_ne hz fun e => hzs e
    have hzne : z ≠ z₀ := fun e => hy0 (by simp [e])
    obtain ⟨hz1, hfd, -⟩ := hball z (hBr hz)
    have hreg := (hz1 hzne).2
    have hstrict := hfd.hasStrictFDerivAt (by norm_num)
    set L : ℂ ≃L[ℝ] ℂ :=
      (LinearEquiv.ofBijective (fderiv ℝ f z).toLinearMap hreg).toContinuousLinearEquiv
    have hnh : Filter.map f (𝓝 z) = 𝓝 (f z) :=
      HasStrictFDerivAt.map_nhds_eq_of_equiv (f' := L) (hstrict.congr_fderiv (by ext; rfl))
    rw [mem_interior_iff_mem_nhds, ← hnh]
    exact image_mem_map (mem_of_superset (isOpen_ball.mem_nhds hzb) ball_subset_closedBall)
  -- so every such value is taken
  have hsub : ball (f z₀) δ \ {f z₀} ⊆ interior (f '' B) := by
    refine (isPreconnected_ball_diff_center _ hδ).subset_of_closure_inter_subset isOpen_interior
      ?_ fun y hy => hinterior ⟨hy.2, closure_minimal interior_subset hK.isClosed hy.1⟩
    have hlim : ∀ᶠ z in 𝓝[≠] z₀, (f z ∈ ball (f z₀) δ ∧ z ∈ B) ∧ f z ≠ f z₀ :=
      (Eventually.filter_mono nhdsWithin_le_nhds
        ((h.smooth.continuousAt.eventually (ball_mem_nhds _ hδ)).and
          (eventually_mem_set.2 (closedBall_mem_nhds z₀ (half_pos hr))))).and hf0
    obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ := hlim.exists
    exact ⟨f z, ⟨hz1, hz3⟩, hinterior ⟨⟨hz1, hz3⟩, z, hz2, rfl⟩⟩
  refine mem_of_superset (ball_mem_nhds _ hδ) fun y hy => ?_
  by_cases hy0 : y = f z₀
  · exact hy0 ▸ mem_image_of_mem f (mem_of_mem_nhds hU)
  · obtain ⟨z, hz, rfl⟩ := interior_subset (hsub ⟨hy, hy0⟩)
    exact mem_image_of_mem f (hball z (hBr hz)).2.2

end CauchyTransform
