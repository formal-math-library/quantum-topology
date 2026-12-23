/-
The length of the field that follows a moving curve.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuideForm

/-!
# Value and length of the field of a guide

The one-form of a guide is made such that its field is a given vector of length one along the curve,
and such that its length is one to second order there.

## Main results

* `SeibergWitten.HeegaardPlug.Guide.contDiffAt_form`: the one-form is smooth.
* `SeibergWitten.HeegaardPlug.Guide.curlField_form`: the field of the one-form.
* `SeibergWitten.HeegaardPlug.Guide.hasFDerivAt_turnSq`: value and length along the curve.
-/

open Complex Filter Topology
open scoped ContDiff Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

theorem quarterTurn_eq (ν a : ℂ) :
    quarterTurn ν a = a.re • ν - (a.im / ν.im) • (ν.re • ν + 1) := by
  simp [quarterTurn, mul_add]

theorem turnSq_smul (ν : ℂ) (c : ℝ) (u : ℂ × ℝ) : turnSq ν (c • u) = c ^ 2 * turnSq ν u := by
  simp only [turnSq, Prod.smul_fst, Prod.smul_snd, quarterTurn_eq, smul_eq_mul, mul_im, conj_re,
    conj_im, smul_re, smul_im, sub_re, sub_im]
  ring

theorem contDiffAt_quarterTurn {ν : ℂ} (hν : ν.im ≠ 0) (a : ℂ) :
    ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => quarterTurn p.1 p.2) (ν, a) := by
  have hre : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  simp only [quarterTurn_eq]
  fun_prop (disch := assumption)

theorem contDiffAt_turnSq {ν : ℂ} (hν : ν.im ≠ 0) (u : ℂ × ℝ) :
    ContDiffAt ℝ ∞ (fun p : ℂ × ℂ × ℝ => turnSq p.1 p.2) (ν, u) := by
  have hre : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  simp only [turnSq, quarterTurn_eq, mul_im, conj_re, conj_im]
  fun_prop (disch := assumption)

/-- The field of a smooth one-form is smooth. -/
theorem contDiffAt_curlField {f : ℝ × ℂ × ℝ → ℝ × ℝ} {q : ℝ × ℂ × ℝ} (hf : ContDiffAt ℝ ∞ f q) :
    ContDiffAt ℝ ∞ (curlField f) q := by
  have h (v : ℝ × ℂ × ℝ) := (hf.fderiv_right (m := ∞) le_rfl).clm_apply (contDiffAt_const (c := v))
  exact (equivRealProdCLM.symm.contDiff.contDiffAt.comp q ((h (0, I, 0)).snd.prodMk
    ((h (0, 0, 1)).fst.sub (h (0, 1, 0)).snd))).prodMk (contDiffAt_const.sub (h (0, I, 0)).fst)

namespace Guide

variable {E : Guide} {x : ℝ × ℝ}

section

variable (hξ : ContDiffAt ℝ ∞ E.curve x) (hν : ContDiffAt ℝ ∞ E.turn (E.curve x, x.2))
  (hν0 : 0 < (E.turn (E.curve x, x.2)).im) (hv : 0 < (E.vector x).2)
include hξ hν hν0 hv

theorem contDiffAt_vector : ContDiffAt ℝ ∞ E.vector x := by
  have him : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  have h1 := hν.comp x (hξ.prodMk contDiffAt_snd)
  have h2 (v : ℝ × ℝ) := (hξ.fderiv_right (m := ∞) le_rfl).clm_apply (contDiffAt_const (c := v))
  have h3 := (contDiffAt_quarterTurn hν0.ne' _).comp x (h1.prodMk (h2 (1, 0)))
  have h4 := ((h2 (0, 1)).add ((contDiffAt_const (c := (E.sign : ℂ))).mul h3)).prodMk
    ((contDiffAt_const (c := (1 : ℝ))).sub ((contDiffAt_const (c := E.sign)).mul
      (him.contDiffAt.comp x ((conjCLE.contDiff.contDiffAt.comp x (h2 (1, 0))).mul (h2 (0, 1))))))
  have h5 := (contDiffAt_turnSq hν0.ne' _).comp x (h1.prodMk h4)
  have h6 : √(turnSq (E.turn (E.curve x, x.2)) _) ≠ 0 := fun h =>
    hv.ne' ((congrArg (·⁻¹ * _) h).trans (by rw [inv_zero, zero_mul]))
  exact ((h5.sqrt fun h => h6 ((congrArg Real.sqrt h).trans Real.sqrt_zero)).inv h6).smul h4

theorem contDiffAt_change : ContDiffAt ℝ ∞ E.change x :=
  ((contDiffAt_snd.comp x (contDiffAt_vector hξ hν hν0 hv)).fderiv_right (m := ∞) le_rfl).clm_apply
    contDiffAt_const

theorem contDiffAt_pairing {a : ℝ × ℝ → ℂ × ℝ} (ha : ContDiffAt ℝ ∞ a x) :
    ContDiffAt ℝ ∞ (fun y => E.pairing y (a y)) x := by
  have h1 := hν.comp x (hξ.prodMk contDiffAt_snd)
  have h2 := (contDiffAt_turnSq hν0.ne' (E.vector x)).comp (x, E.vector x)
    ((h1.comp (x, E.vector x) contDiffAt_fst).prodMk contDiffAt_snd)
  exact ((ContDiffAt.fderiv h2 (contDiffAt_vector hξ hν hν0 hv) le_rfl).clm_apply ha).div_const _

theorem contDiffAt_slope (a : ℂ) : ContDiffAt ℝ ∞ (fun y => E.slope y a) x := by
  have h1 := hν.comp (x, E.curve x) (contDiffAt_snd.prodMk
    (contDiffAt_snd.comp (x, E.curve x) contDiffAt_fst))
  have h2 := (contDiffAt_turnSq hν0.ne' (E.vector x)).comp (x, E.curve x)
    (h1.prodMk ((contDiffAt_vector hξ hν hν0 hv).comp (x, E.curve x) contDiffAt_fst))
  exact ((ContDiffAt.fderiv h2 hξ le_rfl).clm_apply contDiffAt_const).div_const _

variable (hc : E.pairing x ((fderiv ℝ E.curve x (0, 1)).im * I, 1) ≠ 0)
include hc

theorem contDiffAt_tilt : ContDiffAt ℝ ∞ E.tilt x := by
  have hre : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have h1 := (hξ.fderiv_right (m := ∞) le_rfl).clm_apply
    (contDiffAt_const (c := ((0 : ℝ), (1 : ℝ))))
  have h2 := contDiffAt_pairing hξ hν hν0 hv
    ((((ofRealCLM.comp imCLM).contDiff.contDiffAt.comp x h1).mul
      (contDiffAt_const (c := I))).prodMk (contDiffAt_const (c := (1 : ℝ))))
  have h3 := (contDiffAt_slope hξ hν hν0 hv 1).neg.div h2 hc
  exact equivRealProdCLM.symm.contDiff.contDiffAt.comp x (h3.prodMk
    ((((contDiffAt_pairing hξ hν hν0 hv (contDiffAt_const (c := (I, (0 : ℝ))))).mul
      ((contDiffAt_change hξ hν hν0 hv).sub (h3.mul (hre.contDiffAt.comp x h1)))).sub
        (contDiffAt_slope hξ hν hν0 hv I)).div h2 hc))

/-- The one-form of a guide is smooth. -/
theorem contDiffAt_form (z : ℂ) : ContDiffAt ℝ ∞ E.form (x.1, z, x.2) := by
  have hre : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  have h1 := contDiffAt_vector hξ hν hν0 hv
  have h2 := contDiffAt_change hξ hν hν0 hv
  have h3 := contDiffAt_tilt hξ hν hν0 hv hc
  unfold form wave
  fun_prop

end

/-- The field of the one-form of a guide. -/
theorem curlField_form (hw : E.period ≠ 0) (h1 : DifferentiableAt ℝ E.curve x)
    (h2 : DifferentiableAt ℝ E.vector x) (h3 : DifferentiableAt ℝ E.change x)
    (h4 : DifferentiableAt ℝ E.tilt x) (z : ℂ) :
    let b := fderiv ℝ E.curve x (0, 1)
    let k := fderiv ℝ E.tilt x (0, 1)
    let W := E.wave (x.1, z, x.2)
    let r := (z - E.curve x).im
    let c := Real.cos (2 * π * (z - E.curve x).re / E.period)
    curlField E.form (x.1, z, x.2) = (⟨(E.vector x).1.re,
      -E.change x * z.im - k.re * W * r + (E.tilt x).re * (c * b.re * r + W * b.im) -
        k.im * r ^ 2 / 2 + (E.tilt x).im * r * b.im +
          ((E.vector x).1.im + E.change x * (E.curve x).im) * c⟩,
      (E.vector x).2 + (E.tilt x).re * W + (E.tilt x).im * r) := by
  obtain ⟨s, t⟩ := x
  intro b k W r c
  let P : ℝ × ℂ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℂ × ℝ)).prod
    ((ContinuousLinearMap.snd ℝ ℂ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℂ × ℝ)))
  let Z : ℝ × ℂ × ℝ →L[ℝ] ℂ :=
    (ContinuousLinearMap.fst ℝ ℂ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℂ × ℝ))
  have hP : HasFDerivAt (fun q : ℝ × ℂ × ℝ => (q.1, q.2.2)) P (s, z, t) := P.hasFDerivAt
  have hZ : HasFDerivAt (fun q : ℝ × ℂ × ℝ => q.2.1) Z (s, z, t) := Z.hasFDerivAt
  have g1 := h1.hasFDerivAt.comp (s, z, t) hP
  have g2 := h2.snd.hasFDerivAt.comp (s, z, t) hP
  have g3 := h2.fst.hasFDerivAt.comp (s, z, t) hP
  have g4 := h3.hasFDerivAt.comp (s, z, t) hP
  have g5 := h4.hasFDerivAt.comp (s, z, t) hP
  have g6 := imCLM.hasFDerivAt.comp (s, z, t) hZ
  have g7 := imCLM.hasFDerivAt.comp (s, z, t) (hZ.sub g1)
  have g8 : HasFDerivAt E.wave (c • reCLM.comp (Z - (fderiv ℝ E.curve (s, t)).comp P))
      (s, z, t) := by
    refine (((((reCLM.hasFDerivAt.comp (s, z, t) (hZ.sub g1)).const_mul (2 * π)).mul_const
      E.period⁻¹).sin).const_mul (E.period / (2 * π))).congr_fderiv
        (ContinuousLinearMap.ext fun v => ?_)
    simp [c, div_eq_mul_inv]
    field_simp
  have f1 := (((((hasFDerivAt_const (1 : ℝ) (s, z, t)).sub g2).mul g6).sub
    (((reCLM.hasFDerivAt.comp (s, z, t) g5).mul g8).mul g7)).sub
      (((imCLM.hasFDerivAt.comp (s, z, t) g5).mul (g7.pow 2)).mul_const 2⁻¹)).prodMk
        (((reCLM.hasFDerivAt.comp (s, z, t) g3).mul g6).sub
          (((imCLM.hasFDerivAt.comp (s, z, t) g3).add
            (g4.mul (imCLM.hasFDerivAt.comp (s, z, t) g1))).mul g8))
  have f2 := HasFDerivAt.fderiv (show HasFDerivAt E.form _ (s, z, t) from f1)
  have f3 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ × ℝ →L[ℝ] F) : f (0, 0) = 0 :=
    map_zero f
  rw [curlField, f2]
  refine Prod.ext (Complex.ext ?_ ?_) ?_
  · simp [P, Z, f3]
  · simp [P, Z, f3, W, r, b, k, change]
    ring
  · simp [P, Z, f3, W, r]
    ring

/-- The derivative of the field of the one-form of a guide along the plane, on the curve. -/
theorem exists_hasFDerivAt_curlField (hw : E.period ≠ 0) (h1 : DifferentiableAt ℝ E.curve x)
    (h2 : DifferentiableAt ℝ E.vector x) (h3 : DifferentiableAt ℝ E.change x)
    (h4 : DifferentiableAt ℝ E.tilt x) : ∃ L : ℂ →L[ℝ] ℂ × ℝ,
      HasFDerivAt (fun z => curlField E.form (x.1, z, x.2)) L (E.curve x) ∧
      let b := fderiv ℝ E.curve x (0, 1)
      L 1 = (E.tilt x).re • (b.im * I, 1) ∧
        L I = ((E.tilt x).re * b.re - E.change x) • (I, 0) + (E.tilt x).im • (b.im * I, 1) := by
  set b := fderiv ℝ E.curve x (0, 1)
  have g1 := (hasFDerivAt_id (𝕜 := ℝ) (E.curve x)).sub_const (E.curve x)
  have g2 := imCLM.hasFDerivAt.comp (E.curve x) g1
  have g3 := ((reCLM.hasFDerivAt.comp (E.curve x) g1).const_mul (2 * π)).mul_const E.period⁻¹
  have g4 := g3.cos
  have g5 := g3.sin.const_mul (E.period / (2 * π))
  have g6 := ((((((imCLM.hasFDerivAt (x := E.curve x)).const_mul (-E.change x)).sub
    ((g5.const_mul (fderiv ℝ E.tilt x (0, 1)).re).mul g2)).add
      ((((g4.mul_const b.re).mul g2).add (g5.mul_const b.im)).const_mul (E.tilt x).re)).sub
        (((g2.pow 2).const_mul (fderiv ℝ E.tilt x (0, 1)).im).mul_const 2⁻¹)).add
          ((g2.const_mul (E.tilt x).im).mul_const b.im)).add
            (g4.const_mul ((E.vector x).1.im + E.change x * (E.curve x).im))
  have g7 := (equivRealProdCLM.symm.hasFDerivAt.comp (E.curve x)
    ((hasFDerivAt_const (E.vector x).1.re (E.curve x)).prodMk g6)).prodMk
      (((hasFDerivAt_const (E.vector x).2 (E.curve x)).add (g5.const_mul (E.tilt x).re)).add
        (g2.const_mul (E.tilt x).im))
  simp only [curlField_form hw h1 h2 h3 h4]
  have h5 : E.period / (2 * π) * (E.period⁻¹ * (2 * π)) = 1 := by field_simp
  refine ⟨_, g7, ?_, ?_⟩
  · simp [equivRealProdCLM_symm_apply, h5, mul_assoc]
  · simp [equivRealProdCLM_symm_apply]
    ring

/-- **Value and length** of the field of a guide along its curve. -/
theorem hasFDerivAt_turnSq (E : Guide) {x : ℝ × ℝ} (hw : E.period ≠ 0)
    (hξ : ContDiffAt ℝ ∞ E.curve x) (hν : ContDiffAt ℝ ∞ E.turn (E.curve x, x.2))
    (hν0 : 0 < (E.turn (E.curve x, x.2)).im) (hv : 0 < (E.vector x).2)
    (hc : E.pairing x ((fderiv ℝ E.curve x (0, 1)).im * I, 1) ≠ 0) :
    let q : ℝ × ℂ × ℝ := (x.1, E.curve x, x.2)
    curlField E.form q = E.vector x ∧ turnSq (E.turn q.2) (E.vector x) = 1 ∧
      HasFDerivAt (fun q => turnSq (E.turn q.2) (curlField E.form q))
        (0 : ℝ × ℂ × ℝ →L[ℝ] ℝ) q := by
  intro q
  have h1 := contDiffAt_vector hξ hν hν0 hv
  have h2 := contDiffAt_change hξ hν hν0 hv
  have h3 := contDiffAt_tilt hξ hν hν0 hv hc
  have h4 : ∀ᶠ y in 𝓝 x, curlField E.form (y.1, E.curve y, y.2) = E.vector y := by
    have h5 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℝ → F}
        (hf : ContDiffAt ℝ ∞ f x) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
      ((hf.of_le (m := 1) (by simp)).eventually (by simp)).mono fun y hy =>
        hy.differentiableAt one_ne_zero
    filter_upwards [h5 hξ, h5 h1, h5 h2, h5 h3] with y g1 g2 g3 g4
    rw [curlField_form hw g1 g2 g3 g4]
    simp [wave]
  have h5 : ∀ᶠ y in 𝓝 x, turnSq (E.turn (E.curve y, y.2)) (E.vector y) = 1 := by
    filter_upwards [(h1.continuousAt.snd).eventually (lt_mem_nhds hv)] with y hy
    rw [vector] at hy ⊢
    have h6 := Real.sqrt_ne_zero'.1 (inv_eq_zero.not.1 (left_ne_zero_of_mul hy.ne'))
    rw [turnSq_smul, inv_pow, Real.sq_sqrt h6.le, inv_mul_cancel₀ h6.ne']
  refine ⟨h4.self_of_nhds, h5.self_of_nhds, ?_⟩
  have g1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ × ℝ => E.turn q.2) q := hν.comp q contDiffAt_snd
  have g2 := contDiffAt_curlField (contDiffAt_form hξ hν hν0 hv hc (E.curve x))
  have g3 := (contDiffAt_turnSq hν0.ne' (curlField E.form q)).comp q (g1.prodMk g2)
  have h6 : DifferentiableAt ℝ (fun q => turnSq (E.turn q.2) (curlField E.form q)) q :=
    g3.differentiableAt (by simp)
  refine h6.hasFDerivAt.congr_fderiv ?_
  set F := fderiv ℝ (fun q => turnSq (E.turn q.2) (curlField E.form q)) q
  have h7 (u : ℝ × ℝ) : F (u.1, fderiv ℝ E.curve x u, u.2) = 0 := by
    have h8 := h6.hasFDerivAt.comp x (hasFDerivAt_fst.prodMk ((hξ.differentiableAt
      (by simp)).hasFDerivAt.prodMk hasFDerivAt_snd))
    have h9 := h8.unique ((hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq ?_)
    · exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L u) h9
    · filter_upwards [h4, h5] with y g3 g4
      exact (congrArg (turnSq _) g3).trans g4
  obtain ⟨L, g4, g5, g6⟩ := exists_hasFDerivAt_curlField hw (hξ.differentiableAt (by simp))
    (h1.differentiableAt (by simp)) (h2.differentiableAt (by simp)) (h3.differentiableAt (by simp))
  have h8 (a : ℂ) : F (0, a, 0) = 2 * (E.slope x a + E.pairing x (L a)) := by
    have g7 : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ × ℝ => turnSq (E.turn (p.1, x.2)) p.2)
        (E.curve x, E.vector x) := by
      have g7 := hν.comp (E.curve x, E.vector x) (contDiffAt_fst.prodMk contDiffAt_const)
      exact (contDiffAt_turnSq hν0.ne' (E.vector x)).comp (E.curve x, E.vector x)
        (g7.prodMk contDiffAt_snd)
    have g8 := (g7.differentiableAt (by simp)).hasFDerivAt
    set G := fderiv ℝ (fun p : ℂ × ℂ × ℝ => turnSq (E.turn (p.1, x.2)) p.2) (E.curve x, E.vector x)
    have g9 : E.slope x a = G (a, 0) / 2 := by
      have g9 := HasFDerivAt.comp (f := fun z => (z, E.vector x)) (E.curve x) g8
        (hasFDerivAt_prodMk_left (E.curve x) (E.vector x))
      exact congrArg (fun A : ℂ →L[ℝ] ℝ => A a / 2) g9.fderiv
    have g10 : E.pairing x (L a) = G (0, L a) / 2 := by
      have g10 := HasFDerivAt.comp (f := fun u => (E.curve x, u)) (E.vector x) g8
        (hasFDerivAt_prodMk_right (E.curve x) (E.vector x))
      exact congrArg (fun A : ℂ × ℝ →L[ℝ] ℝ => A (L a) / 2) g10.fderiv
    have g11 : F (0, a, 0) = G (a, L a) := by
      have g11 := HasFDerivAt.comp (f := fun z => (x.1, z, x.2)) (E.curve x) h6.hasFDerivAt
        ((hasFDerivAt_const x.1 (E.curve x)).prodMk (hasFDerivAt_prodMk_left (E.curve x) x.2))
      rw [← h4.self_of_nhds] at g8
      have g12 := HasFDerivAt.comp (f := fun z => (z, curlField E.form (x.1, z, x.2)))
        (E.curve x) g8 ((hasFDerivAt_id (E.curve x)).prodMk g4)
      exact congrArg (fun A : ℂ →L[ℝ] ℝ => A a) (g11.unique g12)
    rw [g9, g10, g11, ← add_div, ← map_add, mul_div_cancel₀ _ two_ne_zero]
    simp
  have h9 (a b : ℂ × ℝ) (k l : ℝ) :
      E.pairing x (k • a + l • b) = k * E.pairing x a + l * E.pairing x b := by
    simp only [pairing, map_add, map_smul, smul_eq_mul]
    ring
  have h10 : (E.tilt x).re * E.pairing x ((fderiv ℝ E.curve x (0, 1)).im * I, 1) = -E.slope x 1 :=
    div_mul_cancel₀ _ hc
  have h11 : (E.tilt x).im * E.pairing x ((fderiv ℝ E.curve x (0, 1)).im * I, 1) =
      E.pairing x (I, 0) * (E.change x - (E.tilt x).re * (fderiv ℝ E.curve x (0, 1)).re) -
        E.slope x I := div_mul_cancel₀ _ hc
  have h12 (z : ℂ) : F (0, z, 0) = 0 := by
    have g7 : (0, z, 0) = z.re • ((0 : ℝ), (1 : ℂ), (0 : ℝ)) + z.im • (0, I, 0) := by
      simp
    have g8 := h9 ((fderiv ℝ E.curve x (0, 1)).im * I, 1) 0 (E.tilt x).re 0
    rw [smul_zero, add_zero, zero_mul, add_zero] at g8
    rw [g7, map_add, map_smul, map_smul, h8, h8, g5, g6, h9, g8, h10, h11]
    simp only [smul_eq_mul]
    ring
  refine ContinuousLinearMap.ext fun v => ?_
  have g7 : v = (v.1, fderiv ℝ E.curve x (v.1, v.2.2), v.2.2) +
      (0, v.2.1 - fderiv ℝ E.curve x (v.1, v.2.2), 0) := by simp
  rw [g7, map_add, h12, h7 (v.1, v.2.2), add_zero]
  rfl

end Guide

end SeibergWitten.HeegaardPlug
