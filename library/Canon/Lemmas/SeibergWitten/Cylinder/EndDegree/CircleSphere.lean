/-
Maps to the circle and the sphere: the pairing is concentrated over a small box.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.Horizontal
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Concentrating the degree over a small box

The one-form of a map `θ` to the circle is a bump near one value plus the differential of a
function, and the area form pulled back by a map to the sphere is a bump near one point plus the
exterior derivative of a one-form.  For two maps to the sphere which agree outside a compact set
the primitives cancel there, so the difference of their pairings is the difference of two
integrals over small boxes.

## Main results

* `SeibergWitten.Cylinder.frameDeriv_arg`: the angle as a primitive.
* `SeibergWitten.Cylinder.frameDeriv_arg_sub_step`: the bump on the circle.
* `SeibergWitten.Cylinder.frameCurl_cut_areaPrimitive`: the bump on the sphere.
* `SeibergWitten.Cylinder.integral_pairing_sub_eq_bumps`: the concentration.
-/

open scoped Manifold ContDiff Topology Matrix Real
open Set Filter Manifold Matrix MeasureTheory Module

noncomputable section

namespace SeibergWitten.Cylinder

/-- For vectors `X`, `Y` orthogonal to a unit vector `n` and any `p`, the triple product with `p`
is `n · p` times that with `n`. -/
theorem dotProduct_cross_eq_mul {n p X Y : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (hX : n ⬝ᵥ X = 0)
    (hY : n ⬝ᵥ Y = 0) : p ⬝ᵥ (X ⨯₃ Y) = (n ⬝ᵥ p) * (n ⬝ᵥ (X ⨯₃ Y)) := by
  linear_combination (norm := (simp only [dotProduct, Fin.sum_univ_three, cross_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring))
    (-(p ⬝ᵥ (X ⨯₃ Y))) * hn + (p ⬝ᵥ (X ⨯₃ n)) * hY - (p ⬝ᵥ (Y ⨯₃ n)) * hX

/-- The wedge of the height over `p` with the connection form about `p`. -/
theorem mul_sub_mul_eq_height {n p X Y : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (hp : p ⬝ᵥ p = 1)
    (hX : n ⬝ᵥ X = 0) (hY : n ⬝ᵥ Y = 0) :
    (p ⬝ᵥ X) * ((n ⨯₃ p) ⬝ᵥ Y) - (p ⬝ᵥ Y) * ((n ⨯₃ p) ⬝ᵥ X) =
      (1 - (n ⬝ᵥ p) ^ 2) * (n ⬝ᵥ (X ⨯₃ Y)) := by
  have h := dotProduct_cross_eq_mul (p := p) hn hX hY
  linear_combination (norm := (simp only [dotProduct, Fin.sum_univ_three, cross_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring))
    (-(n ⬝ᵥ p)) * h + (n ⬝ᵥ (X ⨯₃ Y)) * hp

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

section Circle

variable {θ : M → ℂ}

omit [IsManifold I ∞ M] in
/-- The derivative along the frame of a composite with a real function. -/
theorem frameDeriv_comp_deriv (i : Fin 3) {g : ℝ → ℝ} {f : M → ℝ} {x : M}
    (hg : DifferentiableAt ℝ g (f x)) (hf : MDifferentiableAt I 𝓘(ℝ) f x) :
    frameDeriv e i (fun y => g (f y)) x = deriv g (f x) * frameDeriv e i f x := by
  have h : HasMFDerivAt I 𝓘(ℝ) (fun y => g (f y)) x
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv g (f x))).comp (mfderiv I 𝓘(ℝ) f x)) :=
    (hg.hasDerivAt.hasFDerivAt.hasMFDerivAt).comp x hf.hasMFDerivAt
  have h' := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e i x)) h.mfderiv
  refine h'.trans ?_
  show (ContinuousLinearMap.toSpanSingleton ℝ (deriv g (f x))) _ = _
  rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
  rfl

omit [IsManifold I ∞ M] in
/-- The angle of `θ` against `c` is smooth off the cut and is a primitive of the form of `θ`. -/
theorem frameDeriv_arg (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (hθ1 : ∀ x, ‖θ x‖ = 1) {c : ℂ}
    (hc : ‖c‖ = 1) {x : M} (hx : θ x * c ∈ Complex.slitPlane) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y => (θ y * c).arg / (2 * π)) x ∧
      ∀ l, frameDeriv e l (fun y => (θ y * c).arg / (2 * π)) x =
        angularForm I θ x (fun _ => e l x) := by
  have hG : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y => θ y * c :=
    (ContinuousLinearMap.mul ℝ ℂ).flip c |>.contDiff.comp_contMDiff hθ
  have hsm : ∀ᶠ z in 𝓝 x, ContMDiffAt I 𝓘(ℝ) ∞ (fun y => (θ y * c).arg / (2 * π)) z := by
    filter_upwards [hG.continuous.continuousAt.eventually
      (Complex.isOpen_slitPlane.mem_nhds hx)] with z hz
    have h3 : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => Complex.log (θ y * c)) z :=
      ContDiffAt.comp_contMDiffAt (f := fun y => θ y * c) (x := z)
        ((Complex.contDiffAt_log hz).restrict_scalars ℝ) (hG z)
    refine ((Complex.imCLM.contDiff.div_const (2 * π)).comp_contMDiffAt h3).congr_of_eventuallyEq
      (Eventually.of_forall fun y => ?_)
    simp [Complex.log_im]
  refine ⟨hsm.self_of_nhds, fun l => ?_⟩
  set g : M → ℝ := fun y => (θ y * c).arg / (2 * π) - c.arg / (2 * π) with hg
  have hexp : θ = fun y => Complex.exp (2 * π * g y * Complex.I) := by
    funext y
    have h1 : (2 * π * g y : ℂ) = ((θ y * c).arg : ℂ) - (c.arg : ℂ) := by
      have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp only [hg]
      push_cast
      field_simp
    have h2 := Complex.norm_mul_exp_arg_mul_I (θ y * c)
    have h3 := Complex.norm_mul_exp_arg_mul_I c
    rw [norm_mul, hθ1, hc, one_mul, Complex.ofReal_one, one_mul] at h2
    rw [hc, Complex.ofReal_one, one_mul] at h3
    rw [h1, sub_mul, Complex.exp_sub, h2, h3, mul_div_assoc, div_self, mul_one]
    exact norm_ne_zero_iff.1 (by rw [hc]; exact one_ne_zero)
  have hmd := hsm.self_of_nhds.mdifferentiableAt (by simp)
  have hgd : MDifferentiableAt I 𝓘(ℝ) g x := hmd.sub mdifferentiableAt_const
  have h := angularForm_exp_apply I hgd (fun _ => e l x)
  rw [← hexp] at h
  rw [h]
  have hcomp := frameDeriv_comp_deriv (e := e) l
    (g := fun t => t - c.arg / (2 * π)) (differentiableAt_fun_id.sub_const _) hmd
  rw [deriv_sub_const, deriv_id'', one_mul] at hcomp
  exact hcomp.symm

/-- **The bump on the circle.**  For a step `S` from `0` to `1` inside `(-δ, δ)` the angle less
its step is smooth, and its differential is the form of `θ` less the bump `S'`. -/
theorem frameDeriv_arg_sub_step (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (hθ1 : ∀ x, ‖θ x‖ = 1) {c : ℂ}
    (hc : ‖c‖ = 1) {S : ℝ → ℝ} (hS : ContDiff ℝ ∞ S) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 4)
    (hS0 : ∀ t ≤ -δ, S t = 0) (hS1 : ∀ t, δ ≤ t → S t = 1) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y => (θ y * c).arg / (2 * π) - S ((θ y * c).arg / (2 * π))) ∧
      ∀ l x, frameDeriv e l
          (fun y => (θ y * c).arg / (2 * π) - S ((θ y * c).arg / (2 * π))) x =
        (1 - deriv S ((θ x * c).arg / (2 * π))) * angularForm I θ x (fun _ => e l x) := by
  set h : M → ℝ := fun y => (θ y * c).arg / (2 * π) - S ((θ y * c).arg / (2 * π)) with hh
  have hc' : ‖-c‖ = 1 := by rw [norm_neg, hc]
  have hS' : ∀ t, δ < |t| → deriv S t = 0 := by
    intro t ht
    rcases lt_abs.1 ht with h1 | h1
    · rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ)), deriv_const]
      filter_upwards [lt_mem_nhds h1] with z hz using hS1 z hz.le
    · rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)), deriv_const]
      filter_upwards [gt_mem_nhds (show t < -δ by linarith)] with z hz using hS0 z hz.le
  have key : ∀ x, ContMDiffAt I 𝓘(ℝ) ∞ h x ∧ ∀ l, frameDeriv e l h x =
      (1 - deriv S ((θ x * c).arg / (2 * π))) * angularForm I θ x (fun _ => e l x) := by
    intro x
    by_cases hx : θ x * c ∈ Complex.slitPlane
    · obtain ⟨hs, hd⟩ := frameDeriv_arg (e := e) hθ hθ1 hc hx
      refine ⟨hs.sub (hS.contDiffAt.comp_contMDiffAt hs), fun l => ?_⟩
      have h2 := frameDeriv_comp_deriv (e := e) l (g := fun t => t - S t)
        (differentiableAt_fun_id.sub (hS.differentiable (by simp) _))
        (hs.mdifferentiableAt (by simp))
      rw [deriv_fun_sub differentiableAt_fun_id (hS.differentiable (by simp) _), deriv_id'',
        hd l] at h2
      exact h2
    -- near the cut the function is the opposite angle less a half
    have hneg : θ x * c = -1 := by
      rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hx
      have h1 : ‖θ x * c‖ = 1 := by rw [norm_mul, hθ1, hc, one_mul]
      rw [← Complex.re_add_im (θ x * c), hx.2, Complex.ofReal_zero, zero_mul, add_zero,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hx.1] at h1
      refine Complex.ext ?_ (by simp [hx.2])
      simp only [Complex.neg_re, Complex.one_re]
      linarith
    have hx' : θ x * -c ∈ Complex.slitPlane := by
      rw [mul_neg, hneg, neg_neg]
      exact Complex.one_mem_slitPlane
    obtain ⟨hs, hd⟩ := frameDeriv_arg (e := e) hθ hθ1 hc' hx'
    have hev : ∀ᶠ y in 𝓝 x, δ < |(θ y * c).arg / (2 * π)| ∧
        h y = (θ y * -c).arg / (2 * π) - 1 / 2 := by
      have hlt : |(θ x * -c).arg / (2 * π)| < 1 / 2 - δ := by
        rw [mul_neg, hneg, neg_neg, Complex.arg_one, zero_div, abs_zero]
        linarith
      filter_upwards [(hs.continuousAt.abs).eventually (gt_mem_nhds hlt)] with y hy
      set s := (θ y * -c).arg / (2 * π) with hsdef
      have hne : θ y * -c ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_mul, hθ1, hc']; norm_num)
      have harg : (θ y * -c).arg = 2 * π * s := by
        rw [hsdef]
        field_simp
      obtain ⟨hlo, hhi⟩ := abs_lt.1 hy
      have hπ := Real.pi_pos
      have hyc : θ y * c = -(θ y * -c) := by ring
      rcases le_or_gt (θ y * -c).im 0 with him | him
      · rcases him.lt_or_eq with him | him
        · have ha : (θ y * c).arg = (θ y * -c).arg + π := by
            rw [hyc, Complex.arg_neg_eq_arg_add_pi_of_im_neg him]
          have hv : (θ y * c).arg / (2 * π) = s + 1 / 2 := by
            rw [ha, hsdef]
            field_simp
          have hneg' : s < 0 := by
            rw [hsdef]
            exact div_neg_of_neg_of_pos (Complex.arg_neg_iff.2 him) (by positivity)
          refine ⟨?_, ?_⟩
          · rw [hv, abs_of_pos (by linarith)]
            linarith
          · simp only [hh]
            rw [hv, hS1 _ (by linarith)]
            ring
        · have hre : 0 ≤ (θ y * -c).re := by
            by_contra hcon
            push Not at hcon
            have := (Complex.arg_eq_pi_iff).2 ⟨hcon, him⟩
            have : s = 1 / 2 := by rw [hsdef, this]; field_simp
            linarith
          have hs0 : s = 0 := by rw [hsdef, Complex.arg_eq_zero_iff.2 ⟨hre, him⟩, zero_div]
          have hv : (θ y * c).arg / (2 * π) = 1 / 2 := by
            rw [hyc, Complex.arg_eq_pi_iff.2 ⟨?_, by rw [Complex.neg_im, him, neg_zero]⟩]
            · field_simp
            · simp only [Complex.neg_re, neg_lt_zero]
              exact lt_of_le_of_ne hre fun h0 => hne (Complex.ext h0.symm him)
          refine ⟨?_, ?_⟩
          · rw [hv, abs_of_pos (by norm_num)]
            linarith
          · simp only [hh]
            rw [hv, hS1 _ (by linarith), hs0]
            norm_num
      · have ha : (θ y * c).arg = (θ y * -c).arg - π := by
          rw [hyc, Complex.arg_neg_eq_arg_sub_pi_of_im_pos him]
        have hv : (θ y * c).arg / (2 * π) = s - 1 / 2 := by
          rw [ha, hsdef]
          field_simp
        refine ⟨?_, ?_⟩
        · rw [hv, abs_of_neg (by linarith)]
          linarith
        · simp only [hh]
          rw [hv, hS0 _ (by linarith), sub_zero]
    refine ⟨(hs.sub contMDiffAt_const).congr_of_eventuallyEq (hev.mono fun y hy => hy.2), fun l => ?_⟩
    rw [hS' _ hev.self_of_nhds.1, sub_zero, one_mul]
    have hcomp := frameDeriv_comp_deriv (e := e) l
      (g := fun t => t - (1 / 2 : ℝ)) (differentiableAt_fun_id.sub_const _)
      (hs.mdifferentiableAt (by simp))
    rw [deriv_sub_const, deriv_id'', one_mul, hd l] at hcomp
    rw [← hcomp]
    exact congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e l x))
      (Filter.EventuallyEq.mfderiv_eq (hev.mono fun y hy => hy.2))
  exact ⟨fun x => (key x).1, fun l x => (key x).2 l⟩

end Circle

variable [BoundarylessManifold I M]

/-- **The bump on the sphere.**  With a cut-off `χ` which is `1` near the height `1` over `p`,
the primitive about `-p`, cut off, has as exterior derivative the pull-back of the area form less
the bump `d/dz ((1 + z) χ z)` at the height. -/
theorem frameCurl_cut_areaPrimitive (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {n : M → Fin 3 → ℝ} (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ x, n x ⬝ᵥ n x = 1)
    {p : Fin 3 → ℝ} (hp : p ⬝ᵥ p = 1) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ1 : ∀ᶠ t in 𝓝 1, χ t = 1) :
    (∀ l, ContMDiff I 𝓘(ℝ) ∞
        (fun y => (1 - χ (n y ⬝ᵥ p)) * areaPrimitive e n (fun _ => -p) l y)) ∧
      ∀ k x, frameCurl he
          (fun l y => (1 - χ (n y ⬝ᵥ p)) * areaPrimitive e n (fun _ => -p) l y) k x =
        (1 - (χ (n x ⬝ᵥ p) + deriv χ (n x ⬝ᵥ p) * (1 + n x ⬝ᵥ p))) *
          areaComponent e n (k + 1) (k + 2) x := by
  have hz : ContMDiff I 𝓘(ℝ) ∞ fun y => n y ⬝ᵥ p := contMDiff_dotProduct hn contMDiff_const
  have hcut : ∀ x, n x ⬝ᵥ p = 1 → ∀ᶠ y in 𝓝 x, χ (n y ⬝ᵥ p) = 1 := fun x hx => by
    have := hz.continuous.continuousAt (x := x)
    rw [ContinuousAt, hx] at this
    exact this.eventually hχ1
  have hconst : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ fun _ : M => -p := contMDiff_const
  have hA : ∀ x, n x ⬝ᵥ p ≠ 1 → ∀ l,
      ContMDiffAt I 𝓘(ℝ) ∞ (areaPrimitive e n (fun _ => -p) l) x := fun x hx l =>
    contMDiffAt_areaPrimitive he hn hconst (by
      rw [dotProduct_neg]
      exact fun h => hx (by linarith)) l
  refine ⟨fun l x => ?_, fun k x => ?_⟩
  · by_cases hx : n x ⬝ᵥ p = 1
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hcut x hx] with y hy
      rw [hy, sub_self, zero_mul]
    · exact (contMDiffAt_const.sub (hχ.contDiffAt.comp_contMDiffAt (hz x))).mul (hA x hx l)
  by_cases hx : n x ⬝ᵥ p = 1
  · have hd : deriv χ (n x ⬝ᵥ p) = 0 := by
      rw [hx, Filter.EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ)) hχ1, deriv_const]
    rw [hd, (hcut x hx).self_of_nhds, frameCurl_congr he (μ' := fun _ _ => (0 : ℝ))
      (fun l => by filter_upwards [hcut x hx] with y hy; rw [hy, sub_self, zero_mul]) k]
    simp [frameCurl, Manifold.FrameHodge.frameDeriv_constant]
  set μ : Fin 3 → M → ℝ := areaPrimitive e n (fun _ => -p) with hμ
  set ρ : M → ℝ := fun y => 1 - χ (n y ⬝ᵥ p) with hρ
  have hρd : MDifferentiableAt I 𝓘(ℝ) ρ x :=
    (contMDiffAt_const.sub (hχ.contDiffAt.comp_contMDiffAt (hz x))).mdifferentiableAt (by simp)
  have hμd : ∀ l, MDifferentiableAt I 𝓘(ℝ) (μ l) x := fun l =>
    (hA x hx l).mdifferentiableAt (by simp)
  have hcurl : frameCurl he (fun l y => ρ y * μ l y) k x = ρ x * frameCurl he μ k x
      + (frameDeriv e (k + 1) ρ x * μ (k + 2) x - frameDeriv e (k + 2) ρ x * μ (k + 1) x) := by
    unfold frameCurl
    rw [frameDeriv_fun_mul e _ hρd (hμd _), frameDeriv_fun_mul e _ hρd (hμd _), mul_sub, mul_sub,
      Finset.mul_sum]
    simp only [mul_left_comm (ρ x)]
    ring
  have hκ : frameCurl he μ k x = areaComponent e n (k + 1) (k + 2) x := by
    have h := areaComponent_sub_of_contMDiff he hn hconst (Eventually.of_forall hn1)
      (Eventually.of_forall fun _ => by simp [hp]) (x := x) (by
        rw [dotProduct_neg]
        exact fun h => hx (by linarith)) (k + 1) (k + 2)
    have h0 : areaComponent e (fun _ : M => -p) (k + 1) (k + 2) x = 0 := by
      simp [areaComponent, frameDeriv_fun_const]
    rw [h0, sub_zero] at h
    rw [h]
    rfl
  have hdρ : ∀ l, frameDeriv e l ρ x =
      -(deriv χ (n x ⬝ᵥ p)) * (p ⬝ᵥ frameDeriv e l n x) := fun l => by
    have hd := frameDeriv_comp_deriv (e := e) l (g := fun t => 1 - χ t)
      ((differentiableAt_const _).sub (hχ.differentiable (by simp) _))
      ((hz x).mdifferentiableAt (by simp))
    rw [deriv_const_sub, frameDeriv_fun_dotProduct e l ((hn x).mdifferentiableAt (by simp))
      (contMDiff_const.mdifferentiableAt (n := ∞) (by simp)), frameDeriv_fun_const,
      dotProduct_zero, zero_add, dotProduct_comm (frameDeriv e l n x)] at hd
    exact hd
  have hμx : ∀ l, μ l x = ((n x ⨯₃ p) ⬝ᵥ frameDeriv e l n x) / (1 - n x ⬝ᵥ p) := fun l => by
    simp only [hμ, areaPrimitive, frameDeriv_fun_const, add_zero, dotProduct_neg]
    rw [← sub_eq_add_neg, map_neg, LinearMap.neg_apply, cross_anticomm]
  have htan : ∀ l, n x ⬝ᵥ frameDeriv e l n x = 0 := fun l => by
    have hd : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) n x := (hn x).mdifferentiableAt (by simp)
    have h := frameDeriv_fun_dotProduct e l hd hd
    rw [show (fun y => n y ⬝ᵥ n y) = fun _ => (1 : ℝ) from funext hn1, frameDeriv_fun_const,
      dotProduct_comm (frameDeriv e l n x)] at h
    linarith
  show frameCurl he (fun l y => ρ y * μ l y) k x = _
  rw [hcurl, hκ, hdρ, hdρ, hμx, hμx]
  have hw := mul_sub_mul_eq_height (p := p) (hn1 x) hp (htan (k + 1)) (htan (k + 2))
  have hne : (1 - n x ⬝ᵥ p) ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
  simp only [hρ, areaComponent]
  field_simp
  linear_combination (-(deriv χ (n x ⬝ᵥ p))) * hw

variable [T2Space M] [SigmaCompactSpace M] [LocallyCompactSpace M] [MeasurableSpace M]
  [BorelSpace M]

/-- The differential of a function pairs to zero with a closed two-form of compact support. -/
theorem integral_sum_frameDeriv_mul_eq_zero_of_eq_zero_outside
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {h : M → ℝ}
    (hh : ContMDiff I 𝓘(ℝ) ∞ h) {κ : Fin 3 → M → ℝ} (hκ : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (κ i))
    (hcl : ∀ x, ∑ i, (frameDeriv e i (κ i) x + frameDivergence he i x * κ i x) = 0)
    {K : Set M} (hK : IsCompact K) (hκ0 : ∀ x ∉ K, ∀ i, κ i x = 0) :
    ∫ x, ∑ i, frameDeriv e i h x * κ i x ∂frameVolume e = 0 := by
  obtain ⟨K', hK', hKK'⟩ := exists_compact_superset hK
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I
    (isOpen_interior (s := K')).isClosed_compl hK.isClosed
    (disjoint_compl_left_iff_subset.2 hKK') (n := (⊤ : ℕ∞))
  rw [eventually_nhdsSet_iff_forall] at hχ0 hχ1
  have hs : HasCompactSupport fun y => χ y * h y := HasCompactSupport.intro hK' fun y hy => by
    simp [(hχ0 y fun h => hy (interior_subset h)).self_of_nhds]
  obtain ⟨-, h2⟩ := integral_sum_frameDeriv_mul_eq_neg he (c := fun x i => κ i x)
    (fun i => (hκ i).of_le (by simp)) (χ.contMDiff.mul hh) hs
  have heq : ∀ x, ∑ i, frameDeriv e i h x * κ i x =
      ∑ i, frameDeriv e i (fun y => χ y * h y) x * κ i x := fun x => by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hx : x ∈ K
    · congr 1
      have hev : (fun y => χ y * h y) =ᶠ[𝓝 x] h := by
        filter_upwards [hχ1 x hx] with y hy
        rw [hy, one_mul]
      exact (congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e i x)) hev.mfderiv_eq).symm
    · rw [hκ0 x hx i, mul_zero, mul_zero]
  simp only [heq]
  refine h2.trans ?_
  simp [hcl]

/-- **Concentration.**  For two maps to the sphere which agree and are horizontal outside a
compact set, and bumps which vanish on the horizontal values met there, the difference of the
pairings with the form of `θ` is that of the integrals of the two bumps. -/
theorem integral_pairing_sub_eq_bumps (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {θ : M → ℂ} (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (hθ1 : ∀ x, ‖θ x‖ = 1)
    (hηcl : ∀ k x, frameCurl he (fun l y => angularForm I θ y (fun _ => e l y)) k x = 0)
    {n n' : M → Fin 3 → ℝ} (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
    (hn' : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n') (hn1 : ∀ x, n x ⬝ᵥ n x = 1)
    (hn'1 : ∀ x, n' x ⬝ᵥ n' x = 1) {K : Set M} (hK : IsCompact K)
    (heq : ∀ x ∉ K, n x = n' x) (h2 : ∀ x ∉ K, n x 2 = 0) {c : ℂ} (hc : ‖c‖ = 1) {S : ℝ → ℝ}
    (hS : ContDiff ℝ ∞ S) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 4) (hS0 : ∀ t ≤ -δ, S t = 0)
    (hS1 : ∀ t, δ ≤ t → S t = 1) {p : Fin 3 → ℝ} (hp : p ⬝ᵥ p = 1) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχ1 : ∀ᶠ t in 𝓝 1, χ t = 1) :
    ∫ x, ∑ k, angularForm I θ x (fun _ => e k x) * areaComponent e n (k + 1) (k + 2) x
          ∂frameVolume e
        - ∫ x, ∑ k, angularForm I θ x (fun _ => e k x) * areaComponent e n' (k + 1) (k + 2) x
          ∂frameVolume e =
      ∫ x, deriv S ((θ x * c).arg / (2 * π)) *
        ((χ (n x ⬝ᵥ p) + deriv χ (n x ⬝ᵥ p) * (1 + n x ⬝ᵥ p)) *
            (∑ k, angularForm I θ x (fun _ => e k x) * areaComponent e n (k + 1) (k + 2) x)
          - (χ (n' x ⬝ᵥ p) + deriv χ (n' x ⬝ᵥ p) * (1 + n' x ⬝ᵥ p)) *
            (∑ k, angularForm I θ x (fun _ => e k x) * areaComponent e n' (k + 1) (k + 2) x))
          ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  set η : Fin 3 → M → ℝ := fun k y => angularForm I θ y (fun _ => e k y) with hη
  have hηs : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (η k) := fun k => contMDiff_angularForm_frame he hθ k
  have hE : ∀ l, ContMDiff I I.tangent ∞ fun x => (⟨x, e l x⟩ : TangentBundle I M) :=
    fun l => contMDiff_totalSpace_of_isLocalFrameOn he l
  have h2' : ∀ x ∉ K, n' x 2 = 0 := fun x hx => by rw [← heq x hx]; exact h2 x hx
  obtain ⟨hhs, hhd⟩ := frameDeriv_arg_sub_step (e := e) hθ hθ1 hc hS hδ0 hδ hS0 hS1
  set h : M → ℝ := fun y => (θ y * c).arg / (2 * π) - S ((θ y * c).arg / (2 * π))
  set κ : Fin 3 → M → ℝ := fun i y =>
    areaComponent e n (i + 1) (i + 2) y - areaComponent e n' (i + 1) (i + 2) y with hκdef
  have hκs : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (κ i) := fun i =>
    (contMDiff_areaComponent he hn _ _).sub (contMDiff_areaComponent he hn' _ _)
  have hev : ∀ x ∉ K, n =ᶠ[𝓝 x] n' := fun x hx => eventually_of_notMem_isCompact hK heq hx
  have hκ0 : ∀ x ∉ K, ∀ i, κ i x = 0 := fun x hx i => by
    simp only [hκdef]
    rw [(areaComponent_congr (hev x hx) _ _).self_of_nhds, sub_self]
  have hκcl : ∀ x, ∑ i, (frameDeriv e i (κ i) x + frameDivergence he i x * κ i x) = 0 := by
    intro x
    have a1 := sum_frameDeriv_areaComponent he hn (x := x) (Eventually.of_forall hn1)
    have a2 := sum_frameDeriv_areaComponent he hn' (x := x) (Eventually.of_forall hn'1)
    have hsub : ∀ i, frameDeriv e i (κ i) x = frameDeriv e i (areaComponent e n (i + 1) (i + 2)) x
        - frameDeriv e i (areaComponent e n' (i + 1) (i + 2)) x := fun i =>
      congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e i x))
        (((contMDiff_areaComponent he hn _ _ x).mdifferentiableAt (by simp)).hasMFDerivAt.sub
          ((contMDiff_areaComponent he hn' _ _ x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    simp only [hsub]
    rw [← sub_eq_zero.2 (a1.trans a2.symm), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [hκdef]; ring
  obtain ⟨hμs, hμc⟩ := frameCurl_cut_areaPrimitive he hn hn1 hp hχ hχ1
  obtain ⟨hμs', hμc'⟩ := frameCurl_cut_areaPrimitive he hn' hn'1 hp hχ hχ1
  set μ : Fin 3 → M → ℝ := fun l y => (1 - χ (n y ⬝ᵥ p)) * areaPrimitive e n (fun _ => -p) l y
    - (1 - χ (n' y ⬝ᵥ p)) * areaPrimitive e n' (fun _ => -p) l y with hμdef
  have hμ'' : ∀ l, ContMDiff I 𝓘(ℝ) ∞ (μ l) := fun l => (hμs l).sub (hμs' l)
  have hμ0 : ∀ x ∉ K, ∀ l, μ l x = 0 := fun x hx l => by
    simp only [hμdef]
    rw [(areaPrimitive_congr (hev x hx) (Filter.EventuallyEq.refl _ _) l).self_of_nhds,
      heq x hx, sub_self]
  have hμcurl : ∀ k x, frameCurl he μ k x =
      (1 - (χ (n x ⬝ᵥ p) + deriv χ (n x ⬝ᵥ p) * (1 + n x ⬝ᵥ p))) *
          areaComponent e n (k + 1) (k + 2) x -
        (1 - (χ (n' x ⬝ᵥ p) + deriv χ (n' x ⬝ᵥ p) * (1 + n' x ⬝ᵥ p))) *
          areaComponent e n' (k + 1) (k + 2) x := by
    intro k x
    rw [← hμc, ← hμc']
    have hsub : ∀ i l, frameDeriv e i (μ l) x =
        frameDeriv e i (fun y => (1 - χ (n y ⬝ᵥ p)) * areaPrimitive e n (fun _ => -p) l y) x -
        frameDeriv e i (fun y => (1 - χ (n' y ⬝ᵥ p)) * areaPrimitive e n' (fun _ => -p) l y) x :=
      fun i l => congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e i x))
        ((((hμs l) x).mdifferentiableAt (by simp)).hasMFDerivAt.sub
          (((hμs' l) x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    unfold frameCurl
    rw [hsub, hsub]
    simp only [hμdef, mul_sub, Finset.sum_sub_distrib]
    ring
  have hcs : ∀ {F : M → ℝ}, Continuous F → (∀ x ∉ K, F x = 0) → Integrable F (frameVolume e) :=
    fun hF h0 => hF.integrable_of_hasCompactSupport (HasCompactSupport.intro hK h0)
  have hA := integral_sum_frameDeriv_mul_eq_zero_of_eq_zero_outside he hhs hκs hκcl hK hκ0
  have hB := integral_sum_mul_frameCurl_eq_zero he hηs hμ'' hηcl hK hμ0
  have hC := integral_sum_mul_frameCurl_eq_zero he (η := fun l => frameDeriv e l h)
    (fun l => contMDiff_frameDeriv (hE l) hhs) hμ'' (frameCurl_frameDeriv he hhs) hK hμ0
  have hcurl0 : ∀ x ∉ K, ∀ k, frameCurl he μ k x = 0 := fun x hx k => by
    rw [frameCurl_congr he (μ' := fun _ _ => (0 : ℝ))
      (fun l => eventually_of_notMem_isCompact hK (fun y hy => hμ0 y hy l) hx) k]
    simp [frameCurl, Manifold.FrameHodge.frameDeriv_constant]
  have hcurlc : ∀ k, Continuous (frameCurl he μ k) := fun k =>
    (contMDiff_pi_space.1 (Manifold.FrameHodge.contMDiff_frameCurl_pi he
      (c := fun x l => μ l x) (contMDiff_pi_space.2 hμ'')) k).continuous
  have i1 : Integrable (fun x => ∑ k, frameDeriv e k h x * κ k x) (frameVolume e) :=
    hcs (continuous_finsetSum _ fun k _ => (contMDiff_frameDeriv (hE k) hhs).continuous.mul
      (hκs k).continuous) fun x hx => by simp [hκ0 x hx]
  have i2 : Integrable (fun x => ∑ k, η k x * frameCurl he μ k x) (frameVolume e) :=
    hcs (continuous_finsetSum _ fun k _ => (hηs k).continuous.mul (hcurlc k))
      fun x hx => by simp [hcurl0 x hx]
  have i3 : Integrable (fun x => ∑ k, frameDeriv e k h x * frameCurl he μ k x) (frameVolume e) :=
    hcs (continuous_finsetSum _ fun k _ => (contMDiff_frameDeriv (hE k) hhs).continuous.mul
      (hcurlc k)) fun x hx => by simp [hcurl0 x hx]
  have i4 : Integrable (fun x => ∑ k, η k x * κ k x) (frameVolume e) :=
    hcs (continuous_finsetSum _ fun k _ => (hηs k).continuous.mul (hκs k).continuous)
      fun x hx => by simp [hκ0 x hx]
  rw [← integral_sub (integrable_sum_mul_areaComponent he hηs hn hK h2)
    (integrable_sum_mul_areaComponent he hηs hn' hK h2')]
  have hpt : ∀ x, deriv S ((θ x * c).arg / (2 * π)) *
        ((χ (n x ⬝ᵥ p) + deriv χ (n x ⬝ᵥ p) * (1 + n x ⬝ᵥ p)) *
            (∑ k, η k x * areaComponent e n (k + 1) (k + 2) x)
          - (χ (n' x ⬝ᵥ p) + deriv χ (n' x ⬝ᵥ p) * (1 + n' x ⬝ᵥ p)) *
            (∑ k, η k x * areaComponent e n' (k + 1) (k + 2) x)) =
      (∑ k, η k x * κ k x - ∑ k, frameDeriv e k h x * κ k x) -
        (∑ k, η k x * frameCurl he μ k x - ∑ k, frameDeriv e k h x * frameCurl he μ k x) := by
    intro x
    simp only [hhd, hμcurl, hκdef, hη, Fin.sum_univ_three]
    ring
  have hlhs : ∀ x, ∑ k, η k x * areaComponent e n (k + 1) (k + 2) x
      - ∑ k, η k x * areaComponent e n' (k + 1) (k + 2) x = ∑ k, η k x * κ k x := fun x => by
    rw [← Finset.sum_sub_distrib]
    simp only [hκdef, mul_sub]
  simp only [hη] at hpt
  simp only [hlhs, hpt]
  change ∫ x, ∑ k, η k x * κ k x ∂frameVolume e = ∫ x,
    ((∑ k, η k x * κ k x - ∑ k, frameDeriv e k h x * κ k x) -
      (∑ k, η k x * frameCurl he μ k x - ∑ k, frameDeriv e k h x * frameCurl he μ k x))
      ∂frameVolume e
  have hs1 : ∫ x, ((∑ k, η k x * κ k x - ∑ k, frameDeriv e k h x * κ k x) -
      (∑ k, η k x * frameCurl he μ k x - ∑ k, frameDeriv e k h x * frameCurl he μ k x))
      ∂frameVolume e =
      ∫ x, (∑ k, η k x * κ k x - ∑ k, frameDeriv e k h x * κ k x) ∂frameVolume e -
      ∫ x, (∑ k, η k x * frameCurl he μ k x - ∑ k, frameDeriv e k h x * frameCurl he μ k x)
        ∂frameVolume e := integral_sub (i4.sub i1) (i2.sub i3)
  rw [hs1, integral_sub i4 i1, integral_sub i2 i3, hA, hB, hC, sub_zero, sub_zero, sub_zero]

end SeibergWitten.Cylinder

end
