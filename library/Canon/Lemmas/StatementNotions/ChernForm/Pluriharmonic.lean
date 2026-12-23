import Canon.Lemmas.StatementNotions.ChernForm.TwistedDifferential
import Canon.Lemmas.StatementNotions.ChernForm.TwistedDifferential.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Pluriharmonic functions and maxima

The form `d (dφ ∘ J)` is zero for `φ = log |F|²` with `F` holomorphic without zeros.  Where `φ` has
a local maximum, its value on `v` and `J v` is not negative.

## Main results

* `StatementNotions.extDeriv_twistedDifferential_log_norm_sq`: the logarithm of a holomorphic
  function.
* `StatementNotions.extDeriv_twistedDifferential_nonneg`: the maximum principle.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace StatementNotions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {W' : Type*}
  [NormedAddCommGroup W'] [NormedSpace ℂ W'] {F : M → W} {x : M}

/-- Functions that agree near a point have the same differential. -/
theorem mvfderiv_congr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : M → F} {x : M}
    (h : f =ᶠ[𝓝 x] g) : mvfderiv 𝓘(ℝ, E) f x = mvfderiv 𝓘(ℝ, E) g x :=
  ContinuousLinearMap.ext fun v => congrArg (fun L : E →L[ℝ] F => L v) h.mfderiv_eq

/-- The differential of a differentiable function of a function. -/
theorem mvfderiv_comp_of_hasFDerivAt {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {f : M → F} {x : M} {G : F → F'} {G' : F →L[ℝ] F'}
    (hG : HasFDerivAt G G' (f x)) (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f x) :
    mvfderiv 𝓘(ℝ, E) (G ∘ f) x = G'.comp (mvfderiv 𝓘(ℝ, E) f x) :=
  (hG.hasMFDerivAt.comp x hf.hasMFDerivAt).mfderiv

/-- The differential of a holomorphic function of a function. -/
theorem mvfderiv_comp_apply {G : W → W'} (hG : DifferentiableAt ℂ G (F x))
    (hF : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, W) F x) (v : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) (G ∘ F) x v = fderiv ℂ G (F x) (mvfderiv 𝓘(ℝ, E) F x v) :=
  congrArg (fun L => L v) (mvfderiv_comp_of_hasFDerivAt (hG.hasFDerivAt.restrictScalars ℝ) hF)

/-- A holomorphic function of a complex-linear function is complex-linear. -/
theorem mvfderiv_comp_apply_eq_smul {A : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (h : ∀ v, mvfderiv 𝓘(ℝ, E) F x (A v) = Complex.I • mvfderiv 𝓘(ℝ, E) F x v) {G : W → W'}
    (hG : DifferentiableAt ℂ G (F x)) (hF : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, W) F x)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) (G ∘ F) x (A v) = Complex.I • mvfderiv 𝓘(ℝ, E) (G ∘ F) x v := by
  rw [mvfderiv_comp_apply hG hF, mvfderiv_comp_apply hG hF, h, map_smul]

variable [IsManifold 𝓘(ℝ, E) ∞ M]
  {J : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- If `dφ ∘ J` is the differential of a function near `x`, it is closed at `x`. -/
theorem extDeriv_twistedDifferential_eq_zero {φ g : M → ℝ} {x : M}
    (hg : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 g x)
    (h : ∀ᶠ y in 𝓝 x, ∀ v, mvfderiv 𝓘(ℝ, E) φ y (J y v) = mvfderiv 𝓘(ℝ, E) g y v) :
    Manifold.extDeriv 𝓘(ℝ, E) (twistedDifferential J φ) x = 0 := by
  set z := extChartAt 𝓘(ℝ, E) x x with hz
  set f := g ∘ (extChartAt 𝓘(ℝ, E) x).symm with hf
  have hev : ∀ᶠ w in 𝓝 z, Manifold.formInChartB 𝓘(ℝ, E) x (twistedDifferential J φ) w =
      ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (fderiv ℝ f w) := by
    have h2 := (continuousAt_extChartAt_symm (I := 𝓘(ℝ, E)) x).eventually
      (p := fun y => MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g y ∧ ∀ v : TangentSpace 𝓘(ℝ, E) y,
        mvfderiv 𝓘(ℝ, E) φ y (J y v) = mvfderiv 𝓘(ℝ, E) g y v)
      (by rw [extChartAt_to_inv]; exact (eventually_mdifferentiableAt hg).and h)
    filter_upwards [h2, extChartAt_target_mem_nhds x] with w hw hwt
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [Manifold.formInChart_apply]
    refine (hw.2 _).trans ?_
    rw [mvfderiv_eq_fderiv_comp x hwt hw.1]
    have hs := (extChartAt 𝓘(ℝ, E) x).map_target hwt
    exact congrArg (fderiv ℝ f w) ((tangentCoordChange_comp
      ⟨⟨hs, mem_extChartAt_source _⟩, hs⟩).trans (tangentCoordChange_self hs))
  have key := fun u v => extDeriv_apply_of_eventuallyEq
    (η := twistedDifferential J φ) (differentiableAt_fderiv_comp_symm hg) hev u v
  refine ContinuousAlternatingMap.ext_fin_two fun u v => (key u v).trans ?_
  exact sub_eq_zero.2 (((contDiffAt_comp_extChartAt_symm hg).isSymmSndFDerivAt (by simp)) u v)

/-- **The logarithm of the absolute value of a holomorphic function is pluriharmonic.** -/
theorem extDeriv_twistedDifferential_log_norm_sq {F : M → ℂ} {x : M}
    (hF : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) 2 F x) (h0 : F x ≠ 0)
    (hJ : ∀ᶠ y in 𝓝 x, ∀ v, mvfderiv 𝓘(ℝ, E) F y (J y v) = Complex.I * mvfderiv 𝓘(ℝ, E) F y v) :
    Manifold.extDeriv 𝓘(ℝ, E) (twistedDifferential J fun y => Real.log (‖F y‖ ^ 2)) x = 0 := by
  let G : ℂ → ℂ := fun w => 2 * Complex.log (w / F x)
  have hG : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ G (F y) ∧ MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) F y ∧
      Real.log (‖F y‖ ^ 2) = (G (F y)).re + Real.log (‖F x‖ ^ 2) := by
    have h1 : ∀ᶠ y in 𝓝 x, F y / F x ∈ Complex.slitPlane := by
      refine (hF.continuousAt.div_const _).eventually_mem ?_
      rw [div_self h0]
      exact Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane
    have h2 : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) F y :=
      ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hF).mono fun y hy =>
        hy.mdifferentiableAt (by simp)
    filter_upwards [h1, h2, hF.continuousAt.eventually_ne h0] with y hy hy2 hy3
    refine ⟨((differentiableAt_id.div_const _).clog hy).const_mul 2, hy2, ?_⟩
    have h3 : ‖F x‖ ≠ 0 := norm_ne_zero_iff.2 h0
    have h4 : ‖F y‖ ≠ 0 := norm_ne_zero_iff.2 hy3
    simp only [G, Complex.mul_re, Complex.log_re, norm_div, Real.log_pow, Real.log_div h4 h3]
    norm_num
    ring
  have hGx : ContDiffAt ℂ 2 G (F x) := contDiffAt_const.mul
    ((Complex.contDiffAt_log (by simp [div_self h0])).comp (F x)
      (contDiffAt_id.div_const _))
  have hL : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) 2 (G ∘ F) x :=
    (hGx.restrict_scalars ℝ).contMDiffAt.comp x hF
  refine extDeriv_twistedDifferential_eq_zero (g := (fun w : ℂ => -w.im) ∘ (G ∘ F)) ?_ ?_
  · exact (Complex.imCLM.contDiff.neg.contDiffAt).contMDiffAt.comp x hL
  · filter_upwards [hG.eventually_nhds, hJ] with y hy hJy v
    have hGF : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (G ∘ F) y :=
      ((hy.self_of_nhds.1.restrictScalars ℝ).mdifferentiableAt).comp y hy.self_of_nhds.2.1
    have h1 : (fun y => Real.log (‖F y‖ ^ 2)) =ᶠ[𝓝 y]
        (fun w : ℂ => w.re + Real.log (‖F x‖ ^ 2)) ∘ (G ∘ F) := hy.mono fun z hz => hz.2.2
    have h2 : HasFDerivAt (fun w : ℂ => w.re + Real.log (‖F x‖ ^ 2)) Complex.reCLM ((G ∘ F) y) :=
      Complex.reCLM.hasFDerivAt.add_const _
    have h3 : HasFDerivAt (fun w : ℂ => -w.im) (-Complex.imCLM) ((G ∘ F) y) :=
      Complex.imCLM.hasFDerivAt.neg
    have h4 := mvfderiv_comp_apply_eq_smul (A := J y) hJy hy.self_of_nhds.1 hy.self_of_nhds.2.1 v
    rw [mvfderiv_congr h1, mvfderiv_comp_of_hasFDerivAt (f := G ∘ F) h2 hGF,
      mvfderiv_comp_of_hasFDerivAt (f := G ∘ F) h3 hGF,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h4]
    simp

/-- At a local maximum of `φ` the form `d (dφ ∘ J)` is not negative on complex lines. -/
theorem extDeriv_twistedDifferential_nonneg {φ : M → ℝ} {x : M}
    (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 φ x)
    (hJ : DifferentiableAt ℝ (endomorphismInChart J x) (extChartAt 𝓘(ℝ, E) x x))
    (hJ2 : ∀ v, J x (J x v) = -v) (h : IsLocalMax φ x) (v : TangentSpace 𝓘(ℝ, E) x) :
    0 ≤ Manifold.extDeriv 𝓘(ℝ, E) (twistedDifferential J φ) x ![v, J x v] := by
  set z := extChartAt 𝓘(ℝ, E) x x with hz
  set f := φ ∘ (extChartAt 𝓘(ℝ, E) x).symm with hf
  have hf2 : ContDiffAt ℝ 2 f z := contDiffAt_comp_extChartAt_symm hφ
  have hmax : IsLocalMax f z := by
    have e : f z = φ x := congrArg φ (extChartAt_to_inv x)
    have h1 : Tendsto (extChartAt 𝓘(ℝ, E) x).symm (𝓝 z) (𝓝 x) := by
      have := continuousAt_extChartAt_symm (I := 𝓘(ℝ, E)) x
      rwa [ContinuousAt, extChartAt_to_inv] at this
    filter_upwards [h1.eventually h] with w hw
    rw [e]
    exact hw
  rw [extDeriv_twistedDifferential_apply hφ hJ v (J x v), hmax.fderiv_eq_zero]
  have h1 := fderiv_fderiv_nonpos_of_isLocalMax hf2 hmax v
  have h2 := fderiv_fderiv_nonpos_of_isLocalMax hf2 hmax (J x v)
  have h3 : fderiv ℝ (fderiv ℝ f) z v (J x (J x v)) = -fderiv ℝ (fderiv ℝ f) z v v := by
    rw [hJ2]
    exact map_neg _ _
  rw [h3]
  simp only [_root_.zero_apply, add_zero]
  linarith

end StatementNotions
