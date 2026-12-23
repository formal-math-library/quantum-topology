/-
De Rham cohomology of a manifold and of the cylinder over it: homotopy invariance.
-/
import Canon.Manifold.DeRham
import Canon.Lemmas.Analysis.ParametricInterval
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.Manifold.DifferentialForm.Leibniz
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Canon.Lemmas.Manifold.DeRhamHomotopy.Core

/-!
# Closed forms on the cylinder over a manifold

Let `M` be a manifold without boundary modelled on a finite-dimensional space.  The slices at
times `a` and `b` of a closed form on `M × ℝ` differ by an exact form; conversely, two closed
forms differing by an exact one are slices of a closed form on `M × ℝ`, which may be taken
constant in time wherever a prescribed function of time is constant.  Both statements are made
degree by degree.

## Main results

* `Manifold.pullback_slice_sub_mem_exactForms`: the slices of a closed form differ by an exact
  form.
* `Manifold.exists_closed_interpolation`: the closed form joining `α` and `α + dζ` along a
  function of time.
* `Manifold.sub_mem_exactForms_iff_exists_slices`: two closed forms are cohomologous if and only
  if they are the slices at times `0` and `1` of a closed form on the cylinder.
-/

open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

section Composition

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I : ModelWithCorners ℝ E₁ H₁}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H₁ M]
variable {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I' : ModelWithCorners ℝ E₂ H₂}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H₂ Y]
variable {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
  {H₃ : Type*} [TopologicalSpace H₃] {I'' : ModelWithCorners ℝ E₃ H₃}
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace H₃ Z]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {k : ℕ}

end Composition

universe u

variable {E : Type u} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

section Chart

variable [I.Boundaryless] {k : ℕ}

/-- The form read in the product chart centred at a point, at the coordinates of that point. -/
theorem formInChartB_cylinder_self
    (τ : (y : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ)) y [⋀^Fin k]→L[ℝ] ℝ) (c : M) (r t : ℝ) :
    formInChartB (I.prod 𝓘(ℝ)) (c, r) τ (extChartAt I c c, t) = τ (c, t) := by
  ext u
  have hc := mem_extChartAt_source (I := I) c
  rw [formInChartB_cylinder τ c (mem_extChartAt_target c) r t u, extChartAt_to_inv]
  congr 1
  funext j
  rw [tangentCoordChange_self hc]

end Chart

section Slice

variable {k : ℕ}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [IsManifold I ∞ M] in
/-- A slice of the form pulled back from the manifold is the form itself. -/
theorem pullback_slice_pullback_fst
    (θ : (c : M) → TangentSpace I c [⋀^Fin k]→L[ℝ] V) (r : ℝ) :
    pullback I (I.prod 𝓘(ℝ)) (fun m : M => (m, r)) (pullback (I.prod 𝓘(ℝ)) I Prod.fst θ) = θ := by
  have hincl : MDifferentiable I (I.prod 𝓘(ℝ)) (fun m : M => (m, r)) :=
    (contMDiff_slice r).mdifferentiable (by simp)
  rw [← pullback_comp (mdifferentiable_fst) hincl]
  exact pullback_id θ

end Slice

/-! ### Slices of closed forms -/

section Homotopy

variable [I.Boundaryless]
variable [FiniteDimensional ℝ E]
variable {q : ℕ}

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- A closed form of degree zero on the cylinder takes the same values at all times. -/
theorem pullback_slice_eq_of_closed_zero {σ : (y : M × ℝ) →
      TangentSpace (I.prod 𝓘(ℝ)) y [⋀^Fin 0]→L[ℝ] ℝ}
    (hsmooth : IsSmoothForm (I.prod 𝓘(ℝ)) σ)
    (hzero : extDeriv (I.prod 𝓘(ℝ)) σ = 0) (s t : ℝ) :
    pullback I (I.prod 𝓘(ℝ)) (fun m : M => (m, t)) σ =
      pullback I (I.prod 𝓘(ℝ)) (fun m : M => (m, s)) σ := by
  funext x
  ext u
  -- restrict the form to the vertical line through `x`
  have hline : ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ)) ∞ (fun r : ℝ => (x, r)) :=
    contMDiff_const.prodMk contMDiff_id
  have hclosed :
      extDeriv 𝓘(ℝ, ℝ) (pullback 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ)) (fun r : ℝ => (x, r)) σ) = 0 := by
    rw [extDeriv_pullback hsmooth hline, hzero, pullback_zero]
  have hconst := eq_of_extDeriv_eq_zero (hsmooth.pullback hline) hclosed t s
  rw [pullback_apply, pullback_apply] at hconst ⊢
  convert hconst using 2

/-- **The homotopy formula.**  For a closed form of positive degree on the cylinder, the
difference of the slices at times `b` and `a` is the exterior derivative of the integral over
time of the form with the time direction inserted. -/
theorem exists_extDeriv_eq_pullback_slice_sub {τ : (y : M × ℝ) →
      TangentSpace (I.prod 𝓘(ℝ)) y [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (hsmooth : IsSmoothForm (I.prod 𝓘(ℝ)) τ)
    (hclosed : extDeriv (I.prod 𝓘(ℝ)) τ = 0) (t₀ t₁ : ℝ) :
    ∃ η : (c : M) → TangentSpace I c [⋀^Fin q]→L[ℝ] ℝ,
      IsSmoothForm I η ∧ extDeriv I η =
        pullback I (I.prod 𝓘(ℝ)) (fun m : M => (m, t₁)) τ -
          pullback I (I.prod 𝓘(ℝ)) (fun m : M => (m, t₀)) τ := by
  -- `K` inserts `(0, 1)` into an alternating map on `E × ℝ` and restricts what is left to `E`
  set K : ((E × ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin q]→L[ℝ] ℝ :=
    (ContinuousAlternatingMap.compContinuousLinearMapCLM
      (ContinuousLinearMap.inl ℝ E ℝ)).comp ((ContinuousLinearMap.apply ℝ _
        ((0, 1) : E × ℝ)).comp (ContinuousAlternatingMap.curryLeftLI
          (𝕜 := ℝ) (E := E × ℝ) (F := ℝ) (n := q)).toContinuousLinearMap)
  have K_apply : ∀ (β : (E × ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ) (e : Fin q → E),
      K β e = β (Fin.cons (0, 1) fun j => (e j, 0)) := fun _ _ => rfl
  -- the contraction seen in each product chart, and the form it integrates to
  set A : M → E × ℝ → E [⋀^Fin q]→L[ℝ] ℝ := fun m y =>
    K (formInChartB (I.prod 𝓘(ℝ)) (m, 0) τ y) with hA
  set η : (c : M) → TangentSpace I c [⋀^Fin q]→L[ℝ] ℝ := fun m =>
    show E [⋀^Fin q]→L[ℝ] ℝ from ∫ r in t₀..t₁, A m (extChartAt I m m, r)
  have τ_smooth : ∀ m : M, ContDiffOn ℝ ∞ (formInChartB (I.prod 𝓘(ℝ)) (m, 0) τ)
      ((extChartAt I m).target ×ˢ univ) := by
    intro m
    have hon := hsmooth (m, (0 : ℝ))
    rw [extChartAt_cylinder_target] at hon
    exact hon
  have A_smooth : ∀ m : M, ContDiffOn ℝ ∞ (A m) ((extChartAt I m).target ×ˢ univ) :=
    fun m => K.contDiff.comp_contDiffOn (τ_smooth m)
  have A_cont : ∀ (m : M) {z : E}, z ∈ (extChartAt I m).target →
      Continuous fun r : ℝ => A m (z, r) := fun m z hz =>
    (A_smooth m).continuousOn.comp_continuous (by fun_prop) fun r => ⟨hz, mem_univ r⟩
  have eval_integral : ∀ (e : Fin q → E) (φ : ℝ → E [⋀^Fin q]→L[ℝ] ℝ), Continuous φ →
      (∫ r in t₀..t₁, φ r) e = ∫ r in t₀..t₁, φ r e := fun e φ hφ =>
    ((ContinuousAlternatingMap.apply ℝ E ℝ e).intervalIntegral_comp_comm
      (hφ.intervalIntegrable t₀ t₁)).symm
  -- every chart sees `η` as the integral of the contraction in that chart
  have η_chart : ∀ (m : M) {z : E}, z ∈ (extChartAt I m).target →
      formInChartB I m η z = ∫ r in t₀..t₁, A m (z, r) := by
    intro m z hz
    set p : M := (extChartAt I m).symm z
    ext e
    set T : E →L[ℝ] E := tangentCoordChange I m p p
    rw [eval_integral e _ (A_cont m hz)]
    change (∫ r in t₀..t₁, A p (extChartAt I p p, r)) (fun j => T (e j)) = _
    rw [eval_integral _ _ (A_cont p (mem_extChartAt_target p))]
    apply intervalIntegral.integral_congr
    intro r _
    simp only [hA, K_apply]
    rw [formInChartB_cylinder τ m hz 0 r, formInChartB_cylinder_self τ p 0 r]
    congr 1
    funext l
    cases l using Fin.cases with
    | zero => simp
    | succ j =>
      simp only [Fin.cons_succ]
      rfl
  refine ⟨η, fun m => ?_, ?_⟩
  · exact (ParametricInterval.contDiffOn_integral (isOpen_extChartAt_target m) (A_smooth m)).congr
      fun z hz => η_chart m hz
  -- to differentiate at `m₀`, use the chart centred at that point
  funext m₀
  ext vs
  revert vs
  change ∀ vs : Fin (q + 1) → E, _
  intro vs
  set z₀ : E := extChartAt I m₀ m₀ with hz₀
  set W : Set E := (extChartAt I m₀).target
  have W_open : IsOpen W := isOpen_extChartAt_target m₀
  have z₀_mem : z₀ ∈ W := mem_extChartAt_target m₀
  have tube_open : IsOpen (W ×ˢ (univ : Set ℝ)) := W_open.prod isOpen_univ
  have vert_mem : ∀ r : ℝ, ((z₀, r) : E × ℝ) ∈ W ×ˢ (univ : Set ℝ) :=
    fun r => ⟨z₀_mem, mem_univ r⟩
  have vert_cont : Continuous fun r : ℝ => ((z₀, r) : E × ℝ) := by fun_prop
  set f : E × ℝ → (E × ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ :=
    formInChartB (I.prod 𝓘(ℝ)) (m₀, 0) τ with hf
  have f_diff : ∀ r : ℝ, DifferentiableAt ℝ f (z₀, r) := fun r =>
    ((τ_smooth m₀).differentiableOn (by simp)).differentiableAt (tube_open.mem_nhds (vert_mem r))
  -- evaluating on fixed vectors commutes with differentiating
  have f_eval : ∀ (e : Fin (q + 1) → E × ℝ) (r : ℝ) (d : E × ℝ),
      fderiv ℝ (f · e) (z₀, r) d = fderiv ℝ f (z₀, r) d e := by
    intro e r d
    have hchain := (ContinuousAlternatingMap.apply ℝ (E × ℝ) ℝ e).hasFDerivAt.comp _
      (f_diff r).hasFDerivAt
    have hfun : (fun y => f y e) = ⇑(ContinuousAlternatingMap.apply ℝ (E × ℝ) ℝ e) ∘ f := rfl
    rewrite [hfun, hchain.fderiv]
    rfl
  have f_deriv_cont : ∀ (e : Fin (q + 1) → E × ℝ) (d : E × ℝ),
      Continuous fun r : ℝ => fderiv ℝ (f · e) (z₀, r) d := by
    intro e d
    have heval : ContDiffOn ℝ ∞ (f · e) (W ×ˢ univ) :=
      (ContinuousAlternatingMap.apply ℝ (E × ℝ) ℝ e).contDiff.comp_contDiffOn (τ_smooth m₀)
    have hvert : Continuous fun r : ℝ => fderiv ℝ (fun y => f y e) (z₀, r) :=
      ((heval.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuousOn_fderiv_of_isOpen tube_open
        le_rfl).comp_continuous vert_cont vert_mem
    exact hvert.clm_apply continuous_const
  -- closedness expresses the time derivative through derivatives in the directions of `M`
  set hor : Fin (q + 1) → E × ℝ := fun j => (vs j, 0)
  have time_deriv : ∀ r : ℝ, fderiv ℝ (f · hor) (z₀, r) (0, 1) =
      ∑ l : Fin (q + 1), (-1 : ℤ) ^ (l : ℕ) • fderiv ℝ
        (f · (Fin.cons (0, 1) (l.removeNth hor))) (z₀, r) (hor l) := by
    intro r
    have hmem : ((z₀, r) : E × ℝ) ∈ (extChartAt (I.prod 𝓘(ℝ)) (m₀, (0 : ℝ))).target := by
      rw [extChartAt_cylinder_target]
      exact vert_mem r
    have hvanish : extDerivWithin f (range (I.prod 𝓘(ℝ))) (z₀, r) = 0 := by
      rewrite [hf, ← formInChart_extDeriv hsmooth (m₀, (0 : ℝ)) hmem]
      rewrite [hclosed, formInChart_zero]
      rfl
    rw [ModelWithCorners.Boundaryless.range_eq_univ, extDerivWithin_univ] at hvanish
    have hexpand := extDeriv_apply_cons_time (f_diff r) hor (0, 1)
    rw [hvanish] at hexpand
    exact sub_eq_zero.1 hexpand.symm
  set ev := ContinuousAlternatingMap.apply ℝ (E × ℝ) ℝ hor
  have f_hasDeriv : ∀ r : ℝ, HasDerivAt (fun s : ℝ => f (z₀, s) hor)
      (fderiv ℝ (f · hor) (z₀, r) (0, 1)) r := fun r =>
    ((ev.hasFDerivAt.comp _ (f_diff r).hasFDerivAt).differentiableAt.hasFDerivAt).comp_hasDerivAt
      r ((hasDerivAt_const r z₀).prodMk (hasDerivAt_id r))
  -- the integral may be differentiated under the integral sign
  set P : E → E [⋀^Fin q]→L[ℝ] ℝ := fun z => ∫ r in t₀..t₁, A m₀ (z, r)
  have P_deriv := ParametricInterval.hasFDerivAt_integral (a := t₀) (b := t₁) W_open
    ((A_smooth m₀).of_le (by simp)) z₀_mem
  have A_deriv_contOn :
      ContinuousOn (fun y => (fderiv ℝ (A m₀) y).comp (ContinuousLinearMap.inl ℝ E ℝ))
        (W ×ˢ univ) := by
    have hfd := ((A_smooth m₀).of_le
      (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuousOn_fderiv_of_isOpen tube_open le_rfl
    exact hfd.clm_comp continuousOn_const
  have A_deriv_cont : Continuous fun r : ℝ =>
      (fderiv ℝ (A m₀) (z₀, r)).comp (ContinuousLinearMap.inl ℝ E ℝ) :=
    A_deriv_contOn.comp_continuous vert_cont vert_mem
  have P_term : ∀ (e : Fin q → E) (d : E), fderiv ℝ (P · e) z₀ d =
      ∫ r in t₀..t₁, fderiv ℝ (f · (Fin.cons (0, 1) fun j => (e j, 0))) (z₀, r) (d, 0) := by
    intro e d
    set ev₀ := ContinuousAlternatingMap.apply ℝ E ℝ e
    set L : (E →L[ℝ] (E [⋀^Fin q]→L[ℝ] ℝ)) →L[ℝ] ℝ :=
      ev₀.comp (ContinuousLinearMap.apply ℝ _ d)
    have hL : fderiv ℝ (P · e) z₀ d = L (fderiv ℝ P z₀) := by
      have hchain := ev₀.hasFDerivAt.comp z₀ P_deriv.differentiableAt.hasFDerivAt
      have hfun : (fun z => P z e) = ⇑ev₀ ∘ P := rfl
      rw [hfun, hchain.fderiv]
      rfl
    have hpt : ∀ r : ℝ,
        L ((fderiv ℝ (A m₀) (z₀, r)).comp (ContinuousLinearMap.inl ℝ E ℝ)) =
          fderiv ℝ (f · (Fin.cons (0, 1) fun j => (e j, 0))) (z₀, r) (d, 0) := by
      intro r
      have hAf : fderiv ℝ (A m₀) (z₀, r) = K.comp (fderiv ℝ f (z₀, r)) :=
        (K.hasFDerivAt.comp _ (f_diff r).hasFDerivAt).fderiv
      rewrite [f_eval _ r _, hAf]
      rfl
    rw [hL, P_deriv.fderiv,
      ← L.intervalIntegral_comp_comm (A_deriv_cont.intervalIntegrable t₀ t₁)]
    exact intervalIntegral.integral_congr fun r _ => hpt r
  have η_deriv : extDeriv I η m₀ vs = _root_.extDeriv P z₀ vs := by
    have hnear : formInChartB I m₀ η =ᶠ[𝓝 z₀] P :=
      Filter.eventually_of_mem (W_open.mem_nhds z₀_mem) fun z hz => η_chart m₀ hz
    change extDerivWithin (formInChartB I m₀ η) (range I) z₀ vs = _
    rw [ModelWithCorners.Boundaryless.range_eq_univ, extDerivWithin_univ, hnear.extDeriv_eq]
  -- integrate the time derivative
  have P_extDeriv :
      _root_.extDeriv P z₀ (vs : Fin (q + 1) → E) = f (z₀, t₁) hor - f (z₀, t₀) hor := by
    rw [_root_.extDeriv_apply P_deriv.differentiableAt]
    calc ∑ l : Fin (q + 1), (-1 : ℤ) ^ (l : ℕ) • fderiv ℝ (P · (l.removeNth vs)) z₀ (vs l)
        = ∑ l : Fin (q + 1), ∫ r in t₀..t₁, (-1 : ℤ) ^ (l : ℕ) • fderiv ℝ
            (f · (Fin.cons (0, 1) (l.removeNth hor))) (z₀, r) (hor l) := by
          apply Finset.sum_congr rfl
          intro l _
          simp only [zsmul_eq_mul]
          rw [intervalIntegral.integral_const_mul, P_term]
          rfl
      _ = ∫ r in t₀..t₁, fderiv ℝ (f · hor) (z₀, r) (0, 1) := by
          rewrite [← intervalIntegral.integral_finsetSum]
          · exact intervalIntegral.integral_congr fun r _ => (time_deriv r).symm
          · exact fun l _ => ((f_deriv_cont (Fin.cons (0, 1) (l.removeNth hor))
              (hor l)).fun_const_smul ((-1 : ℤ) ^ (l : ℕ))).intervalIntegrable t₀ t₁
      _ = f (z₀, t₁) hor - f (z₀, t₀) hor :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => f_hasDeriv r)
            ((f_deriv_cont hor (0, 1)).intervalIntegrable t₀ t₁)
  refine η_deriv.trans (P_extDeriv.trans ?_)
  rw [hf, hz₀, formInChartB_cylinder_self τ m₀ 0 t₁, formInChartB_cylinder_self τ m₀ 0 t₀]
  have hlate := (pullback_slice_apply τ t₁ m₀ vs).symm
  have hearly := (pullback_slice_apply τ t₀ m₀ vs).symm
  refine .trans ?_ (ContinuousAlternatingMap.sub_apply _ _ _).symm
  exact congrArg₂ (· - ·) hlate hearly

/-- **The slices of a closed form on the cylinder are cohomologous.** -/
theorem pullback_slice_sub_mem_exactForms {τ : (y : M × ℝ) →
      TangentSpace (I.prod 𝓘(ℝ)) y [⋀^Fin q]→L[ℝ] ℝ}
    (hsmooth : IsSmoothForm (I.prod 𝓘(ℝ)) τ)
    (hclosed : extDeriv (I.prod 𝓘(ℝ)) τ = 0) (t₀ t₁ : ℝ) :
    pullback I (I.prod 𝓘(ℝ)) (fun m : M => (m, t₁)) τ -
        pullback I (I.prod 𝓘(ℝ)) (fun m : M => (m, t₀)) τ ∈ exactForms I M q := by
  cases q with
  | zero =>
    have hsame := pullback_slice_eq_of_closed_zero hsmooth hclosed t₀ t₁
    rw [hsame, sub_self]
    exact Submodule.zero_mem _
  | succ n =>
    obtain ⟨η, hη, hprim⟩ := exists_extDeriv_eq_pullback_slice_sub hsmooth hclosed t₀ t₁
    exact ⟨⟨η, hη⟩, hprim⟩

end Homotopy

/-! ### Closed forms joining cohomologous forms -/

section Interpolation

variable {k : ℕ}

/-- For a function `f` of time, the closed form `pr^* α + d (f • pr^* ζ)` has slice
`α + f t • dζ` at time `t`, and near a time at which `f` is locally equal to `c` it is pulled
back from `α + c • dζ`. -/
theorem exists_closed_interpolation
    {θ : (c : M) → TangentSpace I c [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hθ : IsSmoothForm I θ) (hθd : extDeriv I θ = 0)
    {η : (c : M) → TangentSpace I c [⋀^Fin k]→L[ℝ] ℝ}
    (hη : IsSmoothForm I η) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ∃ τ : (y : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ)) y [⋀^Fin (k + 1)]→L[ℝ] ℝ,
      IsSmoothForm (I.prod 𝓘(ℝ)) τ ∧
        extDeriv (I.prod 𝓘(ℝ)) τ = 0 ∧
        (∀ r, pullback I (I.prod 𝓘(ℝ)) (fun m : M => (m, r)) τ = θ + φ r • extDeriv I η) ∧
        ∀ (W : Set ℝ) (a : ℝ), IsOpen W → (∀ r ∈ W, φ r = a) →
          ∀ y : M × ℝ, y.2 ∈ W →
            τ y = pullback (I.prod 𝓘(ℝ)) I Prod.fst (θ + a • extDeriv I η) y := by
  have hproj : ContMDiff (I.prod 𝓘(ℝ)) I ∞ (Prod.fst : M × ℝ → M) := contMDiff_fst
  have hθ' := hθ.pullback hproj
  -- scaling by `φ`, written as a family of linear maps
  set S : M × ℝ → ℝ →L[ℝ] ℝ := fun y => φ y.2 • ContinuousLinearMap.id ℝ ℝ with hS
  have hscal : ContDiff ℝ ∞ fun r : ℝ => r • ContinuousLinearMap.id ℝ ℝ :=
    contDiff_id.smul contDiff_const
  have S_smooth : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ, ℝ →L[ℝ] ℝ) ∞ S :=
    hscal.contMDiff.comp (hφ.contMDiff.comp
      (contMDiff_snd (I := I) (M := M)))
  set ρ : (y : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ)) y [⋀^Fin k]→L[ℝ] ℝ :=
    fun y => (S y).compContinuousAlternatingMap
      (pullback (I.prod 𝓘(ℝ)) I Prod.fst η y) with hρ
  have ρ_smooth : IsSmoothForm (I.prod 𝓘(ℝ)) ρ :=
    IsSmoothForm.clm_comp S_smooth (hη.pullback hproj)
  have ρ_slice : ∀ r, pullback I (I.prod 𝓘(ℝ)) (fun m : M => (m, r)) ρ = φ r • η := by
    intro r
    funext c
    ext e
    have hback := pullback_slice_pullback_fst (I := I) η r
    have hval := congrArg (fun β => φ r * β c e) hback
    exact hval
  refine ⟨pullback (I.prod 𝓘(ℝ)) I Prod.fst θ + extDeriv (I.prod 𝓘(ℝ)) ρ,
    hθ'.add ρ_smooth.extDeriv, ?_, fun r => ?_, ?_⟩
  · rw [extDeriv_add hθ' ρ_smooth.extDeriv, extDeriv_extDeriv ρ_smooth,
      extDeriv_pullback hθ hproj, hθd, pullback_zero, add_zero]
  · rw [pullback_add, pullback_slice_pullback_fst,
      ← extDeriv_pullback ρ_smooth (contMDiff_slice r), ρ_slice r, extDeriv_smul]
  · intro W a W_open hconst y hy
    have ρ_const : ∀ y' : M × ℝ, y'.2 ∈ W →
        ρ y' = pullback (I.prod 𝓘(ℝ)) I Prod.fst (a • η) y' := by
      intro y' hy'
      ext e
      simp [hρ, hS, hconst _ hy', pullback]
      rfl
    have strip_open : IsOpen {y' : M × ℝ | y'.2 ∈ W} := W_open.preimage continuous_snd
    rw [pullback_add, Pi.add_apply, Pi.add_apply, extDeriv_congr_of_eqOn strip_open ρ_const hy,
      extDeriv_pullback (hη.const_smul a) hproj, extDeriv_smul]

variable [I.Boundaryless]
  [FiniteDimensional ℝ E] {q : ℕ}

/-- **Concordant means cohomologous.**  Two closed forms differ by an exact form if and only if
they are the slices at times `0` and `1` of a closed form on the cylinder. -/
theorem sub_mem_exactForms_iff_exists_slices
    {θ₀ θ₁ : (c : M) → TangentSpace I c [⋀^Fin q]→L[ℝ] ℝ}
    (hsm : IsSmoothForm I θ₀) (hcl : extDeriv I θ₀ = 0) :
    θ₁ - θ₀ ∈ exactForms I M q ↔
      ∃ τ : (y : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ)) y [⋀^Fin q]→L[ℝ] ℝ,
        IsSmoothForm (I.prod 𝓘(ℝ)) τ ∧
          extDeriv (I.prod 𝓘(ℝ)) τ = 0 ∧
          pullback I (I.prod 𝓘(ℝ)) (fun m : M => (m, (0 : ℝ))) τ = θ₀ ∧
          pullback I (I.prod 𝓘(ℝ)) (fun m : M => (m, (1 : ℝ))) τ = θ₁ := by
  refine ⟨fun hdiff => ?_, ?_⟩
  · cases q with
    | zero =>
      -- exact forms of degree zero vanish, so a family constant in time suffices
      have hsame : θ₁ = θ₀ := sub_eq_zero.1 ((Submodule.mem_bot ℝ).1 hdiff)
      subst hsame
      have hproj : ContMDiff (I.prod 𝓘(ℝ)) I ∞ (Prod.fst : M × ℝ → M) := contMDiff_fst
      refine ⟨_, hsm.pullback hproj, ?_, pullback_slice_pullback_fst _ _,
        pullback_slice_pullback_fst _ _⟩
      rw [extDeriv_pullback hsm hproj, hcl, pullback_zero]
    | succ n =>
      -- in positive degree, move from one form to the other at unit speed
      obtain ⟨⟨η, hη⟩, hprim : extDeriv I η = θ₁ - θ₀⟩ := hdiff
      obtain ⟨τ, hτ, hτd, hslice, -⟩ :=
        exists_closed_interpolation hsm hcl hη contDiff_id
      refine ⟨τ, hτ, hτd, ?_, ?_⟩
      · rw [hslice]
        simp
      · rw [hslice, hprim]
        simp
  · rintro ⟨τ, hτ, hτd, hstart, hend⟩
    have hdiff := pullback_slice_sub_mem_exactForms hτ hτd 0 1
    rwa [hstart, hend] at hdiff

end Interpolation

end Manifold
