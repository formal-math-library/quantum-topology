/-
Stokes' theorem for a one-form on a parametrised annulus or disc in a three-manifold.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.DifferentialForm.WedgeLeibniz
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Tactic

/-!
# Stokes' theorem on a periodic strip

Let `Φ : ℝ × ℝ → M` be smooth and periodic of period `T` in its second variable, and let `α` be a
smooth one-form on `M` whose differential is positive on `(∂₁Φ, ∂₂Φ)` over the open rectangle
`(a, b) × (0, T)`.  Then the integral of `α` over the circle `Φ (b, ·)` exceeds that over
`Φ (a, ·)`: at some time the value of `α` on `∂₂Φ` is larger at `b` than at `a`.

## Main results

* `Manifold3.PageStokes.integral_edge_lt`: the integrals;
* `Manifold3.PageStokes.exists_edge_lt`: the values at some time.
-/

open scoped Manifold ContDiff
open Set MeasureTheory

namespace Manifold3.PageStokes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem continuous_apply_mfderiv {α : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : Manifold.IsSmoothForm I α) {Φ : ℝ × ℝ → M} (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ Φ)
    (v : ℝ × ℝ) : Continuous fun p => α (Φ p) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ p v] := by
  have hs : ContDiff ℝ ∞ (Manifold.pullback 𝓘(ℝ, ℝ × ℝ) I Φ α) :=
    (Manifold.isSmoothForm_self_iff (V := ℝ) (k := 1) _).1 (hα.pullback hΦ)
  refine ((ContinuousAlternatingMap.apply ℝ (ℝ × ℝ) ℝ ![v]).continuous.comp hs.continuous).congr
    fun p => (Manifold.pullback_apply Φ α p ![v]).trans (congrArg (α (Φ p)) (funext fun j => ?_))
  fin_cases j
  rfl

/-- **Stokes' theorem on a periodic strip**: where `dα` is positive on the strip, the integral of
`α` is larger over the outgoing edge than over the incoming one. -/
theorem integral_edge_lt {α : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : Manifold.IsSmoothForm I α) {Φ : ℝ × ℝ → M} (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ Φ)
    {a b T : ℝ} (hab : a < b) (hT : 0 < T) (hper : ∀ p : ℝ × ℝ, Φ (p + (0, T)) = Φ p)
    (hpos : ∀ p ∈ Ioo a b ×ˢ Ioo 0 T, 0 < Manifold.extDeriv I α (Φ p)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ p ((1, 0) : ℝ × ℝ),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ p ((0, 1) : ℝ × ℝ)]) :
    ∫ t in 0..T, α (Φ (a, t)) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ (a, t) ((0, 1) : ℝ × ℝ)] <
      ∫ t in 0..T, α (Φ (b, t)) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ (b, t) ((0, 1) : ℝ × ℝ)] := by
  set η : ℝ × ℝ → (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ := Manifold.pullback 𝓘(ℝ, ℝ × ℝ) I Φ α with hη
  have hs : ContDiff ℝ ∞ η :=
    (Manifold.isSmoothForm_self_iff (V := ℝ) (k := 1) _).1 (hα.pullback hΦ)
  have hval : ∀ p v, η p ![v] = α (Φ p) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ p v] := fun p v => by
    refine (Manifold.pullback_apply Φ α p ![v]).trans (congrArg (α (Φ p)) (funext fun j => ?_))
    fin_cases j
    rfl
  set f : ℝ × ℝ → ℝ := fun p => η p ![(0, 1)] with hf
  set g : ℝ × ℝ → ℝ := fun p => -(η p ![(1, 0)]) with hg
  set ev : ℝ × ℝ → ((ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ := fun v =>
    ContinuousAlternatingMap.apply ℝ (ℝ × ℝ) ℝ ![v] with hev
  have hfd : ∀ p, HasFDerivAt f ((ev (0, 1)).comp (fderiv ℝ η p)) p := fun p =>
    (ev (0, 1)).hasFDerivAt.comp p (hs.differentiable (by simp) p).hasFDerivAt
  have hgd : ∀ p, HasFDerivAt g (-((ev (1, 0)).comp (fderiv ℝ η p))) p := fun p =>
    ((ev (1, 0)).hasFDerivAt.comp p (hs.differentiable (by simp) p).hasFDerivAt).neg
  set D : ℝ × ℝ → ℝ := fun p => ((ev (0, 1)).comp (fderiv ℝ η p)) (1, 0) +
    (-((ev (1, 0)).comp (fderiv ℝ η p))) (0, 1) with hD
  have hDeq : ∀ p, D p = Manifold.extDeriv I α (Φ p)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ p ((1, 0) : ℝ × ℝ),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ p ((0, 1) : ℝ × ℝ)] := fun p => by
    have h1 : _root_.extDeriv η p ![(1, 0), (0, 1)] = D p := by
      rw [← extDerivWithin_univ, Manifold.extDerivWithin_apply_pair, fderivWithin_univ]
      simp [hD, hev]
      ring
    have h2 : Manifold.extDeriv 𝓘(ℝ, ℝ × ℝ) (M := ℝ × ℝ) η p =
        Manifold.pullback 𝓘(ℝ, ℝ × ℝ) I Φ (Manifold.extDeriv I α) p :=
      congrFun (Manifold.extDeriv_pullback hα hΦ) p
    rw [← h1, ← congrFun (Manifold.extDeriv_self (E := ℝ × ℝ) (V := ℝ) (k := 1) η) p, h2]
    refine (Manifold.pullback_apply Φ (Manifold.extDeriv I α) p ![((1, 0) : ℝ × ℝ), (0, 1)]).trans
      (congrArg (Manifold.extDeriv I α (Φ p)) (funext fun j => ?_))
    fin_cases j <;> rfl
  have hDc : Continuous D := by
    have h := hs.continuous_fderiv (by simp)
    exact (((ev (0, 1)).continuous.comp (h.clm_apply continuous_const))).add
      (((ev (1, 0)).continuous.comp (h.clm_apply continuous_const)).neg)
  have key := integral2_divergence_prod_of_hasFDerivAt f g
    (fun p => (ev (0, 1)).comp (fderiv ℝ η p)) (fun p => -((ev (1, 0)).comp (fderiv ℝ η p)))
    a 0 b T (continuous_iff_continuousAt.2 fun p => (hfd p).continuousAt).continuousOn
    (continuous_iff_continuousAt.2 fun p => (hgd p).continuousAt).continuousOn
    (fun p _ => hfd p) (fun p _ => hgd p)
    (hDc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc))
  have hgper : ∀ s, g (s, T) = g (s, 0) := fun s => by
    have hτ : HasFDerivAt (fun p : ℝ × ℝ => p + (0, T)) (ContinuousLinearMap.id ℝ (ℝ × ℝ))
        ((s, 0) : ℝ × ℝ) := (hasFDerivAt_id _).add_const _
    have hm : mfderiv 𝓘(ℝ, ℝ × ℝ) I (Φ ∘ fun p : ℝ × ℝ => p + (0, T)) (s, 0) =
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ ((s, 0) + (0, T))).comp
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => p + (0, T)) (s, 0)) :=
      mfderiv_comp (s, 0) (hΦ.mdifferentiableAt (by simp)) hτ.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hτ.fderiv] at hm
    let G : M → E → ℝ := fun x v => α x ![v]
    have hG : ∀ p, g p =
        -G (Φ p) (show E from mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ p ((1, 0) : ℝ × ℝ)) := fun p =>
      congrArg Neg.neg (hval p (1, 0))
    have hv : (show E from mfderiv 𝓘(ℝ, ℝ × ℝ) I (Φ ∘ fun p : ℝ × ℝ => p + (0, T)) (s, 0)
        ((1, 0) : ℝ × ℝ)) =
        (show E from mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ ((s, 0) + (0, T)) ((1, 0) : ℝ × ℝ)) :=
      DFunLike.congr_fun hm ((1, 0) : ℝ × ℝ)
    have hfun : (Φ ∘ fun p : ℝ × ℝ => p + (0, T)) = Φ := funext hper
    rw [show ((s, T) : ℝ × ℝ) = (s, 0) + (0, T) by simp, hG, hG, ← hv, hper, hfun]
  have hlhs : 0 < ∫ x in a..b, ∫ y in (0 : ℝ)..T, D (x, y) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun x y =>
        D (x, y)) hDc 0 T).intervalIntegrable a b) (fun x hx => ?_) hab
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      ((hDc.comp (Continuous.prodMk_right x)).intervalIntegrable 0 T) (fun y hy => ?_) hT
    exact (hDeq (x, y)).symm ▸ hpos (x, y) ⟨hx, hy⟩
  simp only [hgper] at key
  have hval' (c : ℝ) : ∫ t in 0..T, α (Φ (c, t)) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ (c, t) (0, 1)] =
      ∫ t in 0..T, f (c, t) :=
    intervalIntegral.integral_congr fun t _ => (hval (c, t) (0, 1)).symm
  rw [hval', hval']
  linarith

/-- Stokes' theorem on a periodic strip: where `dα` is positive on the strip, `α` is larger
somewhere on the outgoing edge than at the same time on the incoming one. -/
theorem exists_edge_lt {α : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : Manifold.IsSmoothForm I α) {Φ : ℝ × ℝ → M} (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ Φ)
    {a b T : ℝ} (hab : a < b) (hT : 0 < T) (hper : ∀ p : ℝ × ℝ, Φ (p + (0, T)) = Φ p)
    (hpos : ∀ p ∈ Ioo a b ×ˢ Ioo 0 T, 0 < Manifold.extDeriv I α (Φ p)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ p ((1, 0) : ℝ × ℝ),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ p ((0, 1) : ℝ × ℝ)]) :
    ∃ t, α (Φ (a, t)) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ (a, t) ((0, 1) : ℝ × ℝ)] <
      α (Φ (b, t)) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I Φ (b, t) ((0, 1) : ℝ × ℝ)] := by
  by_contra! hle
  have hc := continuous_apply_mfderiv hα hΦ (0, 1)
  exact (integral_edge_lt hα hΦ hab hT hper hpos).not_ge (intervalIntegral.integral_mono_on hT.le
    ((hc.comp (Continuous.prodMk_right b)).intervalIntegrable 0 T)
    ((hc.comp (Continuous.prodMk_right a)).intervalIntegrable 0 T) fun t _ => hle t)

end Manifold3.PageStokes
