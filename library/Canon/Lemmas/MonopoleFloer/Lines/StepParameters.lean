/-
Short steps for other parameters.
-/
import Canon.Lemmas.MonopoleFloer.Lines.LabelledSteps
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Steps for other parameters

A smooth function `σ` between spaces of parameters gives a family of data the parameters `σ w`.  The
steps of the new family are steps of the old one.  So ways along a path of parameters are ways in
each family that contains this path.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.IsLabelledStep.of_comp`: steps for other parameters.
* `FurtherProofs.MonopoleKnot.DataPath.isStop_comp`: stops.
-/

open Manifold MonopoleFloer
open scoped ContDiff

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The image of a line in another space. -/
def TimeLine.map {s s' : W} (L : TimeLine s s') {σ : W → V} (hσ : ContDiff ℝ ∞ σ) :
    TimeLine (σ s) (σ s') where
  toFun τ := σ (L.toFun τ)
  contDiff := hσ.comp L.contDiff
  bound := L.bound
  one_le_bound := L.one_le_bound
  eq_left τ hτ := congrArg σ (L.eq_left τ hτ)
  eq_right τ hτ := congrArg σ (L.eq_right τ hτ)

theorem TimeLine.IsSlow.map {t s s' : W} {L : TimeLine s s'} {ρ ρ' K : ℝ} {n : ℕ}
    (h : L.IsSlow t ρ n) {σ : W → V} (hσ : ContDiff ℝ ∞ σ)
    (hK : ∀ w, ‖w - t‖ ≤ ρ → ‖fderiv ℝ σ w‖ ≤ K) (hρ : K * ρ ≤ ρ') :
    (L.map hσ).IsSlow (σ t) ρ' n where
  norm_sub_le τ := by
    have h0 : 0 ≤ ρ := (norm_nonneg _).trans (h.norm_sub_le τ)
    have h1 := (convex_closedBall t ρ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := σ)
      (fun w _ => hσ.differentiable (by simp) w) (fun w hw => hK w (mem_closedBall_iff_norm.1 hw))
      (Metric.mem_closedBall_self h0) (mem_closedBall_iff_norm.2 (h.norm_sub_le τ))
    exact h1.trans ((mul_le_mul_of_nonneg_left (h.norm_sub_le τ)
      ((norm_nonneg _).trans (hK _ (h.norm_sub_le τ)))).trans hρ)
  norm_deriv_le τ := by
    have h1 : deriv (L.map hσ).toFun τ = fderiv ℝ σ (L.toFun τ) (deriv L.toFun τ) :=
      fderiv_comp_deriv τ (hσ.differentiable (by simp) _) (L.contDiff.differentiable (by simp) τ)
    rw [h1]
    exact (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul (hK _ (h.norm_sub_le τ))
      (h.norm_deriv_le τ) (norm_nonneg _)
      ((norm_nonneg _).trans (hK _ (h.norm_sub_le τ)))).trans hρ)
  exists_eq := by
    obtain ⟨c, hc⟩ := h.exists_eq
    exact ⟨c, fun a b hab τ hτ => congrArg σ (hc a b hab τ hτ)⟩

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {Λ : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a : ℝ} {P : DataPath Y V} {σ : W → V}
  {hσ : ContDiff ℝ ∞ σ} {ρ ρ' K : ℝ} (hρ : ρ ≤ ρ') (hρ' : K * ρ ≤ ρ') {s s' : W}
  (hK : ∀ w, ‖w - s‖ ≤ ρ → ‖fderiv ℝ σ w‖ ≤ K)

include hρ hρ' hK

/-- Short maps for other parameters. -/
private theorem IsShortMap.of_comp {u u' : W}
    {c : ((P.comp hσ).datum u).Change} {c' : ((P.comp hσ).datum u').Change}
    {hr : c.datum.IsRegular} {d} {hr' : c'.datum.IsRegular} {d'} {F}
    (hF : (P.comp hσ).IsShortMap s ρ hr d hr' d' F) :
    P.IsShortMap (σ s) ρ' (s := σ u) (s' := σ u') (c := c) (c' := c') hr d hr' d' F := by
  obtain ⟨L, hL1, hL, e, he, P', h1, h2, ⟨ζ, hζ, h3⟩, h4⟩ := hF
  exact ⟨L.map hσ, hL1, hL.map hσ hK hρ', e, he, P', h1, h2,
    ⟨ζ, ⟨hζ.1, hζ.2.1, fun x => (hζ.2.2 x).trans hρ⟩, h3⟩, h4⟩

/-- **Steps for other parameters.** -/
theorem IsLabelledStep.of_comp {α β : ℝ} {X : ((P.comp hσ).datum s).LabelledDatum lab a}
    {X' : ((P.comp hσ).datum s').LabelledDatum lab a} {F}
    (hF : (P.comp hσ).IsLabelledStep ρ α β X X' F) :
    P.IsLabelledStep ρ' α β (s := σ s) (s' := σ s') X X' F := by
  obtain ⟨Z, Z', E, G, E', h1, h2, h3, h4, h5, h6⟩ := hF
  exact ⟨Z, Z', E, G, E', h1, h2, h3, h4, h5.of_comp hρ hρ' hK, h6⟩

omit hρ hρ' hK in
/-- Stops for other parameters. -/
theorem isStop_comp {κ b θ α α' : ℝ} {X : ((P.comp hσ).datum s).LabelledDatum lab a} :
    (P.comp hσ).IsStop ρ κ b θ α α' X ↔ P.IsStop ρ κ b θ α α' (t := σ s) X :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩

end DataPath

end FurtherProofs.MonopoleKnot
