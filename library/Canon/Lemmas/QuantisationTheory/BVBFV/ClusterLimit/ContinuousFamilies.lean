/-
Seam families of forms continuous up to width zero.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.BaseReadings
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.OffSeamReading
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.PairFamilies

/-!
# Forms continuous in point and width

A form on points and widths, or on pairs and widths, whose readings in all product charts are
continuous up to width zero has base parts at every configuration, so its slices have seam
families; so does a family of forms on pairs continuous in pair and width.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.SeamCentring.hasSeamFamily_continuousPoint`,
  `hasSeamFamily_continuousPair`, `hasSeamFamily_continuousPairForms`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Filter Set Metric Function BVBFV
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n k m q N : ℕ} {P : PolarisedManifold (n + 1)} {seam W : Set P.M} {t : P.M → ℝ}
  {c : Fin k → P.M} {e : Fin m → P.N} {s : Set (ConfigurationVector (n + 1) k m)}
  {K : SeamCentring P seam W t c e s} {es : P.M → Coord N} {ν : Coord N} {δ : ℝ}
  (hW : IsSeamHeight P seam W t) (hs : IsCompact s) (hδ : 0 < δ)

include hW hs hδ

/-- **A seam family of a form continuous in point and width.** -/
theorem SeamCentring.hasSeamFamily_continuousPoint
    {σ : (x : P.M × ℝ) → TangentSpace ((𝓡∂ (n + 2)).prod 𝓘(ℝ)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hσ : ∀ x, ContinuousOn (Manifold.formInChartB ((𝓡∂ (n + 2)).prod 𝓘(ℝ)) (x, (0 : ℝ)) σ)
      ((extChartAt (𝓡∂ (n + 2)) x).target ×ˢ Icc 0 δ))
    (p : Fin k ⊕ Fin m) {f : ℝ → (x : P.M) → TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hf : ∀ᶠ h in 𝓝[>] 0, f h =
      Manifold.pullback (𝓡∂ (n + 2)) ((𝓡∂ (n + 2)).prod 𝓘(ℝ)) (fun y : P.M => (y, h)) σ)
    (ends : Fin k × Fin k) : K.HasSeamFamily es ν (SeamFactor.point p q f) ends :=
  K.hasSeamFamily_pointSlice σ p hf fun _ hz _ =>
    K.hasFlatParts_pointReading_of_continuousOn hW hs hz p univ_mem hδ
      ((hσ _).mono fun _ hx => ⟨hx.1.2, hx.2⟩)

/-- **A seam family of a form continuous in pair and width.** -/
theorem SeamCentring.hasSeamFamily_continuousPair
    {σ : (x : (P.M × P.M) × ℝ) →
      TangentSpace (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hσ : ∀ x y, ContinuousOn (Manifold.formInChartB
        (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) ((x, y), (0 : ℝ)) σ)
      (((extChartAt (𝓡∂ (n + 2)) x).target ×ˢ (extChartAt (𝓡∂ (n + 2)) y).target) ×ˢ Icc 0 δ))
    (p p' : Fin k ⊕ Fin m) {f : ℝ → P.PairForm q}
    (hf : ∀ᶠ h in 𝓝[>] 0, f h = Manifold.pullback ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
      (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) (fun y : P.M × P.M => (y, h)) σ)
    (ends : Fin k × Fin k) : K.HasSeamFamily es ν (SeamFactor.pair p p' q f) ends :=
  K.hasSeamFamily_pairSlice σ p p' hf fun _ hz _ =>
    K.hasFlatParts_pairReading_of_continuousOn hW hs hz p p' univ_mem hδ
      ((hσ _ _).mono fun _ hx => ⟨hx.1.2, hx.2⟩)

/-- **A seam family of forms on pairs continuous in pair and width**, the width having no
velocity in them. -/
theorem SeamCentring.hasSeamFamily_continuousPairForms {g : ℝ → P.PairForm q}
    (hg : ∀ x y, ContinuousOn (fun z : (Coord (n + 2) × Coord (n + 2)) × ℝ =>
        Manifold.formInChartB ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (x, y) (g z.2) z.1)
      (((extChartAt (𝓡∂ (n + 2)) x).target ×ˢ (extChartAt (𝓡∂ (n + 2)) y).target) ×ˢ Icc 0 δ))
    (p p' : Fin k ⊕ Fin m) (ends : Fin k × Fin k) :
    K.HasSeamFamily es ν (SeamFactor.pair p p' q g) ends := by
  refine SeamCentring.hasSeamFamily_continuousPair hW hs hδ (σ := fun x =>
    Manifold.pullback (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
      ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) Prod.fst (g x.2) x) (fun x y => ?_) p p'
    (Eventually.of_forall fun h => funext fun y => ContinuousAlternatingMap.ext fun v => ?_) ends
  · refine ((ContinuousAlternatingMap.compContinuousLinearMapCLM
      (ContinuousLinearMap.fst ℝ (Coord (n + 2) × Coord (n + 2)) ℝ)).continuous.comp_continuousOn
        (hg x y)).congr fun z hz => ?_
    obtain ⟨z, τ⟩ := z
    refine Eq.trans ?_ (formInChartB_pullback_fst (g τ) (x, y) (0 : ℝ) (J := 𝓘(ℝ)) (z := z)
      (by rw [extChartAt_prod]; exact hz.1) (y := τ) (by simp [chartAt_self_eq]))
    have hsnd : ((extChartAt (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
        ((x, y), (0 : ℝ))).symm (z, τ)).2 = τ := by
      rw [extChartAt_prod, PartialEquiv.prod_coe_symm]
      simp [chartAt_self_eq]
    have key : ∀ w : (P.M × P.M) × ℝ, w.2 = τ →
        Manifold.pullback (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
            ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) Prod.fst (g w.2) w =
          Manifold.pullback (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
            ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) Prod.fst (g τ) w := fun w h => by rw [h]
    unfold Manifold.formInChartB
    exact congrArg (fun L => ContinuousAlternatingMap.compContinuousLinearMap L _) (key _ hsnd)
  · rw [Manifold.pullback_apply, Manifold.pullback_apply]
    refine congrArg (g h y) (funext fun i => ?_)
    have h' := hasMFDerivAt_id (I := (𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) y |>.prodMk
      (hasMFDerivAt_const (I := (𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (I' := 𝓘(ℝ)) h y)
    rw [mfderiv_fst, show (fun y : P.M × P.M => (y, h)) = fun y => (id y, h) from rfl,
      h'.mfderiv]
    rfl

end QuantisationTheory.BVBFV.ClusterLimit

end
