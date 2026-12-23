/-
Combinations of one-forms that move at two places.
-/
import Canon.Lemmas.MonopoleFloer.Lines.PlaceSequences

/-!
# Combinations of one-forms that move at two places

A combination of two one-forms which move at two places is another such one-form, up to a
correction. The correction is smooth, and it vanishes for both one-forms and at early and late
times.

## Main results

* `FurtherProofs.MonopoleKnot.isSmoothFunctionFamily_exactForm`: exact one-forms of smooth
  families.
* `FurtherProofs.MonopoleKnot.DataPath.isSmoothFunctionFamily_familyCorrection`: the correction is
  smooth.
* `FurtherProofs.MonopoleKnot.DataPath.familyCorrection_eq_zero`: where it vanishes.
-/

open Manifold MonopoleFloer Set
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- The exact one-forms of a smooth family of primitives are a smooth family. -/
theorem isSmoothFunctionFamily_exactForm {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {ξ : P → Y → Fin 3 → ℝ}
    (hξ : IsSmoothFunctionFamily ξ) : IsSmoothFunctionFamily fun p => exactForm he (ξ p) := by
  have hi (k : Fin 3) : IsSmoothFunctionFamily fun p y => ξ p y k :=
    hξ.clm_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k)
  have hs (k l : Fin 3) : IsSmoothFunctionFamily fun (_ : P) y =>
      structureFunction he (k + 1) (k + 2) l y :=
    (contMDiff_structureFunction he _ _ l).comp contMDiff_snd
  have h : IsSmoothFunctionFamily fun p y k => frameCurl he (fun i y => ξ p y i) k y :=
    contMDiff_pi_space.2 fun k => (((hi (k + 2)).frameDeriv he (k + 1)).sub
      ((hi (k + 1)).frameDeriv he (k + 2))).sub (.sum fun l => (hs k l).smul (hi l))
  exact h

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {P : DataPath Y} {s : ℝ}
  {Ξ : ℝ → ℝ → Y → Fin 3 → ℝ} {S c : ℝ} (u u' : ℝ)

/-- The correction for a combination is smooth. -/
theorem isSmoothFunctionFamily_familyCorrection
    (hΞ : IsSmoothFunctionFamily fun x : ℝ × ℝ => Ξ x.1 x.2) :
    IsSmoothFunctionFamily fun x : ℝ × ℝ => familyCorrection P s Ξ S c u u' x.1 x.2 := by
  have h0 := isSmoothFunctionFamily_exactForm (P.isLocalFrameOn s) hΞ
  have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ => AffineMap.lineMap u u' x.1 := by
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  have h2 {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ ∞ v) :
      IsSmoothFunctionFamily fun x : ℝ × ℝ => twoPlaceForm P s Ξ S c (v x) u' x.2 := by
    have h3 : ContDiff ℝ ∞ fun x : ℝ × ℝ => (TimeLine.step (v x) u').toFun (x.2 - c) :=
      hv.add ((Real.smoothTransition.contDiff.comp (contDiff_snd.sub contDiff_const)).smul
        (contDiff_const.sub hv))
    exact (h0.comp_left (hv.prodMk contDiff_snd)).add
      ((h0.comp_left (h3.prodMk contDiff_const)).sub (h0.comp_left (hv.prodMk contDiff_const)))
  have h3 : IsSmoothFunctionFamily fun (x : ℝ × ℝ) (_ : Y) => x.1 :=
    contDiff_fst.contMDiff.comp contMDiff_fst
  have h4 : IsSmoothFunctionFamily fun (x : ℝ × ℝ) (_ : Y) => 1 - x.1 :=
    (contDiff_const.sub contDiff_fst).contMDiff.comp contMDiff_fst
  have h5 := (h2 h1).sub ((h4.smul (h2 (v := fun _ => u) contDiff_const)).add
    (h3.smul (h2 (v := fun _ => u') contDiff_const)))
  refine (funext₂ fun x y => ?_ :
    (fun x : ℝ × ℝ => familyCorrection P s Ξ S c u u' x.1 x.2) = _) ▸ h5
  simp only [familyCorrection, AffineMap.lineMap_apply_module, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply]

/-- **The correction vanishes** for both one-forms, and before and after the two places. -/
theorem familyCorrection_eq_zero (hS : ∀ u, ∀ t ≤ -S, Ξ u t = Ξ 0 (-S))
    (hS' : ∀ u, ∀ t ≥ S, Ξ u t = Ξ u S) (hc : S ≤ c) (hS0 : 0 ≤ S) :
    (∀ r t, c + 1 < |t| → familyCorrection P s Ξ S c u u' r t = 0) ∧
      familyCorrection P s Ξ S c u u' 0 = 0 ∧ familyCorrection P s Ξ S c u u' 1 = 0 := by
  refine ⟨fun r t ht => ?_, funext fun t => ?_, funext fun t => ?_⟩
  · rcases lt_abs.1 ht with h | h
    · have h1 (v : ℝ) : (TimeLine.step v u').toFun (t - c) = u' :=
        (TimeLine.step v u').eq_right _ (show (1 : ℝ) < t - c by linarith)
      simp only [familyCorrection, twoPlaceForm, h1, hS' _ t (by linarith), add_sub_cancel,
        sub_self, add_zero, AffineMap.lineMap_same_apply]
    · have h1 (v : ℝ) : (TimeLine.step v u').toFun (t - c) = v :=
        (TimeLine.step v u').eq_left _ (show t - c < -(1 : ℝ) by linarith)
      simp only [familyCorrection, twoPlaceForm, h1, hS _ t (by linarith), sub_self, add_zero,
        AffineMap.lineMap_same_apply]
  · simp [familyCorrection]
  · simp [familyCorrection]

end DataPath

end FurtherProofs.MonopoleKnot
