/-
Functions of paths on the blow-up are continuous.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.PairPoint
import Canon.Lemmas.MonopoleFloer.PathSections.ChainRule
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Functional
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.PathLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.Curves

/-!
# Continuity of functions of paths

A sequence of paths of configurations which converges with all derivatives over bounded intervals
has a subsequence on a smooth curve of paths through the limit.  Therefore the values of a smooth
function of paths converge.

## Main result

* `MonopoleFloer.IsPathFunction.tendsto_of_tendsToPath`: **functions of paths are continuous**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

/-- A smooth positive function that is the identity from one on. -/
private theorem exists_contDiff_pos : ∃ m : ℝ → ℝ, ContDiff ℝ ∞ m ∧ (∀ x, 0 < m x) ∧
    ∀ x, 1 ≤ x → m x = x := by
  refine ⟨fun x => 1 / 2 + (x - 1 / 2) * Real.smoothTransition (2 * x - 1), contDiff_const.add
    ((contDiff_id.sub contDiff_const).mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const))), fun x => ?_, fun x hx => ?_⟩
  · beta_reduce
    rcases le_or_gt x (1 / 2) with h | h
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
      norm_num
    · nlinarith [mul_nonneg (sub_nonneg.2 h.le) (Real.smoothTransition.nonneg (2 * x - 1))]
  · beta_reduce
    rw [Real.smoothTransition.one_of_one_le (by linarith)]
    ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {U : Set (ℝ → BlownUp Y)} {F : (ℝ → BlownUp Y) → ℂ}
include he

/-- **Functions of paths are continuous** along paths of configurations which converge with all
derivatives over bounded intervals. -/
theorem IsPathFunction.tendsto_of_tendsToPath (hF : IsPathFunction U F) {γ : ℕ → ℝ → BlownUp Y}
    {γ₀ : ℝ → BlownUp Y} (hγ : ∀ n, IsSmoothTangentPath (coordinates (γ n)))
    (hc : ∀ n t, IsConfiguration e (γ n t)) (hγ₀ : IsSmoothTangentPath (coordinates γ₀))
    (hc₀ : ∀ t, IsConfiguration e (γ₀ t)) (h₀ : γ₀ ∈ U)
    (h : FurtherProofs.MonopoleKnot.TendsToPath e univ (fun n t => (γ n t).toPair)
      fun t => (γ₀ t).toPair) : Tendsto (fun n => F (γ n)) atTop (𝓝 (F γ₀)) := by
  obtain ⟨m, hm, hm0, hm1⟩ := exists_contDiff_pos
  -- points of the blow-up which depend smoothly on pairs
  let P (x : Field Y) : BlownUp Y := ⟨x.1, √(m (∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e)) - 1,
    (√(m (∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e)))⁻¹ • x.2⟩
  have hP {c : BlownUp Y} (hc : IsConfiguration e c) : P c.toPair = c := by
    have h1 : 1 ≤ 1 + c.radius := by linarith [hc.2.1]
    have h2 : ∫ y, ‖c.toPair.2 y‖ ^ 2 ∂frameVolume e = (1 + c.radius) ^ 2 := by
      simp only [BlownUp.toPair, Pi.smul_apply, norm_smul, mul_pow, integral_const_mul, hc.2.2,
        mul_one, Real.norm_eq_abs, sq_abs]
    have h3 : √(m (∫ y, ‖c.toPair.2 y‖ ^ 2 ∂frameVolume e)) = 1 + c.radius := by
      rw [h2, hm1 _ (one_le_pow₀ h1), Real.sqrt_sq (by linarith)]
    refine BlownUp.ext rfl ((congrArg (· - 1) h3).trans (add_sub_cancel_left _ _)) ?_
    change (√(m (∫ y, ‖c.toPair.2 y‖ ^ 2 ∂frameVolume e)))⁻¹ • (1 + c.radius) • c.spinor = c.spinor
    rw [h3, inv_smul_smul₀ (by linarith)]
  let S (f : ℝ × Y → (Fin 3 → ℝ) × ℍ[ℝ]) : ℂ :=
    F fun t => P (fun y => (f (t, y)).1, fun y => (f (t, y)).2)
  have hS {γ : ℝ → BlownUp Y} (hc : ∀ t, IsConfiguration e (γ t)) :
      S (cylinderField fun t => (γ t).toPair) = F γ :=
    congrArg F (funext fun t => hP (hc t))
  have hs {γ : ℝ → BlownUp Y} (hγ : IsSmoothTangentPath (coordinates γ)) :
      IsSmoothFamily fun t => (γ t).toPair :=
    ⟨hγ.1.1, ((contDiff_const.add hγ.2).contMDiff.comp contMDiff_fst).smul hγ.1.2⟩
  have key := tendsto_of_continuousAt_smoothCurve (isLocalFrameOn_cylinderFrame he) (S := S)
    (fun G hG hG0 => ?_) (fun n => contMDiff_cylinderField (hs (hγ n)))
    (contMDiff_cylinderField (hs hγ₀)) fun K hK k => ?_
  · simpa only [hS (hc _), hS hc₀] using key
  · -- along smooth curves the points form smooth families
    let z (p : (Fin 1 → ℝ) × ℝ) : Field Y :=
      (fun y => (G (p.1 0, (p.2, y))).1, fun y => (G (p.1 0, (p.2, y))).2)
    have hz : IsSmoothFamily z := by
      have h1 : ContMDiff (𝓘(ℝ, (Fin 1 → ℝ) × ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) ∞
          fun p : ((Fin 1 → ℝ) × ℝ) × Y => (p.1.1 0, (p.1.2, p.2)) :=
        ((by fun_prop : ContDiff ℝ ∞ fun p : (Fin 1 → ℝ) × ℝ => p.1 0).contMDiff.comp
          contMDiff_fst).prodMk ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
      exact ⟨(ContinuousLinearMap.fst ℝ _ _).contMDiff.comp (hG.comp h1),
        (ContinuousLinearMap.snd ℝ _ _).contMDiff.comp (hG.comp h1)⟩
    have hI : ContDiff ℝ ∞ fun p => ∫ y, ‖(z p).2 y‖ ^ 2 ∂frameVolume e := by
      have h1 := contDiff_fieldInner he (z := fun p => (0, (z p).2)) (w := fun p => (0, (z p).2))
        ⟨contMDiff_const, hz.2⟩ ⟨contMDiff_const, hz.2⟩
      simpa [fieldInner] using h1
    have hr : ContDiff ℝ ∞ fun p => √(m (∫ y, ‖(z p).2 y‖ ^ 2 ∂frameVolume e)) :=
      (hm.comp hI).sqrt fun p => (hm0 _).ne'
    have hΓ : IsSmoothPathFamily fun (x : Fin 1 → ℝ) t => P (z (x, t)) :=
      ⟨⟨hz.1, ((hr.inv fun p => (Real.sqrt_pos.2 (hm0 _)).ne').contMDiff.comp
        contMDiff_fst).smul hz.2⟩, hr.sub contDiff_const⟩
    have h1 : (fun t => P (z (0, t))) = γ₀ := funext fun t => by
      simp only [z, Pi.zero_apply, hG0]
      exact hP (hc₀ t)
    have h2 := (hF.contDiffAt hΓ (x := 0) (by rwa [h1])).continuousAt
    exact ContinuousAt.comp (g := fun x : Fin 1 → ℝ => F fun t => P (z (x, t)))
      (f := fun s _ => s) h2 (by fun_prop)
  · obtain ⟨r, hr⟩ := (hK.image continuous_fst).isBounded.subset_ball 0
    rw [Real.ball_eq_Ioo] at hr
    exact h.isSupClose he (fun n => hs (hγ n)) (hs hγ₀) (mem_univ _) (mem_univ _) hK
      (fun p hp => ⟨hr (mem_image_of_mem _ hp), mem_univ _⟩) k

end MonopoleFloer
