/-
The choice of the filling in the Pontryagin number of a framing standard at infinity.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.EndIntegral
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.FramingNumber

/-!
# Independence of the filling

Two fillings of a framing standard at infinity differ near infinity by a change of frame which
reads in the end parametrisation as for the frame of translations of the three-sphere filled by
the same two fillings.  So, when closed framings have one Pontryagin number, the number of the
filled framing less that of the filled translations does not depend on the filling.

* `Manifold3.KKT.translation_standard`: the translations are standard at infinity.
* `Manifold3.KKT.frameRatio_filled_eq`: the two changes have one reading.
* `Manifold3.KKT.sub_eq_sub_of_fillings`: independence of the filling.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module Manifold MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3.KKT

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N]
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) N}
  {e : VecThree → M} {e₀ φ₀ : VecThree → N}

/-- **The frame of translations is standard at infinity.** -/
theorem translation_standard (he₀ : IsEndParametrisation o' e₀)
    (hinv : ∀ w, w ≠ 0 → ‖w‖ < 1 → φ₀ (EuclideanGeometry.inversion 0 1 w) = e₀ w)
    {τ₀ : (x : N) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) x}
    (hτ₀ : ∀ x v, τ₀ (φ₀ x) v = mfderiv (𝓡 3) (𝓡 3) φ₀ x v) {w : VecThree} (hw : w ≠ 0)
    (hw1 : ‖w‖ < 1) (v : VecThree) :
    τ₀ (e₀ w) v = mfderiv (𝓡 3) (𝓡 3) e₀ w
      (fderiv ℝ (EuclideanGeometry.inversion 0 1) (EuclideanGeometry.inversion 0 1 w) v) := by
  let inv : VecThree → VecThree := EuclideanGeometry.inversion 0 1
  have hne : ∀ {y : VecThree}, y ≠ 0 → inv y ≠ 0 := fun {y} hy => by
    rw [Ne, EuclideanGeometry.inversion_eq_center one_ne_zero]
    exact hy
  have hd : ∀ {y : VecThree}, y ≠ 0 → MDifferentiableAt (𝓡 3) (𝓡 3) inv y := fun {y} hy =>
    (contDiffAt_const.inversion contDiffAt_const contDiffAt_id hy (n := (1 : ℕ∞))
      ).differentiableAt (by simp) |>.mdifferentiableAt
  have h2 : inv (inv w) = w := EuclideanGeometry.inversion_inversion _ one_ne_zero w
  have hev : φ₀ =ᶠ[𝓝 (inv w)] e₀ ∘ inv := by
    have hb : inv (inv w) ∈ Metric.ball (0 : VecThree) 1 := by
      rwa [h2, mem_ball_zero_iff]
    filter_upwards [(hd (hne hw)).continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hb),
      isOpen_compl_singleton.mem_nhds (hne hw)] with y hy hy0
    show φ₀ y = e₀ (inv y)
    rw [← hinv _ (hne hy0) (mem_ball_zero_iff.1 hy)]
    exact congrArg φ₀ (EuclideanGeometry.inversion_inversion _ one_ne_zero y).symm
  have he : MDifferentiableAt (𝓡 3) (𝓡 3) e₀ (inv (inv w)) := by
    rw [h2]
    exact ((he₀.1 ⟨w, mem_ball_zero_iff.2 hw1⟩).contMDiffAt).mdifferentiableAt (by simp)
  have h : ∀ p, p = φ₀ (inv w) →
      (show VecThree from τ₀ p v) = (show VecThree from mfderiv (𝓡 3) (𝓡 3) φ₀ (inv w) v) := by
    rintro _ rfl
    exact hτ₀ _ v
  refine (h _ (hinv w hw hw1).symm).trans ?_
  rw [hev.mfderiv_eq, mfderiv_comp (inv w) he (hd (hne hw)), mfderiv_eq_fderiv, h2]
  rfl

open Classical in
/-- The reading of a filled framing in the end: the filling inside, the translations outside. -/
def filledReading (ρ : ℝ) (h : VecThree → VecThree ≃ₗ[ℝ] VecThree) (w v : VecThree) : VecThree :=
  if ‖w‖ ≤ ρ then h w v
  else fderiv ℝ (EuclideanGeometry.inversion 0 1) (EuclideanGeometry.inversion 0 1 w) v

variable {τ σ σ₁ σ₂ : (x : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) x}
  {σ₁' σ₂' : (x : N) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) x} {r ρ ρ₁ ρ₂ : ℝ}
  {h h₁ h₂ : VecThree → VecThree ≃ₗ[ℝ] VecThree}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A filled framing has the reading of its filling and of the translations. -/
theorem filled_apply_end (hi : InjOn e (Metric.ball 0 1)) (hr : r ≤ 1) (hρ : 0 ≤ ρ) (hρr : ρ < r)
    (hstd : ∀ w, w ≠ 0 → ‖w‖ < r → ∀ v, τ (e w) v = mfderiv (𝓡 3) (𝓡 3) e w
      (fderiv ℝ (EuclideanGeometry.inversion 0 1) (EuclideanGeometry.inversion 0 1 w) v))
    (hf : IsFilledFraming e ρ h τ σ) {w : VecThree} (hw : ‖w‖ < r) (v : VecThree) :
    σ (e w) v = mfderiv (𝓡 3) (𝓡 3) e w (filledReading ρ h w v) := by
  unfold filledReading
  split_ifs with hle
  · exact hf.2 w (mem_closedBall_zero_iff.2 hle) v
  · rw [hf.1 (e w) ?_]
    · exact hstd w (fun h0 => hle (by rw [h0, norm_zero]; exact hρ)) hw v
    rintro ⟨u, hu, hue⟩
    have hub : u ∈ Metric.ball (0 : VecThree) 1 :=
      mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hu).trans_lt (hρr.trans_le hr))
    refine hle ?_
    rw [← hi hub (mem_ball_zero_iff.2 (hw.trans_le hr)) hue]
    exact mem_closedBall_zero_iff.1 hu

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- **The change between two frames depends only on their readings.** -/
theorem frameRatio_filled_eq {w : VecThree} {A B : VecThree → VecThree}
    (hd : Function.Injective (mfderiv (𝓡 3) (𝓡 3) e w))
    (h₁ : ∀ v, σ₁ (e w) v = mfderiv (𝓡 3) (𝓡 3) e w (A v))
    (h₂ : ∀ v, σ₂ (e w) v = mfderiv (𝓡 3) (𝓡 3) e w (B v))
    (h₁' : ∀ v, σ₁' (e₀ w) v = mfderiv (𝓡 3) (𝓡 3) e₀ w (A v))
    (h₂' : ∀ v, σ₂' (e₀ w) v = mfderiv (𝓡 3) (𝓡 3) e₀ w (B v)) :
    frameRatio σ₁ σ₂ (e w) = frameRatio σ₁' σ₂' (e₀ w) := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hu : A (frameRatio σ₁ σ₂ (e w) v) = B v := hd (by
    rw [← h₁, ← h₂, frameRatio_apply, LinearEquiv.apply_symm_apply])
  rw [frameRatio_apply (τ := σ₁'), LinearEquiv.eq_symm_apply, h₁', h₂', hu]

omit [IsManifold (𝓡 3) ∞ M] in
/-- Two fillings agree off the image of the larger ball. -/
theorem frameRatio_filled_eq_one (h₁f : IsFilledFraming e ρ₁ h₁ τ σ₁)
    (h₂f : IsFilledFraming e ρ₂ h₂ τ σ₂) {x : M}
    (hx : x ∉ e '' Metric.closedBall 0 (max ρ₁ ρ₂)) : frameRatio σ₁ σ₂ x = 1 := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [frameRatio_apply, h₁f.1 x fun h => hx (image_mono (Metric.closedBall_subset_closedBall
    (le_max_left _ _)) h), h₂f.1 x fun h => hx (image_mono (Metric.closedBall_subset_closedBall
    (le_max_right _ _)) h), LinearEquiv.symm_apply_apply, one_apply_eq_self]

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  {τ₀ : (x : N) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) x}

/-- **Independence of the filling.**  The number of a filled framing less that of the filled
translations is the same for two fillings, when each of the second two has one number. -/
theorem sub_eq_sub_of_fillings (hs : IsStandardAtInfinity o e r τ)
    (he₀ : IsEndParametrisation o' e₀)
    (hinv : ∀ w, w ≠ 0 → ‖w‖ < 1 → φ₀ (EuclideanGeometry.inversion 0 1 w) = e₀ w)
    (hτ₀ : ∀ x v, τ₀ (φ₀ x) v = mfderiv (𝓡 3) (𝓡 3) φ₀ x v)
    (hρ₁ : 0 < ρ₁) (hρ₁r : ρ₁ < r) (hρ₂ : 0 < ρ₂) (hρ₂r : ρ₂ < r)
    (hf₁ : IsFilledFraming e ρ₁ h₁ τ σ₁) (hf₁' : IsFilledFraming e₀ ρ₁ h₁ τ₀ σ₁')
    (hf₂ : IsFilledFraming e ρ₂ h₂ τ σ₂) (hf₂' : IsFilledFraming e₀ ρ₂ h₂ τ₀ σ₂')
    (huniq : ∀ a b, IsFramingNumber o σ₂ a → IsFramingNumber o σ₂ b → a = b)
    (huniq₀ : ∀ a b, IsFramingNumber o' σ₂' a → IsFramingNumber o' σ₂' b → a = b)
    {q₁ q₁' q₂ q₂' : ℝ} (hq₁ : IsFramingNumber o σ₁ q₁) (hq₁' : IsFramingNumber o' σ₁' q₁')
    (hq₂ : IsFramingNumber o σ₂ q₂) (hq₂' : IsFramingNumber o' σ₂' q₂') :
    q₁ - q₁' = q₂ - q₂' := by
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, EndThree) ∞ (frameRatio σ₁ σ₂) := fun x =>
    contMDiffAt_frameRatio hq₁.2.1 hq₂.2.1 isOpen_univ (mem_univ x)
  have hk : ContMDiff (𝓡 3) 𝓘(ℝ, EndThree) ∞ (frameRatio σ₁' σ₂') := fun x =>
    contMDiffAt_frameRatio hq₁'.2.1 hq₂'.2.1 isOpen_univ (mem_univ x)
  have hint := integral_cubeTraceForm_eq_of_ends hs.1 he₀ (max_lt hρ₁r hρ₂r) hs.2.2.1 hg
    (fun x => bijective_frameRatio x) (fun x hx => frameRatio_filled_eq_one hf₁ hf₂ hx) hk
    (fun x => bijective_frameRatio x) (fun x hx => frameRatio_filled_eq_one hf₁' hf₂' hx)
    fun w hw => by
      have hwr := mem_ball_zero_iff.1 hw
      have hw1 : w ∈ Metric.ball (0 : VecThree) 1 := Metric.ball_subset_ball hs.2.2.1 hw
      have hstd₀ : ∀ u : VecThree, u ≠ 0 → ‖u‖ < r → ∀ v, τ₀ (e₀ u) v = _ := fun u hu hur v =>
        translation_standard he₀ hinv hτ₀ hu (hur.trans_le hs.2.2.1) v
      exact frameRatio_filled_eq
        (((hs.1.1 ⟨w, hw1⟩).mfderivToContinuousLinearEquiv (by simp)).injective)
        (filled_apply_end hs.1.2.1 hs.2.2.1 hρ₁.le hρ₁r hs.2.2.2.2.2 hf₁ hwr)
        (filled_apply_end hs.1.2.1 hs.2.2.1 hρ₂.le hρ₂r hs.2.2.2.2.2 hf₂ hwr)
        (filled_apply_end he₀.2.1 hs.2.2.1 hρ₁.le hρ₁r hstd₀ hf₁' hwr)
        (filled_apply_end he₀.2.1 hs.2.2.1 hρ₂.le hρ₂r hstd₀ hf₂' hwr)
  have h₂ := isFramingNumber_frameMul hg
    (fun x => det_frameRatio_pos (hq₁.1.2 x) (hq₂.1.2 x)) hq₁
  have h₂' := isFramingNumber_frameMul hk
    (fun x => det_frameRatio_pos (hq₁'.1.2 x) (hq₂'.1.2 x)) hq₁'
  rw [frameMul_frameRatio] at h₂ h₂'
  rw [huniq _ _ hq₂ h₂, huniq₀ _ _ hq₂' h₂', hint]
  ring

end Manifold3.KKT

end
