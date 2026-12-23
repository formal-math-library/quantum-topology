/-
Smooth configurations that differ by a gauge transformation of Sobolev class.
-/
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.Manifold.SobolevEmbedding.Smooth
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Gauge

/-!
# Gauge transformations of Sobolev class

On a closed three-manifold the gauge group is often completed to the maps to the unit circle of some
Sobolev class.  Two smooth configurations that differ by such a map differ by a smooth one, since
the map solves a linear equation of the first order with smooth coefficients.  So the smooth
configurations have the same classes for both groups.

## Main result

* `MonopoleFloer.exists_mem_gaugeGroup_iff_sobolev`
-/

open Set MeasureTheory Manifold
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- **Gauge equivalence in Sobolev class.**  Two smooth configurations on a closed three-manifold
differ by a map to the unit circle of class `L²_{k+1}` exactly when they differ by a smooth one.
The configurations are smooth here, as critical points and trajectories are up to gauge. -/
theorem exists_mem_gaugeGroup_iff_sobolev
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    {x x' : Field Y} (hx : IsSmoothField x) (hx' : IsSmoothField x') (k : ℕ) :
    (∃ g ∈ gaugeGroup Y, x' = gaugeField he u g x) ↔
      ∃ (g : Y → ℂ) (D : Fin 3 → Y → ℂ), MemFrameL2Sobolev he (k + 1) g ∧
        (∀ᵐ y ∂frameVolume e, ‖g y‖ = 1) ∧ (∀ a, IsWeakFrameDeriv he a g (D a)) ∧
        (∀ a, ∀ᵐ y ∂frameVolume e, Complex.I * x'.1 y a =
          Complex.I * x.1 y a - 2 * ((g y)⁻¹ * D a y)) ∧
        ∀ᵐ y ∂frameVolume e, x'.2 y =
          SeibergWitten.spinorSMul (SeibergWitten.direction he u y) (g y) (x.2 y) := by
  have hn := SeibergWitten.contMDiff_direction he u hu hu0
  have := isOpenPosMeasure_frameVolume he
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨g, fun a => frameDeriv e a g, memFrameL2Sobolev_of_contMDiff he _ hg.1,
      ae_of_all _ hg.2, fun a => isWeakFrameDeriv_frameDeriv he a (hg.1.of_le (by simp)),
      fun a => ae_of_all _ fun y => ?_, ae_of_all _ fun y => rfl⟩
    have h := SeibergWitten.re_conj_mul_frameDeriv (e := e) hg.1 hg.2 a y
    rw [← Complex.inv_eq_conj (hg.2 y)] at h
    apply Complex.ext
    · simp [gaugeField, h]
    · simp [gaugeField]
  · rintro ⟨g, D, hgk, h1, hD, hx1, hx2⟩
    have hc : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => 2⁻¹ * (x.1 y a - x'.1 y a) := fun a =>
      contMDiff_const.mul ((contMDiff_pi_space.1 hx.1 a).sub (contMDiff_pi_space.1 hx'.1 a))
    have hDe : ∀ a, D a =ᵐ[frameVolume e] fun y =>
        (2⁻¹ * (x.1 y a - x'.1 y a)) • (Complex.I * g y) := fun a => by
      filter_upwards [h1, hx1 a] with y hy hya
      have hgy : g y ≠ 0 := norm_ne_zero_iff.1 (by simp [hy])
      have h : D a y = 2⁻¹ * (Complex.I * x.1 y a - Complex.I * x'.1 y a) * g y := by
        rw [hya, sub_sub_cancel]
        field_simp
      rw [h, Complex.real_smul]
      push_cast
      ring
    have hall : ∀ l, MemFrameL2Sobolev he l g := by
      intro l
      induction l with
      | zero => exact hgk.memLp
      | succ l ih =>
        refine ⟨hgk.memLp, D, fun a => ⟨hD a, ?_⟩⟩
        have h := ih.clm_field (A := fun y => (2⁻¹ * (x.1 y a - x'.1 y a)) •
          ContinuousLinearMap.mul ℝ ℂ Complex.I) ((hc a).smul contMDiff_const)
        exact h.congr_ae ((hDe a).mono fun y hy => by simp [hy])
    obtain ⟨g₀, hg₀, hgg⟩ :=
      SobolevEmbedding.exists_contMDiff_ae_eq_of_forall_memFrameL2Sobolev he hall
    have hg1 : ∀ y, ‖g₀ y‖ = 1 := congrFun ((hg₀.continuous.norm.ae_eq_iff_eq (frameVolume e)
      continuous_const).1 (by filter_upwards [h1, hgg] with y hy hyg; rw [← hyg, hy]))
    have hG : IsSmoothField (gaugeField he u g₀ x) :=
      FurtherProofs.MonopoleKnot.isSmoothField_gaugeField hn ⟨hg₀, hg1⟩ hx
    refine ⟨g₀, ⟨hg₀, hg1⟩, Prod.ext ?_ ?_⟩
    · refine (hx'.1.continuous.ae_eq_iff_eq (frameVolume e) hG.1.continuous).1 ?_
      have h := ae_all_iff.2 fun a => ((hD a).congr hgg (ae_eq_refl _)).ae_eq
        (isWeakFrameDeriv_frameDeriv he a (hg₀.of_le (by simp)))
      filter_upwards [h, hgg, ae_all_iff.2 hx1] with y hy hyg hy1
      refine funext fun a => ?_
      have h2 := congrArg Complex.im (hy1 a)
      rw [hy, hyg] at h2
      simpa [gaugeField] using h2
    · refine (hx'.2.continuous.ae_eq_iff_eq (frameVolume e) hG.2.continuous).1 ?_
      filter_upwards [hx2, hgg] with y hy hyg
      rw [hy, hyg, gaugeField]

end MonopoleFloer
