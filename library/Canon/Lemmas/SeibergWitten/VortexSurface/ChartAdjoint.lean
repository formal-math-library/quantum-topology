/-
Values of the adjoint of the linearised equation of a holomorphic curve in a chart.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.DualSolution

/-!
# Values of the adjoint equation in a chart of a holomorphic curve

In coordinates on a part of a holomorphic curve, functions with compact support are conormal spinors
along the curve. The adjoint operator of the plane gives the normal fields that are the values of
the adjoint of the linearised equation at them.

## Main result

* `SeibergWitten.VortexSurface.IsDualChart.exists_isDualValue`
-/

open Manifold FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface SeibergWitten.LargeField Set
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

namespace SeibergWitten.VortexSurface

/-- **The adjoint in a chart**: a function on the plane gives a conormal spinor, and the value of
the adjoint of the linearised equation at it is given by the adjoint operator of the plane. -/
theorem IsDualChart.exists_isDualValue {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ}
    {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {Ω : Set (ℝ × Y)} {K K' : ℝ} {U : Set ℂ}
    {F : ℂ → ℝ × Y} {k k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {a : ℂ → ℝ} {A A' C : ℂ → ℂ →L[ℝ] ℂ}
    (hF : IsDualChart he u v σ d foot Ω K U F k k' a)
    (hF' : IsCurveChart he u v σ P B d foot K' U F k k' A A' C) (hd : IsRetraction e σ d foot R)
    (hA : ContDiffOn ℝ ∞ A U) (hA' : ContDiffOn ℝ ∞ A' U) (hC : ContDiffOn ℝ ∞ C U) {g : ℂ → ℂ}
    (hg : IsPlaneTest U g) : ∃ w s : ℝ → Y → ℍ[ℝ], IsTestField univ w ∧ IsConormal he u v σ w ∧
      IsTestField univ s ∧ (∀ t y, imQ (v t y) * s t y = s t y * imQ (direction he u y)) ∧
      (∀ t y, σ t y = 0 → (t, y) ∉ F '' tsupport g → w t y = 0 ∧ s t y = 0) ∧
      (∀ z ∈ U, ∀ b, ⟪w (F z).1 (F z).2, k' z b⟫ * a z = ⟪g z, b⟫ ∧
        ⟪s (F z).1 (F z).2, k z b⟫ * a z = ⟪planeAdjoint A A' C g z, b⟫) ∧
      (∀ Ω' : Set (ℝ × Y), (∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d → foot p ∈ F '' tsupport g → p ∈ Ω') →
        IsTestField Ω' (spread σ d foot w)) ∧
      curveIntegral e σ foot (fun t y => ‖w t y‖ ^ 2) ≤ K * ∫ z, ‖g z‖ ^ 2 ∧
      ∀ Z : Set (ℝ × Y), IsClosed Z → Z ⊆ Ω →
        IsDualValue he u v σ P B d foot (curveRegion σ d foot Z) w s 0 := by
  have hgD := isPlaneTest_planeAdjoint hF.isOpen hA hA' hC hg
  have hgs : tsupport (planeAdjoint A A' C g) ⊆ tsupport g := fun z hz => by
    by_contra h
    exact ((isPlaneTest_planeAdjoint (hF.isOpen.sdiff isClosed_singleton) (hA.mono sdiff_subset)
      (hA'.mono sdiff_subset) (hC.mono sdiff_subset) ⟨hg.contDiff, hg.hasCompactSupport,
        subset_sdiff_singleton hg.tsupport_subset h⟩).tsupport_subset hz).2 rfl
  obtain ⟨w, hw, hwc, hw0, hwg, hwΩ, hwn⟩ := hF.exists_conormal g hg
  obtain ⟨s, hs, hsv, hs0, hsg⟩ := hF.exists_normal _ hgD
  have h0 (t : ℝ) (y : Y) (h : σ t y = 0) (hty : (t, y) ∉ F '' tsupport g) :
      s t y = 0 ∧ w t y = 0 := ⟨hs0 t y h fun h' => hty (image_mono hgs h'), hw0 t y h hty⟩
  refine ⟨w, s, hw, hwc, hs, hsv, fun t y h hty => (h0 t y h hty).symm,
    fun z hz b => ⟨hwg z hz b, hsg z hz b⟩, hwΩ, hwn, fun Z hZ hZΩ η w' hη hηs hηv hw' hηw => ?_⟩
  obtain ⟨η₀, hη₀, hηk, -⟩ := hF.exists_coordinates η hη hηv ((closure_minimal (fun p hp => by
    refine mem_of_tsupport_spread hd hηs.2.2 hp.1 (subset_tsupport _ ?_)
    show spread σ d foot η p.1 p.2 ≠ 0
    rw [spread_of_eq_zero hd hp.1]
    exact hp.2) hZ).trans hZΩ)
  rw [hF.curveIntegral_inner_sub_eq hF' hF.isOpen hA hA' hC hs.1.continuous hw.1.continuous
    hg.hasCompactSupport hg.tsupport_subset h0 hgD.contDiff.continuous
    ⟨hg.contDiff, hg.hasCompactSupport, subset_inter subset_rfl hg.tsupport_subset⟩ hsg hwg hη
    ⟨hηs.1, hηs.2.1, subset_univ _⟩ hηv hw' hηw hη₀ hηk]
  simp

end SeibergWitten.VortexSurface
