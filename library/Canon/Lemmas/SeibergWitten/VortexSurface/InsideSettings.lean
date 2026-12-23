/-
A static curve with its retraction, if the frames change but not near the curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FrameBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.InsideCurve
import Canon.Lemmas.SeibergWitten.VortexSurface.SameFrames
import Canon.Lemmas.SeibergWitten.VortexSurface.StaticCurve

/-!
# Retractions of static curves in changed frames

If the frames of a closed three-manifold change, but not over an open set that contains the zeros of
a static section, then the section and its retraction are as before in a narrow tube, and elsewhere
only bounds for derivatives are needed.

## Main result

* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_isCurveSetting_inside`: **the curve and its
  retraction** in the changed frames.
-/

open Manifold FurtherProofs.MonopoleKnot Set SeibergWitten.LargeField
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e e₁ : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  {he₁ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e₁ univ}
  {u₁ : (y : Y) → TangentSpace (𝓡 3) y} {v v₁ : Y → Fin 3 → ℝ} {U : Set Y} {W : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The repeated derivatives in two frames agree where the frames do. -/
private theorem pathDerivs_eq (hU : IsSameOn he he₁ u u₁ v v₁ U) (f : ℝ → Y → W)
    (l : List (Fin 4)) (t : ℝ) {y : Y} (hy : y ∈ U) :
    pathDerivs e f l t y = pathDerivs e₁ f l t y := by
  induction l generalizing t y with
  | nil => rfl
  | cons k l ih =>
    refine congrFun ((hU.pathDeriv_eq hy _).trans (pathDeriv_congr ?_)) (unit k)
    filter_upwards [(hU.isOpen.preimage continuous_snd).mem_nhds (x := (t, y)) hy] with q hq
    exact ih q.1 hq

/-- Tangent vectors in two frames agree where the frames do. -/
private theorem tangentVector_eq (hU : IsSameOn he he₁ u u₁ v v₁ U) {p : ℝ × Y} (hp : p.2 ∈ U)
    (h : ℍ[ℝ]) : tangentVector e p h = tangentVector e₁ p h := by
  simp only [tangentVector, hU.frame_eq _ hp]
  rfl

variable [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] {g : ℕ} {X : WideCurve Y g}
  {K κ A r ℓ α β k c : ℝ} {p q q' : Fin g → Bool → ℝ}

/-- **A static curve with its retraction** in changed frames. -/
theorem WideCurve.IsWide.exists_isCurveSetting_inside (hX : X.IsWide he u K κ A r ℓ α β k p q q')
    (hs : X.IsStatic c) (hU : IsSameOn he he₁ u u₁ v v₁ U)
    (hn : ∀ y, direction he₁ u₁ y = direction he u y)
    (hu₁ : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u₁ x⟩ : TangentBundle (𝓡 3) Y))) (hu₁0 : ∀ x, u₁ x ≠ 0)
    (hσ : ∀ y, X.σ 0 y = 0 → y ∈ U) : ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀,
      (∀ t y, ‖X.σ t y‖ ≤ d → y ∈ U) ∧ let X₁ := X.inside U d
      IsCurveSetting he₁ u₁ X₁.v X₁.Ω X₁.σ X₁.P X₁.B X₁.d X₁.foot X₁.R ∧
        IsTransverseSection he₁ u₁ X₁.v X₁.σ := by
  have ht := hX.isTransverseSection
  replace hX := hX.isCurveSetting
  have hN := hX.isNormalSection
  have hσc : Continuous (X.σ 0) :=
    hN.contMDiff.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨d₁, hd₁, h1⟩ : ∃ d₁ > 0, ∀ y, ‖X.σ 0 y‖ ≤ d₁ → y ∈ U := by
    obtain ⟨a, ha, h1⟩ := hU.isOpen.isClosed_compl.isCompact.exists_forall_le' hσc.norm.continuousOn
      (a := 0) fun y hy => norm_pos_iff.2 fun h => hy (hσ y h)
    exact ⟨a / 2, half_pos ha, fun y h => of_not_not fun hy => (h1 y hy).not_gt (by linarith)⟩
  refine ⟨min X.d d₁, lt_min hX.isRetraction.pos hd₁, fun d hd => ?_⟩
  have hdX := hd.2.trans (min_le_left _ _)
  have h2 (t : ℝ) (y : Y) (h : ‖X.σ t y‖ ≤ d) : y ∈ U :=
    h1 y ((hs.section_eq t ▸ h).trans (hd.2.trans (min_le_right _ _)))
  have hb {W : Type _} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ → Y → W}
      (hf : HasBoundedDerivs e f) := (hf.of_frame he he₁).exists_norm_le
  have hbσ := hb ⟨hN.contMDiff, fun l => (hN.exists_norm_le l).imp fun _ h t y => (h t y).1⟩
  have h3 (t : ℝ) (y : Y) (h : X.σ t y = 0) : y ∈ U := h2 t y (by rw [h, norm_zero]; exact hd.1.le)
  have hR := hX.isRetraction
  refine ⟨h2, ⟨hu₁, hu₁0, hX.contMDiff, hX.dotProduct_self,
    hb ⟨hX.contMDiff, hX.exists_norm_pathDerivs_le⟩, ⟨hN.contMDiff, hN.contMDiff_form,
      hN.contMDiff_spinor, fun l => ?_, fun t y => ?_, fun t y => ?_, ?_, ?_⟩,
    ⟨hd.1, hR.contMDiffOn.mono fun p (hp : _ < d) => hp.trans_le hdX, fun p hp =>
      hR.eq_zero p (hp.trans_le hdX), hR.eq_self, fun p hp h => ?_, fun t y w h0 => ?_, fun l => ?_,
        ?_⟩, ?_⟩, ⟨hN.contMDiff, hbσ, fun t y => ?_, ?_⟩⟩
  · obtain ⟨C, hC⟩ := hbσ l
    obtain ⟨D, hD⟩ := hb ⟨hN.contMDiff_form, fun l =>
      (hN.exists_norm_le l).imp fun _ h t y => (h t y).2.1⟩ l
    obtain ⟨E, hE⟩ := hb ⟨hN.contMDiff_spinor, fun l =>
      (hN.exists_norm_le l).imp fun _ h t y => (h t y).2.2⟩ l
    exact ⟨max C (max D E), fun t y => ⟨(hC t y).trans (le_max_left _ _), (hD t y).trans
      ((le_max_left _ _).trans (le_max_right _ _)), (hE t y).trans
        ((le_max_right _ _).trans (le_max_right _ _))⟩⟩
  · rw [hn]
    exact hN.imQ_mul t y
  · rw [hn]
    exact hN.imQ_mul_spinor t y
  · refine hN.exists_pathDirac_le.imp fun C hC t y h => ?_
    rw [← hU.pathDirac_eq h.2.2, pathGradient, ← hU.pathDeriv_eq h.2.2]
    exact hC t y h.1
  · refine hN.exists_normalVector_le.imp fun C hC t y h w hw => ?_
    rw [← hU.normalVector_eq h.2.2]
    exact hC t y h.1 w (hn y ▸ hw)
  · rw [← tangentVector_eq hU (h2 p.1 p.2 hp.le)]
    exact (hR.mfderiv_apply p (hp.trans_le hdX) h).trans
      (tangentVector_eq hU (h3 _ _ (hR.eq_zero p (hp.trans_le hdX))) _)
  · rw [← hU.normalVector_eq (h3 t y h0)]
    exact hR.apply_normalVector t y w h0
  · refine (hR.exists_le l).imp fun C hC t y h => ?_
    rw [← pathDerivs_eq hU _ l t (h2 t y h.le)]
    exact hC t y (h.trans_le hdX)
  · refine hR.exists_norm_le.imp fun C hC t y h => ?_
    rw [← hU.pathDeriv_eq (h2 t y h.le)]
    exact hC t y (h.trans_le hdX)
  · refine hX.exists_norm_le.imp fun C hC t y h => ?_
    rw [← hU.pathDeriv_eq (h2 t y h.le), hn]
    exact hC t y (h.trans_le hdX)
  · rw [hn]
    exact hN.imQ_mul t y
  · obtain ⟨a, ha, h4⟩ := ht.exists_le
    refine ⟨min a d, lt_min ha hd.1, fun t y h w hw => ?_⟩
    rw [← hU.normalVector_eq (h2 t y (h.le.trans (min_le_right _ _)))]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg w)).trans
      (h4 t y (h.trans_le (min_le_left _ _)) w (hn y ▸ hw))

end SeibergWitten.VortexSurface
