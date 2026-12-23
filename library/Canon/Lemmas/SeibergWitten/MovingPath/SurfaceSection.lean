/-
Solutions with bounds along a surface are sections in charts along the surface.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.SectionChange
import Canon.Lemmas.SeibergWitten.MovingPath.SheetSection
import Canon.Lemmas.SeibergWitten.MovingPath.StartPositions

/-!
# Sections along a surface

Consider solutions of the expected size for perturbations whose directions are near a given one. In
small coordinates along a surface that is holomorphic for the given direction they are sections of a
line bundle that nearly obey the vortex equations.

## Main results

* `SeibergWitten.MovingPath.HaveBoundsOver.exists_isSheetSection`: **these sections**.
-/

open Complex Filter Manifold MeasureTheory Metric Set
open SeibergWitten.LargeField SeibergWitten.VortexPosition
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

private theorem IsFieldAt.fieldLength_and {D r : ℝ} {l : ℝ → Y → ℝ} {v W : ℝ → Y → Fin 3 → ℝ}
    {t : ℝ} {y : Y} (h : IsFieldAt e D l v t y) (hr : 0 < r) (hW : W t y = (r * l t y) • v t y) :
    fieldLength r W t y = l t y ∧ fieldDirection W t y = v t y := by
  have h1 := h.eventually_dotProduct_self.self_of_nhds
  have h2 := h.length_bounds.2.1
  exact ⟨fieldLength_eq hr h2.le h1 hW, fieldDirection_eq (mul_pos hr h2) h1 hW⟩

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- The bound of the derivatives is not important. -/
theorem IsAxisChart.mono_right {v : ℝ → Y → Fin 3 → ℝ} {K K' : ℝ} {Z : Set (ℝ × Y)}
    {Ψ : ℂ × ℂ → ℝ × Y} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} (h : IsAxisChart he v K Z Ψ J)
    (hK : K ≤ K') : IsAxisChart he v K' Z Ψ J where
  contMDiffOn := h.contMDiffOn
  injOn := h.injOn
  contDiffOn := h.contDiffOn
  isNearlyStandard := h.isNearlyStandard.of_le hK
  boxQuaternion_apply := h.boxQuaternion_apply
  norm_le p hp x := (h.norm_le p hp x).trans (by gcongr)
  norm_iteratedFDeriv_le p hp k hk := (h.norm_iteratedFDeriv_le p hp k hk).trans hK
  apply_eq := h.apply_eq
  norm_iteratedFDeriv_structure_le p hp := (h.norm_iteratedFDeriv_structure_le p hp).trans hK
  mem_iff := h.mem_iff

variable [MeasurableSpace Y] [BorelSpace Y] {ι : Type*} {r : ℕ → ℝ} {W : ℕ → ℝ → Y → Fin 3 → ℝ}
  {d : ℝ → Y → Fin 3 → ℝ} {O A : Set Y} {z : ι → ℕ → ℝ → MonopoleFloer.Field Y}

/-- The perturbations have no zeros over compact sets. -/
theorem HaveBoundsOver.eventually_fieldLength_pos (hz : HaveBoundsOver he u r W d O z)
    (hr : Tendsto r atTop atTop) (hA : IsCompact A) (hAO : A ⊆ O) :
    ∀ᶠ n in atTop, ∀ t, ∀ y ∈ A, 0 < fieldLength (r n) (W n) t y := by
  obtain ⟨κ, h⟩ := hz A hA hAO
  filter_upwards [h, hr.eventually_gt_atTop 0] with n ⟨l, v, h1, _⟩ h2 t y hy
  obtain ⟨h3, h4, -⟩ := h1 t y hy
  exact (h4.fieldLength_and h2 h3).1 ▸ h4.length_bounds.2.1

variable [CompactSpace Y] [T2Space Y]
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir hn

/-- **Solutions with bounds are sections** in small coordinates along surfaces. -/
theorem HaveBoundsOver.exists_isSheetSection (hz : HaveBoundsOver he u r W d O z)
    (hr : Tendsto r atTop atTop) (hA : IsCompact A) (hAO : A ⊆ O) : ∃ c : ℝ, 0 < c ∧
    ∀ K : ℝ, ∃ K' : ℝ, 1 ≤ K' ∧ ∀ᶠ n in atTop, ∀ (S : Set (ℝ × Y)) (s : ℝ) (Ψ : ℂ × ℂ → ℝ × Y)
      (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ), IsAxisChart he d K S Ψ J →
      (∀ p ∈ ball (0 : ℂ × ℂ) 2, Ψ p ∈ Icc s (s + 1) ×ˢ A ∧
        (∀ x, ‖boxQuaternion he Ψ p x‖ ≤ c * ‖x‖) ∧ ∀ x, ‖J p x - I • x‖ ≤ ‖x‖ / 16) →
      ∃ (q : ℂ × ℂ → ℍ[ℝ]) (L : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ), IsUnitSection he u (W n) Ψ q ∧ ∀ j,
        let z' (t : ℝ) : MonopoleFloer.Field Y := ((z j n t).1, (√(r n))⁻¹ • (z j n t).2)
        ∃ w : ℂ × ℂ → ℂ,
          EqOn w (fieldCoordinate he u (fieldLength (r n) (W n)) z' Ψ q) (ball 0 2) ∧
          IsSheetSection (fun p => ‖alphaField he u (fieldDirection (W n)) z' p.1 p.2‖ /
            √(fieldLength (r n) (W n) p.1 p.2)) Ψ J K' (r n) w
              (lineConnection he u (fun t => (z j n t).1) Ψ q) L := by
  obtain ⟨κ, h1⟩ := hz A hA hAO
  obtain ⟨c, hc, h2⟩ := exists_unit_section_of_le hdir hn κ
  refine ⟨c, hc, fun K => ?_⟩
  obtain ⟨C, hC, h3⟩ := exists_setIntegral_chart_le he K
  obtain ⟨K', hK', h4⟩ := exists_isSheetSection_of_isAxisChart (he := he) hdir hn κ κ
    (max K (max κ (C * κ)))
  refine ⟨K', hK', ?_⟩
  filter_upwards [h1, hr.eventually_ge_atTop K', hr.eventually_gt_atTop 0]
    with n ⟨l, v, a1, a2⟩ a3 a4 S s Ψ J hΨ hΨA
  have b1 (p) (hp : p ∈ ball (0 : ℂ × ℂ) 2) := a1 (Ψ p).1 (Ψ p).2 (hΨA p hp).1.2
  have b2 (p) (hp : p ∈ ball (0 : ℂ × ℂ) 2) := (b1 p hp).2.1.fieldLength_and a4 (b1 p hp).1
  obtain ⟨q, hq, hq1⟩ := h2 l v Ψ hΨ.contMDiffOn fun p hp => ⟨(b1 p hp).2.1, (hΨA p hp).2.1⟩
  obtain ⟨L, hL⟩ := h4 (r n) l d v S Ψ J q a3 (hΨ.mono_right (le_max_left _ _))
    (fun p hp => ⟨(hΨA p hp).2.2, (b1 p hp).2.2.trans ((le_max_left _ _).trans (le_max_right _ _))⟩)
    hq hq1 fun p hp => (b1 p hp).2.1
  refine ⟨q, L, ⟨hq, fun p hp => ⟨(hq1 p hp).1, ?_⟩⟩, fun j => ?_⟩
  · rw [(b2 p hp).2]
    exact (hq1 p hp).2
  · intro z'
    refine ⟨fieldCoordinate he u l z' Ψ q, fun p hp => ?_, ?_⟩
    · simp only [fieldCoordinate, (b2 p hp).1]
    obtain ⟨a5, a6⟩ := a2 j
    have b3 (p) (hp : p ∈ ball (0 : ℂ × ℂ) 2) := a5 (Ψ p).1 (Ψ p).2 (hΨA p hp).1.2
    have h0 : (0 : ℂ × ℂ) ∈ ball (0 : ℂ × ℂ) 2 := mem_ball_self two_pos
    have b4 : Continuous fun p : ℝ × Y => r n * |defect l z' p.1 p.2| :=
      continuous_const.mul ((b1 0 h0).2.1.smooth_length.continuous.sub
        ((b3 0 h0).smooth.2.continuous.norm.pow 2)).abs
    have := isLocallyFiniteMeasure_frameVolume he
    have b5 := b4.continuousOn.integrableOn_compact (μ := volume.prod (frameVolume e))
      ((isCompact_Icc (a := s) (b := s + 1)).prod hA)
    have b6 : Ψ '' ball 0 2 ⊆ Icc s (s + 1) ×ˢ A := image_subset_iff.2 fun p hp => (hΨA p hp).1
    have b7 (p : ℝ × Y) : 0 ≤ r n * |defect l z' p.1 p.2| := mul_nonneg a4.le (abs_nonneg _)
    have b8 := (h3 d (ball 0 2) Ψ J isOpen_ball hΨ.toIsFieldChart _ b7 (b5.mono_set b6)).trans
      (mul_le_mul_of_nonneg_left ((setIntegral_mono_set b5 (ae_of_all _ b7) b6.eventuallyLE).trans
        (a6 s)) hC.le)
    have b9 := hL _ b3 (b8.trans ((le_max_right _ _).trans (le_max_right _ _)))
    exact { b9 with
      norm_eq := fun p hp => (b9.norm_eq p hp).trans (by simp only [alphaField, b2 p hp, z']) }

end SeibergWitten.MovingPath
