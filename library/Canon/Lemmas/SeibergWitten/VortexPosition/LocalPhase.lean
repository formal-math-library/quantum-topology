/-
Two solutions of the same length differ near each point by a phase.
-/
import Canon.Lemmas.SeibergWitten.VortexPosition.SectionPhase
import Canon.Lemmas.SeibergWitten.VortexPosition.ThickBox
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Local phases

The first parts of two solutions of the Seiberg-Witten equations with a large perturbation `r` are
sections of a line bundle. If they have nearly the same length and bounded mass, then in each ball
whose radius is a multiple of `1 / √r` they differ by a phase, up to small errors.

The manifold `Y` is in `Type`, not in an arbitrary universe, as `exists_isVortexSection_of_box`
requires.

## Main result

* `SeibergWitten.VortexPosition.exists_local_phase`
-/

open Complex EmbeddedContact Manifold MeasureTheory Metric Set
open SeibergWitten.LargeField FurtherProofs.MonopoleKnot
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexPosition

open VortexSurface (leftMul)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)

include hdir hn hv hv1 hb

/-- **Local phases**: near each point two solutions of the same length differ by a phase. -/
theorem exists_local_phase {Φ : ℂ × ℂ → ℝ × Y} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {q : ℂ × ℂ → ℍ[ℝ]}
    {U V : Set (ℂ × ℂ)} (hUc : IsCompact (closure U)) (hUV : closure U ⊆ V) (hV : IsOpen V)
    (hΦ : IsBox (leftMul he v) V Φ J) (hq : ContDiffOn ℝ ∞ q V)
    (hq1 : ∀ p ∈ V, ‖q p‖ = 1 ∧ imQ (v (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2)) {C : ℝ}
    (hJ : IsNearlyStandard J C V) (E R : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ K, 0 < K ∧ ∀ r, K ≤ r → ∀ z z',
      IsThickPath he u v b E r z → IsThickPath he u v b E r z' →
      (∀ t y, |‖alphaPath he u v z t y‖ - ‖alphaPath he u v z' t y‖| ≤ 1 / K) → ∀ c ∈ U,
        ∃ g : ℂ × ℂ → ℂ, ContDiffOn ℝ ∞ g (ball c (R / √r)) ∧ ∀ p ∈ ball c (R / √r), ‖g p‖ = 1 ∧
          ‖g p * lineCoordinate he u v z Φ q p - lineCoordinate he u v z' Φ q p‖ ≤ ε ∧
          ∀ x, |lineConnection he u (fun t => (z t).1) Φ q p x - (conj (g p) * fderiv ℝ g p x).im -
            lineConnection he u (fun t => (z' t).1) Φ q p x| ≤ ε * √r * ‖x‖ := by
  obtain ⟨W, hW, hUW, hWV, hWc⟩ := exists_open_between_and_isCompact_closure hUc hV hUV
  obtain ⟨t, ht, htW⟩ := hUc.exists_cthickening_subset_open hW hUW
  have hJW := hJ.mono (subset_closure.trans hWV)
  obtain ⟨K₁, h₁⟩ := exists_isVortexSection_of_box hdir hn hv hv1 hb hWc hWV hW hV hΦ hq hq1 hJW E
  obtain ⟨K₂, hK₂, h₂⟩ := exists_phase_of_isVortexSection (max (2 * |K₁|) C) (R := R) ht hε
  refine ⟨|K₁| + K₂, by positivity, fun r hr z z' hz hz' hl c hc => ?_⟩
  have b₁ := le_abs_self K₁
  have b₂ := abs_nonneg K₁
  have hr0 : 0 < r := (add_pos_of_nonneg_of_pos b₂ hK₂).trans_le hr
  obtain ⟨hA, hm⟩ := h₁ r ((le_add_of_le_of_nonneg b₁ hK₂.le).trans hr) z hz
  obtain ⟨hA', -⟩ := h₁ r ((le_add_of_le_of_nonneg b₁ hK₂.le).trans hr) z' hz'
  have hcW : ball c t ⊆ W :=
    (ball_subset_closedBall.trans (closedBall_subset_cthickening (subset_closure hc) t)).trans htW
  have hi : IntegrableOn (fun p => ‖windingForm (lineCoordinate he u v z Φ q)
      (lineConnection he u (fun t => (z t).1) Φ q) p‖) W := Integrable.norm <|
    IntegrableOn.of_bound ((measure_mono subset_closure).trans_lt hWc.measure_lt_top)
      ((contDiffOn_windingForm hW hA.contDiffOn
        hA.contDiffOn_form).continuousOn.aestronglyMeasurable hW.measurableSet) _
          (ae_restrict_of_forall_mem hW.measurableSet fun p hp => hA.norm_windingForm_le hW hr0 hp)
  refine h₂ J r W ![lineCoordinate he u v z Φ q, lineCoordinate he u v z' Φ q]
    ![lineConnection he u (fun t => (z t).1) Φ q, lineConnection he u (fun t => (z' t).1) Φ q] c
    ((le_add_of_nonneg_left b₂).trans hr) hW (hJW.of_le (le_max_right _ _)) (Fin.forall_fin_two.2
      ⟨hA.of_le hr0 (le_max_left _ _), hA'.of_le hr0 (le_max_left _ _)⟩) hcW
    ((setIntegral_mono_set hi (.of_forall fun _ => norm_nonneg _) hcW.eventuallyLE).trans
      (hm.trans (((le_add_of_le_of_nonneg b₁ b₂).trans_eq (two_mul _).symm : K₁ ≤ 2 * |K₁|).trans
          (le_max_left _ _)))) fun p hp => ?_
  have hp' := hq1 p (hWV (subset_closure hp))
  change |‖lineCoordinate he u v z Φ q p‖ - ‖lineCoordinate he u v z' Φ q p‖| ≤ _
  rw [norm_lineCoordinate hn hv1 hp', norm_lineCoordinate hn hv1 hp']
  exact (hl _ _).trans (one_div_le_one_div_of_le hK₂ (le_add_of_nonneg_left b₂))

end SeibergWitten.VortexPosition
