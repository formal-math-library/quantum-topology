/-
Points of a box where the first part is long.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.EmbeddedContact.ThickCurve.LongSection
import Canon.Lemmas.SeibergWitten.LargeField.Parts
import Canon.Lemmas.SeibergWitten.LargeField.WindingCount
import Canon.Lemmas.SeibergWitten.LargeField.WindingForm
import Canon.Lemmas.SeibergWitten.VortexPosition.BoxCover
import Canon.Lemmas.SeibergWitten.VortexPosition.Constants
import Canon.Lemmas.SeibergWitten.VortexPosition.ThickBox

/-!
# Points of a box where the first part is long

## Main results

* `SeibergWitten.VortexPosition.exists_le_norm_alphaPath_of_isBox`: points where the first part is
  long.
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory Metric Set
open SeibergWitten.LargeField hiding boxFrame
open scoped ContDiff Manifold Matrix Quaternion Topology

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

namespace SeibergWitten.VortexPosition

open VortexSurface (leftMul)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ} {Φ : ℂ × ℂ → ℝ × Y}

variable [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

variable (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)

include hdir hn hv hv1 hb in
/-- **The part `α` is long** at some point near each point of a box. -/
theorem exists_le_norm_alphaPath_of_isBox {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    {q : ℂ × ℂ → ℍ[ℝ]} {C : ℝ}
    (hΦ : IsBox (leftMul he v) (ball 0 2) Φ J) (hJ : IsNearlyStandard J C (ball 0 2))
    (hq : ContDiffOn ℝ ∞ q (ball 0 2)) (hq1 : ∀ p ∈ ball (0 : ℂ × ℂ) 2, ‖q p‖ = 1 ∧
      imQ (v (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2)) (E : ℝ) :
    ∃ ρ K, 0 < ρ ∧ ∀ r, K ≤ r → ∀ z, IsThickPath he u v b E r z → ∀ x ∈ closedBall (0 : ℂ × ℂ) 1,
      ∃ y ∈ ball x (ρ / √r), 1 / 2 ≤ ‖alphaPath he u v z (Φ y).1 (Φ y).2‖ := by
  first | exact exists_le_norm_alphaPath hdir hn hv hv1 hb hΦ hJ hq hq1 E |
  have h1 : closure (ball (0 : ℂ × ℂ) (3 / 2)) = closedBall 0 (3 / 2) :=
    closure_ball _ (by norm_num)
  have h2 : closedBall (0 : ℂ × ℂ) (3 / 2) ⊆ ball 0 2 := closedBall_subset_ball (by norm_num)
  have h3 : ball (0 : ℂ × ℂ) (3 / 2) ⊆ ball 0 2 := ball_subset_closedBall.trans h2
  obtain ⟨K, hK⟩ := exists_isVortexSection_of_box hdir hn hv hv1 hb (U := ball 0 (3 / 2))
    (h1 ▸ isCompact_closedBall _ _) (h1 ▸ h2) isOpen_ball isOpen_ball hΦ hq hq1 (hJ.mono h3) E
  obtain ⟨ρ, K', hρ, h4⟩ := exists_lt_norm_sq (max C (2 * |K|)) (one_half_pos (α := ℝ))
  refine ⟨ρ, |K| + |K'| + ρ ^ 2 + 1, hρ, fun r hr z hz x hx => ?_⟩
  have hρ2 := sq_nonneg ρ
  have hr0 : 0 < r := by linarith [abs_nonneg K, abs_nonneg K']
  obtain ⟨h5, h6⟩ := hK r (by linarith [le_abs_self K, abs_nonneg K']) z hz
  have h7 : ball x (1 / 2) ⊆ ball 0 (3 / 2) := ball_subset_ball' (
    le_sub_iff_add_le'.1 ((mem_closedBall.1 hx).trans (by norm_num)))
  have h8 : IntegrableOn (fun p => ‖windingForm (lineCoordinate he u v z Φ q)
      (lineConnection he u (fun t => (z t).1) Φ q) p‖) (ball 0 (3 / 2)) :=
    Integrable.norm <| IntegrableOn.of_bound measure_ball_lt_top
      ((contDiffOn_windingForm isOpen_ball h5.contDiffOn
        h5.contDiffOn_form).continuousOn.aestronglyMeasurable measurableSet_ball) _
      (ae_restrict_of_forall_mem measurableSet_ball fun q hq =>
        h5.norm_windingForm_le isOpen_ball hr0 hq)
  have h9 : K ≤ max C (2 * |K|) := by
    linarith [le_abs_self K, abs_nonneg K, le_max_right C (2 * |K|)]
  obtain ⟨y, hy, h10⟩ := h4 J r (ball 0 (3 / 2)) _ _ x
    (by linarith [le_abs_self K', abs_nonneg K]) isOpen_ball
    ((hJ.mono h3).of_le (le_max_left _ _)) (h5.of_le hr0 (le_max_right _ _)) h7
    ((setIntegral_mono_set h8 (.of_forall fun _ => norm_nonneg _) h7.eventuallyLE).trans
      (h6.trans h9))
  refine ⟨y, hy, ?_⟩
  have h11 : y ∈ ball (0 : ℂ × ℂ) 2 := by
    have h12 : ρ / √r ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.2 hr0)]
      exact Real.le_sqrt_of_sq_le (by linarith [abs_nonneg K, abs_nonneg K'])
    exact ball_subset_ball' (by linarith [mem_closedBall.1 hx]) hy
  rw [norm_lineCoordinate hn hv1 (hq1 y h11)] at h10
  nlinarith [norm_nonneg (alphaPath he u v z (Φ y).1 (Φ y).2)]

end SeibergWitten.VortexPosition
