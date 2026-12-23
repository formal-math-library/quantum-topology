/-
Stationary solutions for large multiples of an exact field where it has length one.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Stationary
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StationaryOn
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SteadyOn
import Canon.Lemmas.SeibergWitten.LargeField.FieldVacuumExists
import Canon.Lemmas.SeibergWitten.LargeField.Zeros

/-!
# Stationary solutions where the field has length one

For larger and larger multiples of an exact field we look at stationary solutions, as paths that do
not depend on the time.  Where the field has length one, the spinors are bounded by two, and the
mass is bounded by the curvature.

## Main result

* `SeibergWitten.HeegaardPlug.PathSequence.IsStationaryOn.isSteadyAt`
-/

open Filter Manifold MeasureTheory Set Topology
open SeibergWitten.LargeField
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten

/-- The part `α` of a spinor has length one if the vector of the spinor is the unit field. -/
theorem LargeField.abs_one_sub_norm_sq_alphaPart_le {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1)
    (hn : n ⬝ᵥ n = 1) (φ : ℍ[ℝ]) :
    |1 - ‖alphaPart v n φ‖ ^ 2| ≤ 2 * ‖spinorVector n φ - v‖ := by
  set w := spinorVector n φ
  have h1 : ‖imQ (w - v)‖ ≤ 2 * ‖w - v‖ := by
    rw [norm_imQ_eq]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h (k : Fin 3) : (w - v) k * (w - v) k ≤ ‖w - v‖ ^ 2 := by
      rw [← sq, ← sq_abs, ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ k) 2
    rw [dotProduct, Fin.sum_univ_three]
    linarith [h 0, h 1, h 2, sq_nonneg ‖w - v‖]
  have h2 : imQ (w - v) = imQ w - imQ v := map_sub imQCLM _ _
  have h3 : ‖imQ w‖ = ‖alphaPart v n φ‖ ^ 2 + ‖betaPart v n φ‖ ^ 2 := by
    rw [norm_imQ_spinorVector hn, norm_sq_eq hv hn]
  have h4 := (abs_norm_sub_norm_le (imQ w) (imQ v)).trans (h2 ▸ h1)
  have h5 := (abs_real_inner_le_norm (imQ (w - v)) (imQ v)).trans_eq
    (by rw [norm_imQ hv, mul_one])
  rw [h2, inner_sub_left, inner_imQ, sum_spinorVector_mul, real_inner_self_eq_norm_sq,
    norm_imQ hv, ← h2] at h5
  rw [h3, norm_imQ hv] at h4
  rw [abs_le] at h4 h5 ⊢
  constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]

namespace HeegaardPlug.PathSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  [MeasurableSpace M] [BorelSpace M] {G : ExactField o} {P : PathSequence o} {V : Set M}
  {x : ℕ → MonopoleFloer.Field M} {y : M}

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The function in the mass of a smooth spinor is continuous. -/
private theorem continuous_mass (P : PathSequence o) (G : ExactField o) (r : ℝ)
    {φ : M → ℍ[ℝ]} (hφ : Continuous φ) :
    Continuous fun z => r * ‖spinorVector (P.direction z) (φ z) - G.field z‖ := by
  refine continuous_const.mul ((continuous_pi fun k => ?_).sub G.contMDiff.continuous).norm
  unfold spinorVector
  exact (continuous_const.mul hφ).inner (hφ.mul
    (imQCLM.continuous.comp P.contMDiff_direction.continuous))

/-- Solutions over the whole manifold are solutions over each open set. -/
theorem IsStationary.isStationaryOn (h : P.IsStationary G x) (hV : IsOpen V) :
    P.IsStationaryOn G V x := by
  have hdir := P.direction_eq 0
  rw [h.field_eq] at hdir
  have hsmooth := P.contMDiff_direction
  have hself := P.direction_self
  rw [← hdir] at hsmooth hself
  have hx (n : ℕ) := (isPath_const_iff.1 (h.isPath n)).1.2.continuous
  refine ⟨hV, h.field_eq, h.path_eq, fun n t y _ => (h.isPath n).isPathAt t y, ?_, ?_⟩
  · obtain ⟨κ, -, hκ⟩ := exists_norm_sq_spinor_le_sqrt (b := 0) hsmooth hself G.contMDiff
      contMDiff_const
    have h1 : Tendsto (fun n => κ * P.strength n ^ (-(1 / 3) : ℝ)) atTop (𝓝 (κ * 0)) :=
      ((tendsto_rpow_neg_atTop (by norm_num)).comp P.tendsto_strength).const_mul κ
    filter_upwards [h1.eventually_lt_const (show κ * 0 < 1 by norm_num),
      P.tendsto_strength.eventually_ge_atTop 1] with n h2 h3 y _
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn (hx n).continuousOn
    have h4 := hκ _ h3 _ B (h.isPath n) (fun _ y => hB y (mem_univ y)) 0 y
    linarith
  · obtain ⟨C, hC⟩ := h.exists_integral_le
    refine ⟨max C 0, fun n => ?_⟩
    have := isLocallyFiniteMeasure_frameVolume G.isFrame
    rcases le_total 0 (P.strength n) with h1 | h1
    · have h2 := (continuous_mass P G (P.strength n) (hx n)).integrable_of_hasCompactSupport
        (μ := frameVolume G.frame) (.of_compactSpace _)
      exact ((setIntegral_le_integral h2 (.of_forall fun z => by positivity)).trans (hC n)).trans
        (le_max_left _ _)
    · exact (integral_nonpos fun z => mul_nonpos_of_nonpos_of_nonneg h1 (norm_nonneg _)).trans
        (le_max_right _ _)

/-- Where the field has length one, the sequence is steady and has a bounded mass. -/
theorem IsStationaryOn.isSteadyAt (h : P.IsStationaryOn G V x) (hyV : y ∈ V)
    (hy : ∀ᶠ z in 𝓝 y, G.field z ⬝ᵥ G.field z = 1) : P.IsSteadyAt 0 y ∧ P.IsBoundedAt y := by
  have hself := P.direction_self
  obtain ⟨U, hU, hUo, hyU⟩ := eventually_nhds_iff.1 (hy.and (h.isOpen.mem_nhds hyV))
  have hx (n : ℕ) : Continuous (x n).2 := by
    have h1 : FurtherProofs.MonopoleKnot.IsSmoothFunctionFamily fun _ : ℝ => (x n).2 :=
      (h.isPathAt n 0 y hyV).smooth.2
    exact (h1.contMDiff 0).continuous
  refine ⟨⟨⟨0, hy.mono fun z hz n _ => ?_⟩, U, hUo.mem_nhds hyU, fun S => ?_⟩, fun S => ?_⟩
  · simpa only [h.field_eq, implies_true, true_and] using hz
  · filter_upwards [h.eventually_norm_sq_le] with n h2
    rw [h.field_eq, h.path_eq]
    refine ⟨fun t _ z hz => h.isPathAt n t z (hU z hz).2, fun t _ z hz => ?_, ?_⟩
    · have h3 := h2 z (hU z hz).2
      rw [(hU z hz).1, Real.sqrt_one] at h3
      exact abs_le_of_sq_le_sq' (by linarith) two_pos.le |>.2
    · simp [show imQ (fun _ => (0 : ℝ)) = 0 from map_zero imQCLM]
  · obtain ⟨C, hC⟩ := h.exists_integral_le
    refine ⟨U, hUo.mem_nhds hyU, 2 * |S| * (2 * C), ?_⟩
    filter_upwards [P.tendsto_strength.eventually_ge_atTop 0] with n hn
    have := isLocallyFiniteMeasure_frameVolume G.isFrame
    have h2 := ((continuous_mass P G (P.strength n) (hx n)).integrable_of_hasCompactSupport
      (μ := frameVolume G.frame) (.of_compactSpace _)).const_mul 2
    have h3 : ∫ z in U, P.strength n *
        |1 - ‖alphaPart (G.field z) (P.direction z) ((x n).2 z)‖ ^ 2| ∂frameVolume G.frame ≤
          2 * C := by
      refine (integral_mono_of_nonneg (.of_forall fun z => by positivity) h2.integrableOn
        ((ae_restrict_iff' hUo.measurableSet).2 (.of_forall fun z hz => ?_))).trans
          ((setIntegral_mono_set h2.integrableOn (.of_forall fun z => by positivity)
            (.of_forall fun z hz => (hU z hz).2)).trans ?_)
      · linarith [mul_le_mul_of_nonneg_left (abs_one_sub_norm_sq_alphaPart_le (hU z hz).1
          (hself z) ((x n).2 z)) hn]
      · rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hC n) two_pos.le
    have h4 : 0 ≤ ∫ z in U, P.strength n *
        |1 - ‖alphaPart (G.field z) (P.direction z) ((x n).2 z)‖ ^ 2| ∂frameVolume G.frame :=
      integral_nonneg fun z => by positivity
    simp only [PathSequence.mass, LargeField.mass, alphaPath, P.direction_eq]
    simp only [h.field_eq, h.path_eq, intervalIntegral.integral_const, smul_eq_mul]
    have h5 : S - -S ≤ 2 * |S| := by linarith [le_abs_self S]
    exact (mul_le_mul_of_nonneg_right h5 h4).trans (mul_le_mul_of_nonneg_left h3 (by positivity))

end HeegaardPlug.PathSequence

end SeibergWitten
