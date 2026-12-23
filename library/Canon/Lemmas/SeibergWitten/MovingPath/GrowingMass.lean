import Canon.Lemmas.SeibergWitten.MovingPath.LineOver
import Canon.Lemmas.SeibergWitten.MovingPath.OuterFlux

/-!
# The mass along a function

A function grows along the perturbation of the Seiberg-Witten equations off a compact set. The flux
of the curvature of a solution through its differential is zero. So the mass of the solution is
bounded where the differential is not small, if it is bounded near the compact set.

## Main result

* `SeibergWitten.MovingPath.exists_mass_of_growing`
-/

open Manifold MeasureTheory FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField
open scoped ContDiff

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

include hdir hn

/-- **The mass along a function** `f` that grows along the field off the set `K`, from the mass
near `K`. -/
theorem exists_mass_of_growing (D E : ℝ) {O A K L : Set Y} (hO : IsOpen O) (hA : IsCompact A)
    (hAO : A ⊆ O) (hK : IsCompact K) (hL : IsCompact L) (hKL : K ⊆ interior L) (hLO : L ⊆ O)
    {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) (h0 : ∀ y ∉ A, ∀ k, frameDeriv e k f y = 0) :
    ∃ C, 1 ≤ C ∧ ∀ l v r z, C ≤ r → IsLineOver he u O D E l v r z →
      (∀ t, ∀ y ∉ K, ‖fun k => frameDeriv e k f y‖ ^ 2 ≤
        D * ((fun k => frameDeriv e k f y) ⬝ᵥ v t y)) → ∀ s,
      ∫ p in Icc (s - 2) (s + 2) ×ˢ L, r * |defect l z p.1 p.2| ∂(volume.prod (frameVolume e)) ≤ E →
      ∫ p in Icc (s - 1) (s + 1) ×ˢ univ, ‖fun k => frameDeriv e k f p.2‖ ^ 2 *
        (r * |defect l z p.1 p.2|) ∂(volume.prod (frameVolume e)) ≤ C := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) Y
  have := isFiniteMeasure_frameVolume he
  rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · refine ⟨1, le_rfl, fun l v r z hr hz hv s hF => ?_⟩
    have h1 (y : Y) : (fun k => frameDeriv e k f y) = 0 := funext fun k => h0 y (notMem_empty y) k
    simp [h1]
  obtain ⟨η, hη⟩ : ∃ η : Y → Fin 3 → ℝ, η = fun y k => frameDeriv e k f y := ⟨_, rfl⟩
  have hη1 : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η := by
    rw [hη]
    exact FrameHodge.contMDiff_frameDeriv_pi he hf
  have hη0 (y : Y) (hy : y ∉ A) : η y = 0 := by
    rw [hη]
    exact funext fun k => h0 y hy k
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) (𝓡 3)
    isOpen_interior.isClosed_compl hK.isClosed (disjoint_compl_left_iff_subset.2 hKL)
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  -- the differential near `K` and elsewhere, cut off in the time
  let X (c : Y → ℝ) (t : ℝ) (y : Y) : Fin 3 → ℝ := b t • c y • η y
  have hX {c : Y → ℝ} (hc : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ c) : IsSmoothFunctionFamily (X c) :=
    (b.contDiff.contMDiff.comp contMDiff_fst).smul
      ((hc.comp contMDiff_snd).smul (hη1.comp contMDiff_snd))
  have hX0 {c : Y → ℝ} {S : Set Y} (hc : ∀ y ∉ S, c y • η y = 0) (p : ℝ × Y)
      (hp : p ∉ Metric.closedBall (0 : ℝ) 2 ×ˢ S) : X c p.1 p.2 = 0 := by
    by_cases hp1 : p.2 ∈ S
    · have h1 : 2 < dist p.1 0 := by simpa [hp1] using hp
      exact (congrArg (· • c p.2 • η p.2) (b.zero_of_le_dist h1.le)).trans (zero_smul ℝ _)
    · exact (congrArg (b p.1 • ·) (hc _ hp1)).trans (smul_zero _)
  have hXL := hX0 (c := χ) (S := L) fun y hy => by
    rw [hχ0 fun h => hy (interior_subset h), Pi.zero_apply, zero_smul]
  have hXA := hX0 (c := fun y => 1 - χ y) (S := A) fun y hy => by rw [hη0 y hy, smul_zero]
  obtain ⟨B₁, hB₁, hLB, hB₁O⟩ := exists_compact_between hL hO hLO
  obtain ⟨B₂, hB₂, hAB, hB₂O⟩ := exists_compact_between hA hO hAO
  have hball {S B : Set Y} (h : S ⊆ interior B) : Metric.closedBall (0 : ℝ) 2 ×ˢ S ⊆
      interior (Metric.closedBall (0 : ℝ) 3 ×ˢ B) := by
    rw [interior_prod_eq]
    exact prod_mono ((Metric.closedBall_subset_ball (by norm_num)).trans
      Metric.ball_subset_interior_closedBall) h
  have hc₁ := (isCompact_closedBall (0 : ℝ) 2).prod hL
  have hc₂ := (isCompact_closedBall (0 : ℝ) 2).prod hA
  have hX₁ := hX χ.contMDiff
  have hX₂ := hX (c := fun y => 1 - χ y) (contMDiff_const.sub χ.contMDiff)
  obtain ⟨D₁, hD₁⟩ := exists_derivSize_le he hc₁ 2 hX₁ hXL
  obtain ⟨C₁, hC₁, h₁⟩ := exists_abs_integral_dotProduct_starCurvature_le (he := he) (u := u) hdir
    hn (max D D₁) E ((isCompact_closedBall (0 : ℝ) 3).prod hB₁) hc₁ (hball hLB)
  obtain ⟨C₂, hC₂, h₂⟩ := exists_integral_defect_le (he := he) (u := u) hdir hn D (max E C₁)
    ((isCompact_closedBall (0 : ℝ) 3).prod hB₂) hc₂ (hball hAB) hX₂ hXA
  have hE : 0 ≤ 2 * (D₁ ^ 2 * |E|) := by positivity
  refine ⟨C₁ + 2 * C₂ + 2 * (D₁ ^ 2 * |E|), by linarith, fun l v r z hr hz hv s hF => ?_⟩
  have hr0 : 0 < r := by linarith
  have hz' := hz.comp_add_const s
  have ha : IsSmoothFunctionFamily fun t => (z (t + s)).1 := hz'.smooth.1
  have hd : IsSmoothFunctionFamily (defect (fun t => l (t + s)) fun t => z (t + s)) :=
    (hz'.isFieldAt 0 x (hAO hx)).smooth_length.sub (isSmoothFunctionFamily_norm_sq hz'.smooth.2)
  have hF' : ∫ p in Metric.closedBall (0 : ℝ) 2 ×ˢ L, r * |defect (fun t => l (t + s))
      (fun t => z (t + s)) p.1 p.2| ∂(volume.prod (frameVolume e)) ≤ E := by
    have h3 := setIntegral_comp_add_const (ν := frameVolume e)
      (fun p : ℝ × Y => r * |defect l z p.1 p.2|) L s (-2) 2
    rw [neg_add_eq_sub, add_comm 2 s] at h3
    rw [Real.closedBall_eq_Icc, zero_sub, zero_add]
    exact h3.trans_le hF
  -- the flux near `K`
  have h3 := h₁ _ _ r _ (X χ) (by linarith) (fun p hp => ⟨(hz'.isFieldAt _ _ (hB₁O hp.2)).mono
    (le_max_left _ _), hz'.isPathAt _ _ (hB₁O hp.2)⟩) (hz'.setIntegral_le hr0.le
      ((isCompact_closedBall _ _).prod hB₁)).2 hF' hX₁ (fun t y => (hD₁ t y).trans
        (le_max_right _ _)) hXL
  have hint {c : Y → ℝ} {S : Set Y} (hS : IsCompact S) (hc : IsSmoothFunctionFamily (X c))
      (h : ∀ p ∉ Metric.closedBall (0 : ℝ) 2 ×ˢ S, X c p.1 p.2 = 0) :
      Integrable (fun p : ℝ × Y => X c p.1 p.2 ⬝ᵥ MonopoleFloer.starCurvature he u (z (p.1 + s)).1
        p.2) (volume.prod (frameVolume e)) ∧
      Integrable (fun p : ℝ × Y => ‖X c p.1 p.2‖ ^ 2 * (r * |defect (fun t => l (t + s))
        (fun t => z (t + s)) p.1 p.2|)) (volume.prod (frameVolume e)) := by
    obtain ⟨_, _, -, -, hI⟩ := exists_integral_eq (he := he)
      ((isCompact_closedBall (0 : ℝ) 2).prod hS)
    exact ⟨(hI _ (continuous_finsetSum _ fun k _ =>
      (isSmoothFunctionFamily_apply hc k).continuous.mul
        (isSmoothFunctionFamily_starCurvature (he := he) hdir ha k).continuous) fun p hp => by
          simp [h p hp]).1, (hI _ ((hc.continuous.norm.pow 2).mul (continuous_const.mul
          hd.continuous.abs)) fun p hp => by simp [h p hp]).1⟩
  obtain ⟨hi₁, hj₁⟩ := hint hL hX₁ hXL
  obtain ⟨hi₂, hj₂⟩ := hint hA hX₂ hXA
  have hsum (t : ℝ) (y : Y) : X χ t y + X (fun y => 1 - χ y) t y = b t • η y := by
    rw [← smul_add, ← add_smul, add_sub_cancel, one_smul]
  have h4 : ∫ p : ℝ × Y, X (fun y => 1 - χ y) p.1 p.2 ⬝ᵥ MonopoleFloer.starCurvature he u
      (z (p.1 + s)).1 p.2 ∂(volume.prod (frameVolume e)) = -∫ p : ℝ × Y, X χ p.1 p.2 ⬝ᵥ
        MonopoleFloer.starCurvature he u (z (p.1 + s)).1 p.2 ∂(volume.prod (frameVolume e)) := by
    rw [eq_neg_iff_add_eq_zero, add_comm, ← integral_add hi₁ hi₂]
    refine (integral_prod _ (hi₁.add hi₂)).trans ?_
    simp only [Pi.add_apply]
    simp only [← add_dotProduct, hsum, smul_dotProduct, smul_eq_mul, integral_const_mul]
    simp only [hη, integral_frameDeriv_dotProduct_starCurvature hdir hn hf (ha.contMDiff _),
      mul_zero, integral_zero]
  have h5 := h₂ _ _ r _ (by linarith) (fun p hp => ⟨hz'.isFieldAt _ _ (hB₂O hp.2),
    hz'.isPathAt _ _ (hB₂O hp.2), .inl ?_⟩) ((hz'.setIntegral_le hr0.le
      ((isCompact_closedBall _ _).prod hB₂)).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        hr0.le)) (by rw [h4, abs_neg]; exact h3.trans (le_max_right _ _))
  swap
  · by_cases hpK : p.2 ∈ K
    · have h6 : X (fun y => 1 - χ y) p.1 p.2 = 0 := by
        change b p.1 • (1 - χ p.2) • η p.2 = 0
        rw [hχ1 hpK, Pi.one_apply, sub_self, zero_smul, smul_zero]
      simp [h6]
    · have h6 := hv (p.1 + s) p.2 hpK
      have h7 : 0 ≤ b p.1 * (1 - χ p.2) := mul_nonneg (b.nonneg' _) (sub_nonneg.2 (hχ _).2)
      have h8 : b p.1 * (1 - χ p.2) ≤ 1 := mul_le_one₀ b.le_one (sub_nonneg.2 (hχ _).2)
        (sub_le_self _ (hχ _).1)
      change ‖b p.1 • (1 - χ p.2) • η p.2‖ ^ 2 ≤
        D * ((b p.1 • (1 - χ p.2) • η p.2) ⬝ᵥ v (p.1 + s) p.2)
      rw [smul_smul, norm_smul, mul_pow, smul_dotProduct, smul_eq_mul, Real.norm_eq_abs, sq_abs,
        mul_left_comm D]
      rw [hη]
      exact mul_le_mul (pow_le_of_le_one h7 h8 two_ne_zero) h6 (sq_nonneg _) h7
  have hm : Continuous fun p : ℝ × Y => r * |defect (fun t => l (t + s)) (fun t => z (t + s))
      p.1 p.2| := continuous_const.mul hd.continuous.abs
  have h6 : ∫ p : ℝ × Y, ‖X χ p.1 p.2‖ ^ 2 * (r * |defect (fun t => l (t + s))
      (fun t => z (t + s)) p.1 p.2|) ∂(volume.prod (frameVolume e)) ≤ D₁ ^ 2 * |E| := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.closedBall (0 : ℝ) 2 ×ˢ L)
      fun p hp => by simp [hXL p hp]]
    refine (setIntegral_mono_on hj₁.integrableOn ((hm.continuousOn.integrableOn_compact
      hc₁).const_mul (D₁ ^ 2)) hc₁.measurableSet fun p _ => mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) ((norm_le_derivSize (e := e) 2 _ _ _).trans (hD₁ _ _)) 2)
          (by positivity)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hF'.trans (le_abs_self E)) (sq_nonneg _)
  have h7 := setIntegral_comp_add_const (ν := frameVolume e)
    (fun p : ℝ × Y => ‖η p.2‖ ^ 2 * (r * |defect l z p.1 p.2|)) univ s (-1) 1
  rw [neg_add_eq_sub, add_comm 1 s, hη] at h7
  rw [← h7]
  have h8 := (hj₁.const_mul 2).add (hj₂.const_mul 2)
  have h9 : Continuous fun p : ℝ × Y => ‖η p.2‖ ^ 2 * (r * |defect (fun t => l (t + s))
      (fun t => z (t + s)) p.1 p.2|) := ((hη1.continuous.comp continuous_snd).norm.pow 2).mul hm
  rw [hη] at h9
  refine (setIntegral_mono_on (h9.continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_univ)) h8.integrableOn (measurableSet_Icc.prod .univ)
      fun p hp => ?_).trans ((setIntegral_le_integral h8 (.of_forall fun p => ?_)).trans ?_)
  · have h10 : b p.1 = 1 := b.one_of_mem_closedBall (by simpa using abs_le.2 hp.1)
    have h11 := norm_add_le (X χ p.1 p.2) (X (fun y => 1 - χ y) p.1 p.2)
    rw [hsum, h10, one_smul, hη] at h11
    exact (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) h11 2).trans add_sq_le)
      (by positivity)).trans_eq (by rw [mul_add, add_mul, mul_assoc, mul_assoc]; rfl)
  · exact add_nonneg (by positivity) (by positivity)
  · refine (integral_add (hj₁.const_mul 2) (hj₂.const_mul 2)).trans_le ?_
    rw [integral_const_mul, integral_const_mul]
    linarith

end SeibergWitten.MovingPath
