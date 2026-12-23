/-
The mass of a solution along a one-form is bounded at all times if its flux is.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.FluxMass
import Canon.Lemmas.SeibergWitten.MovingPath.LineVacuum

/-!
# The mass along a one-form at all times

Where the zeros of a solution may be, a one-form is positive on the direction of the field. If its
flux is bounded around some time, then so is the mass of the solution there.

## Main result

* `SeibergWitten.MovingPath.exists_mass_over`
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField
open SeibergWitten.VortexSurface (HasBoundedDerivs)
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {O A : Set Y} {σ : ℝ → Y → ℍ[ℝ]} {η : Y → Fin 3 → ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir hn in
/-- **The mass along a one-form at all times**, if its flux is bounded. -/
theorem exists_mass_over (D E : ℝ) {δ : ℝ} (hδ : 0 < δ) (hσ : HasBoundedDerivs e σ)
    (hO : IsOpen O) (hA : IsCompact A) (hAO : A ⊆ O) (hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η)
    (h0 : ∀ y ∉ A, η y = 0) (b : ContDiffBump (0 : ℝ)) :
    ∃ C, 1 ≤ C ∧ ∀ l v r z, C ≤ r → IsLineOver he u O D E l v r z →
      (∀ t, ∀ y ∈ O, δ ≤ 2 * ‖σ t y‖ → 4 * defect l z t y ≤ l t y) →
      (∀ t, ∀ y ∈ A, ‖η y‖ ^ 2 ≤ D * (η y ⬝ᵥ v t y) ∨ δ ≤ ‖σ t y‖) → ∀ s,
      |∫ t, b t * ∫ y, η y ⬝ᵥ MonopoleFloer.starCurvature he u (z (t + s)).1 y ∂frameVolume e| ≤
        E →
      ∫ p in Icc (s - b.rIn) (s + b.rIn) ×ˢ univ, ‖η p.2‖ ^ 2 * (r * |defect l z p.1 p.2|)
        ∂(volume.prod (frameVolume e)) ≤ C := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨1, le_rfl, fun l v r z hr hz hs hv s hF => by simp [h0]⟩
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) Y
  have := isFiniteMeasure_frameVolume he
  obtain ⟨κ, hκ, h1⟩ := exists_vacuum_over (he := he) (u := u) hdir hn D E hδ hσ hO hA hAO
  obtain ⟨B, hB, hAB, hBO⟩ := exists_compact_between hA hO hAO
  have hX : IsSmoothFunctionFamily fun t y => b t • η y :=
    (b.contDiff.contMDiff.comp contMDiff_fst).smul (hη.comp contMDiff_snd)
  have hX0 : ∀ p ∉ Metric.closedBall (0 : ℝ) b.rOut ×ˢ A, b p.1 • η p.2 = 0 := fun p hp => by
    by_cases hp1 : p.2 ∈ A
    · rw [b.zero_of_le_dist (le_of_lt (by simpa [hp1] using hp)), zero_smul]
    · rw [h0 _ hp1, smul_zero]
  obtain ⟨C, hC, h2⟩ := exists_integral_defect_le (he := he) (u := u) hdir hn (|D| + κ) E
    ((isCompact_closedBall (0 : ℝ) (b.rOut + 1)).prod hB)
    ((isCompact_closedBall (0 : ℝ) b.rOut).prod hA) (by
      rw [interior_prod_eq]
      exact prod_mono ((Metric.closedBall_subset_ball (by linarith)).trans
        Metric.ball_subset_interior_closedBall) hAB) hX hX0
  refine ⟨max C κ, hC.trans (le_max_left _ _), fun l v r z hr hz hs hv s hF => ?_⟩
  have hz' := hz.comp_add_const s
  have ha : IsSmoothFunctionFamily fun t => (z (t + s)).1 := hz'.smooth.1
  have hd : IsSmoothFunctionFamily (defect (fun t => l (t + s)) fun t => z (t + s)) :=
    (hz'.isFieldAt 0 x (hAO hx)).smooth_length.sub (isSmoothFunctionFamily_norm_sq hz'.smooth.2)
  obtain ⟨_, _, -, -, hI⟩ := exists_integral_eq (he := he)
    ((isCompact_closedBall (0 : ℝ) b.rOut).prod hA)
  have hr0 : 0 < r := by linarith [le_max_left C κ]
  have h3 := h2 _ _ r _ ((le_max_left _ _).trans hr) (fun p hp => ⟨(hz'.isFieldAt _ _
    (hBO hp.2)).mono (by linarith [le_abs_self D]), hz'.isPathAt _ _ (hBO hp.2), ?_⟩)
    (hz'.setIntegral_le hr0.le ((isCompact_closedBall _ _).prod hB)).2 ?_
  · have hi := (hI (fun p => ‖b p.1 • η p.2‖ ^ 2 * (r * |defect (fun t => l (t + s))
      (fun t => z (t + s)) p.1 p.2|)) ((hX.continuous.norm.pow 2).mul (continuous_const.mul
        hd.continuous.abs)) fun p hp => by simp [hX0 p hp]).1
    have h4 := setIntegral_comp_add_const (ν := frameVolume e)
      (fun p : ℝ × Y => ‖η p.2‖ ^ 2 * (r * |defect l z p.1 p.2|)) univ s (-b.rIn) b.rIn
    rw [neg_add_eq_sub, add_comm b.rIn s] at h4
    rw [← h4]
    refine le_trans (le_of_eq ?_) ((setIntegral_le_integral (s := Icc (-b.rIn) b.rIn ×ˢ univ) hi
      (.of_forall fun p => by positivity)).trans (h3.trans (le_max_left _ _)))
    refine setIntegral_congr_fun (measurableSet_Icc.prod .univ) fun p hp => ?_
    have h5 : b p.1 = 1 := b.one_of_mem_closedBall (by simpa using abs_le.2 hp.1)
    simp only [h5, one_smul]
    rfl
  · by_cases hpA : p.2 ∈ A
    · rcases hv (p.1 + s) p.2 hpA with h4 | h4
      · left
        have hD := (hz.isFieldAt (p.1 + s) p.2 (hAO hpA)).length_bounds.1
        have h5 : 0 ≤ η p.2 ⬝ᵥ v (p.1 + s) p.2 :=
          (mul_nonneg_iff_of_pos_left (by linarith)).1 ((sq_nonneg _).trans h4)
        have h6 : b p.1 ^ 2 ≤ b p.1 := pow_le_of_le_one (b.nonneg' _) b.le_one two_ne_zero
        rw [norm_smul, mul_pow, smul_dotProduct, smul_eq_mul, Real.norm_eq_abs, sq_abs]
        calc b p.1 ^ 2 * ‖η p.2‖ ^ 2 ≤ b p.1 * (D * (η p.2 ⬝ᵥ v (p.1 + s) p.2)) :=
              mul_le_mul h6 h4 (sq_nonneg _) (b.nonneg' _)
          _ = D * (b p.1 * (η p.2 ⬝ᵥ v (p.1 + s) p.2)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [le_abs_self D])
            (mul_nonneg (b.nonneg' _) h5)
      · right
        have h5 := (h1 l v r z ((le_max_right _ _).trans hr) hz hs _ _ hpA h4).2.1
        exact (mul_le_mul_of_nonneg_left (le_abs_self _) hr0.le).trans
          (h5.trans (by linarith [abs_nonneg D]))
    · left
      simp [h0 _ hpA]
  · have hi := (hI (fun p => (b p.1 • η p.2) ⬝ᵥ MonopoleFloer.starCurvature he u (z (p.1 + s)).1
      p.2) (continuous_finsetSum _ fun k _ => (isSmoothFunctionFamily_apply hX k).continuous.mul
        (isSmoothFunctionFamily_starCurvature (he := he) hdir ha k).continuous)
          fun p hp => by simp [hX0 p hp]).1
    rw [integral_prod _ hi]
    simpa only [smul_dotProduct, smul_eq_mul, integral_const_mul] using hF

end SeibergWitten.MovingPath
