/-
Lower bounds for the linearised Seiberg-Witten equations at pairs near vortices.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FramesOverParts
import Canon.Lemmas.SeibergWitten.VortexSurface.MassiveFamily
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingSolution
import Canon.Lemmas.SeibergWitten.VortexSurface.NearInverses
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyOver

/-!
# Lower bounds at static pairs near vortices

The linearised Seiberg-Witten equations on the product of the line with a three-manifold are bounded
below at a static pair which is the sum of a start and a slowly small variation near the vortices,
and whose spinor is large elsewhere. The pair does not need to solve the equations. So this holds on
a segment between two monopoles near the same vortices. The frame is that of the start near the
vortices only, and the constants are the same for a smooth family of frames.

## Main results

* `SeibergWitten.VortexSurface.pathMean_pathHessian_comp_neg`: static pairs and the direction of
  time.
* `SeibergWitten.VortexSurface.exists_pathMean_le_of_isNearbyOver`: the lower bound.
-/

open Filter Manifold MeasureTheory FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField (IsFrameFamily)
open scoped ContDiff Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The norm in mean square of a path read backwards. -/
theorem pathMean_comp_neg (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {W : Type*} [NormedAddCommGroup W] (f : ℝ → Y → W) :
    pathMean e (fun t => f (-t)) = pathMean e f := by
  have := isFiniteMeasure_frameVolume he
  have h : MeasurePreserving ((MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl Y))
      (volume.prod (frameVolume e)) (volume.prod (frameVolume e)) :=
    (Measure.measurePreserving_neg volume).prod (.id _)
  exact congrArg Real.sqrt (h.integral_comp' fun p : ℝ × Y => ‖f p.1 p.2‖ ^ 2)

/-- **The linearised equations at a static pair**, read backwards, are their formal adjoint. -/
theorem pathMean_pathHessian_comp_neg
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {A : Y → ℍ[ℝ]} (hA : ∀ y, (A y).re = 0) (φ : Y → ℍ[ℝ])
    (s : ℝ) (V : ℝ → Y → SpinorPair) :
    pathMean e (pathHessian he u s (fun _ => A) (fun _ => φ) fun t => V (-t)) =
      pathMean e (pathHessian he u (-s) (fun _ => A) (fun _ => φ) V) := by
  rw [← pathMean_comp_neg he]
  refine congrArg (pathMean e) (funext fun t => funext fun y => ?_)
  rw [pathHessian_eq, pathHessian_eq, deriv_comp_neg (fun s => V s y), smul_neg, neg_smul]
  simp [fieldTerm, hA]

end

/-- **The lower bound at static pairs near vortices.** Over `Q` the pair is the sum of a start and a
slowly small variation, and off the smaller set `B` its spinor is large. -/
theorem exists_pathMean_le_of_isNearbyOver {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {E : ℝ → Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} (hE : IsFrameFamily E)
    (hE' : ∀ s, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (E s) univ) {m : Y → Fin 3 → ℝ}
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1) {I : Set ℝ}
    (hI : IsCompact I) {B Q : Set Y} (hB : IsCompact B) (hBQ : B ⊆ interior Q)
    (hEQ : ∀ s ∈ I, ∀ y ∈ Q, ∀ k, E s k y = e k y) (K : ℝ) {c : ℝ} (hc : 0 < c) :
    let u (s : ℝ) (y : Y) : TangentSpace (𝓡 3) y := ∑ k, m y k • E s k y
    let u₀ (y : Y) : TangentSpace (𝓡 3) y := ∑ k, m y k • e k y
    ∃ D : ℝ, ∀ τ : ℝ, 0 < τ → 64 * τ ≤ 1 → ∃ ρ₀ : ℝ, ∀ (ρ K' τ' : ℝ)
        (w v n : Y → Fin 3 → ℝ) {k : ℕ} (W : Fin k → ℝ → Y → SpinorPair) (A φ : Y → ℍ[ℝ])
        (V : Y → SpinorPair) (z : MonopoleFloer.Field Y), ρ₀ ≤ ρ → τ' ≤ τ →
      IsMovingStart he u₀ (fun _ => w) (fun _ => v) (fun _ => n) K' τ' ρ (fun _ _ => 1) W
        (fun _ => A) (fun _ => φ) →
      IsNearbyOver he u₀ v n τ ρ A φ Q V z → MonopoleFloer.IsSmoothField z →
      ∀ s ∈ I, (∀ y ∉ B, ‖z.2 y‖ ≤ K * ρ ∧ c * ρ ^ 2 + ∑ k, ‖spinorDeriv (hE' s) (u s)
        (fun _ y => imQ (z.1 y)) (fun _ => z.2) 0 y (unit k)‖ ≤ ‖z.2 y‖ ^ 2) →
      ∀ ς : ℝ, ς = 1 ∨ ς = -1 → ∀ U : ℝ → Y → SpinorPair, IsTestField univ U →
        pathMean (E s) U ≤ D * ρ ^ (8 * τ) * pathMean (E s)
          (pathHessian (hE' s) (u s) ς (fun _ y => imQ (z.1 y)) (fun _ => z.2) U) := by
  intro u u₀
  have hdir {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
      direction he (fun y => ∑ k, m y k • e k y) = m := funext fun y =>
    direction_sum_smul he (by simpa only [dotProduct, ← sq] using hm1 y)
  have hu {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        fun y => (⟨y, ∑ k, m y k • e k y⟩ : TangentBundle (𝓡 3) Y) :=
    ContMDiff.sum_section fun k _ => (contMDiff_pi_space.1 hm k).smul_section
      (contMDiff_totalSpace_of_isLocalFrameOn he k)
  have hu0 {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (y : Y) :
      ∑ k, m y k • e k y ≠ 0 := fun h => by
    have h1 := hm1 y
    rw [← hdir he] at h1
    simp [direction, h] at h1
  obtain ⟨B₁, hB₁, hBB₁, hB₁Q⟩ := exists_compact_between hB isOpen_interior hBQ
  obtain ⟨B₂, hB₂, hB₁₂, hB₂Q⟩ := exists_compact_between hB₁ isOpen_interior hB₁Q
  obtain ⟨D, hD, H1⟩ := exists_pathMean_le_of_parts he u₀ isOpen_interior hB₁ hB₁₂ hB₂ hB₂Q
  obtain ⟨C, H2⟩ := exists_forall_integral_massive_le hE hE' hm hm1 hI
  refine ⟨3 * D, fun τ hτ hτN => ?_⟩
  obtain ⟨ρ₂, H3⟩ := eventually_atTop.1 ((tendsto_rpow_atTop
    (y := 1 / 2) (by norm_num)).eventually_ge_atTop (6 * D / √c))
  refine ⟨max (max 1 (400 ^ (1 / τ))) (max ρ₂ (2 * |C| * |K| / c)), fun ρ K' τ' w v n k W A φ V z hρ
    hτ' h hV hz s hs hm' => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨⟨hρ1, hρ₁⟩, hρ₂, hρc⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hc0 := Real.sqrt_pos.2 hc
  have hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => imQ (z.1 p.2) :=
    (imQCLM.contMDiff.comp hz.1).comp contMDiff_snd
  have hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => z.2 p.2 :=
    hz.2.comp contMDiff_snd
  have hV' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.2 :=
    hV.contMDiff.comp contMDiff_snd
  replace hρ₁ : 400 ≤ ρ ^ τ := by
    have h1 := Real.rpow_le_rpow (by positivity) hρ₁ hτ.le
    rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hτ.ne', Real.rpow_one] at h1
  -- the estimate near the vortices
  have hon := (h.isUniformlyOnto.mono hτ' hρ1).add (hu he) (hu0 he) h.contMDiff_unit.continuous
    h.dotProduct_unit h.contMDiff_form h.contMDiff_spinor hV' (by
      obtain ⟨b₁, hb₁⟩ := exists_norm_pathDerivs_le he (f := fun _ => A) h.contMDiff_form (R := 0)
        (fun _ _ _ _ _ => rfl) []
      obtain ⟨b₂, hb₂⟩ := exists_norm_pathDerivs_le he (f := fun _ => φ) h.contMDiff_spinor (R := 0)
        (fun _ _ _ _ _ => rfl) []
      exact ⟨max b₁ b₂, fun t y => ⟨(hb₁ t y).trans (le_max_left _ _),
        (hb₂ t y).trans (le_max_right _ _)⟩⟩)
    hV.isSlowlySmall hρ1 hρ₁ hτN
  -- the spinor is large elsewhere
  have hfar (U : ℝ → Y → SpinorPair) (hU : IsTestField (univ ×ˢ B₁ᶜ) U) :
      pathMean (E s) U ≤ 2 / (√c * ρ) * pathMean (E s)
        (pathHessian (hE' s) (u s) (-1) (fun _ y => imQ (z.1 y)) (fun _ => z.2) U) := by
    have hU1 : IsTestField univ U := ⟨hU.1, hU.2.1, subset_univ _⟩
    have hds : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction (hE' s) (u s)) := by
      rwa [show direction (hE' s) (u s) = m from hdir _]
    have h1 : (√c / 2 * ρ * pathMean (E s) U) ^ 2 ≤ pathMean (E s) (pathHessian (hE' s) (u s) (-1)
        (fun _ p => imQ (z.1 p)) (fun _ => z.2) U) ^ 2 := by
      refine le_trans ?_ (H2 s hs (fun _ p => imQ (z.1 p)) (fun _ => z.2) U (-1) hA hφ hU1
        (.inr rfl))
      rw [mul_pow, pathMean_sq, ← integral_const_mul]
      refine integral_mono ((hU1.integrable_norm_sq (hE' s)).const_mul _)
        (hU1.integrable_mul_norm_sq (hE' s) (((hφ.continuous.norm.pow 2).sub
          (continuous_finsetSum _ fun k _ => (contMDiff_spinorDeriv hds hA hφ
            (unit k)).continuous.norm)).sub (continuous_const.mul hφ.continuous.norm))) fun p => ?_
      by_cases hp : U p.1 p.2 = 0
      · simp [hp]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      obtain ⟨h2, h3⟩ := hm' p.2 fun h => (hU.2.2 (subset_tsupport _ hp)).2
        (interior_subset (hBB₁ h))
      have h4 : C * ‖z.2 p.2‖ ≤ |C| * (|K| * ρ) :=
        mul_le_mul (le_abs_self C) (h2.trans (mul_le_mul_of_nonneg_right (le_abs_self K) hρ0.le))
          (norm_nonneg _) (abs_nonneg _)
      have h5 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).1 hρc) hρ0.le
      have h6 : (√c / 2 * ρ) ^ 2 = c * ρ ^ 2 / 4 := by
        rw [mul_pow, div_pow, Real.sq_sqrt hc.le]
        ring
      have h7 : 0 < c * ρ ^ 2 := by positivity
      have h8 (k : Fin 4) : spinorDeriv (hE' s) (u s) (fun _ p => imQ (z.1 p)) (fun _ => z.2) p.1
          p.2 (unit k) = spinorDeriv (hE' s) (u s) (fun _ p => imQ (z.1 p)) (fun _ => z.2) 0 p.2
            (unit k) := by
        simp [spinorDeriv, pathDeriv]
      rw [h6, Finset.sum_congr rfl fun k _ => congrArg norm (h8 k)]
      linarith
    have h2 := (sq_le_sq₀ (mul_nonneg (by positivity) (pathMean_nonneg _)) (pathMean_nonneg _)).1 h1
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have key (U : ℝ → Y → SpinorPair) (hU : IsTestField univ U) :
      pathMean (E s) U ≤ 3 * D * ρ ^ (8 * τ) * pathMean (E s)
        (pathHessian (hE' s) (u s) (-1) (fun _ y => imQ (z.1 y)) (fun _ => z.2) U) := by
    have h1 : 1 ≤ ρ ^ (8 * τ) := Real.one_le_rpow hρ1 (by positivity)
    have h2 : ρ ^ (-1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hρ1 (by norm_num)
    have h3 : ρ ^ (8 * τ) * (1 + ρ ^ (-1 / 4 : ℝ)) + 1 ≤ 3 * ρ ^ (8 * τ) := by nlinarith
    refine (H1 (hE' s) (u' := u s) (fun _ p => imQ (z.1 p)) (fun _ => z.2)
      (ρ ^ (8 * τ) * (1 + ρ ^ (-1 / 4 : ℝ))) (2 / (√c * ρ)) (hu (hE' s)) (hu0 (hE' s))
      (fun y hy => ⟨?_, hEQ s hs y (interior_subset hy)⟩) hA hφ (by positivity) (by positivity) ?_
      (fun U hU => ?_) hfar U hU).trans ?_
    · exact Finset.sum_congr rfl fun k _ => by rw [hEQ s hs y (interior_subset hy)]
    · have h4 : ρ ^ (8 * τ) ≤ ρ ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith)
      have h5 : ρ ^ (1 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ) = ρ := by
        rw [← Real.rpow_add hρ0]
        norm_num
      have h6 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc0).1 (H3 ρ hρ₂))
        (by positivity : 0 ≤ ρ ^ (1 / 2 : ℝ))
      rw [← mul_div_assoc, div_le_one (by positivity)]
      have h7 := mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h4 zero_le_three))
        hD.le
      rw [mul_right_comm _ √c, h5] at h6
      linarith
    · have h4 := hon.pathMean_le (hu0 he) h.dotProduct_unit hρ0
        (⟨hU.1, hU.2.1, subset_univ _⟩ : IsTestField univ U)
      refine h4.trans_eq (congrArg (_ * pathMean e ·) (funext fun t => funext fun y => ?_))
      by_cases hy : y ∈ Q
      · simp only [pathHessian, hV.form_eq y hy, hV.spinor_eq y hy]
        rfl
      · have h5 : U t y = 0 := by_contra fun h => hy (interior_subset (hB₂Q
          (hU.2.2 (subset_tsupport (fun p : ℝ × Y => U p.1 p.2) (a := (t, y)) h)).2))
        simp [pathHessian, fieldTerm, h5]
    · rw [mul_assoc, mul_assoc, mul_assoc 3]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (pathMean_nonneg _))
        hD.le).trans_eq ?_
      ring
  rintro ς (rfl | rfl) U hU
  · have h1 := key (fun t => U (-t)) ⟨hU.1.comp ((contDiff_neg.contMDiff.comp
      contMDiff_fst).prodMk contMDiff_snd), hU.2.1.comp_homeomorph ((Homeomorph.neg ℝ).prodCongr
        (.refl Y)), subset_univ _⟩
    rwa [pathMean_comp_neg (hE' s), pathMean_pathHessian_comp_neg (fun y => imQ_re _), neg_neg]
      at h1
  · exact key U hU

end SeibergWitten.VortexSurface
