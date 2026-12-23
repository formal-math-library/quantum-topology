/-
The kernel of the linearised Seiberg-Witten equations at solutions near an approximate solution.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.SolutionDifference

/-!
# Solutions near approximate solutions are rigid

On the product of the line with a closed three-manifold let the linearised Seiberg-Witten equations
satisfy uniform estimates at a connection and a spinor, and let the products with some fields
control their kernel. Then they control the kernel at nearby solutions, too.

## Main result

* `SeibergWitten.VortexSurface.IsUniformlyOnto.exists_pathMean_le`: the estimate at the solution.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The arithmetic of the estimate of the kernel. -/
private theorem kernel_bound {K r ν X g b D q : ℝ} (hK : 0 ≤ K) (hr : 0 < r) (hKr : 4 * K ≤ r)
    (hν : 16 * K ^ 2 * ν ≤ 1) (hX : 0 ≤ X) (hg : 0 ≤ g) (hb : 0 ≤ b)
    (h : X ≤ K * (K * g + (X + g) / r + q)) (hq : q ≤ D * (g + b) + 4 * K * ν * X) :
    X ≤ 2 * (K ^ 2 + 1 + K * D) * (g + b) := by
  have h1 : K * ((X + g) / r) ≤ (X + g) / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ hr four_pos]
    nlinarith
  have h2 := mul_le_mul_of_nonneg_left hq hK
  have h3 := mul_le_mul_of_nonneg_right hν hX
  have h4 : 0 ≤ K ^ 2 * b := by positivity
  linarith

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- Products with a bounded function that is zero outside an interval. -/
private theorem abs_integral_inner_le_of_norm_sub_le
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    {U F G V X : ℝ → Y → SpinorPair} (hU : IsCompactPath U) (hF : IsCompactPath F)
    (hG : IsCompactPath G) (hV : Continuous fun p : ℝ × Y => V p.1 p.2) {K c : ℝ} (hc : 0 ≤ c)
    (hUc : ∀ t y, ‖U t y‖ ≤ c ∧ (K ≤ |t| → U t y = 0))
    (h : ∀ t y, ‖X t y - G t y‖ ≤ 4 * (‖V t y‖ * ‖F t y‖)) :
    |∫ p : ℝ × Y, ⟪U p.1 p.2, X p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤
      pathMean e U * pathMean e G + 4 * c * √(∫ p in Set.Icc (-K) K ×ˢ Set.univ, ‖V p.1 p.2‖ ^ 2
        ∂(volume.prod (frameVolume e))) * pathMean e F := by
  have := isFiniteMeasure_frameVolume he
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have hUF : IsCompactPath fun t y => ‖U t y‖ • F t y :=
    hF.of_eq_zero (hU.1.norm.smul hF.1) fun t y h => by rw [h, smul_zero]
  have h1 := hF.pathMean_le_mul he (f := fun t y => ‖U t y‖ • F t y) hc fun t y => by
    rw [norm_smul, norm_norm]
    exact mul_le_mul_of_nonneg_right (hUc t y).1 (norm_nonneg _)
  have h2 := hUF.integral_norm_mul_norm_le_of_eq_zero he
    (fun t y ht => by rw [(hUc t y).2 ht, norm_zero, zero_smul]) hV
  have h3 : Integrable (fun p : ℝ × Y => ‖‖U p.1 p.2‖ • F p.1 p.2‖ * ‖V p.1 p.2‖)
      (volume.prod (frameVolume e)) :=
    (hUF.1.norm.mul hV.norm).integrable_of_hasCompactSupport hUF.2.norm.mul_right
  have h4 := hU.integrable_norm_mul_norm he hG
  refine (norm_integral_le_of_norm_le (h4.add (h3.const_mul 4))
    (f := fun p : ℝ × Y => ⟪U p.1 p.2, X p.1 p.2⟫) (.of_forall fun p => ?_)).trans ?_
  · have h5 : ‖X p.1 p.2‖ ≤ ‖G p.1 p.2‖ + 4 * (‖V p.1 p.2‖ * ‖F p.1 p.2‖) := by
      linarith [norm_sub_norm_le (X p.1 p.2) (G p.1 p.2), h p.1 p.2]
    refine (norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left h5 (norm_nonneg _)).trans_eq ?_)
    rw [Pi.add_apply, norm_smul, norm_norm]
    ring
  · simp only [Pi.add_apply]
    rw [integral_add h4 (h3.const_mul _), integral_const_mul]
    exact add_le_add (hU.integral_norm_mul_norm_le he hG) ((mul_le_mul_of_nonneg_left
      (h2.trans (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _))) zero_le_four).trans_eq
        (by ring))

variable [T2Space Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v m : ℝ → Y → Fin 3 → ℝ} {τ τ' ρ : ℝ} {χ : ℝ → Y → ℝ}
  {A φ : ℝ → Y → ℍ[ℝ]} {V : ℝ → Y → SpinorPair}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- Solutions of the linearised equations at a nearby connection and spinor. -/
theorem IsUniformlyOnto.abs_integral_le_of_add (h : IsUniformlyOnto he u v m τ' ρ χ A φ)
    (hv : Continuous fun p : ℝ × Y => v p.1 p.2) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2)
    (hVs : IsSlowlySmall he u v m τ ρ χ V) (hρ : 8 ≤ ρ ^ τ') (hτ : 64 * τ' ≤ 1) (hρ1 : 1 ≤ ρ)
    (hτρ : 2 ≤ ρ ^ (τ' - τ)) {F U : ℝ → Y → SpinorPair} (hF : IsTestField Set.univ F)
    (hU : IsTestField Set.univ U) :
    let G := pathHessian he u 1 (fun t y => A t y - 2 * star (V t y).fst)
      (fun t y => φ t y + (V t y).snd) F
    |∫ p : ℝ × Y, ⟪F p.1 p.2, pathHessian he u (-1) A φ U p.1 p.2⟫
      ∂(volume.prod (frameVolume e))| ≤ pathMean e G * pathMean e U +
        (pathMean e F + pathMean e G) / ρ ^ (1 / 8 : ℝ) *
          pathMean e (pathHessian he u (-1) A φ U) := by
  intro G
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) : direction he u y ⬝ᵥ direction he u y = 1 :=
    dotProduct_direction_self he u (hu0 y)
  have hG : IsTestField Set.univ G := hF.pathHessian (he := he) hu hu0
    (contMDiff_sub_two_mul_star_fst hA hV) (contMDiff_add_snd hφ hV) 1
  have hnorm (X : SpinorPair) : ‖X + X‖ = 2 * ‖X‖ := by
    rw [← two_smul ℝ, norm_smul, Real.norm_of_nonneg zero_le_two]
  refine h.abs_integral_le_of_product hu hu0 hv hA hφ hρ hτ hρ1 (hV.add hV).continuous
    (IsSlowlySmall.add hn.continuous hv h.continuous_plane h.continuous_cutoff
      (one_pos.trans_le hρ1) hτρ hV.continuous hV.continuous hVs hVs) hF hG
    (Q := fun t y => shiftTerm (direction he u y) (V t y) (F t y)) (fun t y => ?_) (fun t y => ?_)
    (fun t y => ?_) hU
  · have h1 := pathHessian_eq_add (he := he) (u := u) (s := 1) (V := F) (t := t) (y := y) A φ
      (fun t y => A t y - 2 * star (V t y).fst) (fun t y => φ t y + (V t y).snd)
    rw [sub_sub_cancel_left, add_sub_cancel_left, fieldTerm_eq_shiftTerm] at h1
    exact eq_sub_of_add_eq h1.symm
  · rw [hnorm]
    exact (norm_shiftTerm_le (hn1 y) _ _).trans_eq (by ring)
  · have h1 := norm_smul_slowValue_pathQuadratic_le (hv1 t y) (h.dotProduct_plane_le t y) (hn1 y)
      (V t y) (F t y) (h.cutoff_mem t y)
    have h2 : fastVariation he u v m χ (fun t y => V t y + V t y) t y =
        fastVariation he u v m χ V t y + fastVariation he u v m χ V t y := by
      rw [fastVariation, (isLinearMap_slowPart _ _ _).map_add, smul_add, add_sub_add_comm]
      rfl
    rw [slowValue_shiftTerm (hv1 t y), smul_comm, norm_smul, Real.norm_of_nonneg zero_le_two, h2,
      hnorm, hnorm]
    exact (mul_le_mul_of_nonneg_left h1 zero_le_two).trans_eq (by
      simp only [fastVariation]
      ring)

/-- **The kernel at a nearby solution.** If the products with the fields `W i` control the kernel of
the linearised equations at `(A, φ)`, they control the one at `(A, φ) + V`. -/
theorem IsUniformlyOnto.exists_pathMean_le (h : IsUniformlyOnto he u v m τ' ρ χ A φ)
    (hv : Continuous fun p : ℝ × Y => v p.1 p.2) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2)
    (hVs : IsSlowlySmall he u v m τ ρ χ V) (hρ : 8 ≤ ρ ^ τ') (hτ : 64 * τ' ≤ 1) (hρ1 : 1 ≤ ρ)
    (hτρ : 2 ≤ ρ ^ (τ' - τ)) {K : ℝ} {N : ℕ} {U W : Fin N → ℝ → Y → SpinorPair}
    (hU : ∀ i, IsTestField Set.univ (U i))
    (hW : FixesTime he u K A φ fun i t y => W i t y - pathHessian he u (-1) A φ (U i) t y)
    (hUW : ∀ i t y, ‖U i t y‖ ≤
      (K * pathMean e fun t y => W i t y - pathHessian he u (-1) A φ (U i) t y) ∧
        (K ≤ |t| → U i t y = 0)) (hK : 4 * K ≤ ρ ^ (1 / 8 : ℝ))
    (hKV : 16 * K ^ 2 * √(∫ p in Set.Icc (-K) K ×ˢ Set.univ, ‖V p.1 p.2‖ ^ 2
      ∂(volume.prod (frameVolume e))) ≤ 1) :
    ∃ C : ℝ, ∀ F : ℝ → Y → SpinorPair, IsTestField Set.univ F →
      pathMean e F ≤ C * (pathMean e (pathHessian he u 1 (fun t y => A t y - 2 * star (V t y).fst)
        (fun t y => φ t y + (V t y).snd) F) +
          ‖fun i => ∫ p : ℝ × Y, ⟪W i p.1 p.2, F p.1 p.2⟫ ∂(volume.prod (frameVolume e))‖) := by
  set ν := √(∫ p in Set.Icc (-K) K ×ˢ Set.univ, ‖V p.1 p.2‖ ^ 2 ∂(volume.prod (frameVolume e)))
  set W' := fun i t y => W i t y - pathHessian he u (-1) A φ (U i) t y with hW'
  have hμ := hW.pathMean_pos
  have hK0 := hW.nonneg
  have hD (i : Fin N) : 0 ≤ (1 + pathMean e (U i)) / pathMean e (W' i) :=
    div_nonneg (by linarith [pathMean_nonneg (e := e) (U i)]) (hμ i).le
  refine ⟨2 * (K ^ 2 + 1 + K * ∑ i, (1 + pathMean e (U i)) / pathMean e (W' i)), fun F hF => ?_⟩
  have hG : IsTestField Set.univ (pathHessian he u 1 (fun t y => A t y - 2 * star (V t y).fst)
      (fun t y => φ t y + (V t y).snd) F) := hF.pathHessian (he := he) hu hu0
    (contMDiff_sub_two_mul_star_fst hA hV) (contMDiff_add_snd hφ hV) 1
  set G := pathHessian he u 1 (fun t y => A t y - 2 * star (V t y).fst)
    (fun t y => φ t y + (V t y).snd) F with hGdef
  have h1 := hW.pathMean_le_of_forall F
    (K * pathMean e G + (pathMean e F + pathMean e G) / ρ ^ (1 / 8 : ℝ)) hF
    (add_nonneg (mul_nonneg hK0 (pathMean_nonneg G)) (div_nonneg
      (add_nonneg (pathMean_nonneg F) (pathMean_nonneg G)) (by positivity))) fun X hX => by
      refine (h.abs_integral_le_of_add hu hu0 hv hv1 hA hφ hV hVs hρ hτ hρ1 hτρ hF hX).trans ?_
      rw [add_mul]
      exact add_le_add ((mul_le_mul_of_nonneg_left (hW.pathMean_le X hX)
        (pathMean_nonneg G)).trans_eq (by ring)) le_rfl
  have hF0 := pathMean_nonneg (e := e) F
  have hG0 := pathMean_nonneg (e := e) G
  set b := ‖fun i => ∫ p : ℝ × Y, ⟪W i p.1 p.2, F p.1 p.2⟫ ∂(volume.prod (frameVolume e))‖
  have hb : 0 ≤ b := norm_nonneg _
  refine kernel_bound hK0 (by positivity) hK hKV hF0 hG0 hb h1
    ((pi_norm_le_iff_of_nonneg (add_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ => hD i)
      (by positivity)) (by positivity))).2 fun i => ?_)
  have hP := (hU i).pathHessian (he := he) hu hu0 hA hφ (-1)
  have h2 : ∫ p : ℝ × Y, ⟪W' i p.1 p.2, F p.1 p.2⟫ ∂(volume.prod (frameVolume e)) =
      (∫ p : ℝ × Y, ⟪W i p.1 p.2, F p.1 p.2⟫ ∂(volume.prod (frameVolume e))) -
        ∫ p : ℝ × Y, ⟪U i p.1 p.2, pathHessian he u 1 A φ F p.1 p.2⟫
          ∂(volume.prod (frameVolume e)) := by
    have h3 := integral_inner_pathHessian (he := he) hu hu0 hA hφ (hU i) hF (-1)
    rw [neg_neg] at h3
    rw [← h3, eq_sub_iff_add_eq, ← integral_add
      ((hW.isTestField i).isCompactPath.integrable_inner he hF.isCompactPath)
      (hP.isCompactPath.integrable_inner he hF.isCompactPath)]
    simp only [← inner_add_left, hW', sub_add_cancel]
  have h3 := abs_integral_inner_le_of_norm_sub_le he (hU i).isCompactPath hF.isCompactPath
    hG.isCompactPath hV.continuous (mul_nonneg hK0 (hμ i).le) (hUW i)
    (X := pathHessian he u 1 A φ F) fun t y => by
      have h3 := pathHessian_eq_add (he := he) (u := u) (s := 1) (V := F) (t := t) (y := y) A φ
        (fun t y => A t y - 2 * star (V t y).fst) (fun t y => φ t y + (V t y).snd)
      rw [sub_sub_cancel_left, add_sub_cancel_left, fieldTerm_eq_shiftTerm] at h3
      rw [hGdef, h3, sub_add_cancel_left, norm_neg]
      exact norm_shiftTerm_le (dotProduct_direction_self he u (hu0 y)) _ _
  have h4 : |∫ p : ℝ × Y, ⟪W i p.1 p.2, F p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤ b :=
    norm_le_pi_norm (fun i => ∫ p : ℝ × Y, ⟪W i p.1 p.2, F p.1 p.2⟫
      ∂(volume.prod (frameVolume e))) i
  have h5 : (1 + pathMean e (U i)) * (pathMean e G + b) / pathMean e (W' i) ≤
      (∑ i, (1 + pathMean e (U i)) / pathMean e (W' i)) * (pathMean e G + b) := by
    rw [← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ => hD i) (Finset.mem_univ i))
      (by positivity)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (hμ i), h2]
  refine le_trans ?_ (add_le_add h5 le_rfl)
  rw [div_add' _ _ _ (hμ i).ne', div_le_div_iff_of_pos_right (hμ i)]
  have h6 := mul_nonneg (pathMean_nonneg (e := e) (U i)) hb
  refine (abs_sub _ _).trans ?_
  linarith

end SeibergWitten.VortexSurface
