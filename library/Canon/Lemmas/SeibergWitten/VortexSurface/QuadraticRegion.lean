/-
The quadratic part of the Seiberg-Witten equations on a region with slow directions.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.NearlyFast
import Canon.Lemmas.SeibergWitten.VortexSurface.PathProducts

/-!
# The quadratic part on a region with slow directions

Let `V` be a variation of vortices that is smaller than the spinor by a small factor `δ`. The
quadratic part of the Seiberg-Witten equations at `V` is not small in square mean, but its slow
value is. So `V` is bounded by the value of the equations on a region where the vortices change
slowly along planes.

## Main results

* `SeibergWitten.VortexSurface.exists_norm_pathDeriv_quadratic_le`: the derivative of the quadratic
  part.
* `SeibergWitten.VortexSurface.IsSlowRegion.exists_quadratic_le`: the bounds.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The arithmetic of the estimate: small terms are absorbed. -/
private theorem le_of_small_bounds {P C₀ ρ R δ s l D o T : ℝ} (hρ : 0 < ρ) (hδ : 0 ≤ δ)
    (hR : 0 ≤ R) (hC₀ : 0 ≤ C₀) (hT : T = s + ρ⁻¹ * l + ρ⁻¹ * D + o) (hT0 : 0 ≤ T)
    (hZδ : (44 * P + 68 + 8 * C₀) * δ ≤ 1) (h1 : s ≤ 4 * δ * (P * (R + T)))
    (h2 : l ≤ 2 * δ * ρ * R) (h3 : D ≤ 4 * (δ * ρ * (4 * (P * (R + T)) + (8 * R + C₀ * R))))
    (h4 : o ≤ 2 * δ * (P * (R + T))) : T ≤ R := by
  have l2 : ρ⁻¹ * l ≤ 2 * δ * R := by
    rw [inv_mul_le_iff₀ hρ]
    linarith
  have l3 : ρ⁻¹ * D ≤ 4 * (δ * (4 * (P * (R + T)) + (8 * R + C₀ * R))) := by
    rw [inv_mul_le_iff₀ hρ]
    linarith
  have l5 := mul_le_mul_of_nonneg_right hZδ (add_nonneg hR hT0)
  have l6 : 0 ≤ δ * (34 + 4 * C₀) * T := by positivity
  linarith

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

omit [T2Space Y] in
/-- The derivative of the quadratic part. -/
theorem exists_norm_pathDeriv_quadratic_le : ∃ C, 0 ≤ C ∧
    ∀ (f : ℝ → Y → ℝ) (V : ℝ → Y → SpinorPair),
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => f p.1 p.2) →
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ (fun p : ℝ × Y => V p.1 p.2) →
    ∀ t y h,
      ‖pathDeriv e (fun t y => f t y • pathQuadratic (direction he u y) (V t y) (V t y)) t y h‖ ≤
      ‖V t y‖ * (4 * ‖pathDeriv e (fun t y => f t y • V t y) t y h‖ +
        2 * (|pathDeriv e f t y h| * ‖V t y‖) + C * ‖h‖ * ‖f t y • V t y‖) := by
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨C, hC0, hC⟩ := exists_norm_pathDeriv_le he (contMDiff_quadraticBilin hn)
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  refine ⟨4 * C, by positivity, fun f V hf hV t y h => ?_⟩
  have hfV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y =>
      f p.1 p.2 • V p.1 p.2 := hf.smul hV
  have h1 := hfV.mdifferentiableAt (x := (t, y)) (by simp)
  have h2 := hV.mdifferentiableAt (x := (t, y)) (by simp)
  have h3 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3))
      𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair →L[ℝ] SpinorPair)
      (fun p : ℝ × Y => quadraticBilin (direction he u p.2)) (t, y) :=
    ((contMDiff_quadraticBilin hn).comp contMDiff_snd).mdifferentiableAt (by simp)
  obtain ⟨M, hM⟩ : ∃ M : ℝ → Y → SpinorPair, M = fun t y => f t y • V t y := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ → Y → SpinorPair →L[ℝ] SpinorPair →L[ℝ] SpinorPair,
    N = fun _ y => quadraticBilin (direction he u y) := ⟨_, rfl⟩
  replace h1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) (fun p : ℝ × Y => M p.1 p.2)
      (t, y) := by rw [hM]; exact h1
  replace h3 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3))
      𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair →L[ℝ] SpinorPair)
      (fun p : ℝ × Y => N p.1 p.2) (t, y) := by rw [hN]; exact h3
  have h4 := pathDeriv_bilin (e := e)
    (ContinuousLinearMap.id ℝ (SpinorPair →L[ℝ] SpinorPair →L[ℝ] SpinorPair)) h3 h1 h
  have h5 := pathDeriv_bilin (e := e) (ContinuousLinearMap.id ℝ (SpinorPair →L[ℝ] SpinorPair))
    (f := fun t y => N t y (M t y)) (h3.clm_apply h1) h2 h
  simp only [ContinuousLinearMap.id_apply] at h4 h5
  have h6 : (fun t y => f t y • pathQuadratic (direction he u y) (V t y) (V t y)) =
      fun t y => N t y (M t y) (V t y) := by
    funext t y
    rw [hM, hN, map_smul, smul_apply, quadraticBilin_apply]
  have h7 : pathDeriv e M t y h = pathDeriv e f t y h • V t y + f t y • pathDeriv e V t y h := by
    rw [hM]
    exact pathDeriv_bilin (.lsmul ℝ ℝ) (hf.mdifferentiableAt (by simp)) h2 h
  have h8 : N t y (M t y) (pathDeriv e V t y h) = N t y (V t y) (pathDeriv e M t y h) -
      pathDeriv e f t y h • N t y (V t y) (V t y) := by
    rw [h7, hM, map_smul, smul_apply, map_add, map_smul, map_smul, add_sub_cancel_left]
  have h9 (A B : SpinorPair) : ‖N t y A B‖ ≤ 2 * (‖A‖ * ‖B‖) := by
    rw [hN]
    exact norm_pathQuadratic_le_mul (hn1 y) A B
  have h10 : ‖pathDeriv e N t y h (M t y) (V t y)‖ ≤ 4 * C * ‖h‖ * ‖M t y‖ * ‖V t y‖ := by
    have h11 := norm_pathDeriv_le (e := e) (f := N) (t := t) (y := y) (C := C) (fun k => by
      rw [hN]; exact hC k t y) h
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h11 (norm_nonneg _)))
        (norm_nonneg _))
  rw [h6, h5, h4, add_apply, h8]
  have h11 := h9 (pathDeriv e M t y h) (V t y)
  have h12 := h9 (V t y) (pathDeriv e M t y h)
  have h13 : ‖pathDeriv e f t y h • N t y (V t y) (V t y)‖ ≤
      |pathDeriv e f t y h| * (2 * (‖V t y‖ * ‖V t y‖)) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h9 _ _) (abs_nonneg _)
  rw [show (fun t y => f t y • V t y) = M from hM.symm, show f t y • V t y = M t y by rw [hM]]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_sub_le _ _)).trans ?_)
  linarith

variable [MeasurableSpace Y] [BorelSpace Y] {v : ℝ → Y → Fin 3 → ℝ}
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)

include hv hvl hv1

omit [T2Space Y] hvl in
/-- The norms of the quadratic part. -/
private theorem IsSlowRegion.exists_pathMean_quadratic_le : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (K ρ δ R : ℝ)
    (Ω : Set (ℝ × Y)) (m : ℝ → Y → Fin 3 → ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (w f : ℝ → Y → ℝ)
    (V M M₁ Q : ℝ → Y → SpinorPair), 1 ≤ ρ → 0 ≤ δ →
      IsSlowRegion he u v m Ω K ρ A φ w → IsTestField Ω f →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ (fun p : ℝ × Y => V p.1 p.2) →
      (∀ t y, ‖V t y‖ ≤ δ * ρ) → M = (fun t y => f t y • V t y) →
      M₁ = (fun t y => slowPart (v t y) (m t y) (direction he u y) (M t y)) →
      Q = (fun t y => f t y • pathQuadratic (direction he u y) (V t y) (V t y)) →
      pathMean e M ≤ R → (∀ i, pathMean e (fun t y => pathDeriv e f t y (unit i) • V t y) ≤ R) →
      IsTestField Ω M ∧ IsTestField Ω Q ∧
        pathMean e (fun t y => slowValue (v t y) (m t y) (direction he u y) (Q t y)) ≤
          4 * δ * (ρ * pathMean e (M - M₁)) ∧ pathMean e Q ≤ 2 * δ * ρ * R ∧
        (∀ k, pathMean e (planeDeriv e v m Q k) ≤
          δ * ρ * (4 * pathMean e (planeDeriv e v m M k) + (8 * R + C₀ * R))) ∧
        pathMean e (fun t y => w t y • Q t y) ≤
          2 * δ * (ρ * pathMean e fun t y => w t y • M t y) := by
  obtain ⟨C₀, hC₀, h0⟩ := exists_norm_pathDeriv_quadratic_le (he := he) hu hu0
  refine ⟨C₀, hC₀, fun K ρ δ R Ω m A φ w f V M M₁ Q hρ hδ hr hf hV hVδ hM hM₁ hQ hMR hfR => ?_⟩
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hMt : IsTestField Ω M := by
    rw [hM]
    exact hf.bilin (ContinuousLinearMap.lsmul ℝ ℝ) hV
  have hQt : IsTestField Ω Q := by
    rw [hQ]
    exact hf.bilin (ContinuousLinearMap.lsmul ℝ ℝ)
      ((((contMDiff_quadraticBilin hn).comp contMDiff_snd).clm_apply hV).clm_apply hV)
  have hm := hr.contMDiff_plane
  have hsl := hr.isSlowAlong
  have hδρ : 0 ≤ δ * ρ := by positivity
  obtain ⟨hM₁t, -, -⟩ := hsl.isTestField_slowPart hu hu0 hv hv1 hm hMt hM₁
  have hM₂t : IsTestField Ω (M - M₁) := hMt.sub hM₁t
  have hQn1 (t : ℝ) (y : Y) : ‖Q t y‖ ≤ 2 * δ * ρ * ‖M t y‖ := by
    have k1 := norm_pathQuadratic_le_mul (hn1 y) (V t y) (V t y)
    have k2 := mul_le_mul_of_nonneg_right (hVδ t y) (norm_nonneg (M t y))
    rw [hM, norm_smul] at k2
    rw [hQ, hM, norm_smul, norm_smul]
    nlinarith [mul_le_mul_of_nonneg_left k1 (norm_nonneg (f t y))]
  have j1 : pathMean e (fun t y => slowValue (v t y) (m t y) (direction he u y) (Q t y)) ≤
      4 * δ * (ρ * pathMean e (M - M₁)) := by
    rw [show 4 * δ * (ρ * pathMean e (M - M₁)) = 4 * (δ * ρ) * pathMean e (M - M₁) by ring]
    refine pathMean_le_mul he (by positivity) hM₂t fun t y => ?_
    by_cases hp : (t, y) ∈ Ω
    · have k1 := norm_smul_slowValue_pathQuadratic_le (hv1 t y) (hsl.dotProduct_plane t y hp).le
        (hn1 y) (V t y) (V t y) (c := 1) ⟨zero_le_one, le_rfl⟩
      rw [one_smul, one_smul] at k1
      have k2 : ‖(M - M₁) t y‖ = ‖f t y‖ *
          ‖V t y - slowPart (v t y) (m t y) (direction he u y) (V t y)‖ := by
        rw [← norm_smul, smul_sub, ← (isLinearMap_slowPart _ _ _).map_smul]
        rw [Pi.sub_apply, Pi.sub_apply, hM₁, hM]
      rw [hQ, (isLinearMap_slowValue _ _ _).map_smul, norm_smul, k2]
      have k3 := mul_le_mul_of_nonneg_left k1 (norm_nonneg (f t y))
      have k4 := mul_le_mul_of_nonneg_right (hVδ t y) (mul_nonneg (norm_nonneg (f t y)) (norm_nonneg
        (V t y - slowPart (v t y) (m t y) (direction he u y) (V t y))))
      linarith
    · rw [hQt.apply_eq_zero hp, (isLinearMap_slowValue _ _ _).map_zero, norm_zero]
      positivity
  have j2 : pathMean e Q ≤ 2 * δ * ρ * R :=
    (pathMean_le_mul he (by positivity) hMt hQn1).trans
      (mul_le_mul_of_nonneg_left hMR (by positivity))
  have j3 (k : Fin 4) :
      pathMean e (planeDeriv e v m Q k) ≤
        δ * ρ * (4 * pathMean e (planeDeriv e v m M k) + (8 * R + C₀ * R)) := by
    have k0 (i : Fin 4) : IsCompactPath fun t y => ‖pathDeriv e f t y (unit i) • V t y‖ := by
      have h := ((hf.pathDeriv he (unit i)).bilin (ContinuousLinearMap.lsmul ℝ ℝ) hV).isCompactPath
      exact h.of_eq_zero h.1.norm fun t y h => by rw [← norm_zero (E := SpinorPair), ← h]; rfl
    have k1 := IsCompactPath.sum Finset.univ fun i _ => k0 i
    have k2 : pathMean e (fun t y => ∑ i, ‖pathDeriv e f t y (unit i) • V t y‖) ≤ 4 * R := by
      refine (IsCompactPath.pathMean_sum_le he Finset.univ fun i _ => k0 i).trans
        ((Finset.sum_le_sum fun i _ => ?_).trans_eq (by simp : ∑ _ : Fin 4, R = 4 * R))
      refine Eq.trans_le ?_ (hfR i)
      simp only [pathMean, norm_norm]
    have k3 : IsCompactPath fun t y =>
        2 * ∑ i, ‖pathDeriv e f t y (unit i) • V t y‖ + C₀ * ‖M t y‖ :=
      (k1.of_eq_zero (continuous_const.mul k1.1) fun t y h => by rw [h, mul_zero]).add
        (hMt.isCompactPath.of_eq_zero (continuous_const.mul hMt.1.continuous.norm) fun t y h => by
          rw [h, norm_zero, mul_zero])
    have k4 := (k1.norm_le_add he hMt.isCompactPath zero_le_two hC₀ (h := fun t y =>
      2 * ∑ i, ‖pathDeriv e f t y (unit i) • V t y‖ + C₀ * ‖M t y‖) fun t y => by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_mul, Real.norm_two, norm_mul, Real.norm_of_nonneg hC₀, norm_norm]).1
    have k5 := ((hMt.planeDeriv he hv hm k).isCompactPath.norm_le_add he k3
      (mul_nonneg hδρ zero_le_four) hδρ (h := planeDeriv e v m Q k) fun t y => by
        by_cases hp : (t, y) ∈ Ω
        · obtain ⟨h, hh⟩ : ∃ h, h = betaPart (v t y) (m t y) (unit k) := ⟨_, rfl⟩
          have l1 : ‖h‖ ≤ 1 := by
            rw [hh]
            exact (norm_betaPart_le (hv1 t y) (hsl.dotProduct_plane t y hp) _).trans_eq
              (norm_unit k)
          have l2 := h0 f V hf.1 hV t y h
          have l3 : |pathDeriv e f t y h| * ‖V t y‖ ≤
              ∑ i, ‖pathDeriv e f t y (unit i) • V t y‖ := by
            rw [← Real.norm_eq_abs, ← norm_smul, pathDeriv_eq_sum, Finset.sum_smul]
            refine norm_sum_le_of_le _ fun i _ => ?_
            rw [smul_assoc, norm_smul]
            refine mul_le_of_le_one_left (norm_nonneg _) ((norm_inner_le_norm _ _).trans ?_)
            rwa [norm_unit, one_mul]
          have l7 : f t y • V t y = M t y := by rw [hM]
          rw [← hQ, ← hM, l7] at l2
          rw [planeDeriv, planeDeriv, ← hh]
          have l4 := mul_le_mul_of_nonneg_right l1 (mul_nonneg hC₀ (norm_nonneg (M t y)))
          have l5 : 0 ≤ 4 * ‖pathDeriv e M t y h‖ + 2 * (|pathDeriv e f t y h| * ‖V t y‖) +
              C₀ * ‖h‖ * ‖M t y‖ := by positivity
          have l6 := mul_le_mul_of_nonneg_right (hVδ t y) l5
          rw [Real.norm_of_nonneg (by positivity)]
          refine l2.trans (l6.trans ?_)
          rw [mul_assoc (δ * ρ), ← mul_add]
          exact mul_le_mul_of_nonneg_left (by linarith) hδρ
        · rw [(hQt.planeDeriv he hv hm k).apply_eq_zero hp, norm_zero]
          positivity).1
    refine k5.trans ?_
    rw [mul_add, mul_assoc (δ * ρ) 4]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (k4.trans ?_) hδρ)
    have := mul_le_mul_of_nonneg_left hMR hC₀
    linarith
  have j4 : pathMean e (fun t y => w t y • Q t y) ≤
      2 * δ * (ρ * pathMean e fun t y => w t y • M t y) := by
    rw [← mul_assoc]
    refine pathMean_le_mul he (by positivity) (hMt.bilin (ContinuousLinearMap.lsmul ℝ ℝ).flip
      hr.contMDiff_weight) fun t y => ?_
    change ‖w t y • Q t y‖ ≤ 2 * δ * ρ * ‖w t y • M t y‖
    rw [norm_smul, norm_smul]
    linarith [mul_le_mul_of_nonneg_left (hQn1 t y) (norm_nonneg (w t y))]
  exact ⟨hMt, hQt, j1, j2, j3, j4⟩

/-- **The quadratic part** on a region with slow directions. -/
theorem IsSlowRegion.exists_quadratic_le : ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧ ∀ (K ρ δ R : ℝ)
    (Ω : Set (ℝ × Y)) (m : ℝ → Y → Fin 3 → ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (w f : ℝ → Y → ℝ)
    (V M M₁ Q : ℝ → Y → SpinorPair), 1 ≤ K → 1 ≤ ρ → 0 ≤ δ → C * K ^ N * δ ≤ 1 →
      IsSlowRegion he u v m Ω K ρ A φ w → IsTestField Ω f →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ (fun p : ℝ × Y => V p.1 p.2) →
      (∀ t y, ‖V t y‖ ≤ δ * ρ) → M = (fun t y => f t y • V t y) →
      M₁ = (fun t y => slowPart (v t y) (m t y) (direction he u y) (M t y)) →
      Q = (fun t y => f t y • pathQuadratic (direction he u y) (V t y) (V t y)) →
      pathMean e M ≤ R → (∀ i, pathMean e (fun t y => pathDeriv e f t y (unit i) • V t y) ≤ R) →
      pathMean e (fun t y => pathHessian he u 1 A φ M t y + Q t y) ≤ R →
      pathMean e (fun t y => slowValue (v t y) (m t y) (direction he u y) (Q t y)) ≤
          C * K ^ N * δ * R ∧ pathMean e Q ≤ 2 * δ * ρ * R ∧
        pathFour e (M - M₁) ≤ C * K ^ N * R ∧ pathFour e M ≤ C * K ^ N * (√ρ * R) ∧
          pathFour e (fun t y => w t y • M t y) ≤ C * K ^ N * R := by
  obtain ⟨C₀, hC₀, h0⟩ := IsSlowRegion.exists_pathMean_quadratic_le (he := he) hu hu0 hv hv1
  obtain ⟨C₁, N, h1⟩ := IsSlowRegion.exists_nearlyFast_le (he := he) hu hu0 hv hvl hv1
  obtain ⟨C₃, h3⟩ := exists_pathFour_le he SpinorPair
  refine ⟨(44 * |C₁| + 68 + 8 * C₀) * (1 + |C₃|), N, ?_, fun K ρ δ R Ω m A φ w f V M M₁ Q hK hρ hδ
    hKδ hr hf hV hVδ hM hM₁ hQ hMR hfR hLR => ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (by linarith [abs_nonneg C₁]) (by simp)
  obtain ⟨hMt, hQt, j1, j2, j3, j4⟩ :=
    h0 K ρ δ R Ω m A φ w f V M M₁ Q hρ hδ hr hf hV hVδ hM hM₁ hQ hMR hfR
  have hρ0 : 0 < ρ := by linarith
  have hR : 0 ≤ R := (pathMean_nonneg _).trans hMR
  have hMR0 := pathMean_nonneg (e := e) M
  obtain ⟨s, hs⟩ : ∃ s, s = pathMean e fun t y =>
    slowValue (v t y) (m t y) (direction he u y) (Q t y) := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = pathMean e Q := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin 4 → ℝ, d = fun k => pathMean e (planeDeriv e v m Q k) := ⟨_, rfl⟩
  obtain ⟨o, ho⟩ : ∃ o, o = pathMean e fun t y => w t y • Q t y := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs ▸ pathMean_nonneg _
  have hl0 : 0 ≤ l := hl ▸ pathMean_nonneg _
  have hd0 (k : Fin 4) : 0 ≤ d k := by rw [hd]; exact pathMean_nonneg _
  have ho0 : 0 ≤ o := ho ▸ pathMean_nonneg _
  have hd1 := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hd0 k
  obtain ⟨T, hT⟩ : ∃ T, T = s + ρ⁻¹ * l + ρ⁻¹ * ∑ k, d k + o := ⟨_, rfl⟩
  have hl1 : 0 ≤ ρ⁻¹ * l := by positivity
  have hd2 : 0 ≤ ρ⁻¹ * ∑ k, d k := by positivity
  have hneg (k : Fin 4) : pathMean e (planeDeriv e v m (fun t y => -Q t y) k) = d k := by
    have i1 (t : ℝ) (y : Y) : planeDeriv e v m (fun t y => -Q t y) k t y =
        -planeDeriv e v m Q k t y := by
      have i2 := pathDeriv_comp (e := e) (g := ⇑(-ContinuousLinearMap.id ℝ SpinorPair))
        (hQt.1.mdifferentiableAt (x := (t, y)) (by simp)) (ContinuousLinearMap.differentiableAt _)
        (betaPart (v t y) (m t y) (unit k))
      rw [ContinuousLinearMap.fderiv] at i2
      exact i2
    simp only [hd, pathMean, i1, norm_neg]
  have hQn : IsTestField Ω fun t y => -Q t y := by
    simpa using hQt.bilin (ContinuousLinearMap.lsmul ℝ ℝ).flip (g := fun _ _ => (-1 : ℝ))
      contMDiff_const
  have hRT : 0 ≤ R + T := by linarith
  obtain ⟨i1, i2, i3, i4, i5⟩ := h1 K ρ (R + T) Ω m A φ w M M₁ (fun t y => -Q t y) hK hρ hr hMt
    hQn hM₁ (by linarith) (by
      refine Eq.trans_le ?_ (hLR.trans (by linarith))
      simp only [pathMean, Pi.sub_apply, sub_neg_eq_add]) (by
      have j1 (t : ℝ) (y : Y) : ‖slowValue (v t y) (m t y) (direction he u y) (-Q t y)‖ =
          ‖slowValue (v t y) (m t y) (direction he u y) (Q t y)‖ := by
        rw [(isLinearMap_slowValue _ _ _).map_neg, norm_neg]
      simp only [pathMean, j1] at hs ⊢
      linarith) (by
      rw [← inv_mul_le_iff₀ hρ0]
      simp only [pathMean, norm_neg] at hl ⊢
      rw [← hl]
      linarith) (fun k => by
      rw [hneg, ← inv_mul_le_iff₀ hρ0]
      have := mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := d) (fun k _ => hd0 k)
        (Finset.mem_univ k)) (inv_nonneg.2 hρ0.le)
      linarith) (by
      simp only [pathMean, smul_neg, norm_neg] at ho ⊢
      linarith)
  obtain ⟨P, hP⟩ : ∃ P, P = |C₁| * K ^ N := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 44 * |C₁| + 68 + 8 * C₀ := ⟨_, rfl⟩
  rw [← hZ] at hKδ ⊢
  have hKN : 1 ≤ K ^ N := one_le_pow₀ hK
  have hCP {x z : ℝ} (hz : 0 ≤ z) (hx : x ≤ C₁ * K ^ N * z) : x ≤ P * z :=
    hx.trans (mul_le_mul_of_nonneg_right (by rw [hP]; gcongr; exact le_abs_self _) hz)
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have hZ0 : 0 ≤ Z := by rw [hZ]; positivity
  have hZK : 44 * P + 68 + 8 * C₀ ≤ Z * K ^ N := by
    rw [hP, hZ]
    have := mul_le_mul_of_nonneg_left hKN (by positivity : 0 ≤ 68 + 8 * C₀)
    linarith
  have hZδ : (44 * P + 68 + 8 * C₀) * δ ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right hZK hδ).trans (le_trans ?_ hKδ)
    gcongr
    exact le_mul_of_one_le_right hZ0 (by linarith [abs_nonneg C₃])
  have q1 := hCP hRT i1
  have q2 := hCP hRT i2
  have q3 := pathMeanOne_nonneg (e := e) fun t y => w t y • M t y
  rw [← hs] at j1
  rw [← hl] at j2
  rw [← ho] at j4
  have hTR : T ≤ R := by
    refine le_of_small_bounds hρ0 hδ hR hC₀ hT (by linarith) hZδ
      (j1.trans (mul_le_mul_of_nonneg_left q1 (by positivity))) j2
      ((Finset.sum_le_sum fun k _ => ?_).trans_eq (by simp : ∑ _ : Fin 4, δ * ρ *
        (4 * (P * (R + T)) + (8 * R + C₀ * R)) = _))
      (j4.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
    rw [hd]
    exact (j3 k).trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (hCP hRT (i3 k)) zero_le_four) le_rfl)
        (by positivity))
  have hRT2 : R + T ≤ 2 * R := by linarith
  have q4 : P ≤ Z * K ^ N := by linarith
  have q5 : Z * K ^ N ≤ Z * (1 + |C₃|) * K ^ N := by
    rw [mul_right_comm]
    exact le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg C₃])
  have q6 : 0 ≤ Z * (1 + |C₃|) * K ^ N := by positivity
  have q7 : 8 * P ≤ Z * (1 + |C₃|) * K ^ N := by linarith
  have q8 {x z : ℝ} (hz : 0 ≤ z) (hx : x ≤ P * (2 * z)) : x ≤ Z * (1 + |C₃|) * K ^ N * z := by
    refine hx.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hz
  refine ⟨?_, hl ▸ j2, ?_, ?_, ?_⟩
  · rw [← hs]
    refine j1.trans ((mul_le_mul_of_nonneg_left (q1.trans (mul_le_mul_of_nonneg_left hRT2 hP0))
      (by positivity)).trans ?_)
    have := mul_le_mul_of_nonneg_right q7 (mul_nonneg hδ hR)
    linarith
  · exact q8 hR ((hCP hRT i4).trans (mul_le_mul_of_nonneg_left hRT2 hP0))
  · refine q8 (by positivity) ((hCP (by positivity) i5).trans (mul_le_mul_of_nonneg_left ?_ hP0))
    have := mul_le_mul_of_nonneg_left hRT2 (Real.sqrt_nonneg ρ)
    linarith
  · have hwM : IsTestField Ω fun t y => w t y • M t y :=
      hMt.bilin (ContinuousLinearMap.lsmul ℝ ℝ).flip hr.contMDiff_weight
    have l1 : pathMeanOne e (fun t y => w t y • M t y) ≤ P * (2 * R) :=
      ((le_add_of_nonneg_left (mul_nonneg hρ0.le (pathMean_nonneg _))).trans q2).trans
        (mul_le_mul_of_nonneg_left hRT2 hP0)
    have l2 : C₃ * pathMeanOne e (fun t y => w t y • M t y) ≤ |C₃| * (P * (2 * R)) :=
      mul_le_mul (le_abs_self _) l1 q3 (abs_nonneg _)
    refine (h3 _ ⟨hwM.1, hwM.2.1, Set.subset_univ _⟩).trans (l2.trans ?_)
    have l3 : |C₃| * (2 * P) ≤ (1 + |C₃|) * (Z * K ^ N) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have l4 := mul_le_mul_of_nonneg_right l3 hR
    linarith

end SeibergWitten.VortexSurface
