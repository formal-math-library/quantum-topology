/-
Products with the quadratic part of the Seiberg-Witten equations near vortices along a surface.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingLine
import Canon.Lemmas.SeibergWitten.VortexSurface.QuadraticGauge
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowCover

/-!
# The quadratic part of the equations near vortices

Near vortices along a surface we estimate a variation `V` by the value of the Seiberg-Witten
equations at it, also when `V` is only smaller than the spinor by a constant factor `δ`. The
quadratic part at `V` is small with this factor in products.

## Main results

* `SeibergWitten.VortexSurface.pathFour_sub_slowPart_le`: fast parts for other planes.
* `SeibergWitten.VortexSurface.IsSlowPiece.exists_hasLocalSquares`: the estimate on one region.
* `SeibergWitten.VortexSurface.exists_hasSmallSquares`: the estimate.
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)

include he

omit [T2Space Y] in
/-- The fast part for other planes, which are close where the weight is small. -/
theorem pathFour_sub_slowPart_le {v m n : ℝ → Y → Fin 3 → ℝ} {k : Y → Fin 3 → ℝ} {K ρ : ℝ}
    {w : ℝ → Y → ℝ} {M : ℝ → Y → SpinorPair} (hK : 0 ≤ K) (hρ : 0 < ρ)
    (hv : Continuous fun p : ℝ × Y => v p.1 p.2) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
    (hm : Continuous fun p : ℝ × Y => m p.1 p.2) (hk : Continuous k)
    (hw : Continuous fun p : ℝ × Y => w p.1 p.2) (hM : IsCompactPath M)
    (hmn : ∀ t y, M t y ≠ 0 → ‖n t y - m t y‖ ≤ K * (|w t y| + ρ⁻¹)) :
    pathFour e (fun t y => M t y - slowPart (v t y) (n t y) (k y) (M t y)) ≤
      pathFour e (fun t y => M t y - slowPart (v t y) (m t y) (k y) (M t y)) +
        K * (pathFour e (fun t y => w t y • M t y) + ρ⁻¹ * pathFour e M) := by
  have hρ0 := inv_nonneg.2 hρ.le
  have hwM : IsCompactPath fun t y => w t y • M t y :=
    hM.of_eq_zero (hw.smul hM.1) fun t y h => by rw [h, smul_zero]
  have h1 : IsCompactPath fun t y => ‖w t y • M t y‖ + ρ⁻¹ * ‖M t y‖ :=
    hM.of_eq_zero (hwM.1.norm.add (continuous_const.mul hM.1.norm)) fun t y h => by simp [h]
  have h2 := ((hM.sub (hM.slowPart hv hm hk).1).norm_le_add he h1 zero_le_one hK (h := fun t y =>
    M t y - slowPart (v t y) (n t y) (k y) (M t y)) fun t y => by
      refine (norm_sub_le_norm_sub_add_norm_sub _ (slowPart (v t y) (m t y) (k y) (M t y)) _).trans
        (add_le_add (one_mul _).ge ?_)
      rw [norm_sub_rev]
      refine (norm_slowPart_sub_le (hv1 t y) _ _).trans ?_
      rcases eq_or_ne (M t y) 0 with hy | hy
      · simp [hy]
      · rw [Real.norm_of_nonneg (by positivity), norm_smul, Real.norm_eq_abs, ← add_mul,
          ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hmn t y hy) (norm_nonneg _)).2
  have h3 := (hwM.norm_le_add he hM zero_le_one hρ0 (h := fun t y =>
    ‖w t y • M t y‖ + ρ⁻¹ * ‖M t y‖) fun t y => by
      rw [Real.norm_of_nonneg (by positivity), one_mul]).2
  rw [one_mul] at h2 h3
  exact h2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h3 hK))

omit he in
/-- The constants in the estimate for one region. -/
private theorem le_of_piece_bounds {C₁ C₂ K δ R a P : ℝ} {N₁ N₂ : ℕ} (hC₁ : 1 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hK : 1 ≤ K) (hδ : 0 ≤ δ) (hR : 0 ≤ R) (ha : 0 ≤ a)
    (hP : P = 77 * (C₁ + 2 * C₂) * K ^ (N₁ + N₂ + 2)) :
    C₁ * K ^ N₁ ≤ P ∧ C₁ * K ^ N₁ * (11 * K * R) ≤ P * R ∧
      C₁ * K ^ N₁ * (11 * K * R) + K * (C₁ * K ^ N₁ * (11 * K * R) + C₁ * K ^ N₁ * (11 * K * R)) ≤
        P * R ∧
      (C₁ * K ^ N₁ * δ * (11 * K * R) + 2 * δ * (11 * K * R) * (C₂ * K ^ N₂)) * (7 * K * a) ≤
        P * δ * R * a := by
  have hK0 : 0 ≤ K := by linarith
  have h0 (i : ℕ) (hi : i ≤ 2) : K ^ (N₁ + i) ≤ K ^ (N₁ + N₂ + 2) := pow_le_pow_right₀ hK (by omega)
  have h1 : K ^ (N₂ + 2) ≤ K ^ (N₁ + N₂ + 2) := pow_le_pow_right₀ hK (by omega)
  have h2 (i : ℕ) (hi : i ≤ 2) : 77 * C₁ * K ^ (N₁ + i) ≤ P := by
    rw [hP]
    exact mul_le_mul (by linarith) (h0 i hi) (by positivity) (by positivity)
  have h3 (i : ℕ) : 0 ≤ C₁ * K ^ (N₁ + i) := by positivity
  have h4 := h2 0 (by omega)
  have h5 := h2 1 (by omega)
  have h6 := h2 2 le_rfl
  have h7 := h3 0
  have h8 := h3 1
  have h9 := h3 2
  rw [add_zero] at h4 h7
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · rw [show C₁ * K ^ N₁ * (11 * K * R) = 11 * (C₁ * K ^ (N₁ + 1)) * R by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) hR
  · rw [show C₁ * K ^ N₁ * (11 * K * R) + K * (C₁ * K ^ N₁ * (11 * K * R) +
      C₁ * K ^ N₁ * (11 * K * R)) =
        (11 * (C₁ * K ^ (N₁ + 1)) + 22 * (C₁ * K ^ (N₁ + 2))) * R by ring]
    refine mul_le_mul_of_nonneg_right ?_ hR
    have h10 : C₁ * K ^ (N₁ + 1) ≤ C₁ * K ^ (N₁ + 2) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK (by omega)) (by linarith)
    linarith
  · rw [show (C₁ * K ^ N₁ * δ * (11 * K * R) + 2 * δ * (11 * K * R) * (C₂ * K ^ N₂)) * (7 * K * a) =
      77 * (C₁ * K ^ (N₁ + 2) + 2 * C₂ * K ^ (N₂ + 2)) * δ * R * a by ring]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hδ)
      hR) ha
    rw [hP]
    linarith [mul_le_mul_of_nonneg_left (h0 2 le_rfl) (by linarith : 0 ≤ C₁),
      mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * C₂)]

variable {he} {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {v : ℝ → Y → Fin 3 → ℝ}
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)

include hu hu0 hv hvl hv1

/-- **The quadratic part on one region.** -/
theorem IsSlowPiece.exists_hasLocalSquares : ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧
    ∀ (n : ℝ → Y → Fin 3 → ℝ) (K ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (χ : ℝ → Y → ℝ), 1 ≤ K → 1 ≤ ρ →
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
    IsSlowPiece he u v n K ρ A φ χ → (∀ t y, |χ t y| ≤ 1) →
      HasLocalSquares he u v n (C * K ^ N) (C * K ^ N * √ρ) (C * K ^ N) 1 (fun _ _ => 1) χ
        (fun _ _ => ρ) A φ := by
  obtain ⟨C₁, N₁, hC₁, h1⟩ := IsSlowRegion.exists_quadratic_le (he := he) hu hu0 hv hvl hv1
  obtain ⟨C₂, N₂, h2⟩ := IsSlowRegion.exists_hasSlowEstimates (he := he) hu hu0 hv hvl hv1
  refine ⟨77 * (C₁ + 2 * |C₂|), N₁ + N₂ + 2, by linarith [abs_nonneg C₂], fun n K ρ A φ χ hK hρ hA
    hφ hχ hχ1 b V δ R hb hb0 hV hδ hKδ hVδ hR1 hR2 hR3 => ?_⟩
  simp only [fastVariation, one_smul, one_mul, mul_assoc _ (√ρ), mul_assoc (χ _ _ ^ 2)] at hR1 ⊢
  obtain ⟨θ, w, Ω, m, A', φ', hχs, hθ, hχΩ, hχK, hm, h3⟩ := hχ
  have hR : 0 ≤ R := (meanOn_nonneg _).trans hR1
  obtain ⟨P, hP⟩ : ∃ P, P = 77 * (C₁ + 2 * |C₂|) * K ^ (N₁ + N₂ + 2) := ⟨_, rfl⟩
  have h4 (a : ℝ) (ha : 0 ≤ a) := le_of_piece_bounds hC₁ (abs_nonneg C₂) hK hδ hR ha hP
  rw [← hP] at hKδ ⊢
  have hρ0 : 0 < ρ := by linarith
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨V', hV'⟩ : ∃ V', V' = turnVariation he u θ V := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℝ → Y → ℝ, f = fun t y => χ t y * b t := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = fun t y => f t y • V' t y := ⟨_, rfl⟩
  obtain ⟨M₁, hM₁⟩ : ∃ M₁ : ℝ → Y → SpinorPair, M₁ = fun t y =>
    slowPart (v t y) (m t y) (direction he u y) (M t y) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ → Y → SpinorPair, Q = fun t y =>
    f t y • pathQuadratic (direction he u y) (V' t y) (V' t y) := ⟨_, rfl⟩
  have hVs := contMDiff_turnVariation (he := he) hu0 hu hθ hV
  rw [← hV'] at hVs
  have hVn (t : ℝ) (y : Y) : ‖V' t y‖ = ‖V t y‖ := by rw [hV', norm_turnVariation hu0]
  obtain ⟨h5, h6, h7, h8⟩ := pathMean_cutoff_le (he := he) hu hu0 hK hA hφ hm.contMDiff_form
    hm.contMDiff_spinor hχs hχ1 hχK hχΩ hθ hb hb0 hV
    (fun t y hp => ⟨(h3 t y hp).1, (h3 t y hp).2.1⟩) hf hV'
    (mul_le_mul_of_nonneg_left hR1 (by linarith)) (hR2.trans (le_mul_of_one_le_left hR hK))
    (hR3.trans (le_mul_of_one_le_left hR hK))
  rw [← hM] at h6
  rw [← mul_assoc] at h6 h7 h8
  have hKR : 0 ≤ 11 * K * R := by positivity
  obtain ⟨i1, i2, i3, i4, i5⟩ := h1 K ρ δ (11 * K * R) Ω m A' φ' w f V' M M₁ Q hK hρ hδ
    ((mul_le_mul_of_nonneg_right (h4 0 le_rfl).1 hδ).trans hKδ) hm h5 hVs
    (fun t y => (hVn t y).trans_le (hVδ t y)) hM hM₁ hQ h6 h7 (by rw [hM, hQ]; exact h8)
  have hMt : IsTestField Ω M := by
    rw [hM]
    exact h5.bilin (ContinuousLinearMap.lsmul ℝ ℝ) hVs
  have hQt : IsTestField Ω Q := by
    rw [hQ]
    exact h5.bilin (ContinuousLinearMap.lsmul ℝ ℝ)
      ((((contMDiff_quadraticBilin hn).comp contMDiff_snd).clm_apply hVs).clm_apply hVs)
  have hρ1 : ρ⁻¹ * (√ρ * (11 * K * R)) ≤ 11 * K * R := by
    rw [inv_mul_le_iff₀ hρ0]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 ⟨hρ0.le, by nlinarith⟩) hKR
  have hC₁0 : 0 ≤ C₁ * K ^ N₁ := by positivity
  refine ⟨?_, ?_, fun U hU => ?_⟩
  · refine ((hMt.isCompactPath.pathFour_le_mul he zero_le_one fun t y => ?_).trans_eq
      (one_mul _)).trans (i4.trans ?_)
    · rw [one_mul, hM, norm_smul, norm_smul, hVn, hf]
    · have h9 := mul_le_mul_of_nonneg_left (h4 0 le_rfl).2.1 (Real.sqrt_nonneg ρ)
      linarith
  · have h9 := pathFour_sub_slowPart_le he (n := n) (K := K) (by linarith) hρ0 hv.continuous hv1
      hm.contMDiff_plane.continuous hn.continuous hm.contMDiff_weight.continuous hMt.isCompactPath
      fun t y hy => (h3 t y (by_contra fun hp => hy (hMt.apply_eq_zero hp))).2.2
    have h10 (t : ℝ) (y : Y) : ‖M t y - slowPart (v t y) (n t y) (direction he u y) (M t y)‖ =
        ‖(χ t y * b t) • (V t y - slowPart (v t y) (n t y) (direction he u y) (V t y))‖ := by
      have h11 : M t y - slowPart (v t y) (n t y) (direction he u y) (M t y) = f t y •
          turnVariation he u θ (fun t y =>
            V t y - slowPart (v t y) (n t y) (direction he u y) (V t y)) t y := by
        rw [hM, (isLinearMap_slowPart _ _ _).map_smul, ← smul_sub, hV',
          (slowPart_turnVariation _ _ _ _ _).1, ← turnVariation_sub]
        rfl
      rw [h11, norm_smul, norm_turnVariation hu0, norm_smul, hf]
    have h11 : pathFour e (fun t y => (χ t y * b t) • (V t y -
        slowPart (v t y) (n t y) (direction he u y) (V t y))) =
          pathFour e fun t y => M t y - slowPart (v t y) (n t y) (direction he u y) (M t y) := by
      simp only [pathFour, windowFour, h10]
    have h12 : (fun t y => M t y - slowPart (v t y) (m t y) (direction he u y) (M t y)) =
        M - M₁ := by
      rw [hM₁]
      rfl
    rw [h11]
    rw [h12] at h9
    refine h9.trans (le_trans (add_le_add i3 (mul_le_mul_of_nonneg_left (add_le_add i5 ?_)
      (by linarith))) (h4 0 le_rfl).2.2.1)
    have h13 := mul_le_mul_of_nonneg_left i4 (inv_nonneg.2 hρ0.le)
    have h14 := mul_le_mul_of_nonneg_left hρ1 hC₁0
    linarith
  · obtain ⟨Z, hZ⟩ : ∃ Z : ℝ → Y → SpinorPair, Z = fun t y => χ t y • turnVariation he u θ U t y :=
      ⟨_, rfl⟩
    obtain ⟨j1, j2, j3⟩ := pathMean_pathHessian_cutoff_le (he := he) hu hu0 hK hA hφ
      hm.contMDiff_form hm.contMDiff_spinor hχs hχ1 hχK hχΩ hθ
      (fun t y hp => ⟨(h3 t y hp).1, (h3 t y hp).2.1⟩) hU hZ
    obtain ⟨T, hT⟩ : ∃ T, T = tsupport fun p : ℝ × Y => χ p.1 p.2 := ⟨_, rfl⟩
    rw [← hT] at j2 j3 ⊢
    obtain ⟨a, ha⟩ : ∃ a, a = meanOn e T U + meanOn e T (pathHessian he u (-1) A φ U) := ⟨_, rfl⟩
    have hU0 := meanOn_nonneg (e := e) (T := T) U
    have hU1 := meanOn_nonneg (e := e) (T := T) (pathHessian he u (-1) A φ U)
    have ha0 : 0 ≤ a := by linarith
    have hKa := mul_le_mul_of_nonneg_right hK ha0
    have hKU := mul_le_mul_of_nonneg_right hK hU1
    have hKU' := mul_le_mul_of_nonneg_right hK hU0
    have h9 : 0 ≤ |C₂| * K ^ N₂ := by positivity
    have h10 := abs_integral_quadratic_le (he := he) (Ω := Ω) (m := m) (Q := Q) (Z := Z)
      (N := 7 * K * a) hu hu0 (b := b) (χ := χ) (θ := θ) (V := V) h9 hρ0 hv hm.contMDiff_plane
      (by rw [hQ, hf, hV']) hQt hZ j1 ((h2 K ρ Ω m A' φ' w hK hρ hm).mono
        (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) hρ0.le)
      (by rw [ha] at hKa ⊢; linarith) (by rw [ha] at hKa ⊢; linarith)
    refine h10.trans ?_
    rw [← ha]
    refine le_trans (mul_le_mul_of_nonneg_right (add_le_add i1 ?_) (by positivity)) (h4 a ha0).2.2.2
    rw [div_le_iff₀ hρ0]
    have h11 := mul_le_mul_of_nonneg_right i2 h9
    linarith

/-- **The quadratic part of the equations** near vortices along a surface is small in the dual
norm. -/
theorem exists_hasSmallSquares : ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧ ∀ {ι : Type*} [Fintype ι]
    (n : ℝ → Y → Fin 3 → ℝ) (K τ ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (χ : ι → ℝ → Y → ℝ), 1 ≤ K → 1 ≤ ρ →
    C * K ^ N ≤ ρ ^ τ → Continuous (fun p : ℝ × Y => n p.1 p.2) →
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
    Fintype.card ι ≤ K → (∀ t y, ∑ i, χ i t y ^ 2 = 1) →
    (∀ i, IsSlowPiece he u v n K ρ A φ (χ i)) →
      HasSmallSquares he u v n (C * K ^ N) τ ρ (fun _ _ => 1) (fun _ _ => ρ) A φ := by
  obtain ⟨C, N, hC, h⟩ := IsSlowPiece.exists_hasLocalSquares (he := he) hu hu0 hv hvl hv1
  refine ⟨C, N + 1, hC, fun {ι} _ n K τ ρ A φ χ hK hρ hρK hn hA hφ hι hχ hp b V δ R hb hb0 hV hδ hKδ
    hVδ hR1 hR2 hR3 => ?_⟩
  have hR : 0 ≤ R := (pathMean_nonneg _).trans hR1
  have hk := contMDiff_direction he u hu hu0
  have hχ1 (i : ι) (t : ℝ) (y : Y) : |χ i t y| ≤ 1 := by
    refine abs_le_one_iff_mul_self_le_one.2 ?_
    rw [← sq, ← hχ t y]
    exact Finset.single_le_sum (fun i _ => sq_nonneg (χ i t y)) (Finset.mem_univ i)
  have hχs (i : ι) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => χ i p.1 p.2 := by
    obtain ⟨-, -, -, -, -, -, h7, -⟩ := hp i
    exact h7
  have hKN : C * K ^ N * δ ≤ 1 := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hK N.le_succ) (by linarith)) hδ).trans hKδ
  have hG := (contMDiff_pathHessian (he := he) hu hu0 hA hφ hV 1).continuous.add
    ((((contMDiff_quadraticBilin hk).comp contMDiff_snd).clm_apply hV).clm_apply hV).continuous
  have h1 (i : ι) := h n K ρ A φ (χ i) hK hρ hA hφ (hp i) (hχ1 i) b V δ R hb hb0 hV hδ hKN hVδ
    (((hb0.isCompactPath_smul hb.continuous hV.continuous).meanOn_le_pathMean he).trans
      (hR1.trans_eq (one_mul R).symm))
    (((hb0.deriv.isCompactPath_smul (hb.continuous_deriv (by simp))
      hV.continuous).meanOn_le_pathMean he).trans hR2)
    (((hb0.isCompactPath_smul hb.continuous hG).meanOn_le_pathMean he).trans hR3)
  have hC0 : 0 ≤ C * K ^ N := by positivity
  have hbY {F : ℝ × Y → SpinorPair} (hF : Continuous F) {g : ℝ × Y → ℝ} (hg : Continuous g) :
      IsCompactPath fun t y => (g (t, y) * b t) • F (t, y) := by
    refine ⟨(hg.mul (hb.continuous.comp continuous_fst)).smul hF,
      HasCompactSupport.of_support_subset_isCompact (hb0.isCompact.prod isCompact_univ)
        fun p hp => ⟨subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_smul hp)), trivial⟩⟩
  -- sums over the regions
  have h2 {F : ℝ × Y → SpinorPair} (hF : Continuous F) {B : ℝ} (hB : 0 ≤ B)
      (hi : ∀ i, pathFour e (fun t y => (χ i t y * b t) • F (t, y)) ≤ B) :
      pathFour e (fun t y => b t • F (t, y)) ≤ K * B := by
    have i1 (i : ι) := hbY hF (g := fun p => χ i p.1 p.2 ^ 2) ((hχs i).continuous.pow 2)
    have i2 : (fun t y => b t • F (t, y)) =
        fun t y => ∑ i, (χ i t y ^ 2 * b t) • F (t, y) := by
      funext t y
      rw [← Finset.sum_smul, ← Finset.sum_mul, hχ, one_mul]
    rw [i2]
    refine (IsCompactPath.pathFour_sum_le he Finset.univ fun i _ => i1 i).trans
      (le_trans (b := ∑ _ : ι, B) (Finset.sum_le_sum fun i _ => ?_) ?_)
    · refine (((hbY hF (hχs i).continuous).pathFour_le_mul he zero_le_one fun t y => ?_).trans_eq
        (one_mul _)).trans (hi i)
      rw [one_mul, norm_smul, norm_smul, sq, mul_assoc, norm_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (hχ1 i t y))
        (norm_nonneg _)
    · simpa using mul_le_mul_of_nonneg_right hι hB
  refine ⟨?_, ?_, fun U hU => ?_⟩
  · have i1 := h2 (F := fun p => V p.1 p.2) hV.continuous (B := C * K ^ N * √ρ * R)
      (by positivity) fun i => (h1 i).1
    have i2 := mul_le_mul_of_nonneg_right hρK (by positivity : 0 ≤ √ρ * R)
    rw [pow_succ] at i2
    rw [Real.rpow_add (by linarith), ← Real.sqrt_eq_rpow]
    linarith
  · have i1 := h2 (F := fun p => V p.1 p.2 - slowPart (v p.1 p.2) (n p.1 p.2) (direction he u p.2)
      (V p.1 p.2)) (hV.continuous.sub (continuous_slowPart hv.continuous hn
        (hk.continuous.comp continuous_snd) hV.continuous)) (B := C * K ^ N * R) (by positivity)
      fun i => by simpa only [fastVariation, one_smul] using (h1 i).2.1
    have i2 := mul_le_mul_of_nonneg_right hρK hR
    rw [pow_succ] at i2
    simp only [fastVariation, one_smul]
    linarith
  · obtain ⟨a, ha⟩ : ∃ a, a = pathMean e U + pathMean e (pathHessian he u (-1) A φ U) := ⟨_, rfl⟩
    have ha0 : 0 ≤ a := ha ▸ add_nonneg (pathMean_nonneg _) (pathMean_nonneg _)
    obtain ⟨Q, hQ⟩ : ∃ Q : ℝ × Y → SpinorPair, Q = fun p =>
      pathQuadratic (direction he u p.2) (V p.1 p.2) (V p.1 p.2) := ⟨_, rfl⟩
    have hQc : Continuous Q := by
      rw [hQ]
      exact ((((contMDiff_quadraticBilin hk).comp contMDiff_snd).clm_apply hV).clm_apply
        hV).continuous
    have i1 (i : ι) : Integrable (fun p : ℝ × Y => χ i p.1 p.2 ^ 2 * (b p.1 * ⟪Q p, U p.1 p.2⟫))
        (volume.prod (frameVolume e)) := by
      refine ((hbY hQc (g := fun p => χ i p.1 p.2 ^ 2)
        ((hχs i).continuous.pow 2)).integrable_inner he hU.isCompactPath).congr
          (.of_forall fun p => ?_)
      simp only [real_inner_smul_left, mul_assoc]
    have i2 (p : ℝ × Y) : b p.1 * ⟪Q p, U p.1 p.2⟫ =
        ∑ i, χ i p.1 p.2 ^ 2 * (b p.1 * ⟪Q p, U p.1 p.2⟫) := by
      rw [← Finset.sum_mul, hχ, one_mul]
    have i3 (i : ι) := ((h1 i).2.2 U hU).trans (mul_le_mul_of_nonneg_left (c := a) (by
      rw [ha, one_mul]
      exact add_le_add (hU.isCompactPath.meanOn_le_pathMean he) ((hU.pathHessian (he := he) hu hu0
        hA hφ (-1)).isCompactPath.meanOn_le_pathMean he)) (by positivity))
    simp only [mul_assoc (χ _ _ _ ^ 2)] at i3
    rw [← ha]
    change |∫ p : ℝ × Y, b p.1 * ⟪(fun p : ℝ × Y => pathQuadratic (direction he u p.2) (V p.1 p.2)
      (V p.1 p.2)) p, U p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤ _
    rw [← hQ, integral_congr_ae (.of_forall i2), integral_finsetSum _ fun i _ => i1 i]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (b := ∑ _ : ι, C * K ^ N * δ * R * a)
      (Finset.sum_le_sum fun i _ => ?_) ?_)
    · rw [hQ]
      exact i3 i
    · have i4 := mul_le_mul_of_nonneg_right hι (by positivity : 0 ≤ C * K ^ N * δ * R * a)
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, pow_succ]
      linarith

end SeibergWitten.VortexSurface
