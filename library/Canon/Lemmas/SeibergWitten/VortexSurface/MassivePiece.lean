/-
Small variations where they have mass.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CutVariation
import Canon.Lemmas.SeibergWitten.VortexSurface.LocalEstimates
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowStability
import Canon.Lemmas.SeibergWitten.VortexSurface.Sobolev
import Canon.Lemmas.SeibergWitten.VortexSurface.ThinMeans
import Canon.Lemmas.SeibergWitten.ZeroLine.Pieces

/-!
# Pieces where variations have mass

Where the spinor is large and nearly parallel the linearised Seiberg-Witten equations have mass:
they bound a variation and its first derivatives with a large factor. There the estimates for slow
and fast parts and those for small variations hold with any unit fields.

## Main result

* `SeibergWitten.VortexSurface.exists_hasPieces_of_mass`: the estimates.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} (hu : ContMDiff (𝓡 3)
  ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)))
  (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- **Where variations have mass**, the estimates for small variations and those for slow and fast
parts hold with any unit fields. -/
theorem exists_hasPieces_of_mass (K : ℝ) : ∃ C : ℝ,
    ∀ {v m : ℝ → Y → Fin 3 → ℝ} {τ ρ : ℝ} {A φ : ℝ → Y → ℍ[ℝ]} {ξ Λ : ℝ → Y → ℝ} {Ω : Set (ℝ × Y)},
      1 ≤ ρ → 0 < τ → C ≤ ρ ^ τ → Continuous (fun p : ℝ × Y => v p.1 p.2) →
      Continuous (fun p : ℝ × Y => m p.1 p.2) →
      (∀ t y, v t y ⬝ᵥ v t y = 1 ∧ m t y ⬝ᵥ m t y ≤ 1) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => ξ p.1 p.2) →
      (∀ t y j, |ξ t y| ≤ 1 ∧ |pathDeriv e ξ t y (unit j)| ≤ K) →
      tsupport (fun p : ℝ × Y => ξ p.1 p.2) ⊆ Ω →
      (∀ t y, (t, y) ∈ Ω → ‖A t y‖ ≤ K * ρ ∧ ‖φ t y‖ ≤ K * ρ ∧ Λ t y ≤ K * ρ ∧ ρ ≤ K * Λ t y) →
      (∀ (s : ℝ) (U : ℝ → Y → SpinorPair), s = 1 ∨ s = -1 → IsTestField Ω U →
        ρ * pathMean e U ≤ K * (pathMean e U + pathMean e (pathHessian he u s A φ U))) →
        HasPieces he u v m C τ ρ ξ Λ A φ ∧ HasLocalEstimates he u v m Ω C ρ ρ A φ := by
  obtain ⟨C₁, h1⟩ := exists_pathMeanOne_le (he := he) hu hu0
  obtain ⟨C₂, h2⟩ := exists_pathFour_le he SpinorPair
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have := isFiniteMeasure_frameVolume he
  obtain ⟨k, hk⟩ : ∃ k, k = |K| + 1 := ⟨_, rfl⟩
  have hKk : K ≤ k := (le_abs_self K).trans (by linarith)
  have hk1 : 1 ≤ k := by linarith [abs_nonneg K]
  obtain ⟨P, hP⟩ : ∃ P, P = |C₂| * (|C₁| * (1 + k ^ 2)) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := hP ▸ by positivity
  obtain ⟨a, ha⟩ : ∃ a, a = (frameVolume e).real univ := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = 100 * (P + 1) ^ 2 * k ^ 4 + 2 * k * √a := ⟨_, rfl⟩
  have hC1 {x : ℝ} (i : ℕ) (hx : x ≤ (P + 1) ^ 2) (hi : i ≤ 4) : 100 * x * k ^ i ≤ C := by
    have k1 := mul_le_mul (mul_le_mul_of_nonneg_left hx (by norm_num : (0 : ℝ) ≤ 100))
      (pow_le_pow_right₀ hk1 hi) (by positivity) (by positivity)
    have k2 : 0 ≤ 2 * k * √a := by positivity
    linarith
  refine ⟨C, fun {v m τ ρ A φ ξ Λ Ω} hρ hτ hCρ hv hm hvm hA hφ hξ hξK hξΩ hΩ hmass => ?_⟩
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  -- the mass bounds all derivatives
  have hmass' {s : ℝ} (hs : s = 1 ∨ s = -1) {W : ℝ → Y → SpinorPair} (hW : IsTestField Ω W) :
      ρ * pathMean e W ≤ k * (pathMean e W + pathMean e (pathHessian he u s A φ W)) ∧
        pathFour e W ≤ P * (pathMean e W + pathMean e (pathHessian he u s A φ W)) := by
    have k0 : 0 ≤ pathMean e W + pathMean e (pathHessian he u s A φ W) :=
      add_nonneg (pathMean_nonneg _) (pathMean_nonneg _)
    have k1 := (hmass s W hs hW).trans (mul_le_mul_of_nonneg_right hKk k0)
    refine ⟨k1, ?_⟩
    have k2 := h1 (k * ρ) s Ω A φ W (one_le_mul_of_one_le_of_one_le hk1 hρ) hs hA hφ
      (fun t y hp => ⟨(hΩ t y hp).1.trans (mul_le_mul_of_nonneg_right hKk hρ0.le),
        (hΩ t y hp).2.1.trans (mul_le_mul_of_nonneg_right hKk hρ0.le)⟩) hW
    have k3 := h2 W ⟨hW.1, hW.2.1, subset_univ _⟩
    have k4 : pathMean e (pathHessian he u s A φ W) + k * ρ * pathMean e W ≤
        (1 + k ^ 2) * (pathMean e W + pathMean e (pathHessian he u s A φ W)) := by
      have l1 := mul_le_mul_of_nonneg_left k1 (by positivity : 0 ≤ k)
      have l2 := pathMean_nonneg (e := e) W
      linarith
    have k5 := pathMean_nonneg (e := e) W
    have k6 := pathMean_nonneg (e := e) (pathHessian he u s A φ W)
    rw [hP, mul_assoc, mul_assoc]
    refine (k3.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pathMeanOne_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (k2.trans ?_) (abs_nonneg _))
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left k4 (abs_nonneg _))
  -- fast parts are at most twice as large
  have hfast (s t : ℝ) (y : Y) (V : SpinorPair) :
      ‖V - slowHalf s (v t y) (m t y) (direction he u y) V‖ ≤ 2 * ‖V‖ := by
    have k1 := norm_slowHalf_le (hvm t y).1.le (hvm t y).2 (hn1 y).le s V
    linarith [norm_sub_le V (slowHalf s (v t y) (m t y) (direction he u y) V)]
  have hfast1 (t : ℝ) (y : Y) (V : SpinorPair) :
      ‖V - slowPart (v t y) (m t y) (direction he u y) V‖ ≤ 2 * ‖V‖ := by
    simpa [slowHalf] using hfast 1 t y V
  have hC2 : 100 * (P + 1) ^ 2 ≤ C := by simpa using hC1 0 le_rfl (by norm_num)
  have hC3 : 100 * k ^ 4 ≤ C := by simpa using hC1 (x := 1) 4 (by nlinarith) le_rfl
  have hC4 : 1 ≤ C := by nlinarith [one_le_pow₀ hk1 (n := 4)]
  have hΛ (t : ℝ) (y : Y) (hp : (t, y) ∈ Ω) : 0 ≤ Λ t y ∧ Λ t y ≤ k * ρ ∧ ρ ≤ k * Λ t y := by
    obtain ⟨l1, -, l2, l3⟩ := hΩ t y hp
    have l4 : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans l1) hρ0
    have l5 : 0 ≤ Λ t y := (pos_of_mul_pos_right (hρ0.trans_le l3) l4).le
    exact ⟨l5, l2.trans (mul_le_mul_of_nonneg_right hKk hρ0.le),
      l3.trans (mul_le_mul_of_nonneg_right hKk l5)⟩
  have hξ0 (t : ℝ) (y : Y) (h : (t, y) ∉ tsupport fun p : ℝ × Y => ξ p.1 p.2) : ξ t y = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => ξ p.1 p.2) h
  have hξk (t : ℝ) (y : Y) (j : Fin 4) : |ξ t y| ≤ 1 ∧ |pathDeriv e ξ t y (unit j)| ≤ k :=
    ⟨(hξK t y j).1, (hξK t y j).2.trans hKk⟩
  have hVk {V : ℝ → Y → SpinorPair} {δ : ℝ} (hδ : 0 ≤ δ) (hVδ : ∀ t y, ‖V t y‖ ≤ δ * Λ t y) (t : ℝ)
      (y : Y) : |ξ t y| * ‖V t y‖ ≤ |ξ t y| * (δ * k * ρ) := by
    by_cases hp : (t, y) ∈ tsupport fun p : ℝ × Y => ξ p.1 p.2
    · refine mul_le_mul_of_nonneg_left ((hVδ t y).trans ?_) (abs_nonneg _)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hΛ t y (hξΩ hp)).2.1 hδ
    · simp [hξ0 t y hp]
  -- products with cut-off functions
  have key {b : ℝ → ℝ} {V : ℝ → Y → SpinorPair} {δ R : ℝ} (hb : ContDiff ℝ ∞ b)
      (hb0 : HasCompactSupport b)
      (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2)
      (hδ : 0 ≤ δ) (hCδ : C * δ ≤ 1) (hVδ : ∀ t y, ‖V t y‖ ≤ δ * Λ t y)
      (hR1 : meanOn e (tsupport fun p : ℝ × Y => ξ p.1 p.2) (fun t y => b t • V t y) ≤ 1 * R)
      (hR2 : meanOn e (tsupport fun p : ℝ × Y => ξ p.1 p.2) (fun t y => deriv b t • V t y) ≤ R)
      (hR3 : meanOn e (tsupport fun p : ℝ × Y => ξ p.1 p.2) (fun t y => b t •
        (pathHessian he u 1 A φ V t y + pathQuadratic (direction he u y) (V t y) (V t y))) ≤ R) :
      IsCompactPath (fun t y => (ξ t y * b t) • V t y) ∧
        ρ * pathMean e (fun t y => (ξ t y * b t) • V t y) ≤ 24 * k ^ 2 * R ∧
        pathFour e (fun t y => (ξ t y * b t) • V t y) ≤ 24 * P * k * R := by
    rw [one_mul] at hR1
    have hR : 0 ≤ R := (meanOn_nonneg _).trans hR2
    have hR' : R ≤ k * R := le_mul_of_one_le_left hR hk1
    obtain ⟨i1, i2, -, i3⟩ := pathMean_cut_le (he := he) hu hu0 hk1 hA hφ hξ hξk hξΩ hb hb0 hV
      (mul_le_mul_of_nonneg_left hR1 (by positivity)) (hR2.trans hR') (hR3.trans hR')
    have hMt : IsTestField Ω fun t y => (ξ t y * b t) • V t y :=
      i1.bilin (ContinuousLinearMap.lsmul ℝ ℝ) hV
    have hQt : IsTestField Ω fun t y =>
        (ξ t y * b t) • pathQuadratic (direction he u y) (V t y) (V t y) :=
      i1.bilin (ContinuousLinearMap.lsmul ℝ ℝ)
        ((((contMDiff_quadraticBilin hn).comp contMDiff_snd).clm_apply hV).clm_apply hV)
    have i4 := (((hMt.pathHessian (he := he) hu hu0 hA hφ 1).isCompactPath.add
      hQt.isCompactPath).norm_le_add he hMt.isCompactPath zero_le_one
        (by positivity : 0 ≤ 2 * (δ * k * ρ))
          (h := pathHessian he u 1 A φ fun t y => (ξ t y * b t) • V t y) fun t y => by
        rw [one_mul]
        refine (norm_le_add_norm_add _ ((ξ t y * b t) •
          pathQuadratic (direction he u y) (V t y) (V t y))).trans (add_le_add le_rfl ?_)
        have l1 := mul_le_mul_of_nonneg_left (norm_pathQuadratic_le_mul (hn1 y) (V t y) (V t y))
          (norm_nonneg (ξ t y * b t))
        have l2 := mul_le_mul_of_nonneg_right (hVk hδ hVδ t y)
          (mul_nonneg (abs_nonneg (b t)) (norm_nonneg (V t y)))
        rw [norm_smul, norm_smul]
        simp only [norm_mul, Real.norm_eq_abs] at l1 ⊢
        linarith).1
    obtain ⟨k1, k2⟩ := hmass' (.inl rfl) hMt
    have k3 := i2.trans hR1
    obtain ⟨x, hx⟩ : ∃ x, x = pathMean e fun t y => (ξ t y * b t) • V t y := ⟨_, rfl⟩
    obtain ⟨L, hL⟩ : ∃ L, L = pathMean e (pathHessian he u 1 A φ
      fun t y => (ξ t y * b t) • V t y) := ⟨_, rfl⟩
    rw [← hx, ← hL] at k1 k2
    rw [← hx] at k3 i4 ⊢
    rw [← hL, one_mul] at i4
    have k4 : 0 ≤ x + L := add_nonneg (hx ▸ pathMean_nonneg _) (hL ▸ pathMean_nonneg _)
    have k5 : x + L ≤ 24 * (k * R) := by
      have l1 : 4 * k ^ 2 * δ ≤ 1 := by
        refine (mul_le_mul_of_nonneg_right ?_ hδ).trans hCδ
        exact (mul_le_mul (by norm_num) (pow_le_pow_right₀ hk1 (by norm_num)) (by positivity)
          (by norm_num)).trans hC3
      have l2 := mul_le_mul_of_nonneg_left k1 (by positivity : 0 ≤ 2 * (δ * k))
      have l3 := mul_le_mul_of_nonneg_right l1 k4
      linarith
    refine ⟨hMt.isCompactPath, k1.trans ?_, k2.trans ?_⟩
    · exact (mul_le_mul_of_nonneg_left k5 (by positivity)).trans_eq (by ring)
    · exact (mul_le_mul_of_nonneg_left k5 hP0).trans_eq (by ring)
  refine ⟨⟨Unit, inferInstance, fun _ => ξ, fun _ => 1, fun t y => by simp, by simpa using hC4,
    fun p => (Nat.cast_le_one.2 (ncard_le_one_of_subsingleton _)).trans hC4, fun V hV => ?_,
    fun _ => ⟨one_pos, le_rfl, fun t y hp => ?_, hξ,
      fun b V δ R hb hb0 hV hδ hCδ hVδ hR1 hR2 hR3 => ?_,
      fun b V δ R s hb hb0 hV hδ hCδ hs hVδ hR1 hR2 hR3 => ?_⟩⟩,
    ⟨fun V hV => ?_, fun V hV => ?_, fun U hU => ?_⟩⟩
  · simp only [Finset.univ_unique, Finset.sum_singleton, div_one]
    refine (pow_le_pow_left₀ (meanOn_nonneg _) (hV.isCompactPath.meanOn_le_pathMean he) 2).trans ?_
    nlinarith [sq_nonneg (pathMean e V), sq_nonneg (pathMean e (pathHessian he u 1 A φ V))]
  · obtain ⟨l1, l2, l3⟩ := hΛ t y (hξΩ hp)
    have l4 : k ^ 2 ≤ C := by nlinarith [pow_le_pow_right₀ hk1 (by norm_num : 2 ≤ 4)]
    rw [mul_one]
    exact ⟨((pow_le_pow_left₀ l1 l2 2).trans_eq (mul_pow k ρ 2)).trans
      (mul_le_mul_of_nonneg_right l4 (sq_nonneg ρ)), ((pow_le_pow_left₀ hρ0.le l3 2).trans_eq
        (mul_pow k _ 2)).trans (mul_le_mul_of_nonneg_right l4 (sq_nonneg _))⟩
  · obtain ⟨i0, i1, i2⟩ := key hb hb0 hV hδ hCδ hVδ hR1 hR2 hR3
    have hR : 0 ≤ R := (meanOn_nonneg _).trans hR2
    have hPk : 2 * (24 * P * k) ≤ ρ ^ τ := by
      have l1 := hC1 (x := P) 1 (by nlinarith) (by norm_num)
      linarith [mul_nonneg hP0 (zero_le_one.trans hk1)]
    refine ⟨i2.trans (mul_le_mul_of_nonneg_right ?_ hR), ?_, fun U hU => ?_⟩
    · refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hρ (by linarith : τ ≤ 1 / 2 + τ))
      linarith [mul_nonneg hP0 (zero_le_one.trans hk1)]
    · refine (i0.pathFour_le_mul he zero_le_two fun t y => ?_).trans
        ((mul_le_mul_of_nonneg_left i2 zero_le_two).trans ?_)
      · rw [norm_smul, norm_smul, mul_left_comm, fastVariation, one_smul]
        exact mul_le_mul_of_nonneg_left (hfast1 t y _) (norm_nonneg _)
      · rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hPk hR
    · obtain ⟨j1, j2, -⟩ := pathMean_pathHessian_cut_le (he := he) hu hu0 hk1 hA hφ hξ hξk hξΩ hU
      have k1 : |∫ p : ℝ × Y, ξ p.1 p.2 ^ 2 * b p.1 *
          ⟪pathQuadratic (direction he u p.2) (V p.1 p.2) (V p.1 p.2), U p.1 p.2⟫
            ∂(volume.prod (frameVolume e))| ≤ 2 * (δ * k * ρ) *
              (pathMean e (fun t y => (ξ t y * b t) • V t y) *
                pathMean e fun t y => ξ t y • U t y) := by
        refine (abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
          (.of_forall fun _ => abs_nonneg _) ((i0.integrable_norm_mul_norm he
            j1.isCompactPath).const_mul (2 * (δ * k * ρ))) (.of_forall fun p => ?_))).trans
              ((integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left
                (i0.integral_norm_mul_norm_le he j1.isCompactPath) (by positivity)))
        have l1 := (abs_real_inner_le_norm (pathQuadratic (direction he u p.2) (V p.1 p.2)
          (V p.1 p.2)) (U p.1 p.2)).trans (mul_le_mul_of_nonneg_right (norm_pathQuadratic_le_mul
            (hn1 p.2) _ _) (norm_nonneg _))
        have l2 := mul_le_mul_of_nonneg_left l1 (abs_nonneg (ξ p.1 p.2 ^ 2 * b p.1))
        have l3 := mul_le_mul_of_nonneg_right (hVk hδ hVδ p.1 p.2)
          (by positivity : 0 ≤ |ξ p.1 p.2| * |b p.1| * ‖V p.1 p.2‖ * ‖U p.1 p.2‖)
        simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow] at l2 ⊢
        linarith
      refine k1.trans ?_
      obtain ⟨x, hx⟩ : ∃ x, x = pathMean e fun t y => (ξ t y * b t) • V t y := ⟨_, rfl⟩
      obtain ⟨z, hz⟩ : ∃ z, z = pathMean e fun t y => ξ t y • U t y := ⟨_, rfl⟩
      have hz0 : 0 ≤ z := hz ▸ pathMean_nonneg _
      rw [← hx] at i1 ⊢
      rw [← hz] at j2 ⊢
      calc 2 * (δ * k * ρ) * (x * z) = 2 * δ * k * z * (ρ * x) := by ring
        _ ≤ 2 * δ * k * z * (24 * k ^ 2 * R) := mul_le_mul_of_nonneg_left i1 (by positivity)
        _ = 48 * k ^ 3 * (δ * R * z) := by ring
        _ ≤ C * (δ * R * z) := mul_le_mul_of_nonneg_right ((mul_le_mul (by norm_num)
          (pow_le_pow_right₀ hk1 (by norm_num)) (by positivity) (by norm_num)).trans hC3)
            (by positivity)
        _ = C * δ * R * z := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (j2.trans (le_add_of_nonneg_right
          (mul_nonneg zero_le_one (meanOn_nonneg _)))) (by positivity)
  · obtain ⟨i0, i1, -⟩ := key hb hb0 hV hδ hCδ hVδ hR1 hR2 hR3
    have hR : 0 ≤ R := (meanOn_nonneg _).trans hR2
    have hs0 : 0 < s := zero_lt_one.trans_le hs
    obtain ⟨X, hX⟩ : ∃ X, X = ∫ t, (b t ^ 2 + deriv b t ^ 2) := ⟨_, rfl⟩
    rw [← hX, one_mul, one_mul]
    rcases le_total s ρ with h | h
    · refine (((le_div_iff₀' hρ0).2 i1).trans
        (div_le_div_of_nonneg_left (by positivity) hs0 h)).trans ?_
      rw [mul_div_assoc]
      refine (mul_le_mul_of_nonneg_right ?_ (div_nonneg hR hs0.le)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by linarith))
      exact (mul_le_mul (by norm_num) (pow_le_pow_right₀ hk1 (by norm_num)) (by positivity)
        (by norm_num)).trans hC3
    · have k1 := pathMean_le_of_thin he (f := fun t y => (ξ t y * b t) • V t y) (a := 0)
        (c := δ * k * s) (S := univ) (k := a) i0 hb hb0 isClosed_univ le_rfl (by positivity)
        (measureReal_inter_Icc_le .univ fun t => by simp [ha]) (fun t y hp => absurd trivial hp)
        fun t y _ => ?_
      · rw [zero_mul, add_zero, ← hX, Real.sqrt_mul (ha ▸ measureReal_nonneg)] at k1
        refine k1.trans (le_trans (le_of_eq (by ring : _ = 2 * k * √a * (s * δ * √X)))
          ((mul_le_mul_of_nonneg_right ?_ (by positivity)).trans (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right (div_nonneg hR hs0.le)) (by linarith))))
        have : 0 ≤ 100 * (P + 1) ^ 2 * k ^ 4 := by positivity
        linarith
      · rw [norm_smul, norm_mul, mul_right_comm]
        refine mul_le_mul_of_nonneg_right ((hVk hδ hVδ t y).trans ?_) (abs_nonneg _)
        exact (mul_le_of_le_one_left (by positivity) (hξk t y 0).1).trans
          (mul_le_mul_of_nonneg_left h (by positivity))
  · obtain ⟨x, hx⟩ : ∃ x, x = pathMean e V := ⟨_, rfl⟩
    obtain ⟨L, hL⟩ : ∃ L, L = pathMean e (pathHessian he u 1 A φ V) := ⟨_, rfl⟩
    have k0 : 0 ≤ x := hx ▸ pathMean_nonneg _
    have k1 : 0 ≤ L := hL ▸ pathMean_nonneg _
    have k2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hmass' (.inl rfl) hV).2 2
    rw [← hx, ← hL] at k2 ⊢
    refine k2.trans ?_
    have k3 : (x + L) ^ 2 ≤ 2 * (ρ * x * (x + L) + L ^ 2) := by
      have l1 := mul_le_mul_of_nonneg_right hρ (mul_nonneg k0 (add_nonneg k0 k1))
      nlinarith [mul_nonneg k0 k1]
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left k3 (sq_nonneg P)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  · refine (hV.isCompactPath.pathFour_le_mul he zero_le_two fun t y => hfast1 t y (V t y)).trans
      ((mul_le_mul_of_nonneg_left (hmass' (.inl rfl) hV).2 zero_le_two).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith)
      (add_nonneg (pathMean_nonneg _) (pathMean_nonneg _))
  · have k1 := hU.isCompactPath.pathMean_le_mul he (f := fun t y => U t y -
      slowValue (v t y) (m t y) (direction he u y) (U t y)) zero_le_two fun t y => by
        have l1 := hfast (-1) t y (U t y)
        rwa [slowHalf, if_neg (by norm_num)] at l1
    refine (mul_le_mul_of_nonneg_left k1 hρ0.le).trans ?_
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left (hmass' (.inr rfl) hU).1 zero_le_two).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith [le_self_pow₀ hk1 four_ne_zero])
      (add_nonneg (pathMean_nonneg _) (pathMean_nonneg _))

end SeibergWitten.VortexSurface
