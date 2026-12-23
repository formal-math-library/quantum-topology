/-
Small variations on pieces of different size together.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.LocalSquares
import Canon.Lemmas.SeibergWitten.VortexSurface.QuadraticTerm
import Canon.Lemmas.SeibergWitten.VortexSurface.SmallMeans
import Canon.Lemmas.SeibergWitten.VortexSurface.ThinMeans
import Canon.Lemmas.SeibergWitten.ZeroLine.Pieces

/-!
# Pieces of different size together

Slow pieces of size one are pieces in the sense of `HasPieces`. If the functions of a partition are
cut into pieces, small variations satisfy the estimates for square means everywhere.

## Main results

* `SeibergWitten.VortexSurface.exists_hasPieces_of_isSlowPiece`: pieces of size one.
* `SeibergWitten.VortexSurface.exists_hasSmallSquares_of_hasPieces`: all pieces together.
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {K K' B B' B₁ B₂ l c : ℝ} {ξ Λ Λ' : ℝ → Y → ℝ}
  {A φ : ℝ → Y → ℍ[ℝ]}

/-- Larger constants, and variations that are smaller by a factor. -/
theorem HasLocalSquares.mono {v m : ℝ → Y → Fin 3 → ℝ} {χ : ℝ → Y → ℝ}
    (h : HasLocalSquares he u v m K B B' l χ ξ Λ A φ) (hl : 0 < l) (hc : 0 ≤ c)
    (hΛ : ∀ t y, Λ' t y ≤ c * Λ t y) (hK : K * c ≤ K') (hB : B ≤ B₁) (hB' : B' ≤ B₂) :
    HasLocalSquares he u v m K' B₁ B₂ l χ ξ Λ' A φ := by
  intro b V δ R hb hb0 hV hδ hKδ hVδ h1 h2 h3
  have hR : 0 ≤ R := (meanOn_nonneg _).trans h2
  have h4 := mul_le_mul_of_nonneg_right hK hδ
  obtain ⟨h5, h6, h7⟩ := h b V (c * δ) R hb hb0 hV (mul_nonneg hc hδ)
    ((mul_assoc K c δ).symm.trans_le (h4.trans hKδ)) (fun t y => (hVδ t y).trans
      ((mul_le_mul_of_nonneg_left (hΛ t y) hδ).trans_eq (by ring))) h1 h2 h3
  refine ⟨h5.trans (mul_le_mul_of_nonneg_right hB hR), h6.trans (mul_le_mul_of_nonneg_right hB' hR),
    fun U hU => (h7 U hU).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((mul_assoc K c δ).symm.trans_le h4) hR) (add_nonneg (meanOn_nonneg _)
        (mul_nonneg hl.le (meanOn_nonneg _))))⟩

/-- Larger constants, and variations that are smaller by a factor. -/
theorem HasLocalMeans.mono (h : HasLocalMeans he u K l ξ Λ A φ) (hl : 0 < l) (hc : 0 ≤ c)
    (hΛ : ∀ t y, Λ' t y ≤ c * Λ t y) (hK : K * c ≤ K') (hK' : K ≤ K') :
    HasLocalMeans he u K' l ξ Λ' A φ := by
  intro b V δ R s hb hb0 hV hδ hKδ hs hVδ h1 h2 h3
  have hR : 0 ≤ R := (meanOn_nonneg _).trans h2
  have h4 := mul_le_mul_of_nonneg_right hK hδ
  refine (h b V (c * δ) R s hb hb0 hV (mul_nonneg hc hδ)
    ((mul_assoc K c δ).symm.trans_le (h4.trans hKδ)) hs (fun t y => (hVδ t y).trans
      ((mul_le_mul_of_nonneg_left (hΛ t y) hδ).trans_eq (by ring))) h1 h2 h3).trans ?_
  have h5 := mul_nonneg (zero_le_one.trans hs)
    (Real.sqrt_nonneg (l * ∫ t, (b t ^ 2 + deriv b t ^ 2)))
  have h6 : 0 ≤ l * R / s := div_nonneg (mul_nonneg hl.le hR) (zero_le_one.trans hs)
  nlinarith [mul_le_mul_of_nonneg_right h4 h5, mul_le_mul_of_nonneg_right hK' h6]

variable [T2Space Y] [CompactSpace Y] (hu : ContMDiff (𝓡 3)
  ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)))
  (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- **Slow pieces of size one.** -/
theorem exists_hasPieces_of_isSlowPiece {v : ℝ → Y → Fin 3 → ℝ}
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hK : 1 ≤ K) : ∃ C : ℝ,
    ∀ (m : ℝ → Y → Fin 3 → ℝ) (τ ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (ξ Λ : ℝ → Y → ℝ), 1 ≤ ρ → 0 < τ →
      C ≤ ρ ^ τ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      IsSlowPiece he u v m K ρ A φ ξ → IsThinPiece he u K ρ A φ ξ → (∀ t y, Λ t y ≤ K * ρ) →
      (∀ t y, (t, y) ∈ tsupport (fun p : ℝ × Y => ξ p.1 p.2) → ρ ≤ K * Λ t y) →
      HasPieces he u v m C τ ρ ξ Λ A φ := by
  obtain ⟨C₁, N, hC₁, h1⟩ := IsSlowPiece.exists_hasLocalSquares (he := he) hu hu0 hv hvl hv1
  obtain ⟨C₂, h2⟩ := exists_hasLocalMeans (he := he) hu hu0 hK
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  obtain ⟨P, hP⟩ : ∃ P, P = C₁ * K ^ N := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := hP ▸ one_le_mul_of_one_le_of_one_le hC₁ (one_le_pow₀ hK)
  have hPK : P ≤ P * K := le_mul_of_one_le_right (by linarith) hK
  have hCK : |C₂| ≤ |C₂| * K := le_mul_of_one_le_right (abs_nonneg _) hK
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have hC : K ^ 2 ≤ P * K + |C₂| * K + K ^ 2 := by linarith [abs_nonneg C₂]
  refine ⟨P * K + |C₂| * K + K ^ 2, fun m τ ρ A φ ξ Λ hρ hτ hCρ hA hφ hξ hξ' hΛ hΛ' => ?_⟩
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  obtain ⟨-, -, -, -, -, hξs, -, -, -, -, -, h3, -⟩ := id hξ'
  have h4 := h1 m K ρ A φ ξ hK hρ hA hφ hξ fun t y => (h3 t y 0).1
  rw [← hP] at h4
  have h5 : P ≤ ρ ^ τ := by linarith [abs_nonneg C₂]
  refine ⟨Unit, inferInstance, fun _ => ξ, fun _ => 1, fun t y => by simp, ?_, fun p => ?_,
    fun V hV => ?_, fun _ => ⟨one_pos, le_rfl, fun t y hp => ?_, hξs,
      h4.mono one_pos hK0 hΛ (by linarith [abs_nonneg C₂]) ?_ h5,
      (h2 ρ A φ ξ hρ hA hφ hξ').mono one_pos hK0 hΛ ?_ ?_⟩⟩
  · exact (Finset.sum_const (1 : ℝ)).trans_le (by simpa using hK2.trans hC)
  · exact (Nat.cast_le_one.2 (ncard_le_one_of_subsingleton _)).trans (hK2.trans hC)
  · simp only [Finset.univ_unique, Finset.sum_singleton, div_one]
    refine (pow_le_pow_left₀ (meanOn_nonneg _) (hV.isCompactPath.meanOn_le_pathMean he) 2).trans ?_
    nlinarith [sq_nonneg (pathMean e V), sq_nonneg (pathMean e (pathHessian he u 1 A φ V))]
  · have h6 := hΛ' t y hp
    have h7 : 0 ≤ Λ t y := (pos_of_mul_pos_right (hρ0.trans_le h6) hK0).le
    rw [mul_one]
    exact ⟨((pow_le_pow_left₀ h7 (hΛ t y) 2).trans_eq (mul_pow K ρ 2)).trans
      (mul_le_mul_of_nonneg_right hC (sq_nonneg ρ)), ((pow_le_pow_left₀ hρ0.le h6 2).trans_eq
        (mul_pow K _ 2)).trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _))⟩
  · rw [Real.rpow_add hρ0, ← Real.sqrt_eq_rpow, mul_comm]
    exact mul_le_mul_of_nonneg_left h5 (Real.sqrt_nonneg ρ)
  · nlinarith [le_abs_self C₂]
  · nlinarith [le_abs_self C₂]

/-- **All pieces together.** -/
theorem exists_hasSmallSquares_of_hasPieces (hK : 1 ≤ K) : ∃ C : ℝ,
    ∀ (v m : ℝ → Y → Fin 3 → ℝ) (τ ρ M : ℝ) (Λ : ℝ → Y → ℝ) (A φ : ℝ → Y → ℍ[ℝ]) {ι : Type}
      [Fintype ι] (η : ι → ℝ → Y → ℝ), 0 < ρ → C ≤ ρ ^ τ →
      Continuous (fun p : ℝ × Y => v p.1 p.2) → Continuous (fun p : ℝ × Y => m p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      (∀ t y, ‖A t y‖ ≤ M ∧ ‖φ t y‖ ≤ M) → Fintype.card ι ≤ K →
      (∀ t y, ∑ i, η i t y ^ 2 = 1) → (∀ i, HasPieces he u v m K τ ρ (η i) Λ A φ) →
        HasSmallSquares he u v m C (2 * τ) ρ (fun _ _ => 1) Λ A φ ∧ HasSmallMeans he u C Λ A φ := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hK2 : K ≤ K ^ 2 := le_self_pow₀ hK two_ne_zero
  obtain ⟨C₁, h1⟩ := exists_hasSmallSquares_of_local (he := he) hu hu0 (K ^ 2)
  obtain ⟨C₂, h2⟩ := exists_hasSmallMeans_of_local (he := he) hu hu0 (hK.trans hK2)
  refine ⟨max C₁ C₂, fun v m τ ρ M Λ A φ ι _ η hρ hCρ hv hm hA hφ hAφ hι hη h => ?_⟩
  choose κ hκ ξ l h3 h4 h5 h6 h7 using h
  have h8 {f : ι → ℝ} {x : ℝ} (hx : 0 ≤ x) (hf : ∀ i, f i ≤ K * x) : ∑ i, f i ≤ K ^ 2 * x := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => hf i).trans ?_
    rw [nsmul_eq_mul, sq, mul_assoc]
    exact mul_le_mul_of_nonneg_right hι (mul_nonneg hK0.le hx)
  let ξ' (i : Σ i, κ i) := ξ i.1 i.2
  let l' (i : Σ i, κ i) := l i.1 i.2
  have h9 : IsScaledCover (K ^ 2) ξ' l' := by
    refine ⟨hK.trans hK2, fun i => (h7 i.1 i.2).2.2.2.1,
      fun i => ⟨(h7 i.1 i.2).1, (h7 i.1 i.2).2.1⟩, fun t y => ?_, fun p => ?_,
        fun p i j hi hj => ?_⟩
    · rw [Fintype.sum_sigma, ← hη t y]
      exact Finset.sum_congr rfl fun i _ => h3 i t y
    · classical
      rw [show {i | p ∈ tsupport fun p : ℝ × Y => ξ' i p.1 p.2} = ((Finset.univ.sigma fun i =>
        Finset.univ.filter fun j => p ∈ tsupport fun p : ℝ × Y => ξ i j p.1 p.2) : Finset _) by
          ext; simp [ξ'], ncard_coe_finset, Finset.card_sigma, Nat.cast_sum, ← mul_one (K ^ 2)]
      refine h8 zero_le_one fun i => ?_
      rw [← ncard_coe_finset, mul_one]
      simpa using h5 i p
    · have h9 := ((h7 i.1 i.2).2.2.1 p.1 p.2 hi).2.trans (mul_le_mul_of_nonneg_left
        ((h7 j.1 j.2).2.2.1 p.1 p.2 hj).1 hK0.le)
      exact le_of_mul_le_mul_left (h9.trans_eq (by ring)) (pow_pos hρ 2)
  have h10 : ∑ i, l' i ≤ K ^ 2 := by
    rw [Fintype.sum_sigma, ← mul_one (K ^ 2)]
    exact h8 zero_le_one fun i => (h4 i).trans_eq (mul_one K).symm
  have h11 (t : ℝ) (y : Y) : Λ t y ≤ 1 * Λ t y := (one_mul _).ge
  have h12 (V : ℝ → Y → SpinorPair) (hV : IsTestField univ V) :
      ∑ i, (meanOn e (tsupport fun p : ℝ × Y => ξ' i p.1 p.2) V / l' i) ^ 2 ≤
        K ^ 2 * (pathMean e V ^ 2 + pathMean e (pathHessian he u 1 A φ V) ^ 2) := by
    rw [Fintype.sum_sigma]
    exact h8 (by positivity) fun i => h6 i V hV
  refine ⟨fun b V δ R hb hb0 hV hδ hCδ hVΛ hR1 hR2 hR3 => ?_,
    fun b V δ R hb hb0 hV hδ hCδ hVΛ hR1 hR2 => ?_⟩
  · have h13 := mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hδ
    have hR := (pathMean_nonneg _).trans hR1
    exact (h1 v m τ ρ M (fun _ _ => 1) Λ A φ ξ' l' hρ ((le_max_left _ _).trans hCρ) h9 hv hm
      continuous_const hA hφ hAφ (fun i => (h7 i.1 i.2).2.2.2.2.1.mono
        (h9.length_mem i).1 zero_le_one h11 (by linarith) le_rfl le_rfl) h12 b V δ R hb hb0 hV hδ
          (h13.trans hCδ) hVΛ hR1 hR2 hR3).imp_right (And.imp_right fun h U hU =>
            (h U hU).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h13 hR)
              (add_nonneg (pathMean_nonneg _) (pathMean_nonneg _))))
  · exact (h2 Λ A φ ξ' l' hA hφ (fun i => (h9.contMDiff i).continuous) h9.length_mem h10 h9.sum_sq
      h9.ncard_le (fun i => (h7 i.1 i.2).2.2.2.2.2.mono (h9.length_mem i).1
        zero_le_one h11 (by linarith) hK2) b V δ R hb hb0 hV hδ
          ((mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hδ).trans hCδ) hVΛ hR1 hR2).trans
            (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (add_nonneg (mul_nonneg hδ
              (Real.sqrt_nonneg _)) ((pathMean_nonneg _).trans hR1)))

end SeibergWitten.VortexSurface
