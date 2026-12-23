/-
Operators on paths with equations for clocks near a holomorphic curve.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.ChangedRows
import Canon.Lemmas.SeibergWitten.VortexSurface.ClockProducts

/-!
# Operators with equations for clocks

Near a holomorphic curve with thin vortices an operator on paths is given by the linearised
Seiberg-Witten equations. The clocks of the curve are further equations. They may be replaced by the
modes of their normal fields, and the sign of the operator stays the same.

## Main result

* `SeibergWitten.VortexSurface.IsCurveSetting.exists_eq_of_rows`
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open FurtherProofs.InstantonKnot
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped BoundedContinuousFunction ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d κ m₀ : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  {g : ℂ → ℝ} {μ : ℝ → Y → ℝ}

/-- **The clocks may be replaced by modes** in an even number of equations, without a change of the
sign. -/
theorem IsCurveSetting.exists_eq_of_rows (h : IsCurveSetting he u v Ω σ P B d foot R)
    (hσ : IsTransverseSection he u v σ) (hg : IsProfile κ g) (hκ : 0 < κ)
    (hμ : HasBoundedDerivs e μ) (hm : 0 < m₀) (hμm : ∀ t y, m₀ ≤ μ t y)
    (hμσ : ∃ M, ∀ p ∈ Ω, |μ p.1 p.2 - 1| ≤ M * ‖σ p.1 p.2‖ ^ 2) {n : ℕ} (hn : Even n)
    {b : Fin n → ℝ → ℝ} {η : Fin n → Y → Fin 3 → ℝ} (hb : ∀ i, ContDiff ℝ ∞ (b i) ∧
      HasCompactSupport (b i) ∧ ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (η i) ∧
        tsupport (fun p : ℝ × Y => clockField he (b i) (η i) p.1 p.2) ⊆ interior Ω) (M : ℝ) :
    ∃ ε > 0, ∃ ρ₀ : ℝ, ∀ (ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]), ρ₀ ≤ ρ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      (∀ p ∈ Ω, ‖A p.1 p.2 - (vortexForm he u v g ρ P σ p.1 p.2 + strengthForm e v μ p.1 p.2)‖ ≤ 1 ∧
        ‖φ p.1 p.2 - √(μ p.1 p.2) • vortexSpinor κ g ρ σ B p.1 p.2‖ ≤ 1) →
      let G := fun i => unitMode he u v κ g σ d foot (clockNormal he u v σ (b i) (η i)) ρ
      (∀ i, IsTestField univ (G i)) → (∀ V, IsTestField univ V → pathMean e V ≤
        M * (pathMean e (pathHessian he u 1 A φ V) +
          ∑ i, |∫ p : ℝ × Y, ⟪G i p.1 p.2, V p.1 p.2⟫ ∂(volume.prod (frameVolume e))|)) →
      ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R' : PathOperator H} {β : ℝ →ᵇ H →L[ℝ] H},
        (∀ V V', IsTestField univ V → IsTestField univ V' →
          ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
        Dense {f | ∃ V, IsTestField univ V ∧ R' f = ι V} →
        (∀ {f V}, IsTestField univ V → R' f = ι V →
          greenOperator R' β f = ι (pathHessian he u 1 A φ V)) → ∀ {a : Fin n → SquarePaths H}
        {S S' : SquarePaths H × (Fin 0 → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ)},
        (∀ i, ‖a i - ι (G i)‖ ≤ ε) → (∀ x, S x = (greenOperator R' β x.1,
          fun i => ⟪ι (clockField he (b i) (η i)), R' x.1⟫)) →
        (∀ x, S' x = (greenOperator R' β x.1, fun i => ⟪a i, R' x.1⟫)) → S.IsInvertible →
        ∀ {𝒟 : Set (PathOperator H)} {τ : BorderFunction (SquarePaths H) (SquarePaths H)},
          Orients 𝒟 τ → greenOperator R' β ∈ 𝒟 → S'.IsInvertible ∧ τ S' = τ S := by
  have h1 (i : Fin n) := h.exists_abs_mul_integral_clockField_add_le hσ hg hκ hμ hm hμm hμσ (hb i).1
    (hb i).2.1 (hb i).2.2.1 (hb i).2.2.2
  choose C ρ₀ hC h1 using h1
  obtain ⟨N, hN⟩ : ∃ N, N = 2 * √(2 / κ) * √(∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2) := ⟨_, rfl⟩
  have hN0 : 0 < N := by
    have h2 := Real.sqrt_pos.2 (integral_norm_modeValue_sq_pos hg hκ (a := 1) (b := 1)
      (.inl one_ne_zero))
    rw [hN]
    positivity
  rw [← hN] at h1
  have hC0 : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => hC i
  obtain ⟨M', hM0, hMM'⟩ : ∃ M', 0 ≤ M' ∧ ∀ (l : ℝ) (x : Fin n → ℝ), 0 ≤ l →
      M * (l + ∑ i, |x i|) ≤ M' * (l + ‖x‖) := by
    refine ⟨|M| * (1 + n), by positivity, fun l x hl => ?_⟩
    have h2 : ∑ i, |x i| ≤ n * ‖x‖ := by
      simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => |x i|) ‖x‖
        fun i _ => norm_le_pi_norm x i
    have h3 : M * (l + ∑ i, |x i|) ≤ |M| * (l + n * ‖x‖) := mul_le_mul (le_abs_self M)
      (by linarith) (add_nonneg hl (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (abs_nonneg M)
    have h4 : 0 ≤ |M| * (n * l + ‖x‖) := by positivity
    linarith
  obtain ⟨ε, hε, hMε⟩ : ∃ ε > 0, M' * ε < 1 := ⟨(M' + 1)⁻¹, by positivity, by
    rw [mul_inv_lt_iff₀ (by positivity)]
    linarith⟩
  refine ⟨ε, hε, max 1 (max (∑ i, |ρ₀ i|) ((∑ i, C i) / N / ε)), fun ρ A φ hρ hA hφ hAφ => ?_⟩
  intro G hG hM H _ _ _ ι R' β hι hd hL a S S' ha hS hS' i 𝒟 τ hτ h𝒟
  simp only [max_le_iff] at hρ
  obtain ⟨r1, r2, r3⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le r1
  have hLV {V} (hV : IsTestField univ V) : IsTestField univ (pathHessian he u 1 A φ V) :=
    hV.pathHessian (he := he) h.contMDiff_field h.field_ne_zero hA hφ 1
  have hn1 {V} (hV : IsTestField univ V) : ‖ι V‖ = pathMean e V := by
    refine (pow_left_inj₀ (norm_nonneg _) (pathMean_nonneg _) two_ne_zero).1 ?_
    rw [← real_inner_self_eq_norm_sq, hι V V hV hV, pathMean_sq]
    simp only [real_inner_self_eq_norm_sq]
  refine hτ.eq_of_rows (C := (∑ i, C i) / N) (c := -(ρ / N)) h𝒟 rfl hn hS hS' hd hM0
    (by positivity) (neg_ne_zero.2 (by positivity)) hε.le hMε (fun f hf => ?_) (fun f hf j => ?_)
      ha i
  · obtain ⟨V, hV, hf⟩ := hf
    rw [hf, hL hV hf, hn1 hV, hn1 (hLV hV)]
    simp only [hι _ V (hG _) hV]
    exact (hM V hV).trans (hMM' _ _ (pathMean_nonneg _))
  · obtain ⟨V, hV, hf⟩ := hf
    have h2 := h1 j ρ A φ V ((le_abs_self _).trans ((Finset.single_le_sum
      (f := fun i => |ρ₀ i|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)).trans r2)) hA hφ hAφ hV
    have hF := isTestField_clockField (he := he) (hb j).1 (hb j).2.1 (hb j).2.2.1
    rw [hf, hL hV hf, hn1 hV, hn1 (hLV hV), hι _ V (hG _) hV,
      hι _ V ⟨hF.1, hF.2.1, subset_univ _⟩ hV]
    have hv0 := pathMean_nonneg (e := e) V
    have hl0 := pathMean_nonneg (e := e) (pathHessian he u 1 A φ V)
    generalize ∫ p : ℝ × Y, ⟪clockField he (b j) (η j) p.1 p.2, V p.1 p.2⟫
      ∂(volume.prod (frameVolume e)) = I₁ at *
    change |ρ * I₁ + N * ∫ p : ℝ × Y, ⟪G j p.1 p.2, V p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤ _
      at h2
    generalize ∫ p : ℝ × Y, ⟪G j p.1 p.2, V p.1 p.2⟫ ∂(volume.prod (frameVolume e)) = I₂ at *
    generalize pathMean e (pathHessian he u 1 A φ V) = l at *
    generalize pathMean e V = x at *
    have h3 : -(ρ / N) * I₁ - I₂ = -(ρ * I₁ + N * I₂) / N := by
      field_simp
      ring
    have h4 : C j ≤ ∑ i, C i := Finset.single_le_sum (fun i _ => hC i) (Finset.mem_univ j)
    generalize ∑ i, C i = D at *
    have h5 : D * (x / ρ) ≤ ε * x * N := by
      rw [div_div, div_le_iff₀ (by positivity)] at r3
      rw [← mul_div_assoc, div_le_iff₀ hρ0]
      exact (mul_le_mul_of_nonneg_right r3 hv0).trans_eq (by ring)
    rw [h3, abs_div, abs_neg, abs_of_pos hN0, div_le_iff₀ hN0]
    refine (h2.trans (mul_le_mul_of_nonneg_right h4 (by positivity))).trans ?_
    rw [add_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hN0.ne']
    linarith

end SeibergWitten.VortexSurface
