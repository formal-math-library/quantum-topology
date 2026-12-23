/-
Means over windows of time of fields that are small off a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Parity
import Canon.Lemmas.SeibergWitten.VortexSurface.WindowMean

/-!
# Errors near a curve

An error of bounded size that decays like `exp (-c ρ r)` at the distance `r` of a holomorphic curve,
up to an error of the size `ρ⁻¹`, has the size `ρ⁻¹` in mean square over windows of time.

## Main result

* `SeibergWitten.VortexSurface.IsNormalSection.exists_windowMean_le`
-/

open Manifold MeasureTheory Set FurtherProofs.MonopoleKnot
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} [T2Space Y] [CompactSpace Y] [MeasurableSpace Y]
  [BorelSpace Y]

/-- **Fields that are small off the curve** are small in the mean over windows. -/
theorem IsNormalSection.exists_windowMean_le
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {v : ℝ → Y → Fin 3 → ℝ}
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]}
    (hσ : IsNormalSection he u v Ω σ P B) {d : ℝ} {foot : ℝ × Y → ℝ × Y}
    {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (hd : IsRetraction e σ d foot R)
    (hr : ∀ p : ℝ × Y, σ p.1 p.2 = 0 → p ∈ regularSet e σ) {χ : ℝ → Y → ℝ}
    (hχ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => χ p.1 p.2)
    (hχl : ∃ K, ∀ t y h, |pathDeriv e χ t y h| ≤ K * ‖h‖) (hχΩ : ∀ p : ℝ × Y, 0 < χ p.1 p.2 → p ∈ Ω)
    {c : ℝ} (hc : 0 < c) (K : ℝ) : ∃ C ρ₀ : ℝ, ∀ (ρ : ℝ) (E : ℝ → Y → SpinorPair), ρ₀ ≤ ρ →
      Continuous (fun p : ℝ × Y => E p.1 p.2) → (∀ t y, ‖E t y‖ ≤ K * (Real.exp
        (-(c * ρ * ‖σ t y‖)) + ρ⁻¹) ∧ (χ t y < 1 → ‖E t y‖ ≤ K * ρ⁻¹)) →
          ∀ s, windowMean e E s ≤ C / ρ := by
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨C, ρ₀, h⟩ := hσ.exists_setIntegral_exp_le hn hn1 hv hvl hv1 hd hr hχ hχl hχΩ
    (c := 2 * c) (by positivity)
  set V : ℝ := (frameVolume e).real univ
  refine ⟨√(2 * K ^ 2 * (V + |C|)), max ρ₀ 1, fun ρ E hρ hE hEK s => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le ((le_max_right _ _).trans hρ)
  set S : Set (ℝ × Y) := Icc s (s + 1) ×ˢ univ with hSd
  have hS : IsCompact S := isCompact_Icc.prod isCompact_univ
  set A : Set (ℝ × Y) := {p | p.1 ∈ Icc s (s + 1) ∧ 1 ≤ χ p.1 p.2}
  have hA : IsClosed A :=
    (isClosed_Icc.preimage continuous_fst).inter (isClosed_le continuous_const hχ.continuous)
  let μ : Measure (ℝ × Y) := volume.prod (frameVolume e)
  let g (p : ℝ × Y) : ℝ := Real.exp (-(2 * c * ρ * ‖σ p.1 p.2‖))
  have hg : Continuous g := by
    have := hσ.contMDiff.continuous
    fun_prop
  have hgA : IntegrableOn (A.indicator g) S μ :=
    (hg.continuousOn.integrableOn_compact hS).indicator hA.measurableSet
  have hint : IntegrableOn (fun _ => ρ⁻¹ ^ 2) S μ := integrableOn_const hS.measure_lt_top.ne
  have h1 (p : ℝ × Y) (hp : p ∈ S) :
      ‖E p.1 p.2‖ ^ 2 ≤ 2 * K ^ 2 * (ρ⁻¹ ^ 2 + A.indicator g p) := by
    obtain ⟨h2, h3⟩ := hEK p.1 p.2
    rcases lt_or_ge (χ p.1 p.2) 1 with h4 | h4
    · rw [indicator_of_notMem fun h => h4.not_ge h.2, add_zero]
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) (h3 h4) 2, sq_nonneg (K * ρ⁻¹)]
    · have h5 : g p = Real.exp (-(c * ρ * ‖σ p.1 p.2‖)) ^ 2 := by
        rw [← Real.exp_nat_mul]
        exact congrArg Real.exp (by push_cast; ring)
      rw [indicator_of_mem (show p ∈ A from ⟨hp.1, h4⟩), h5]
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) h2 2,
        sq_nonneg (K * (Real.exp (-(c * ρ * ‖σ p.1 p.2‖)) - ρ⁻¹))]
  have h2 : ∫ p in S, ‖E p.1 p.2‖ ^ 2 ∂μ ≤ 2 * K ^ 2 * (V + |C|) / ρ ^ 2 := by
    refine (setIntegral_mono_on ((hE.norm.pow 2).continuousOn.integrableOn_compact hS)
      ((hint.add hgA).const_mul _) hS.measurableSet h1).trans ?_
    rw [integral_const_mul, integral_add' hint hgA, setIntegral_const,
      setIntegral_indicator hA.measurableSet,
      inter_eq_right.2 (show A ⊆ S from fun p hp => ⟨hp.1, mem_univ _⟩), hSd, measureReal_prod_prod,
      Real.volume_real_Icc_of_le (by linarith), add_sub_cancel_left, one_mul, smul_eq_mul, inv_pow,
      ← div_eq_mul_inv, mul_div_assoc, add_div]
    gcongr
    exact (h ρ ((le_max_left _ _).trans hρ) s).trans (by gcongr; exact le_abs_self C)
  rw [windowMean]
  refine (Real.sqrt_le_sqrt h2).trans_eq ?_
  rw [Real.sqrt_div' _ (sq_nonneg ρ), Real.sqrt_sq hρ0.le]

end SeibergWitten.VortexSurface
