/-
Operators with walls on strips between two edges.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.BarrierCutoff
import Canon.Lemmas.SeibergWitten.DiscSurface.PlaneSolvable
import Canon.Lemmas.SeibergWitten.DiscSurface.WallEstimates

/-!
# Strips between two edges

On a strip between two edges with walls behind them an equation of order one has solutions if the
directions at the edges differ. They are cut off behind barriers in the walls, where they are small,
and slowly along the strip.

## Main result

* `SeibergWitten.DiscSurface.exists_isPlaneSolvable_of_strip`: the solutions, up to a small error.
-/

open Complex MeasureTheory Set
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.DiscSurface

/-- The error of the cut-off of a solution. -/
private theorem real_le {C ε E E' G x y : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E) (hG : 0 ≤ G)
    (hx : x ≤ C ^ 2 * (ε ^ 2 * E + 4 * E')) (hy : y ≤ C ^ 2 * (ε ^ 2 * E + 4 * E')) :
    8 * (2 * (x + y)) + 8 * ε ^ 2 * G ≤
      ((6 * C + 3) * ε) ^ 2 * (G + E) + 128 * C ^ 2 * E' := by
  nlinarith [mul_nonneg (sq_nonneg ε) hG, mul_nonneg (sq_nonneg ε) hE,
    mul_nonneg (sq_nonneg (C * ε)) hG, mul_nonneg (sq_nonneg (C * ε)) hE,
    mul_nonneg hC (mul_nonneg (sq_nonneg ε) (add_nonneg hG hE))]

/-- **Strips with two edges**: if the directions at the edges differ, and the walls behind them end
behind barriers, the equation can be solved up to a small error. -/
theorem exists_isPlaneSolvable_of_strip {K θ : ℝ} (hK : 0 < K) (hθ : 0 < θ) :
    ∃ c₀ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ ε > 0, ∃ a : ℝ, ∀ κ ℓ : ℝ, 0 ≤ κ → 0 < ℓ → ℓ ≤ 1 → κ * ℓ ≤ c₀ →
      ∃ r₀ > 0, ∀ {r τ x₀ x₁ x₂ x₃ : ℝ} {p q : ℂ} {S : Set ℝ} {m c : ℂ → ℝ}
        {A A' Q : ℂ → ℂ →L[ℝ] ℂ} {β : ℝ → ℝ}, 0 < r → r ≤ r₀ →
        IsWallOperator K κ ℓ r τ p q univ S m c A A' Q → θ ≤ ‖p - q‖ →
        IsBarrier a r univ S m x₀ x₁ →
        IsBarrier a r univ {x | ℓ - x ∈ S} (fun z => m (ℓ - conj z)) x₃ x₂ →
        ContDiff ℝ ∞ β → (∀ x, β x ∈ Icc 0 1 ∧ |deriv β x| ≤ ε) →
          IsPlaneSolvable (planeOperator A A' Q) {z | β z.im = 1 ∧ z.re ∈ Icc x₀ (ℓ - x₃)}
            {z | z.im ∈ tsupport β ∧ z.re ∈ Icc (x₁ - r) (ℓ - x₂ + r)} C (C * ε) {0} := by
  obtain ⟨c₀, hc₀, C₁, hC₁, h1⟩ := exists_isWallOperator_le hK hθ
  obtain ⟨C₂, hC₂, h2⟩ := exists_smoothStep
  set C₃ := 6 * C₂ + 3 with hC₃
  have hC₃1 : 1 ≤ C₃ := by linarith
  refine ⟨c₀, hc₀, (C₁ + 1) * (4 * C₃), by positivity, fun ε hε => ?_⟩
  obtain ⟨a, h1⟩ := h1 (ε ^ 2) (by positivity)
  refine ⟨a, fun κ ℓ hκ hℓ hℓ1 hκℓ => ?_⟩
  obtain ⟨r₀, hr₀, h3⟩ := h1 κ ℓ hκ hℓ hκℓ
  refine ⟨r₀, hr₀, ?_⟩
  intro r τ x₀ x₁ x₂ x₃ p q S m c A A' Q β hr hrr hA hpq hb hb' hβ hβ'
  obtain ⟨χ₁, hχ₁, hχ₁01, hχ₁1, hχ₁0, hχ₁c, hχ₁d⟩ := h2 x₁ hr
  obtain ⟨χ₂, hχ₂, hχ₂01, hχ₂1, hχ₂0, hχ₂c, hχ₂d⟩ := h2 x₂ hr
  obtain ⟨hA1, hA2, hA3, hA4⟩ := hA.contDiffOn
  have h4 {w : ℂ → ℂ} (hw : IsPlaneTest univ w) := h3 hr hrr isOpen_univ
    (fun _ _ _ => mem_univ _) hA hpq hw
  -- the cut-off
  set χ : ℝ → ℝ := fun x => χ₁ x * χ₂ (ℓ - x) with hχd
  have hχ : ContDiff ℝ ∞ χ := hχ₁.mul (hχ₂.comp (contDiff_const.sub contDiff_id))
  have hχ01 (x : ℝ) : χ x ∈ Icc 0 1 := ⟨mul_nonneg (hχ₁01 x).1 (hχ₂01 _).1,
    mul_le_one₀ (hχ₁01 x).2 (hχ₂01 _).1 (hχ₂01 _).2⟩
  set ρ : ℝ → ℝ := fun x => 2 * (deriv χ₁ x ^ 2 + deriv χ₂ (ℓ - x) ^ 2) with hρd
  have hχρ (x : ℝ) : deriv χ x ^ 2 ≤ ρ x := by
    have h5 : HasDerivAt χ (deriv χ₁ x * χ₂ (ℓ - x) + χ₁ x * (deriv χ₂ (ℓ - x) * -1)) x :=
      (hχ₁.differentiable (by simp) x).hasDerivAt.mul
        ((hχ₂.differentiable (by simp) (ℓ - x)).hasDerivAt.comp x ((hasDerivAt_id x).const_sub ℓ))
    have h6 : (deriv χ₁ x * χ₂ (ℓ - x)) ^ 2 ≤ deriv χ₁ x ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (hχ₂01 _).1 (hχ₂01 _).2)
    have h7 : (χ₁ x * deriv χ₂ (ℓ - x)) ^ 2 ≤ deriv χ₂ (ℓ - x) ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hχ₁01 _).1 (hχ₁01 _).2)
    rw [h5.deriv]
    nlinarith [sq_nonneg (deriv χ₁ x * χ₂ (ℓ - x) + χ₁ x * deriv χ₂ (ℓ - x))]
  have hd₁ : Continuous (deriv χ₁) := hχ₁.continuous_deriv (by simp)
  have hd₂ : Continuous fun x => deriv χ₂ (ℓ - x) :=
    (hχ₂.continuous_deriv (by simp)).comp (continuous_const.sub continuous_id)
  have hρ : Continuous ρ := continuous_const.mul ((hd₁.pow 2).add (hd₂.pow 2))
  have hψ := fderiv_mul_re_im hβ hχ
  have hψc : ContDiff ℝ ∞ fun z : ℂ => β z.im * χ z.re :=
    (hβ.comp imCLM.contDiff).mul (hχ.comp reCLM.contDiff)
  set X' : Set ℂ := {z | z.im ∈ tsupport β ∧ z.re ∈ Icc (x₁ - r) (ℓ - x₂ + r)}
  have hX' : IsClosed X' := ((isClosed_tsupport β).preimage continuous_im).inter
    (isClosed_Icc.preimage continuous_re)
  set X : Set ℂ := {z | β z.im = 1 ∧ z.re ∈ Icc x₀ (ℓ - x₃)}
  have hX : IsClosed X := (isClosed_singleton.preimage (hβ.continuous.comp continuous_im)).inter
    (isClosed_Icc.preimage continuous_re)
  refine (isPlaneSolvable_of_cutoff (c := C₁ * ℓ ^ 2) (M := 2) (δ := C₃ * ε) (ε := 0)
    (N := 128 * C₂ ^ 2) (V := univ) (X := X) (X' := X') (Q := univ) (ψ := fun z => β z.im * χ z.re)
      (a := 0) (T := {0}) (by positivity) (by positivity) two_pos.le le_rfl isOpen_univ hA1 hA2 hA3
        (fun w hw => (h4 hw).1) hX isClosed_univ (subset_univ _) (subset_univ _)
          (fun z _ => hA4 z (mem_univ z)) hψc (fun z => ⟨mul_nonneg (hβ' _).1.1 (hχ01 _).1,
            mul_le_one₀ (hβ' _).1.2 (hχ01 _).1 (hχ01 _).2⟩) (fun z hz => ?_)
              (closure_minimal (fun z hz => ⟨?_, ?_⟩) hX') contDiff_const (fun z => ?_) ?_
                (fun g hg _ _ => ⟨0, rfl, ?_⟩) (fun g hg => ?_)).mono ?_ ?_ ?_ ?_ Subset.rfl
                  Subset.rfl fun h hh => ?_
  · show β z.im * (χ₁ z.re * χ₂ (ℓ - z.re)) = 1
    rw [hz.1, hχ₁1 _ (hb.le.trans hz.2.1), hχ₂1 _ (by linarith [hz.2.2, hb'.le]), one_mul, one_mul]
  · exact subset_tsupport _ fun h => hz (by simp [h])
  · constructor
    · exact le_of_not_gt fun h => hz (by simp [hχd, hχ₁0 _ h.le])
    · exact le_of_not_gt fun h => hz (by simp [hχd, hχ₂0 (ℓ - z.re) (by linarith)])
  · rw [Pi.zero_apply, norm_zero]
    exact two_pos.le
  · rintro f rfl
    exact ⟨contDiff_const, .zero, by simp [tsupport]⟩
  · simp [tsupport]
  · have h8 := integral_sq_mul_le (hd₁.comp continuous_re) hr (fun z => hχ₁c _)
      (fun z hz => hχ₁d _ (not_lt.1 hz)) hg.contDiff.continuous hg.hasCompactSupport
        (((h4 hg).2.2 x₀ x₁).1 hb)
    have h9 := integral_sq_mul_le (hd₂.comp continuous_re) hr (fun z => hχ₂c _)
      (fun z hz => hχ₂d _ (not_lt.1 hz)) hg.contDiff.continuous hg.hasCompactSupport
        (((h4 hg).2.2 x₃ x₂).2 hb')
    obtain ⟨hD, hDc⟩ := hg.continuous_planeOperator isOpen_univ hA1.continuousOn hA2.continuousOn
      hA3.continuousOn
    have h10 := integral_norm_sq_cutoff_le (fun z => hA4 z (mem_univ z)) hg.contDiff.continuous
      hg.hasCompactSupport hρ (φ := fun z => β z.im * deriv χ z.re)
        (φ' := fun z => deriv β z.im * χ z.re) (ε := ε) fun z => ⟨?_, ?_⟩
    · simp only [(hψ _).1, (hψ _).2, Pi.zero_apply, zero_apply, sub_zero]
      refine h10.trans ?_
      have hg2 := integrable_norm_sq hg.contDiff.continuous hg.hasCompactSupport
      have hi {f : ℝ → ℝ} (hf : Continuous f) : Integrable fun z : ℂ => f z.re ^ 2 * ‖g z‖ ^ 2 :=
        (((hf.comp continuous_re).pow 2).mul
          (hg.contDiff.continuous.norm.pow 2)).integrable_of_hasCompactSupport
            (hg.hasCompactSupport.mono fun z hz h => hz (by simp [h]))
      have h11 : ∫ z : ℂ, ρ z.re * ‖g z‖ ^ 2 = 2 * ((∫ z : ℂ, deriv χ₁ z.re ^ 2 * ‖g z‖ ^ 2) +
          ∫ z : ℂ, deriv χ₂ (ℓ - z.re) ^ 2 * ‖g z‖ ^ 2) := by
        rw [← integral_add (hi hd₁) (hi hd₂), ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun z => ?_)
        simp only [hρd]
        ring
      rw [h11, Measure.restrict_univ, integral_add hg2 (integrable_norm_sq hD hDc)]
      set E := ∫ z, ‖planeOperator A A' Q g z‖ ^ 2
      have hE : 0 ≤ E := integral_nonneg fun z => sq_nonneg _
      have hG : 0 ≤ ∫ z, ‖g z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
      have h12 {U : Set ℂ} (hU : U ⊆ univ \ X) :
          C₂ ^ 2 * (ε ^ 2 * E + 4 * ∫ z in U, ‖planeOperator A A' Q g z‖ ^ 2) ≤
            C₂ ^ 2 * (ε ^ 2 * E + 4 * ∫ z in univ \ X, ‖planeOperator A A' Q g z‖ ^ 2) := by
        gcongr
        exacts [.of_forall fun z => sq_nonneg _, (integrable_norm_sq hD hDc).integrableOn]
      exact real_le hC₂ hE hG
        (h8.trans (h12 fun z hz => ⟨mem_univ z, fun h => h.2.1.not_gt hz⟩))
          (h9.trans (h12 fun z hz => ⟨mem_univ z, fun h => (le_sub_comm.1 h.2.2).not_gt hz⟩))
    · show (β z.im * deriv χ z.re) ^ 2 ≤ ρ z.re
      rw [mul_pow]
      exact (mul_le_of_le_one_left (sq_nonneg _)
        (pow_le_one₀ (hβ' _).1.1 (hβ' _).1.2)).trans (hχρ _)
    · show |deriv β z.im * χ z.re| ≤ ε
      rw [abs_mul, abs_of_nonneg (hχ01 _).1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hχ01 _).2).trans (hβ' _).2
  · positivity
  · have h6 : C₁ * ℓ ^ 2 ≤ C₁ := mul_le_of_le_one_right hC₁ (pow_le_one₀ hℓ.le hℓ1)
    nlinarith
  · positivity
  · have h6 : C₁ * ℓ ^ 2 ≤ C₁ := mul_le_of_le_one_right hC₁ (pow_le_one₀ hℓ.le hℓ1)
    have h7 : 0 ≤ C₃ * ε := by positivity
    nlinarith
  · obtain ⟨f, rfl, hf⟩ := hh
    exact funext fun z => (hf z).trans (by simp)

end SeibergWitten.DiscSurface
