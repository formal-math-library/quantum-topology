import Canon.Lemmas.SurfaceSubgroups.GoodPants.Axes
import Canon.Lemmas.SurfaceSubgroups.GoodPants.Counting
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Counting in balanced sets with an exponentially small error

Given bumps whose correlations under `Γ` converge exponentially fast to a constant, a Lipschitz
function supported on balanced matrices of parameter `R` sums over any `g₀⁻¹ Γ g₁` to a constant
times its integral, up to `exp (-q R)` times the volume of a balanced set.

## Main results

* `Hyperbolic.GoodPants.exists_count_balanced`: the count.
-/

open Matrix MatrixGroups MeasureTheory Set Topology
open scoped Pointwise Matrix.Norms.Elementwise

noncomputable section

namespace Hyperbolic.GoodPants

variable [MeasurableSpace SL(2, ℂ)] [BorelSpace SL(2, ℂ)] (μ : Measure SL(2, ℂ))
  [μ.IsHaarMeasure] (Γ : Subgroup SL(2, ℂ))

/-- For every compact set there are bumps of every radius whose correlations with their translates
under the group, based in that set, are within a power of the radius times a negative power of the
size of the translation of one constant `c`. -/
def HasCorrelationDecay : Prop :=
  ∀ K : Set SL(2, ℂ), IsCompact K → ∃ c > (0 : ℝ), ∃ q > (0 : ℝ), ∃ p C : ℝ,
    ∀ w ∈ Ioc (0 : ℝ) 1, ∃ ρ : SL(2, ℂ) → ℝ, Continuous ρ ∧ HasCompactSupport ρ ∧
      Function.support ρ ⊆ nearOne w ∧ (∀ x, 0 ≤ ρ x) ∧ ∫ x, ρ x ∂μ = 1 ∧
      ∀ g₀ ∈ K, ∀ g₁ ∈ K, ∀ a : SL(2, ℂ),
        |(∑' γ : Γ, ∫ h, ρ (a * h * γ * g₁) * ρ (h * g₀) ∂μ) - c| ≤
          C * w ^ (-p) * ‖a.1‖ ^ (-q)

omit [MeasurableSpace SL(2, ℂ)] [BorelSpace SL(2, ℂ)] in
/-- The balanced sets are compact. -/
theorem isCompact_balanced (R C : ℝ) : IsCompact (balanced R C) := by
  refine (isCompact_boundedMatrices (C * Real.exp (R / 2))).of_isClosed_subset ?_ fun X hX => hX.1
  have e : balanced R C = {X : SL(2, ℂ) | ∀ i j, ‖X.1 i j‖ ≤ C * Real.exp (R / 2)} ∩
      {X | Real.exp (R / 2) / C ≤ ‖X.1 1 1‖} := rfl
  rw [e]
  refine IsClosed.inter ?_ (isClosed_le continuous_const (continuous_entry 1 1).norm)
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_le (continuous_entry i j).norm continuous_const

omit [MeasurableSpace SL(2, ℂ)] [BorelSpace SL(2, ℂ)] in
/-- The neighbourhoods of one are compact. -/
theorem isCompact_nearOne (η : ℝ) : IsCompact (nearOne η) := by
  refine (isCompact_boundedMatrices (1 + η)).of_isClosed_subset ?_ fun g hg i j => ?_
  · simp only [nearOne, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le ((continuous_entry i j).sub continuous_const).norm continuous_const
  · refine (norm_le_norm_add_norm_sub' _ ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j)).trans
      (add_le_add ?_ (hg i j))
    fin_cases i <;> fin_cases j <;> simp

omit [MeasurableSpace SL(2, ℂ)] [BorelSpace SL(2, ℂ)] in
/-- A translation on both sides by elements within `w` of one moves every entry by at most `8 w`
times a bound of the entries. -/
theorem norm_mul_mul_sub_le {w B : ℝ} (hw : w ≤ 1) {x y X : SL(2, ℂ)} (hx : x ∈ nearOne w)
    (hy : y ∈ nearOne w) (hX : ∀ i j, ‖X.1 i j‖ ≤ B) (i j : Fin 2) :
    ‖(x * X * y).1 i j - X.1 i j‖ ≤ 8 * w * B := by
  have hw0 : 0 ≤ w := (norm_nonneg _).trans (hx 0 0)
  have hB : 0 ≤ B := (norm_nonneg _).trans (hX 0 0)
  set P : Matrix (Fin 2) (Fin 2) ℂ := x.1 - 1 with hP
  set Q : Matrix (Fin 2) (Fin 2) ℂ := y.1 - 1 with hQ
  have hPb : ∀ a b, ‖P a b‖ ≤ w := fun a b => hx a b
  have hQb : ∀ a b, ‖Q a b‖ ≤ w := fun a b => hy a b
  have hmul : ∀ (M N : Matrix (Fin 2) (Fin 2) ℂ) (s t : ℝ), (∀ a b, ‖M a b‖ ≤ s) →
      (∀ a b, ‖N a b‖ ≤ t) → ∀ a b, ‖(M * N) a b‖ ≤ 2 * s * t := by
    intro M N s t hM hN a b
    have hs : 0 ≤ s := (norm_nonneg _).trans (hM a 0)
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    nlinarith [mul_le_mul (hM a 0) (hN 0 b) (norm_nonneg _) hs,
      mul_le_mul (hM a 1) (hN 1 b) (norm_nonneg _) hs]
  have e : (x * X * y).1 - X.1 = P * X.1 + X.1 * Q + P * X.1 * Q := by
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, hP, hQ]
    noncomm_ring
  have e' := congrFun (congrFun e i) j
  simp only [Matrix.sub_apply, Matrix.add_apply] at e'
  rw [e']
  have h1 := hmul P X.1 w B hPb hX
  refine (norm_add₃_le).trans ?_
  nlinarith [h1 i j, hmul X.1 Q B w hX hQb i j, hmul _ Q _ w h1 hQb i j,
    mul_le_mul_of_nonneg_right hw (mul_nonneg hw0 hB)]

omit [MeasurableSpace SL(2, ℂ)] [BorelSpace SL(2, ℂ)] in
/-- Small two-sided translates of balanced matrices are balanced. -/
theorem mul_mul_mem_balanced {R C w : ℝ} (hC : 1 ≤ C) (hw : 16 * w * C ^ 2 ≤ 1)
    {x y X : SL(2, ℂ)} (hx : x ∈ nearOne w) (hy : y ∈ nearOne w) (hX : X ∈ balanced R C) :
    x * X * y ∈ balanced R (2 * C) := by
  have hw0 : 0 ≤ w := (norm_nonneg _).trans (hx 0 0)
  have hw1 : w ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hC (mul_nonneg hw0 (by linarith : 0 ≤ C))]
  have hN := Real.exp_pos (R / 2)
  set N := Real.exp (R / 2)
  have h := norm_mul_mul_sub_le hw1 hx hy hX.1
  have hsmall : 8 * w * (C * N) ≤ N / (2 * C) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hhalf : N / (2 * C) ≤ C * N := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul hC hC zero_le_one (by linarith : (0 : ℝ) ≤ C)]
  refine ⟨fun i j => ?_, ?_⟩
  · have := (norm_le_norm_add_norm_sub' ((x * X * y).1 i j) (X.1 i j)).trans
      (add_le_add (hX.1 i j) (h i j))
    linarith
  · have := norm_sub_norm_le (X.1 1 1) ((x * X * y).1 1 1)
    rw [norm_sub_rev] at this
    have h2 : N / C = 2 * (N / (2 * C)) := by field_simp
    linarith [hX.2, h 1 1]

variable {μ Γ} in
/-- **Counting in balanced sets.** -/
theorem exists_count_balanced [DiscreteTopology Γ] [CompactSpace (SL(2, ℂ) ⧸ Γ)]
    (hdec : HasCorrelationDecay μ Γ) :
    ∃ c > (0 : ℝ), ∃ q > (0 : ℝ), ∀ C₀ ≥ (1 : ℝ), ∃ C C₁ R₀ : ℝ, C₀ ≤ C₁ ∧ ∀ R ≥ R₀,
      ∀ (g₀ g₁ : SL(2, ℂ)) (L : ℝ) (Φ : SL(2, ℂ) → ℝ), 0 ≤ L → Measurable Φ →
        (∀ X, |Φ X| ≤ 1) → Function.support Φ ⊆ balanced R C₀ →
        (∀ w ∈ Ioc (0 : ℝ) 1, ∀ x ∈ nearOne w, ∀ y ∈ nearOne w, ∀ X,
          |Φ (x * X * y) - Φ X| ≤ L * w) →
        |(∑' γ : Γ, Φ (g₀⁻¹ * γ * g₁)) - c * ∫ X, Φ X ∂μ| ≤
          C * (L + 1) * Real.exp (-(q * R)) * μ.real (balanced R C₁) := by
  obtain ⟨K, hK, hKΓ⟩ := exists_isCompact_forall_mul_mem Γ
  obtain ⟨c, hc, q, hq, p, D, hdec⟩ := hdec K hK
  set p' := max p 1 with hp'
  have hp1 : 0 < p' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set κ := q / (4 * p') with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨c, hc, min κ (q / 4), lt_min hκ0 (by positivity), fun C₀ hC₀ => ?_⟩
  set η := 1 / (64 * C₀ ^ 2) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨A, hA⟩ := exists_ncard_le μ (Γ := Γ) hK (isCompact_nearOne η) (nearOne_mem_nhds hη0)
  refine ⟨max A 0 + max D 0 * C₀ ^ q, 4 * C₀, max 0 (Real.log (16 * C₀ ^ 2) / κ), by linarith,
    fun R hR g₀ g₁ L Φ hL hΦm hΦ1 hΦS hosc => ?_⟩
  have hR0 : 0 ≤ R := (le_max_left _ _).trans hR
  set w := Real.exp (-(κ * R)) with hw
  have hw0 : 0 < w := Real.exp_pos _
  have hw1 : w ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hwC : 16 * w * C₀ ^ 2 ≤ 1 := by
    have h1 : Real.log (16 * C₀ ^ 2) ≤ κ * R := by
      have := (le_max_right 0 _).trans hR
      rw [div_le_iff₀ hκ0] at this
      linarith
    rw [Real.log_le_iff_le_exp (by positivity)] at h1
    rw [hw, Real.exp_neg, mul_comm (16 : ℝ), mul_assoc, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
    exact h1
  obtain ⟨ρ, hρc, hρs, hρU, hρ0, hρ1, hcorr⟩ := hdec w ⟨hw0, hw1⟩
  obtain ⟨γ₀, hγ₀, hk₀⟩ := hKΓ g₀
  obtain ⟨γ₁, hγ₁, hk₁⟩ := hKΓ g₁
  set e : Γ ≃ Γ := (Equiv.mulLeft (⟨γ₀, hγ₀⟩ : Γ)).trans (Equiv.mulRight (⟨γ₁, hγ₁⟩⁻¹ : Γ))
  have hre : ∑' γ : Γ, Φ (g₀⁻¹ * γ * g₁) = ∑' γ : Γ, Φ ((γ₀ * g₀)⁻¹ * γ * (γ₁ * g₁)) := by
    rw [← e.tsum_eq fun γ : Γ => Φ ((γ₀ * g₀)⁻¹ * γ * (γ₁ * g₁))]
    refine tsum_congr fun γ => congrArg Φ ?_
    simp [e, mul_assoc]
  have hN := Real.exp_pos (R / 2)
  set N := Real.exp (R / 2) with hNdef
  have hS' : IsCompact (balanced R (2 * C₀)) := isCompact_balanced R _
  have hmove : ∀ x ∈ nearOne w, ∀ y ∈ nearOne w, ∀ δ, Φ (x * δ * y) ≠ 0 →
      δ ∈ balanced R (2 * C₀) := fun x hx y hy δ hδ => by
    have := mul_mul_mem_balanced hC₀ hwC (inv_mem_nearOne hx) (inv_mem_nearOne hy) (hΦS hδ)
    rwa [show x⁻¹ * (x * δ * y) * y⁻¹ = δ by group] at this
  set E := max D 0 * C₀ ^ q * Real.exp (-(q / 4 * R))
  have hE : ∀ g, Φ g ≠ 0 → |(∑' γ : Γ, ∫ h, ρ (g⁻¹ * h * γ * (γ₁ * g₁)) *
      ρ (h * (γ₀ * g₀)) ∂μ) - c| ≤ E := fun g hg => by
    refine (hcorr _ hk₀ _ hk₁ g⁻¹).trans ?_
    have h11 : N / C₀ ≤ ‖(g⁻¹).1‖ := by
      refine (hΦS hg).2.trans ?_
      have := Matrix.norm_entry_le_entrywise_sup_norm (g⁻¹).1 (i := 0) (j := 0)
      rw [coe_inv_entries] at this ⊢
      simpa using this
    have hpos : 0 < N / C₀ := by positivity
    have hwp : w ^ (-p) ≤ w ^ (-p') :=
      Real.rpow_le_rpow_of_exponent_ge hw0 hw1 (neg_le_neg (le_max_left _ _))
    calc D * w ^ (-p) * ‖(g⁻¹).1‖ ^ (-q) ≤ max D 0 * w ^ (-p') * (N / C₀) ^ (-q) := by
          refine mul_le_mul (mul_le_mul (le_max_left _ _) hwp (by positivity) (le_max_right _ _))
            (Real.rpow_le_rpow_of_nonpos hpos h11 (by linarith)) (by positivity) (by positivity)
      _ = max D 0 * C₀ ^ q * (Real.exp (q / 4 * R) * Real.exp (-(q / 2 * R))) := by
          rw [hw, ← Real.exp_mul, Real.div_rpow hN.le (by linarith), hNdef, ← Real.exp_mul,
            Real.rpow_neg (by linarith : (0 : ℝ) ≤ C₀), div_inv_eq_mul,
            show -(κ * R) * -p' = q / 4 * R by rw [hκ]; field_simp,
            show R / 2 * -q = -(q / 2 * R) by ring]
          ring
      _ = E := by rw [← Real.exp_add]; simp only [E]; ring_nf
  have hmain := abs_tsum_sub_le μ (Γ := Γ) (M := 1) (e := L * w) (E := E) (c := c)
    (g₀ := γ₀ * g₀) (g₁ := γ₁ * g₁) hρc hρs hρU
    (fun i j => by simpa using hw0.le) (fun x hx => inv_mem_nearOne hx) hρ0 hρ1 hΦm
    (isCompact_balanced R C₀) hΦS hΦ1 hS' hmove
    (fun x hx y hy δ _ => hosc w ⟨hw0, hw1⟩ x hx y hy δ) hE
  rw [← hre] at hmain
  refine hmain.trans ?_
  set V := μ.real (balanced R (4 * C₀))
  have hV0 : 0 ≤ V := measureReal_nonneg
  have hsubV : balanced R (2 * C₀) * nearOne η ⊆ balanced R (4 * C₀) := by
    rintro _ ⟨X, hX, y, hy, rfl⟩
    have := mul_mul_mem_balanced (w := η) (by linarith : (1 : ℝ) ≤ 2 * C₀)
      (le_of_eq (by rw [hη]; field_simp; ring)) (x := 1)
      (fun i j => by simpa using hη0.le) hy hX
    rw [show 2 * (2 * C₀) = 4 * C₀ by ring, one_mul] at this
    exact this
  have hcard : ({γ : Γ | (γ₀ * g₀)⁻¹ * γ * (γ₁ * g₁) ∈ balanced R (2 * C₀)}.ncard : ℝ) ≤
      max A 0 * V := by
    refine (hA _ hS' _ _ hk₁).trans ?_
    refine mul_le_mul (le_max_left _ _) (measureReal_mono hsubV
      (isCompact_balanced R _).measure_lt_top.ne) measureReal_nonneg (le_max_right _ _)
  have hint : ∫ X, |Φ X| ∂μ ≤ V := by
    have hb := isCompact_balanced R (4 * C₀)
    have hsub : balanced R C₀ ⊆ balanced R (4 * C₀) := fun X hX => ⟨fun i j => (hX.1 i j).trans
      (by nlinarith), (div_le_div_of_nonneg_left hN.le (by linarith) (by linarith)).trans hX.2⟩
    have h1 : ∫ X, |Φ X| ∂μ ≤ ∫ X, (balanced R (4 * C₀)).indicator (fun _ => (1 : ℝ)) X ∂μ := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun X => abs_nonneg _)
        ((integrable_indicator_iff hb.measurableSet).2 (integrableOn_const hb.measure_lt_top.ne))
        (Filter.Eventually.of_forall fun X => ?_)
      rcases eq_or_ne (Φ X) 0 with h | h
      · simp only [h, abs_zero]; exact indicator_nonneg (fun _ _ => zero_le_one) _
      · rw [indicator_of_mem (hsub (hΦS h))]; exact hΦ1 X
    rwa [integral_indicator_const _ hb.measurableSet, smul_eq_mul, mul_one] at h1
  set r := Real.exp (-(min κ (q / 4) * R))
  have hwr : w ≤ r := Real.exp_le_exp.2 (by nlinarith [min_le_left κ (q / 4)])
  have hEr : E ≤ max D 0 * C₀ ^ q * r := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (by nlinarith [min_le_right κ (q / 4)]))
    (mul_nonneg (le_max_right _ _) (by positivity))
  have hDC : 0 ≤ max D 0 * C₀ ^ q := mul_nonneg (le_max_right _ _) (by positivity)
  calc L * w * _ + E * ∫ X, |Φ X| ∂μ
      ≤ L * r * (max A 0 * V) + max D 0 * C₀ ^ q * r * V := by
        refine add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hwr hL) hcard
          (Nat.cast_nonneg _) (by positivity)) (mul_le_mul hEr hint
          (integral_nonneg fun _ => abs_nonneg _) (by positivity))
    _ ≤ (max A 0 + max D 0 * C₀ ^ q) * (L + 1) * r * V := by
        have : 0 ≤ r * V := by positivity
        nlinarith [mul_nonneg (mul_nonneg hDC hL) this, mul_nonneg (le_max_right A 0) this]

end Hyperbolic.GoodPants
