/-
Non-collapsing of bubbling-off solutions from coordinates along the horns.
-/
import Canon.Lemmas.Riemannian.Entropy.LowerBound
import Canon.Lemmas.Riemannian.Surgery.Entropy.GlobalBound
import Canon.Lemmas.Riemannian.Surgery.Entropy.SurgeryLoss

/-!
# Non-collapsing of bubbling-off solutions

The constant of non-collapsing depends only on the bound of the entropy of the initial metric
and on the constant of the gain of entropy beyond the levels of a horn. For given constants of
the horns, horizon and radius, a small `h` makes the sum of all losses at surgeries with
threshold `Θ ≤ D / h²` less than `1` at all scales at once, so the solution is not collapsed at
any smaller radius and its entropy is bounded below at all times.

* `Riemannian.Surgery.Stage.exists_entropyGe`: the entropy of a metric is bounded below.
* `Riemannian.Surgery.History.exists_isNoncollapsed_entropyGe`: non-collapsing, and the bound of
  the entropy at all times.
-/

open scoped Manifold ContDiff
open Bundle Set MeasureTheory

noncomputable section

namespace Riemannian.Surgery

universe u

open Coord (Space)

/-- The entropy at time zero of the stages that start from a given metric is bounded below at
bounded scales. -/
theorem Stage.exists_entropyGe (X : ClosedThree.{u}) (g : X.Metric) (b : ℝ) :
    ∃ μ ≤ (0 : ℝ), ∀ (f : ℝ) (G : ℝ → X.Metric) (hG : IsRicciFlowOn G (Icc 0 f)), G 0 = g →
      ∀ τ ∈ Ioc 0 b, Stage.EntropyGe ⟨X, 0, f, G, hG⟩ 0 τ μ := by
  let _ : MeasurableSpace X.carrier := borel _
  have : BorelSpace X.carrier := ⟨rfl⟩
  obtain ⟨C, hC⟩ := Global.exists_le_entropy g (by norm_num) b
  refine ⟨min (-C) 0, min_le_right _ _, fun f G hG h0 τ hτ w hw hpos m₁ m₂ hone => ?_⟩
  obtain rfl : m₁ = borel _ := BorelSpace.measurable_eq
  subst h0
  exact (min_le_left _ _).trans (hC τ hτ w hw hpos hone)

/-- **Non-collapsing of bubbling-off solutions.** For each bound `μ` of the initial entropy and
constant `C` of the horns there are `κ` and `ν` with this: for all bounds `b` of the scales,
constants of the horns, horizon and `D`, if `h` is small, `Θ ≤ D / h²`, every surgery has its
coordinate along the horns with entropy at least `τ R₀ ρ^j / 2 - C` beyond its levels, and there
were canonical neighbourhoods at the surgeries, then the solution is `κ`-noncollapsed below every
radius `σ` with `T + σ² ≤ b`, and its entropy at all times and the scales up to `b - T` is at least
`ν`. -/
theorem History.exists_isNoncollapsed_entropyGe : ∀ μ C : ℝ, ∃ κ > (0 : ℝ), ∃ ν : ℝ,
    ∀ b Λ ρ R₀ T₀ D : ℝ, 1 ≤ ρ → ρ ^ 3 ≤ 2 → 0 ≤ R₀ → ∃ h₀ > (0 : ℝ),
    ∀ {P : SurgeryParams} {S : Stage.{u}} {H : History S} {c : ℝ}, 0 < P.h → P.h ≤ h₀ →
      P.T ≤ T₀ → Real.exp 4 ≤ P.Θ → P.Θ ≤ D / P.h ^ 2 →
      (∀ (A B : Stage.{u}) (old : OpenPartialHomeomorph B.space.carrier A.space.carrier),
        IsSurgery P A B old → A.IsValid P → B.IsValid P →
        HasCanonicalNeighbourhoods (A.metric A.finish) P.ε P.C P.r →
        HasCanonicalNeighbourhoods (B.metric B.start) P.ε P.C P.r → ∀ τ ∈ Ioc 0 b,
        ∃ (N : ℕ) (s : B.space.carrier → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s ∧
          {x | s x ≤ 2 * N + 1} ⊆ old.source ∧ (P.h ^ 2)⁻¹ ≤ Λ * (R₀ * ρ ^ N) ∧
          (∀ j ≤ N, ∀ x, 2 * (j : ℝ) < s x → s x < 2 * j + 1 →
            32 * angleSpeed * Global.gradInner (B.metric B.start) s s x ≤ R₀ * ρ ^ j) ∧
          ∀ [MeasurableSpace B.space.carrier] [BorelSpace B.space.carrier], ∀ j ≤ N,
            ∀ v : B.space.carrier → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ v →
              (∀ x, s x ≤ 2 * (j : ℝ) → v x = 0) →
              (τ * R₀ * ρ ^ j / 2 - C) *
                  (∫ x, v x ^ 2 ∂(Riemannian.volumeMeasure (B.metric B.start))) +
                Real.negMulLog (∫ x, v x ^ 2 ∂(Riemannian.volumeMeasure (B.metric B.start))) ≤
                  Global.entropySq (B.metric B.start) τ v) →
      H.IsBubblingOff P → H.CanonicalBefore P c → S.start < c →
      (∀ τ ∈ Ioc 0 b, H.first.EntropyGe 0 τ μ) →
      (∀ σ : ℝ, T₀ + σ ^ 2 ≤ b → H.IsNoncollapsed κ σ) ∧
        H.ForallTimes fun A s => ∀ τ ∈ Ioc 0 (b - T₀), A.EntropyGe s τ ν := by
  obtain ⟨c₀, hc₀, C₁, hC₁⟩ := History.exists_mul_pow_le_volume
  intro μ C
  refine ⟨Real.exp (min μ (-C - 8) - 1 - C₁), Real.exp_pos _, min μ (-C - 8) - 1,
    fun b Λ ρ R₀ T₀ D hρ hρ3 hR₀ => ?_⟩
  set K := |(b * R₀ + 2) * Λ ^ 4 * R₀ ^ 4| * (1 + 326 * |T₀ * D|)
  refine ⟨min 1 (K + 1)⁻¹, lt_min one_pos (by positivity),
    fun {P S H c} hh hh₀ hT hΘ hΘD hdata hH hCN hc hinit => ?_⟩
  set E := |(b * R₀ + 2) * Λ ^ 4 * R₀ ^ 4| * P.h ^ 8 with hE'
  have hE : 0 ≤ E := by positivity
  have hh1 : P.h ≤ 1 := hh₀.trans (min_le_left _ _)
  have hKh : K * P.h ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left (hh₀.trans (min_le_right _ _)) (by positivity)) ?_
    rw [← div_eq_mul_inv]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  -- the total loss before the horizon
  have hloss : ∀ t ∈ Icc 0 T₀, E * (1 + 326 * t * P.Θ) ≤ 1 := fun t ht => by
    have h1 : t * P.Θ * P.h ^ 2 ≤ |T₀ * D| := by
      have hΘ' := (le_div_iff₀ (pow_pos hh 2)).1 hΘD
      calc t * P.Θ * P.h ^ 2 = t * (P.Θ * P.h ^ 2) := by ring
        _ ≤ T₀ * D := mul_le_mul ht.2 hΘ'
            (mul_nonneg ((Real.exp_pos 4).le.trans hΘ) (sq_nonneg _)) (ht.1.trans ht.2)
        _ ≤ _ := le_abs_self _
    have h2 : P.h ^ 2 * (1 + 326 * t * P.Θ) ≤ 1 + 326 * |T₀ * D| := by
      linarith [pow_le_one₀ (n := 2) hh.le hh1]
    calc E * (1 + 326 * t * P.Θ)
        = |(b * R₀ + 2) * Λ ^ 4 * R₀ ^ 4| * P.h ^ 6 * (P.h ^ 2 * (1 + 326 * t * P.Θ)) := by
          rw [hE']
          ring
      _ ≤ |(b * R₀ + 2) * Λ ^ 4 * R₀ ^ 4| * P.h * (1 + 326 * |T₀ * D|) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_of_le_one hh.le hh1 (by norm_num))
            (abs_nonneg _)) h2 (mul_nonneg (sq_nonneg _) (add_nonneg zero_le_one (mul_nonneg
              (mul_nonneg (by norm_num) ht.1) ((Real.exp_pos 4).le.trans hΘ)))) (by positivity)
      _ = K * P.h := by ring
      _ ≤ 1 := hKh
  -- the loss at one surgery
  have hone : ∀ (A B : Stage.{u}) (old : OpenPartialHomeomorph B.space.carrier A.space.carrier),
      IsSurgery P A B old → A.IsValid P → B.IsValid P →
      HasCanonicalNeighbourhoods (A.metric A.finish) P.ε P.C P.r →
      HasCanonicalNeighbourhoods (B.metric B.start) P.ε P.C P.r →
      ∀ τ ∈ Ioc 0 b, ∀ ν ≤ min μ (-C - 8), A.EntropyGe A.finish τ ν →
        B.EntropyGe B.start τ (ν - E) := fun A B old hsurg hA hB hCNA hCNB τ hτ' ν hν hAν => by
    obtain ⟨N, f, hf, hsub, htop, hgrad, hin⟩ := hdata A B old hsurg hA hB hCNA hCNB τ hτ'
    refine (entropyGe_of_isSurgery hsurg hh hρ hρ3 hR₀ hτ' (hν.trans (min_le_right _ _)) hf
      hsub htop hgrad (fun j hj v hv hv0 => hin j hj v hv hv0) hAν).mono ?_
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) ν
  have hTP : P.T ∈ Icc 0 T₀ :=
    ⟨hH.isValid.start_nonneg.trans (S.start_lt_finish.le.trans hH.isValid.finish_le), hT⟩
  refine ⟨fun σ hσ => ?_, (History.forallTimes_entropyGe hΘ hE (sub_le_sub_left hT b) hone hH hCN
    hc fun τ hτ => (hinit τ hτ).mono (min_le_left μ (-C - 8))).imp fun A s h τ hτ =>
      (h τ hτ).mono (by linarith [hloss P.T hTP])⟩
  clear hTP
  -- the radii below `σ` on the last stage
  have key : ∀ {S : Stage.{u}} {H : History S}, H.IsBubblingOff P → H.CanonicalBefore P c →
      S.start < c →
      (∀ τ ∈ Ioc 0 b, H.first.EntropyGe 0 τ μ) → ∀ t ∈ Icc S.start S.finish,
      ∀ (x : S.space.carrier) (s : ℝ), 0 < s → s ≤ σ →
        S.IsNoncollapsedAt (Real.exp (min μ (-C - 8) - 1 - C₁)) t x s := by
    intro S H hH hCN hc hinit t ht x s hs hsσ hRm _ _
    have htT : t ∈ Icc 0 T₀ := ⟨hH.isValid.start_nonneg.trans ht.1,
      ht.2.trans (hH.isValid.finish_le.trans hT)⟩
    have hτ : (c₀ * s) ^ 2 ≤ b - t := by
      have h2 := pow_le_pow_left₀ (mul_nonneg hc₀.1.le hs.le)
        ((mul_le_of_le_one_left hs.le hc₀.2).trans hsσ) 2
      linarith [htT.2]
    refine le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.2 (by linarith [hloss t htT])) (pow_nonneg hs.le 3)))
      (hC₁ hΘ hE hone hH hCN hc
        (fun τ hτ' => (hinit τ hτ').mono (min_le_left μ (-C - 8))) t ht x s hs hτ hRm s
        (right_mem_Ioc.2 hs))
  -- all stages
  induction H with
  | start S => exact key hH hCN hc hinit
  | surgery H B old ih =>
    rename_i A
    have hlt : A.start < B.start := hH.2.1.time_eq ▸ A.start_lt_finish
    exact ⟨ih hH.1 hCN.1 (hlt.trans hc) hinit,
      key hH hCN hc hinit⟩

end Riemannian.Surgery
