import Canon.Lemmas.SeibergWitten.DiscSurface.WallUnion
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Walls that go on along an axis

An operator with walls behind the edges of a page is given up to some place behind the left edge.
From there on it is the operator along an axis, whose coefficients depend on the distance from the
edge only. We show that both together are an operator with walls, once the coefficients are changed
far away, and that a long piece of the axis is a barrier.

## Main results

* `SeibergWitten.DiscSurface.isWallOperator_of_re`: walls with constant coefficients on lines.
* `SeibergWitten.DiscSurface.exists_isWallOperator_axis`: **walls that go on along an axis**.
-/

open Complex MeasureTheory Set
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.DiscSurface

/-- Walls behind the left edge whose coefficients depend on the distance from the edge only. -/
theorem isWallOperator_of_re {K κ ℓ r σ : ℝ} {f g : ℝ → ℝ} {V : Set ℂ} {B : Set ℝ} (hσ : |σ| = 1)
    (hK : 0 ≤ K) (hr : 0 < r) (hℓ : 0 < ℓ) (hV : ∀ z ∈ V, 0 ≤ κ ∧ z.re < 0) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hB : MeasurableSet B) (hB' : volume B ≤ ENNReal.ofReal (K * r))
    (h : ∀ z ∈ V, z.re ∈ B → -(K / r) ≤ f z.re ∧ |g z.re| ≤ K / r)
    (h' : ∀ z ∈ V, z.re ∉ B → r⁻¹ ≤ f z.re ∧ g z.re = 0) :
    IsWallOperator K κ ℓ r σ 1 (-1) V B (fun z => f z.re) (fun z => g z.re)
      (fun _ => I • 1) (fun _ => (σ : ℂ) • 1)
      fun z => g z.re • (1 - (conjCLE : ℂ →L[ℝ] ℂ)) - f z.re • (I • (conjCLE : ℂ →L[ℝ] ℂ)) := by
  have hre {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun z : ℂ => f z.re :=
    hf.comp reCLM.contDiff
  have hd {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (z : ℂ) : fderiv ℝ (fun z : ℂ => f z.re) z I = 0 := by
    have h1 := ((hf.differentiable (by simp) z.re).hasFDerivAt.comp z reCLM.hasFDerivAt).fderiv
    exact (congrArg (fun L : ℂ →L[ℝ] ℝ => L I) h1).trans (by simp)
  have hS : ContDiff ℝ ∞ fun z : ℂ => g z.re • (1 - (conjCLE : ℂ →L[ℝ] ℂ)) -
      f z.re • (I • (conjCLE : ℂ →L[ℝ] ℂ)) :=
    ((hre hg).smul contDiff_const).sub ((hre hf).smul contDiff_const)
  refine ⟨hσ, fun _ => 1, fun _ => σ, _, contDiffOn_const, contDiffOn_const, hS.contDiffOn,
    ⟨by simp, by simp, hB, hB', (hre hf).contDiffOn, (hre hg).contDiffOn,
      hS.continuous.continuousOn, fun z hz h1 => absurd (hV z hz).2 h1.1.not_gt, fun z hz h1 => ?_,
      fun z hz h1 _ => ?_, fun z hz h1 a => ?_, fun z hz h1 => absurd (hV z hz).2 ?_⟩,
      fun z hz => ?_⟩
  · have := (hV z hz).1
    have := div_nonneg hK hr.le
    refine ⟨(h z hz h1).1, (h z hz h1).2, ?_, ?_⟩
    · rw [hd hf, abs_zero]
      positivity
    · rw [hd hg, abs_zero]
      positivity
  · have h2 := (h' z hz h1).1
    refine ⟨h2, (h' z hz h1).2, ?_, hd hg z⟩
    rw [hd hf, abs_zero]
    exact mul_nonneg (hV z hz).1 ((inv_pos.2 hr).le.trans h2)
  · refine (norm_le_zero_iff.2 ?_).trans (by positivity)
    simp
    ring
  · linarith
  · simp [hK]

/-- **A wall that goes on along an axis**, with a barrier. -/
theorem exists_isWallOperator_axis {κ ℓ K T l a₀ a₁ b₁ : ℝ} {γ : ℝ → ℝ} (hκ : 0 ≤ κ) (hℓ : 0 < ℓ)
    (hK : 1 ≤ K) (hT : 0 < T) (hγ : ContDiff ℝ ∞ γ) (hγ' : ∀ t, 0 < deriv γ t)
    (hγT : ∀ t ≤ -T, γ t = l + (t + T)) (ha : a₀ + 1 < a₁) (hab : a₁ < b₁) (hb : b₁ < l) :
    ∃ K' α₀ : ℝ, 1 ≤ K' ∧ ∃ μ₀ > 0, ∀ {σ μ c D : ℝ} {ρ m₀ c₀ : ℝ → ℝ} {B : Set ℝ} {m c' : ℂ → ℝ}
      {A A' Q : ℂ → ℂ →L[ℝ] ℂ}, |σ| = 1 → 0 < μ → μ ≤ μ₀ → c ∈ Icc (1 / 2) 1 → μ < D →
      μ * (Real.log μ⁻¹ - K) ≤ D →
      -- the coefficients along the axis
      ContDiff ℝ ∞ m₀ → ContDiff ℝ ∞ c₀ → (∀ t ∈ Ico 0 1, m₀ t = 0 ∧ c₀ t = 0) →
      (∀ t ∈ Icc (-T) 0, |m₀ t| ≤ K ∧ |c₀ t| ≤ K) → (∀ t ≤ -T, m₀ t = ρ (γ t) ∧ c₀ t = 0) →
      (∀ t ∈ Icc a₀ b₁, 1 ≤ ρ t) → (∀ t ∈ Icc b₁ l, |ρ t| ≤ K) →
      -- the operator behind the edge
      (∀ (J : Set ℝ) (κ' : ℝ), (∀ x ∈ J, K * Real.exp (-κ / 2 * |x|) ≤ κ') →
        IsWallOperator K κ' ℓ (2 * μ) σ 1 (-1)
          {z | z.re ∈ Ioo (-D / c) (ℓ - 2 * μ) ∧ z.im ∈ J} B m c' A A' Q) →
      (∀ z : ℂ, z.re ∈ Ioo (-D / c) 0 → z.re ∉ B → c / μ ≤ m z) →
      (∀ z : ℂ, z.re ∈ Ioo (-D / c) (-(D - μ) / c) →
        m z = 0 ∧ c' z = 0 ∧ Q z = 0 ∧ ∀ b, A z b = I * b ∧ A' z b = σ * b) →
      let τ (x : ℝ) : ℝ := (D + c * x) / μ
      ∃ (B₁ : Set ℝ) (m₁ c₁ : ℂ → ℝ) (A₁ A₁' Q₁ : ℂ → ℂ →L[ℝ] ℂ) (x₀ x₁ : ℝ),
        γ (τ x₀) = b₁ ∧ γ (τ x₁) = a₁ ∧
        (∀ (J : Set ℝ) (κ' : ℝ), (∀ x ∈ J, K' * Real.exp (-κ / 2 * |x|) ≤ κ') →
          IsWallOperator K' κ' (ℓ / 2) (2 * μ) σ 1 (-1)
            {z | z.im ∈ J ∧ z.re < ℓ / 2} B₁ m₁ c₁ A₁ A₁' Q₁) ∧
        (∀ α : ℝ, 0 ≤ α → α + α₀ ≤ ∫ t in a₁..b₁, ρ t →
          IsBarrier α (2 * μ) {z | z.re < ℓ / 2} B₁ m₁ x₀ x₁) ∧
        (∀ z : ℂ, z.re ∈ Ioo (-D / c) (ℓ / 2) →
          m₁ z = m z ∧ c₁ z = c' z ∧ A₁ z = A z ∧ A₁' z = A' z ∧ Q₁ z = Q z) ∧
        ∀ z : ℂ, z.re < -(D - μ) / c → a₀ + 1 ≤ γ (τ z.re) → m₁ z = c / μ * m₀ (τ z.re) ∧
          c₁ z = c / μ * c₀ (τ z.re) ∧ ∀ b, A₁ z b = I * b ∧ A₁' z b = σ * b ∧ Q₁ z b =
            (c / μ : ℝ) * (c₀ (τ z.re) * (b - conj b) - m₀ (τ z.re) * I * conj b) := by
  have hmono : StrictMono γ := strictMono_of_deriv_pos hγ'
  let d := 1 + l + T - b₁
  have hd : 0 < d := by
    simp only [d]
    linarith
  let K₁ := 2 * K + d
  let χ (s : ℝ) := Real.smoothTransition (2 * (s - a₀) - 1)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hχ₀ {s : ℝ} (hs : s < a₀) : χ s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have hχ₁ {s : ℝ} (hs : a₀ + 1 ≤ s) : χ s = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  refine ⟨2 * K₁, K * d + 2 * K + K ^ 2 + K + 1, by simp only [K₁]; linarith, ℓ / 4, by positivity,
    ?_⟩
  intro σ μ c D ρ m₀ c₀ B m c' A A' Q hσ hμ hμ₀ hc hμD hD hm₀ hc₀ h01 hT0 hTρ hρ hρ' hop hB hfar τ
  have hc0 : 0 < c := by linarith [hc.1]
  let m₂ (t : ℝ) := 1 + χ (γ t) * (m₀ t - 1)
  have hm₂ : ContDiff ℝ ∞ m₂ := contDiff_const.add ((hχ.comp hγ).mul (hm₀.sub contDiff_const))
  have hτ : ContDiff ℝ ∞ τ := by
    simp only [τ]
    fun_prop
  let f (x : ℝ) := c / μ * m₂ (τ x)
  let g (x : ℝ) := c / μ * c₀ (τ x)
  let x₀ := (μ * (b₁ - l - T) - D) / c
  let x₁ := (μ * (a₁ - l - T) - D) / c
  let y := -(D - μ / 2) / c
  let B' := Ico x₀ (-(D - μ) / c)
  have hK₁ : 2 * K + d = K₁ := rfl
  have hf : ContDiff ℝ ∞ f := contDiff_const.mul (hm₂.comp hτ)
  have hg : ContDiff ℝ ∞ g := contDiff_const.mul (hc₀.comp hτ)
  have hτm : StrictMono τ := fun x x' h => by
    simp only [τ]
    gcongr
  have hτ₀ : τ x₀ = b₁ - l - T := by
    simp only [τ, x₀]
    field_simp
    ring
  have hτ₁ : τ x₁ = a₁ - l - T := by
    simp only [τ, x₁]
    field_simp
    ring
  have hγ₀ : γ (τ x₀) = b₁ := by
    rw [hτ₀, hγT _ (by linarith)]
    ring
  have hγ₁ : γ (τ x₁) = a₁ := by
    rw [hτ₁, hγT _ (by linarith)]
    ring
  have hlt {x : ℝ} (hx : x < -(D - μ) / c) : τ x < 1 := by
    rw [lt_div_iff₀ hc0] at hx
    exact (div_lt_one hμ).2 (by linarith)
  have hpos {x : ℝ} (hx : -D / c < x) : 0 < τ x := by
    rw [div_lt_iff₀ hc0] at hx
    exact div_pos (by linarith) hμ
  have hneg {x : ℝ} (hx : x < -(D - μ) / c) : x < 0 :=
    hx.trans (div_neg_of_neg_of_pos (by linarith) hc0)
  have hm {t : ℝ} (ht : a₀ + 1 ≤ γ t) : m₂ t = m₀ t := by
    simp only [m₂, hχ₁ ht]
    ring
  -- the coefficients on both sides of `x₀`
  have hfar₀ {x : ℝ} (hx : x < x₀) : 1 ≤ m₂ (τ x) ∧ c₀ (τ x) = 0 := by
    have h1 : τ x < -T := (hτm hx).trans_le (by linarith)
    have h2 : γ (τ x) < b₁ := (hmono (hτm hx)).trans_eq hγ₀
    refine ⟨?_, (hTρ _ h1.le).2⟩
    rcases lt_or_ge (γ (τ x)) a₀ with h3 | h3
    · simp [m₂, hχ₀ h3]
    · have h4 := hρ _ ⟨h3, h2.le⟩
      rw [← (hTρ _ h1.le).1] at h4
      exact le_add_of_nonneg_right (mul_nonneg (Real.smoothTransition.nonneg _) (by linarith))
  have hnear {x : ℝ} (hx : x₀ ≤ x) (hx' : x < -(D - μ) / c) :
      m₂ (τ x) = m₀ (τ x) ∧ |m₀ (τ x)| ≤ K ∧ |c₀ (τ x)| ≤ K := by
    have h1 : b₁ ≤ γ (τ x) := hγ₀.symm.trans_le (hmono.monotone (hτm.monotone hx))
    refine ⟨hm (by linarith), ?_⟩
    rcases le_total (τ x) (-T) with h2 | h2
    · obtain ⟨h3, h4⟩ := hTρ _ h2
      rw [h3, h4, abs_zero]
      exact ⟨hρ' _ ⟨h1, by rw [hγT _ h2]; linarith⟩, by linarith⟩
    · rcases le_total (τ x) 0 with h3 | h3
      · exact hT0 _ ⟨h2, h3⟩
      · obtain ⟨h4, h5⟩ := h01 _ ⟨h3, hlt hx'⟩
        rw [h4, h5, abs_zero]
        exact ⟨by linarith, by linarith⟩
  have hy : -D / c < y := by
    simp only [y]
    gcongr
    linarith
  have hy' : y < -(D - μ) / c := by
    simp only [y]
    gcongr
    linarith
  have hx₀ : x₀ < -D / c := by
    simp only [x₀]
    gcongr
    linarith [mul_neg_of_pos_of_neg hμ (show b₁ - l - T < 0 by linarith)]
  -- both operators agree near the end of the given one
  have hjoin (z : ℂ) (hz : z.re ∈ Ioo (-D / c) (-(D - μ) / c)) : m z = f z.re ∧ c' z = g z.re ∧
      A z = I • 1 ∧ A' z = (σ : ℂ) • 1 ∧ Q z = g z.re • (1 - (conjCLE : ℂ →L[ℝ] ℂ)) -
        f z.re • (I • (conjCLE : ℂ →L[ℝ] ℂ)) := by
    obtain ⟨h1, h2, h3, h4⟩ := hfar z hz
    obtain ⟨h5, h6⟩ := h01 _ ⟨(hpos hz.1).le, hlt hz.2⟩
    have h7 : f z.re = 0 := by
      simp only [f]
      rw [(hnear (hx₀.trans hz.1).le hz.2).1, h5, mul_zero]
    have h8 : g z.re = 0 := by
      simp only [g]
      rw [h6, mul_zero]
    refine ⟨h1.trans h7.symm, h2.trans h8.symm, ?_, ?_, ?_⟩
    · ext1 b
      simp [(h4 b).1]
    · ext1 b
      simp [(h4 b).2]
    · ext1 b
      simp [h3, h7, h8]
  let B₁ := {t ∈ B' | t ≤ y} ∪ {t ∈ B | y < t}
  let m₁ (z : ℂ) := if z.re ≤ y then f z.re else m z
  have hwall (J : Set ℝ) (κ' : ℝ) (hJ : ∀ x ∈ J, 2 * K₁ * Real.exp (-κ / 2 * |x|) ≤ κ') :
      IsWallOperator (2 * K₁) κ' (ℓ / 2) (2 * μ) σ 1 (-1) {z | z.im ∈ J ∧ z.re < ℓ / 2} B₁ m₁
        (fun z => if z.re ≤ y then g z.re else c' z) (fun z => if z.re ≤ y then I • 1 else A z)
        (fun z => if z.re ≤ y then (σ : ℂ) • 1 else A' z) fun z => if z.re ≤ y then
          g z.re • (1 - (conjCLE : ℂ →L[ℝ] ℂ)) - f z.re • (I • (conjCLE : ℂ →L[ℝ] ℂ)) else Q z := by
    let J' : Set ℝ := {x | K * Real.exp (-κ / 2 * |x|) < κ'}
    let V : Set ℂ := {z | z.im ∈ J' ∧ z.re < ℓ / 2}
    have hJ' : IsOpen J' := isOpen_lt (by fun_prop) continuous_const
    have hV : IsOpen V := (hJ'.preimage continuous_im).inter (isOpen_Iio.preimage continuous_re)
    have hκ' (z) (hz : z ∈ V) : 0 ≤ κ' := le_trans (by positivity) hz.1.le
    have h1 : IsWallOperator K₁ κ' (ℓ / 2) (2 * μ) σ 1 (-1) {z ∈ V | -D / c < z.re} B m c' A A' Q :=
      (hop J' κ' fun x hx => hx.le).mono
        (fun z hz => ⟨⟨hz.2, hz.1.2.trans_le (by linarith)⟩, hz.1.1⟩) (by linarith) (by positivity)
          (by linarith) fun z hz => ⟨hz.1.2.le, hκ' z hz.1⟩
    have h2 := isWallOperator_of_re (K := K₁) (κ := κ') (ℓ := ℓ / 2) (r := 2 * μ)
      (V := {z ∈ V | z.re < -(D - μ) / c}) (B := B') hσ (by linarith) (by positivity)
        (by positivity) (fun z hz => ⟨hκ' z hz.1, hneg hz.2⟩) hf hg measurableSet_Ico ?_
          (fun z hz hz' => ?_) fun z hz hz' => ?_
    · exact (h1.union h2 hy hy' hV (by linarith) (by positivity) hκ' fun z _ => hjoin z).mono
        (fun z hz => ⟨lt_of_lt_of_le (by gcongr; linarith) (hJ _ hz.1), hz.2⟩) le_rfl
          (by positivity) le_rfl fun z hz => ⟨hz.2.le, le_trans (by positivity) (hJ _ hz.1)⟩
    · rw [Real.volume_Ico]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 : -(D - μ) / c - x₀ = μ * d / c := by
        simp only [x₀, d]
        field_simp
        ring
      have h4 : μ * d / c ≤ μ * K₁ / (1 / 2) := by
        gcongr
        · linarith
        · exact hc.1
      linarith
    · obtain ⟨h3, h4, h5⟩ := hnear hz'.1 hz'.2
      have h6 {v : ℝ} (hv : |v| ≤ K) : |c / μ * v| ≤ K₁ / (2 * μ) := by
        rw [abs_mul, abs_of_pos (div_pos hc0 hμ), show K₁ / (2 * μ) = 1 / μ * (K₁ / 2) by ring]
        gcongr
        · exact hc.2
        · linarith
      simp only [f, g, h3]
      exact ⟨(abs_le.1 (h6 h4)).1, h6 h5⟩
    · obtain ⟨h3, h4⟩ := hfar₀ (lt_of_not_ge fun h => hz' ⟨h, hz.2⟩)
      simp only [f, g, h4, mul_zero, and_true]
      have h5 : (2 * μ)⁻¹ ≤ c / μ := by
        rw [show (2 * μ)⁻¹ = 1 / 2 / μ by ring]
        gcongr
        exact hc.1
      exact h5.trans (le_mul_of_one_le_right (by positivity) h3)
  refine ⟨B₁, m₁, _, _, _, _, x₀, x₁, hγ₀, hγ₁, hwall, fun α hα hα' => ?_, fun z hz => ?_,
    fun z hz hz' => ?_⟩
  · have hx₁ : x₁ < x₀ := hτm.lt_iff_lt.1 (by rw [hτ₀, hτ₁]; linarith)
    have hy₀ : y < 0 := hneg hy'
    have hexp (x : ℝ) : Real.exp (-κ / 2 * |x|) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg x))
    have hcont (t : ℝ) : ContinuousOn (fun x : ℝ => m₁ (x + t * I)) (Iio (ℓ / 2)) := by
      obtain ⟨_, _, _, -, -, -, h1, -⟩ := (hwall univ (2 * K₁) fun x _ =>
        mul_le_of_le_one_right (by linarith) (hexp x)).exists_factors
      exact h1.contDiffOn_mass.continuousOn.comp (by fun_prop) fun x hx => by simpa using hx
    have hint (t : ℝ) {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
        IntervalIntegrable (fun x : ℝ => m₁ (x + t * I)) volume a b :=
      ((hcont t).mono fun x hx => (hx.2.trans (max_le ha hb)).trans_lt
        (by positivity)).intervalIntegrable
    -- the part in front of the layers
    have hρint (t : ℝ) : ∫ x in x₁..x₀, m₁ (x + t * I) = ∫ t in a₁..b₁, ρ t := by
      have h1 : EqOn (fun x : ℝ => m₁ (x + t * I))
          (fun x => c / μ * ρ (c / μ * x + (D / μ + l + T))) (uIcc x₁ x₀) := fun x hx => by
        rw [uIcc_of_le hx₁.le] at hx
        have h2 : τ x ≤ -T := (hτm.monotone hx.2).trans (by linarith)
        have h3 : γ (τ x) = c / μ * x + (D / μ + l + T) := by
          rw [hγT _ h2]
          simp only [τ]
          ring
        have h4 : a₁ ≤ γ (τ x) := hγ₁.symm.trans_le (hmono.monotone (hτm.monotone hx.1))
        have h5 : x ≤ y := by linarith [hx.2]
        simp [m₁, f, h5, hm (ha.le.trans h4), (hTρ _ h2).1, h3]
      rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_const_mul,
        ← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_add]
      congr 1
      · rw [← hγ₁, hγT _ (by linarith)]
        simp only [τ]
        ring
      · rw [← hγ₀, hγT _ (by linarith)]
        simp only [τ]
        ring
    refine ⟨hx₁.le, by linarith, ?_, fun z _ => ?_, fun z _ => ?_⟩
    · refine disjoint_left.2 ?_
      rintro x (hx | hx) hx'
      · exact hx.1.1.not_gt hx'
      · exact (hx₀.trans (hy.trans hx.2)).not_gt hx'
    · rw [hρint]
      have : 0 ≤ K * d + 2 * K + K ^ 2 + K + 1 := by positivity
      linarith
    · have h1 : -(K * d) ≤ ∫ x in x₀..y, m₁ (x + z.im * I) := by
        have h2 : ∫ _ in x₀..y, -(c / μ * K) = -((d - 1 / 2) * K) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          simp only [x₀, y, d]
          field_simp
          ring
        refine (show -(K * d) ≤ -((d - 1 / 2) * K) by linarith).trans (h2.symm.trans_le
          (intervalIntegral.integral_mono_on (hx₀.trans hy).le (by simp) (hint _ ?_ ?_)
            fun x hx => ?_))
        · linarith
        · linarith
        · obtain ⟨h3, h4, -⟩ := hnear hx.1 (hx.2.trans_lt hy')
          have h5 : m₁ (x + z.im * I) = c / μ * m₀ (τ x) := by simp [m₁, f, hx.2, h3]
          rw [h5, ← mul_neg]
          gcongr
          exact (abs_le.1 h4).1
      have h2 : D / μ - 1 / 2 - 2 * K - K ^ 2 ≤ ∫ x in y..0, m₁ (x + z.im * I) := by
        obtain ⟨_, _, _, -, -, -, h2, -⟩ := (hop univ K fun x _ =>
          mul_le_of_le_one_right (by linarith) (hexp x)).exists_factors
        have h3 : ∫ x in y..0, B.indicator 1 x ≤ K * (2 * μ) := by
          rw [intervalIntegral.integral_of_le hy₀.le, setIntegral_indicator h2.measurableSet]
          simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
          exact ENNReal.toReal_le_of_le_ofReal (by positivity)
            ((measure_mono inter_subset_right).trans h2.volume_le)
        have h4 : IntervalIntegrable (B.indicator (1 : ℝ → ℝ)) volume y 0 :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hy₀.le).2
            ((integrableOn_const (by simp)).indicator h2.measurableSet)
        have h5 : ∫ x in y..0, (c / μ - (c / μ + K / (2 * μ)) * B.indicator 1 x) ≤
            ∫ x in y..0, m₁ (x + z.im * I) := by
          refine intervalIntegral.integral_mono_on_of_le_Ioo hy₀.le
            ((intervalIntegrable_const).sub (h4.const_mul _)) (hint _ hy₀.le le_rfl) fun x hx => ?_
          have h6 : m₁ (x + z.im * I) = m (x + z.im * I) := by simp [m₁, hx.1]
          rw [h6]
          have h7 : (x + z.im * I : ℂ).re = x := by simp
          have h8 : -D / c < x := hy.trans hx.1
          by_cases h9 : x ∈ B
          · rw [indicator_of_mem h9, Pi.one_apply, mul_one, sub_add_cancel_left]
            exact (h2.layer (x + z.im * I) ⟨h7.symm ▸ ⟨h8, by linarith [hx.2]⟩, trivial⟩
              (h7.symm ▸ h9)).1
          · rw [indicator_of_notMem h9, mul_zero, sub_zero]
            exact hB (x + z.im * I) (h7.symm ▸ ⟨h8, hx.2⟩) (h7.symm ▸ h9)
        refine le_trans ?_ h5
        rw [intervalIntegral.integral_sub intervalIntegrable_const (h4.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
        have h6 : (0 - y) • (c / μ) = D / μ - 1 / 2 := by
          simp only [y, smul_eq_mul]
          field_simp
          ring
        have h7 : (c / μ + K / (2 * μ)) * ∫ x in y..0, B.indicator 1 x ≤
            (1 / μ + K / (2 * μ)) * (K * (2 * μ)) :=
          (mul_le_mul_of_nonneg_left h3 (by positivity)).trans
            (mul_le_mul_of_nonneg_right (by gcongr; exact hc.2) (by positivity))
        have h8 : (1 / μ + K / (2 * μ)) * (K * (2 * μ)) = 2 * K + K ^ 2 := by
          field_simp
        linarith
      have h3 : Real.log (2 * μ)⁻¹ ≤ Real.log μ⁻¹ :=
        Real.log_le_log (by positivity) (by gcongr; linarith)
      have h4 : Real.log μ⁻¹ - K ≤ D / μ := (le_div_iff₀ hμ).2 (by linarith)
      have h5 : x₀ ≤ 0 := by linarith
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint _ (hx₁.le.trans h5) h5)
          (hint _ h5 le_rfl), hρint,
        ← intervalIntegral.integral_add_adjacent_intervals (hint _ h5 hy₀.le)
          (hint _ hy₀.le le_rfl)]
      linarith
  · by_cases h : z.re ≤ y
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hjoin z ⟨hz.1, h.trans_lt hy'⟩
      simp only [m₁, if_pos h]
      exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm⟩
    · simp only [m₁, if_neg h, and_self]
  · by_cases h : z.re ≤ y
    · simp only [m₁, if_pos h, f, g, hm hz', true_and]
      intro b
      simp
      ring
    · obtain ⟨h1, h2, h3, h4⟩ := hfar z ⟨hy.trans (not_le.1 h), hz⟩
      obtain ⟨h5, h6⟩ := h01 _ ⟨(hpos (hy.trans (not_le.1 h))).le, hlt hz⟩
      simp [m₁, if_neg h, h1, h2, h3, h4, h5, h6]

end SeibergWitten.DiscSurface
