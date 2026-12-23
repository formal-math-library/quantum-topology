/-
The surfaces of holomorphic discs near the short orbit of a plug.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.CleanGraph
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Basepoint
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SheetChart

/-!
# The sheet at a puncture

Where a holomorphic disc in the symmetric product contains the basepoint, its surface tends to the
short orbit.  For late times it is a graph over this orbit, also if the strip is made narrower.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.exists_shortSheet`
-/

open Complex Filter FloerAnalysis.GenericCurves HeegaardFloer Manifold Metric Set
open SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Inverse functions that depend on a parameter. -/
private theorem exists_inverse {Φ : ℂ × ℂ → ℂ} (hΦ : ContDiffAt ℂ ω Φ 0) (h0 : Φ 0 = 0)
    (h1 : fderiv ℂ Φ 0 (0, 1) ≠ 0) : ∃ G : ℂ × ℂ → ℂ, G 0 = 0 ∧ ContDiffAt ℂ ω G 0 ∧
      (∀ᶠ x in 𝓝 (0 : ℂ × ℂ), Φ (x.1, G x) = x.2) ∧ ∀ᶠ x in 𝓝 (0 : ℂ × ℂ), G (x.1, Φ x) = x.2 := by
  let f (y : (ℂ × ℂ) × ℂ) : ℂ := Φ (y.1.1, y.2) - y.1.2
  have hf : ContDiffAt ℂ ω f 0 := by
    refine ContDiffAt.sub ?_ (by fun_prop)
    exact ContDiffAt.comp (g := Φ) (f := fun y : (ℂ × ℂ) × ℂ => (y.1.1, y.2)) 0 hΦ (by fun_prop)
  have hf0 : f 0 = 0 := (sub_zero _).trans h0
  have hL : fderiv ℂ f 0 ∘L .inr ℂ (ℂ × ℂ) ℂ = fderiv ℂ Φ 0 ∘L .inr ℂ ℂ ℂ := by
    have h2 := HasFDerivAt.comp (f := fun w : ℂ => ((0 : ℂ × ℂ), w)) 0
      (hf.differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_prodMk_right 0 0)
    have h3 := HasFDerivAt.comp (f := fun w : ℂ => ((0 : ℂ), w)) 0
      (hΦ.differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_prodMk_right 0 0)
    refine h2.unique (h3.congr_of_eventuallyEq (.of_forall fun ζ => ?_))
    simp [f]
  have hi : (fderiv ℂ f 0 ∘L .inr ℂ (ℂ × ℂ) ℂ).IsInvertible := by
    rw [hL]
    refine .of_inverse (g := (fderiv ℂ Φ 0 (0, 1))⁻¹ • .id ℂ ℂ) ?_ ?_ <;> ext <;> simp [h1]
  refine ⟨hf.implicitFunction (by simp) hi, hf.implicitFunction_apply_self (by simp) hi,
    hf.contDiffAt_implicitFunction (by simp) hi, ?_, ?_⟩
  · filter_upwards [hf.eventually_apply_implicitFunction (by simp) hi] with x hx
    exact sub_eq_zero.1 (hx.trans hf0)
  · have h2 : ContinuousAt (fun x : ℂ × ℂ => ((x.1, Φ x), x.2)) 0 :=
      (continuousAt_fst.prodMk hΦ.continuousAt).prodMk continuousAt_snd
    have h3 : ((((0 : ℂ × ℂ).1, Φ 0), (0 : ℂ × ℂ).2) : (ℂ × ℂ) × ℂ) = 0 := by
      rw [h0]
      rfl
    rw [ContinuousAt, h3] at h2
    filter_upwards [h2.eventually (hf.eventually_apply_eq_iff_implicitFunction (by simp) hi)]
      with x hx
    exact hx.1 ((sub_self _).trans hf0.symm)

/-- A graph over the short orbit in terms of the inverse functions. -/
private theorem exists_sheet {β : ℂ × ℂ → ℂ} (hβ : ContDiffAt ℂ ω β 0) {η : ℂ → ℂ}
    (hη : AnalyticAt ℂ η 0) (h0 : η 0 = 0) (h1 : deriv η 0 ≠ 0) {P : ℂ × ℂ → Prop}
    (hP : ∀ᶠ x in 𝓝 0, P x) {T : ℝ} (hT : 0 < T) (k : ℂ) (ν : ℝ) :
    ∃ (G : ℂ × ℂ → ℂ) (S₀ μ₀ : ℝ), 0 < μ₀ ∧ (∀ m : ℂ, ‖m‖ ≤ μ₀ →
      let w (z : ℂ) : ℂ := G (m, exp (-(2 * π * z)))
      let a (z : ℂ) : ℂ := k * exp (2 * π * β (m, w z) / T) * exp (z.im * ν * I - 2 * π * z / T)
      ContDiffOn ℝ ∞ a {z | S₀ < z.re} ∧ ∀ z : ℂ, S₀ < z.re → ‖fderiv ℝ a z‖ ≤ 1 ∧ w z ≠ 0 ∧
        P (m, w z) ∧ exp (-(2 * π * z)) = exp (-(2 * π * β (m, w z))) * η (w z)) ∧
    ∀ S₁ : ℝ, ∃ r > 0, ∀ m w : ℂ, ‖m‖ ≤ μ₀ → w ≠ 0 → ‖w‖ < r →
      ∃ z : ℂ, S₁ < z.re ∧ G (m, exp (-(2 * π * z))) = w := by
  let Φ (x : ℂ × ℂ) : ℂ := exp (-(2 * π * β x)) * η x.2
  have hE : ContDiffAt ℂ ω (fun x => exp (-(2 * π * β x))) 0 := (contDiffAt_const.mul hβ).neg.cexp
  have hΦ : ContDiffAt ℂ ω Φ 0 :=
    hE.mul (ContDiffAt.comp (g := η) (f := Prod.snd) 0 hη.contDiffAt contDiffAt_snd)
  have hΦ0 : Φ 0 = 0 := by simp [Φ, h0]
  have hΦ1 : fderiv ℂ Φ 0 (0, 1) ≠ 0 := by
    have h2 : HasDerivAt (fun w : ℂ => ((0 : ℂ), w)) (0, 1) 0 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    have h3 := (HasFDerivAt.comp_hasDerivAt (0 : ℂ) (hE.differentiableAt (by simp)).hasFDerivAt
      h2).mul hη.differentiableAt.hasDerivAt
    rw [((hΦ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℂ) h2).unique h3, h0,
      mul_zero, zero_add]
    exact mul_ne_zero (exp_ne_zero _) h1
  obtain ⟨G, hG0, hG, h2, h3⟩ := exists_inverse hΦ hΦ0 hΦ1
  let A (x : ℂ × ℂ) : ℂ := k * exp (2 * π * β (x.1, G x) / T)
  have hGx : ContDiffAt ℂ ω (fun x => (x.1, G x)) 0 := contDiffAt_fst.prodMk hG
  have hGx0 : ((0 : ℂ × ℂ).1, G 0) = 0 := by
    rw [hG0]
    rfl
  have hA : ContDiffAt ℂ ω A 0 := by
    have h4 : ContDiffAt ℂ ω (fun x => β (x.1, G x)) 0 :=
      ContDiffAt.comp (g := β) (f := fun x => (x.1, G x)) 0 (by rwa [hGx0]) hGx
    exact contDiffAt_const.mul ((contDiffAt_const.mul h4).div_const _).cexp
  -- the region in which the inverse functions are defined
  obtain ⟨B, hB⟩ : ∃ B, B = ‖A 0‖ + ‖fderiv ℂ A 0‖ + ‖exp (-(2 * π * β 0))‖ + 1 := ⟨_, rfl⟩
  have h4 : ∀ᶠ x in 𝓝 0, (ContDiffAt ℂ ω A x ∧ ‖A x‖ < B ∧ ‖fderiv ℂ A x‖ < B) ∧
      Φ (x.1, G x) = x.2 ∧ P (x.1, G x) := by
    have h5 := hGx.continuousAt.tendsto
    have h6 : ContinuousAt (fderiv ℂ A) 0 := (hA.fderiv_right (m := ω) (by simp)).continuousAt
    rw [hGx0] at h5
    have e1 := norm_nonneg (A 0)
    have e2 := norm_nonneg (fderiv ℂ A 0)
    have e3 := norm_nonneg (exp (-(2 * π * β 0)))
    exact ((hA.eventually (by simp)).and ((hA.continuousAt.norm.eventually_lt_const
      (by linarith)).and (h6.norm.eventually_lt_const (by linarith)))).and
      (h2.and (h5.eventually hP))
  have h5 : ∀ᶠ x in 𝓝 0, G (x.1, Φ x) = x.2 ∧ ‖exp (-(2 * π * β x))‖ < B ∧
      (x.2 ≠ 0 → η x.2 ≠ 0) := by
    have e1 := norm_nonneg (A 0)
    have e2 := norm_nonneg (fderiv ℂ A 0)
    have h6 : ∀ᶠ w in 𝓝 (0 : ℂ), w ≠ 0 → η w ≠ 0 :=
      eventually_nhdsWithin_iff.1 (hη.differentiableAt.hasDerivAt.eventually_ne h1)
    exact h3.and ((hE.continuousAt.norm.eventually_lt_const (by linarith)).and
      ((continuous_snd.tendsto (0 : ℂ × ℂ)).eventually h6))
  obtain ⟨r₁, hr₁, h4⟩ := Metric.eventually_nhds_iff_ball.1 h4
  obtain ⟨r₂, hr₂, h5⟩ := Metric.eventually_nhds_iff_ball.1 h5
  have hmem {r : ℝ} {x : ℂ × ℂ} (h6 : ‖x.1‖ < r) (h7 : ‖x.2‖ < r) : x ∈ ball 0 r := by
    rw [mem_ball_zero_iff, Prod.norm_def]
    exact max_lt h6 h7
  let Λ : ℂ →L[ℝ] ℂ := imCLM.smulRight (ν * I) - (2 * π / T : ℝ) • .id ℝ ℂ
  obtain ⟨S₀, hS₀⟩ : ∃ S₀ : ℝ, ∀ s ≥ S₀, Real.exp (-(2 * π * s)) < min r₁ 1 ∧
      B * (2 * π + ‖Λ‖) * Real.exp (-(2 * π / T * s)) < 1 := by
    have h6 {x : ℝ} (hx : 0 < x) : Tendsto (fun s : ℝ => Real.exp (-(x * s))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hx)
    have h7 := (h6 (by positivity : 0 < 2 * π / T)).const_mul (B * (2 * π + ‖Λ‖))
    rw [mul_zero] at h7
    exact eventually_atTop.1 (((h6 Real.two_pi_pos).eventually_lt_const (lt_min hr₁ one_pos)).and
      (h7.eventually_lt_const one_pos))
  have hX (z : ℂ) : ‖exp (-(2 * π * z))‖ = Real.exp (-(2 * π * z.re)) := by
    rw [norm_exp]
    simp
  have hr := lt_min hr₁ hr₂
  have hΛ (z : ℂ) : z.im * ν * I - 2 * π * z / T = Λ z := by
    simp [Λ]
    ring
  refine ⟨G, S₀, min r₁ r₂ / 2, half_pos hr, fun m hm => ?_, fun S₁ => ?_⟩
  · have ha (z : ℂ) : k * exp (2 * π * β (m, G (m, exp (-(2 * π * z)))) / T) *
        exp (z.im * ν * I - 2 * π * z / T) = A (m, exp (-(2 * π * z))) * exp (Λ z) := by rw [hΛ]
    have hz' {z : ℂ} (hz : S₀ < z.re) : (m, exp (-(2 * π * z))) ∈ ball (0 : ℂ × ℂ) r₁ := by
      refine hmem ?_ ?_
      · linarith [min_le_left r₁ r₂]
      · rw [hX]
        exact (hS₀ _ hz.le).1.trans_le (min_le_left _ _)
    simp only [ha]
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · have h6 : ContDiffAt ℝ ∞ A (m, exp (-(2 * π * z))) :=
        ((h4 _ (hz' hz)).1.1.restrict_scalars ℝ).of_le le_top
      exact ((ContDiffAt.comp (f := fun z : ℂ => (m, exp (-(2 * π * z)))) z h6 (by fun_prop)).mul
        Λ.contDiff.contDiffAt.cexp).contDiffWithinAt
    · obtain ⟨⟨h6, h7, h8⟩, h9, h10⟩ := h4 _ (hz' hz)
      refine ⟨?_, fun h11 => ?_, h10, h9.symm⟩
      · have h11 : HasDerivAt (fun z : ℂ => exp (-(2 * π * z)))
            (exp (-(2 * π * z)) * -(2 * π)) z := by
          simpa using ((hasDerivAt_id z).const_mul (2 * π : ℂ)).neg.cexp
        have h12 := HasFDerivAt.comp_hasDerivAt z (h6.differentiableAt (by simp)).hasFDerivAt
          ((hasDerivAt_const z m).prodMk h11)
        have h13 := h12.hasFDerivAt.restrictScalars ℝ
        have h14 := h13.mul Λ.hasFDerivAt.cexp
        obtain ⟨h15, h16⟩ := hS₀ _ hz.le
        have h17 : ‖exp (Λ z)‖ = Real.exp (-(2 * π / T * z.re)) := by
          rw [norm_exp]
          simp [Λ]
        have h18 : ‖((0 : ℂ), exp (-(2 * π * z)) * -(2 * π))‖ ≤ 2 * π := by
          have h19 : ‖(-(2 * π) : ℂ)‖ = 2 * π := by
            rw [norm_neg, norm_mul, norm_ofNat, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
          rw [Prod.norm_def]
          refine max_le (by simpa using Real.two_pi_pos.le) ?_
          rw [norm_mul, hX, h19]
          exact mul_le_of_le_one_left Real.two_pi_pos.le (h15.le.trans (min_le_right _ _))
        have h19 := ((fderiv ℂ A (m, exp (-(2 * π * z)))).le_opNorm_of_le h18).trans
          (mul_le_mul_of_nonneg_right h8.le Real.two_pi_pos.le)
        refine (congrArg norm h14.fderiv).trans_le ((norm_add_le _ _).trans ?_)
        rw [norm_smul, norm_smul, norm_smul, h17, ContinuousLinearMap.norm_restrictScalars,
          ContinuousLinearMap.norm_toSpanSingleton]
        refine le_trans ?_ h16.le
        have h20 := mul_le_mul_of_nonneg_right h7.le (by positivity :
          0 ≤ Real.exp (-(2 * π / T * z.re)) * ‖Λ‖)
        have h21 := mul_le_mul_of_nonneg_left h19 (Real.exp_pos (-(2 * π / T * z.re))).le
        exact (add_le_add h20 h21).trans_eq (by ring)
      · have h12 := h9.symm
        simp only [Φ, h11, h0, mul_zero] at h12
        exact exp_ne_zero _ h12
  · have hB0 : 0 < B := by
      rw [hB]
      positivity
    have h6 : ∀ᶠ w in 𝓝 (0 : ℂ), B * ‖η w‖ < Real.exp (-(2 * π * S₁)) :=
      (hη.continuousAt.norm.const_mul B).eventually_lt_const
        (by simpa [h0] using Real.exp_pos _)
    obtain ⟨r, hr', h6⟩ := Metric.eventually_nhds_iff_ball.1 h6
    refine ⟨min r r₂, lt_min hr' hr₂, fun m w hm hw0 hw => ?_⟩
    obtain ⟨h7, h8, h9⟩ := h5 (m, w) (hmem (by linarith [min_le_right r₁ r₂])
      (hw.trans_le (min_le_right _ _)))
    have h10 : Φ (m, w) ≠ 0 := mul_ne_zero (exp_ne_zero _) (h9 hw0)
    have h11 : exp (-(2 * π * (-log (Φ (m, w)) / (2 * π)))) = Φ (m, w) := by
      rw [mul_div_cancel₀ _ (by exact_mod_cast Real.two_pi_pos.ne'), neg_neg, exp_log h10]
    refine ⟨-log (Φ (m, w)) / (2 * π), ?_, by rw [h11, h7]⟩
    have h12 := hX (-log (Φ (m, w)) / (2 * π))
    have h13 : ‖Φ (m, w)‖ < Real.exp (-(2 * π * S₁)) := by
      refine lt_of_le_of_lt ?_ (h6 w (mem_ball_zero_iff.2 (hw.trans_le (min_le_left _ _))))
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right h8.le (norm_nonneg _)
    rw [h11] at h12
    rw [h12, Real.exp_lt_exp, neg_lt_neg_iff] at h13
    exact lt_of_mul_lt_mul_left h13 Real.two_pi_pos.le

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] [Nonempty S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}

omit [RiemannSurface S] [Nonempty S] in
/-- **The pages near the short orbit**, in terms of the tube about it. -/
theorem PlugField.exists_pageMap_eq_short (F : PlugField o ι a b c thin T L)
    (hD : IsPlugDiagram a b c T) : ∃ (η : ℂ → ℂ) (k : ℂ) (δ : ℝ), k ≠ 0 ∧ 0 < δ ∧ δ < 1 ∧
      AnalyticAt ℂ η 0 ∧ η 0 = 0 ∧ deriv η 0 ≠ 0 ∧
      ∀ ζ q Z : ℂ, ζ.re ∈ Ioo (-1 / 4) (5 / 4) → q ≠ 0 → ‖q‖ < δ →
        exp (-(2 * π * Z)) = exp (-(2 * π * (I * (2 - ζ)))) * η q →
          let w := k * exp (2 * π * (I * (2 - ζ)) / T) *
            exp (Z.im * F.short.rotation 0 * I - 2 * π * Z / T)
          ‖w‖ < F.short.radius / 2 ∧ F.pageMap (ζ, c.symm q) = (Z.re, F.short (Z.im, w)) := by
  obtain ⟨η, k, δ, hk, hδ, hδ1, hη, h0, h1, -, h2⟩ :=
    F.exists_backMap_eq_tubeMap hD.closedBall_subset hD.lt hD.irrational
  refine ⟨η, k, δ, hk, hδ, hδ1, hη 0 (mem_ball_self hδ), h0, h1, fun ζ q Z hζ hq0 hq he => ?_⟩
  have h3 : (I * (2 - ζ)).im = 2 - ζ.re := by simp
  have h4 := h2 (I * (2 - ζ)) Z q
    ⟨by linarith [hζ.2], by linarith [hζ.1, hD.lt]⟩ hq0 hq he
  have h5 : 2 + I * (I * (2 - ζ)) = ζ := by linear_combination (2 - ζ) * I_mul_I
  have h6 : k * exp (2 * π * (I * (2 - ζ)) / T) *
      exp (Z.im * F.short.rotation 0 * I - 2 * π * Z / T) =
    exp (Z.im * F.short.rotation 0 * I) * (k * exp (2 * π * (I * (2 - ζ) - Z) / T)) := by
    rw [mul_assoc, mul_left_comm (exp (_ * I)), ← exp_add, ← exp_add]
    ring_nf
  rw [h5, ← F.pageMap_symm hD.lt hq0 (hq.trans hδ1) (hD.symm_mem_page_source F hζ hq0
    (hq.trans hδ1)), tubeMap_eq] at h4
  intro w
  rw [show w = _ from h6, norm_exp_rotation]
  exact h4

/-- **The sheet at a puncture**: near a point where a disc contains the basepoint its surface is a
graph over the short orbit, for late times that do not depend on the width of the strip. -/
theorem PlugField.exists_shortSheet (F : PlugField o ι a b c thin T L) (hD : IsPlugDiagram a b c T)
    {ε : ℝ} (hε : ε ∈ Ioc 0 (1 / 4)) {q : ℂ → SymmetricProductSpace S g} {ζ₀ : ℂ}
    (hζ₀ : ζ₀ ∈ verticalStrip 0 1) (hq : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω q ζ₀)
    (hc : IsCleanAt (c.symm 0) q ζ₀) (h0 : c.symm 0 ∈ points (q ζ₀)) {W : Set ℂ} (hW : W ∈ 𝓝 ζ₀) :
    ∃ (S₀ μ₀ : ℝ), 0 < μ₀ ∧
      ∀ S₁ ≥ S₀, ∃ O : Set (ℂ × S), IsOpen O ∧ (ζ₀, c.symm 0) ∈ O ∧ ∀ μ ∈ Ioc 0 μ₀, ∃ a' : ℂ → ℂ,
      ContDiffOn ℝ ∞ a' {z | S₀ < z.re} ∧ (∀ z, a' (z + F.short.period * I) = a' z) ∧
      (∀ z : ℂ, S₀ < z.re → ‖a' z‖ < F.short.radius ∧ ‖fderiv ℝ a' z‖ ≤ 1 ∧
        ∃ x : ℂ × S, x.1 ∈ W ∧ x.2 ∈ points (q x.1) ∧ x.2 ≠ c.symm 0 ∧
          F.pageMap (narrowPoint ε μ x) = (z.re, F.short (z.im, a' z))) ∧
      ∀ x ∈ O, x.2 ∈ points (q x.1) → x.2 ≠ c.symm 0 → ∃ z : ℂ, S₁ < z.re ∧
        F.pageMap (narrowPoint ε μ x) = (z.re, F.short (z.im, a' z)) := by
  obtain ⟨η, k, δ, -, hδ, hδ1, hη, h1, h2, h3⟩ := F.exists_pageMap_eq_short hD
  have hc0 : (0 : ℂ) ∈ c.target := hD.closedBall_subset (mem_closedBall_self zero_le_two)
  have hcs : c.symm 0 ∈ c.source := c.map_target hc0
  obtain ⟨f, hf0, hf, h4⟩ := hc.exists_graph hq h0 hD.mem_maximalAtlas hcs
  rw [c.right_inv hc0] at hf0 hf
  -- the parameter in the narrower strip
  let ζ (x : ℂ × ℂ) : ℂ := (ε - x.1) + (1 - 2 * ε + 2 * x.1) * f x.2
  have hf' : ContDiffAt ℂ ω (fun x : ℂ × ℂ => f x.2) 0 :=
    ContDiffAt.comp (g := f) (f := Prod.snd) 0 hf contDiffAt_snd
  have hζ : ContDiffAt ℂ ω ζ 0 := (contDiffAt_const.sub contDiffAt_fst).add
    ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_fst)).mul hf')
  have hP : ∀ᶠ x in 𝓝 (0 : ℂ × ℂ), ‖x.2‖ < δ ∧ (ζ x).re ∈ Ioo (-1 / 4) (5 / 4) ∧ f x.2 ∈ W ∧
      c.symm x.2 ∈ points (q (f x.2)) := by
    have e1 : ContinuousAt (fun x : ℂ × ℂ => (f x.2, c.symm x.2)) 0 :=
      hf'.continuousAt.prodMk (ContinuousAt.comp (g := c.symm) (c.continuousAt_symm hc0)
        continuousAt_snd)
    have e2 : (ζ 0).re ∈ Ioo (-1 / 4) (5 / 4) := by
      have e3 : (ζ 0).re = ε + (1 - 2 * ε) * ζ₀.re := by simp [ζ, hf0]
      rw [e3]
      constructor <;> nlinarith [hε.1, hε.2, hζ₀.1, hζ₀.2]
    have e3 : ∀ᶠ x in 𝓝 (0 : ℂ × ℂ), ‖x.2‖ < δ :=
      continuous_snd.norm.continuousAt.eventually_lt_const (by simpa)
    have e4 := hf'.continuousAt
    have e5 : Tendsto (fun x : ℂ × ℂ => (f x.2, c.symm x.2)) (𝓝 0) (𝓝 (ζ₀, c.symm 0)) := by
      simpa [ContinuousAt, hf0] using e1
    have e6 : Tendsto (fun x : ℂ × ℂ => f x.2) (𝓝 0) (𝓝 ζ₀) := by
      simpa [ContinuousAt, hf0] using e4
    have e7 : ∀ᶠ x in 𝓝 (0 : ℂ × ℂ), x.2 ∈ c.target :=
      (continuous_snd.tendsto (0 : ℂ × ℂ)).eventually (c.open_target.mem_nhds hc0)
    filter_upwards [e3, (continuous_re.continuousAt.comp hζ.continuousAt).eventually
      (isOpen_Ioo.mem_nhds e2), e6.eventually hW, e5.eventually h4, e7] with x h5 h6 h7 h8 h9
    exact ⟨h5, h6, h7, h8.2 (by rw [c.right_inv h9])⟩
  obtain ⟨G, S₀, μ₀, hμ₀, h5, h6⟩ := exists_sheet (β := fun x => I * (2 - ζ x))
    (contDiffAt_const.mul (contDiffAt_const.sub hζ)) hη h1 h2 hP (by linarith [hD.lt] : 0 < T) k
    (F.short.rotation 0)
  refine ⟨S₀, μ₀, hμ₀, fun S₁ hS₁ => ?_⟩
  obtain ⟨r, hr, h6⟩ := h6 S₁
  have h7 : ∀ᶠ x in 𝓝 (ζ₀, c.symm 0), (x.2 ∈ points (q x.1) ↔ f (c x.2) = x.1) ∧
      x.2 ∈ c.source ∧ ‖c x.2‖ < r := by
    have e1 : ContinuousAt (fun x : ℂ × S => c x.2) (ζ₀, c.symm 0) :=
      ContinuousAt.comp (g := c) (c.continuousAt hcs) continuousAt_snd
    exact h4.and (((continuous_snd.tendsto (ζ₀, c.symm 0)).eventually
      (c.open_source.mem_nhds hcs)).and (e1.norm.eventually_lt_const
        (by simpa [c.right_inv hc0])))
  obtain ⟨O, hO, hO', hO₀⟩ := eventually_nhds_iff.1 h7
  refine ⟨O, hO', hO₀, fun μ hμ => ?_⟩
  have hμ' : ‖(μ : ℂ)‖ ≤ μ₀ := by
    rw [norm_real, Real.norm_of_nonneg hμ.1.le]
    exact hμ.2
  obtain ⟨h8, h9⟩ := h5 μ hμ'
  let w (z : ℂ) : ℂ := G (μ, exp (-(2 * π * z)))
  let a' (z : ℂ) : ℂ := k * exp (2 * π * (I * (2 - ζ (μ, w z))) / T) *
    exp (z.im * F.short.rotation 0 * I - 2 * π * z / T)
  have key (z : ℂ) (hz : S₀ < z.re) : ‖a' z‖ < F.short.radius / 2 ∧
      F.pageMap (narrowPoint ε μ (f (w z), c.symm (w z))) = (z.re, F.short (z.im, a' z)) := by
    obtain ⟨-, e1, ⟨e2, e3, -, -⟩, e4⟩ := h9 z hz
    have e5 := h3 (ζ (μ, w z)) (w z) z e3 e1 e2 e4
    have e6 : narrowPoint ε μ (f (w z), c.symm (w z)) = (ζ (μ, w z), c.symm (w z)) := by
      simp [narrowPoint, ζ]
    rw [e6]
    exact e5
  refine ⟨a', h8, fun z => ?_, fun z hz => ?_, fun x hx hxq hx0 => ?_⟩
  · obtain ⟨n, hn⟩ := F.short_rotation
    have e1 : w (z + F.short.period * I) = w z := by
      have e2 : exp (-(2 * π * (z + F.short.period * I))) = exp (-(2 * π * z)) := by
        rw [exp_eq_exp_iff_exists_int]
        exact ⟨-1, by rw [F.short_period]; push_cast; ring⟩
      simp only [w, e2]
    have e2 : exp ((z + F.short.period * I).im * F.short.rotation 0 * I -
        2 * π * (z + F.short.period * I) / T) =
          exp (z.im * F.short.rotation 0 * I - 2 * π * z / T) := by
      rw [exp_eq_exp_iff_exists_int]
      refine ⟨n, ?_⟩
      rw [hn, F.short_period]
      simp
      ring
    simp only [a', e1, e2]
  · obtain ⟨e1, e2, ⟨e3, -, e4, e5⟩, -⟩ := h9 z hz
    obtain ⟨e6, e7⟩ := key z hz
    refine ⟨e6.trans (half_lt_self F.short.radius_pos), e1, (f (w z), c.symm (w z)), e4, e5,
      fun e8 => e2 ?_, e7⟩
    refine c.symm.injOn (hD.closedBall_subset (mem_closedBall_zero_iff.2 ?_)) hc0 e8
    linarith
  · obtain ⟨e1, e2, e3⟩ := hO x hx
    have e4 : c x.2 ≠ 0 := fun e4 => hx0 (by rw [← e4, c.left_inv e2])
    obtain ⟨z, hz, e5⟩ := h6 μ (c x.2) hμ' e4 e3
    refine ⟨z, hz, ?_⟩
    have e6 := (key z (hS₁.trans_lt hz)).2
    simp only [w, e5, e1.1 hxq, c.left_inv e2] at e6
    exact e6

end SeibergWitten.HeegaardPlug
