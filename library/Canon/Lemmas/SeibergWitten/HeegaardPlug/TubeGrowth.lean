/-
The growth of the contact forms in the tube about the long orbit.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Growth
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TorusMap
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The growth in the tube

In the tube about the long orbit of an ellipsoid the contact form changes most about two lines: the
orbit and its image under a twist. Away from its line each change is smaller. So their sum is less
than the sum of the largest changes.

## Main results

* `SeibergWitten.HeegaardPlug.exists_forall_isGrowthAt`: the bound.
-/

open Complex Filter Manifold Metric Set Topology
open scoped ComplexConjugate ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The differential of the contact form plus a multiple of an exact form. -/
private theorem extDeriv_flatForm_add {η : ℂ × ℝ → (ℂ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ}
    {u : ℂ × ℝ → ℝ} {T : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (hT : ContDiff ℝ ∞ T)
    (h : ∀ p v : ℂ × ℝ, η p ![v] = flatForm p ![v] + u p * (v.2 + fderiv ℝ T p.1 v.1))
    (p w v : ℂ × ℝ) : extDeriv 𝓘(ℝ, ℂ × ℝ) (M := ℂ × ℝ) η p ![w, v] =
      (conj w.1 * v.1).im / (4 * π) + (fderiv ℝ u p w * (v.2 + fderiv ℝ T p.1 v.1) -
        fderiv ℝ u p v * (w.2 + fderiv ℝ T p.1 w.1)) := by
  have hT' : ContDiff ℝ ∞ (fderiv ℝ T) := hT.fderiv_right (by simp)
  have h0 (v : ℂ × ℝ) : (fun p => η p ![v]) = fun p =>
      v.2 + imCLM (conjCLE p.1 * v.1) / (8 * π) + u p * (v.2 + fderiv ℝ T p.1 v.1) := by
    funext p
    rw [h, flatForm_apply]
    rfl
  have hη : ContDiff ℝ ∞ η := by
    let L := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ × ℝ) (F := ℝ) (0 : Fin 1)
    have h1 : ContDiff ℝ ∞ fun p => L.symm (η p) := by
      refine contDiff_clm_apply_iff.2 fun v => ?_
      have h2 : (fun p => L.symm (η p) v) = fun p => η p ![v] := by
        funext p
        exact congrArg (η p) (funext fun i => by fin_cases i; rfl)
      rw [h2, h0]
      fun_prop
    have h2 := L.contDiff.comp h1
    rwa [show L ∘ (fun p => L.symm (η p)) = η from funext fun p => L.apply_symm_apply _] at h2
  have h1 (w v : ℂ × ℝ) : fderiv ℝ (fun p => η p ![v]) p w = (conj w.1 * v.1).im / (8 * π) +
      (fderiv ℝ u p w * (v.2 + fderiv ℝ T p.1 v.1) + u p * fderiv ℝ (fderiv ℝ T) p.1 w.1 v.1) := by
    have hη1 : ContDiff ℝ ∞ fun p => η p ![v] := by
      rw [h0]
      fun_prop
    have hc : HasDerivAt (fun s : ℝ => p + s • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
    have hc0 : p = (fun s : ℝ => p + s • w) 0 := by simp
    have hc1 := hasFDerivAt_fst.comp_hasDerivAt (0 : ℝ) hc
    have hu1 := (hu.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq 0 hc hc0
    have hT1 := ((hT'.differentiable (by simp) p.1).hasFDerivAt.comp_hasDerivAt_of_eq 0 hc1
      (by simp)).clm_apply (hasDerivAt_const 0 v.1)
    have h2 := ((imCLM.hasFDerivAt.comp_hasDerivAt 0 ((conjCLE.hasFDerivAt.comp_hasDerivAt 0
      hc1).mul_const v.1)).div_const (8 * π)).const_add v.2
    have h3 := h2.add (hu1.mul (hT1.const_add v.2))
    have h4 := (hη1.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq 0 hc hc0
    rw [h0] at h4
    rw [h0, h4.unique h3]
    simp
  have hs : fderiv ℝ (fderiv ℝ T) p.1 w.1 v.1 = fderiv ℝ (fderiv ℝ T) p.1 v.1 w.1 :=
    hT.contDiffAt.isSymmSndFDerivAt (by simpa using ENat.LEInfty.out) _ _
  have h2 : (conj v.1 * w.1).im = -(conj w.1 * v.1).im := by
    simp only [mul_im, conj_re, conj_im]
    ring
  rw [extDeriv_oneForm_apply (hη.differentiable (by simp) p), h1, h1, hs, h2]
  ring

/-- Vectors in the kernel of a two-form near the area form of the plane are almost vertical. -/
private theorem norm_fst_le_of_kernel {w : ℂ × ℝ} {D₁ D₂ : ℂ × ℝ →L[ℝ] ℝ} {T : ℂ →L[ℝ] ℝ}
    {s ε L : ℝ} (hs : s ∈ Icc 0 1) (h₁ : ‖D₁‖ ≤ ε) (h₂ : ‖D₂‖ ≤ ε) (hT : ‖T‖ ≤ L)
    (hεL : 16 * π * L * ε ≤ 1)
    (h : ∀ v : ℂ × ℝ,
      (1 - s) * ((conj w.1 * v.1).im / (4 * π) + (D₁ w * v.2 - D₁ v * w.2)) +
        s * ((conj w.1 * v.1).im / (4 * π) +
          (D₂ w * (v.2 + T v.1) - D₂ v * (w.2 + T w.1))) = 0) :
    ‖w.1‖ ≤ 8 * π * (1 + L) * ε * |w.2| := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans h₁
  have hL : 0 ≤ L := (norm_nonneg _).trans hT
  have h3 := h (I * w.1, 0)
  have h4 : (conj w.1 * (I * w.1)).im = ‖w.1‖ ^ 2 := by
    rw [mul_left_comm, conj_mul', ← ofReal_pow, I_mul_im, ofReal_re]
  have h5 : ‖((I * w.1, 0) : ℂ × ℝ)‖ = ‖w.1‖ := by
    simp [Prod.norm_def]
  have h6 : |D₁ (I * w.1, 0)| ≤ ε * ‖w.1‖ := by
    refine (D₁.le_of_opNorm_le h₁ _).trans_eq ?_
    rw [h5]
  have h7 : |D₂ (I * w.1, 0)| ≤ ε * ‖w.1‖ := by
    refine (D₂.le_of_opNorm_le h₂ _).trans_eq ?_
    rw [h5]
  have h8 : |T w.1| ≤ L * ‖w.1‖ := T.le_of_opNorm_le hT _
  have h9 : |T (I * w.1)| ≤ L * ‖w.1‖ := by simpa using T.le_of_opNorm_le hT (I * w.1)
  have h10 : |D₂ w| ≤ ε * (‖w.1‖ + |w.2|) :=
    (D₂.le_of_opNorm_le h₂ _).trans (mul_le_mul_of_nonneg_left
      (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)) hε)
  rw [h4] at h3
  set x := ‖w.1‖
  set y := |w.2|
  have hx : 0 ≤ x := norm_nonneg _
  have hy : 0 ≤ y := abs_nonneg _
  set U := ε * x * ((1 + L) * y + 2 * L * x) with hU
  have h11 : D₁ (I * w.1, 0) * w.2 ≤ U := by
    refine (le_abs_self _).trans ((abs_mul _ _).trans_le ((mul_le_mul_of_nonneg_right h6
      (abs_nonneg _)).trans ?_))
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith
  have h12 : D₂ (I * w.1, 0) * (w.2 + T w.1) - D₂ w * T (I * w.1) ≤ U := by
    have h13 : |D₂ (I * w.1, 0) * (w.2 + T w.1)| ≤ ε * x * (y + L * x) := by
      rw [abs_mul]
      exact mul_le_mul h7 ((abs_add_le _ _).trans (add_le_add_right h8 _)) (abs_nonneg _)
        (by positivity)
    have h14 : |D₂ w * T (I * w.1)| ≤ ε * (x + y) * (L * x) := by
      rw [abs_mul]
      exact mul_le_mul h10 h9 (abs_nonneg _) (by positivity)
    linarith [le_abs_self (D₂ (I * w.1, 0) * (w.2 + T w.1)), neg_abs_le (D₂ w * T (I * w.1))]
  have h15 : x ^ 2 / (4 * π) ≤ U := by
    have h16 := mul_le_mul_of_nonneg_left h11 (sub_nonneg.2 hs.2)
    have h17 := mul_le_mul_of_nonneg_left h12 hs.1
    linarith
  rcases hx.eq_or_lt with h16 | h16
  · rw [← h16]
    positivity
  · have h17 : x ≤ 4 * π * ε * ((1 + L) * y + 2 * L * x) := by
      rw [div_le_iff₀ (by positivity)] at h15
      refine le_of_mul_le_mul_left ?_ h16
      linarith
    nlinarith

/-- The growth on an almost vertical vector. -/
private theorem growth_mem_Icc {a b A B s m t y θ μ e : ℝ} (hs : s ∈ Icc 0 1) (he : e ∈ Ioo 0 1)
    (ha : a ∈ Icc 0 θ) (hb : 0 ≤ b) (hA : A ∈ Icc 0 2) (hB : 0 ≤ B) (hy : y ≠ 0)
    (hm : |m| ≤ μ * |y|) (ht : |t| ≤ μ * |y|) (hμ : 2 * θ + μ ≤ e / 4)
    (hAB : a * A + b * B ≤ (1 + e / 4) * (1 - 2 * e) * (a + b)) :
    let l := (1 - s) * (y + m - a * A * y) + s * (y + m + b * B * (y + t))
    l ≠ 0 ∧ (b * B * (y + t) + a * A * y) * l ∈ Icc 0 ((1 - e) * (a + b) * l ^ 2) := by
  intro l
  have hy0 : 0 < |y| := abs_pos.2 hy
  obtain ⟨m, rfl⟩ : ∃ m', m = y * m' := ⟨m / y, by field_simp⟩
  obtain ⟨t, rfl⟩ : ∃ t', t = y * t' := ⟨t / y, by field_simp⟩
  rw [abs_mul, mul_comm, mul_le_mul_iff_left₀ hy0] at hm ht
  set r := 1 + m - (1 - s) * (a * A) + s * (b * B * (1 + t)) with hr
  set d := b * B * (1 + t) + a * A with hd
  have hl : l = y * r := by
    simp only [l, hr]
    ring
  have hm' := abs_le.1 hm
  have ht' := abs_le.1 ht
  have haA : 0 ≤ a * A := mul_nonneg ha.1 hA.1
  have hbB : 0 ≤ b * B := mul_nonneg hb hB
  have hθ : 0 ≤ θ := ha.1.trans ha.2
  have hμ0 : 0 ≤ 1 + t := by linarith [he.2]
  have h1 : 1 - e / 4 ≤ r := by
    have h6 : a * A ≤ θ * 2 := mul_le_mul ha.2 hA.2 hA.1 hθ
    have h7 : 0 ≤ s * (b * B * (1 + t)) := mul_nonneg hs.1 (mul_nonneg hbB hμ0)
    have h8 : 0 ≤ s * (a * A) := mul_nonneg hs.1 haA
    linarith
  have h2 : 0 ≤ d := add_nonneg (mul_nonneg hbB hμ0) haA
  have h3 : d ≤ (1 - e) * (a + b) * r := by
    have h6 : d ≤ (1 + e / 4) * (a * A + b * B) := by
      have h7 : b * B * (1 + t) ≤ b * B * (1 + e / 4) :=
        mul_le_mul_of_nonneg_left (by linarith) hbB
      have h8 := mul_nonneg he.1.le haA
      linarith
    have h7 : (1 + e / 4) * ((1 + e / 4) * (1 - 2 * e)) ≤ (1 - e) * (1 - e / 4) := by
      nlinarith [he.1, pow_pos he.1 2, pow_pos he.1 3]
    have h8 : 0 ≤ a + b := add_nonneg ha.1 hb
    calc d ≤ (1 + e / 4) * ((1 + e / 4) * (1 - 2 * e) * (a + b)) :=
          h6.trans (mul_le_mul_of_nonneg_left hAB (by linarith [he.1]))
      _ = (1 + e / 4) * ((1 + e / 4) * (1 - 2 * e)) * (a + b) := by ring
      _ ≤ (1 - e) * (1 - e / 4) * (a + b) := mul_le_mul_of_nonneg_right h7 h8
      _ = (1 - e) * (a + b) * (1 - e / 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by linarith [he.2]) h8)
  have h4 : 0 < r := by linarith [he.2]
  have h5 : b * B * (y + y * t) + a * A * y = y * d := by
    rw [hd]
    ring
  rw [h5, hl]
  refine ⟨mul_ne_zero hy h4.ne', ?_, ?_⟩
  · rw [show y * d * (y * r) = y ^ 2 * (d * r) by ring]
    positivity
  · rw [show y * d * (y * r) = y ^ 2 * r * d by ring,
      show (1 - e) * (a + b) * (y * r) ^ 2 = y ^ 2 * r * ((1 - e) * (a + b) * r) by ring]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)

/-- The differential of a function times `1 - ‖q‖² / 4` is bounded. -/
private theorem norm_fderiv_mul_le {σ : ℂ × ℝ → ℝ} {K : ℝ} {p : ℂ × ℝ} (hσ : ContDiff ℝ ∞ σ)
    (h : σ p ∈ Icc 0 2) (hK : ‖fderiv ℝ σ p‖ ≤ K) (hp : ‖p.1‖ ≤ 1) :
    ‖fderiv ℝ (fun p => σ p * (1 - ‖p.1‖ ^ 2 / 4)) p‖ ≤ K + 1 := by
  have h1 : HasFDerivAt (fun p : ℂ × ℝ => 1 - ‖p.1‖ ^ 2 / 4)
      (-((4 : ℝ)⁻¹ • ((2 : ℕ) • innerSL ℝ p.1) ∘L .fst ℝ ℂ ℝ)) p := by
    simp only [div_eq_mul_inv]
    exact (((hasStrictFDerivAt_norm_sq p.1).hasFDerivAt.comp p hasFDerivAt_fst).mul_const
      (4 : ℝ)⁻¹).const_sub 1
  have h2 := (hσ.differentiable (by simp) p).hasFDerivAt.mul h1
  rw [show fderiv ℝ (fun p => σ p * (1 - ‖p.1‖ ^ 2 / 4)) p = _ from h2.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ ?_ fun v => ?_
  · linarith [norm_nonneg (fderiv ℝ σ p)]
  have h3 : |fderiv ℝ σ p v| ≤ K * ‖v‖ := ContinuousLinearMap.le_of_opNorm_le _ hK v
  have h4 : |inner ℝ p.1 v.1| ≤ ‖v‖ := (abs_real_inner_le_norm _ _).trans <|
    (mul_le_of_le_one_left (norm_nonneg _) hp).trans (norm_fst_le v)
  change |σ p * (-(4⁻¹ * ((2 : ℕ) • inner ℝ p.1 v.1))) +
    (1 - ‖p.1‖ ^ 2 / 4) * fderiv ℝ σ p v| ≤ _
  have h5 : |σ p * inner ℝ p.1 v.1| ≤ 2 * ‖v‖ := by
    rw [abs_mul, abs_of_nonneg h.1]
    exact mul_le_mul h.2 h4 (abs_nonneg _) two_pos.le
  have h6 : |(1 - ‖p.1‖ ^ 2 / 4) * fderiv ℝ σ p v| ≤ 1 * (K * ‖v‖) := by
    rw [abs_mul, abs_of_nonneg (by nlinarith [norm_nonneg p.1])]
    exact mul_le_mul (by nlinarith [norm_nonneg p.1]) h3 (abs_nonneg _) zero_le_one
  have h7 := abs_le.1 h5
  have h8 := abs_le.1 h6
  rw [nsmul_eq_mul, abs_le]
  push_cast
  constructor <;> linarith

/-- **The growth in the tube** is smaller than `a + b`, because `0` and `f⁻¹ 0` are different
points. -/
theorem exists_forall_isGrowthAt {f : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ} {τ : ℂ → ℝ} (hτ : ContDiff ℝ ∞ τ)
    (hf0 : f 0 ≠ 0) (hfτ : ∀ q, 2 / 5 ≤ ‖q + 1 / 5‖ → f q = q ∧ τ q = 0) (K : ℝ) :
    ∃ κ < 1, ∃ θ₀ > 0, ∃ δ > 0, ∀ θ ∈ Ioo 0 θ₀, ∀ a ∈ Icc (θ / 2) θ, ∀ b ∈ Icc (θ / 2) θ,
      ∀ σ : ℂ × ℝ → ℝ, ContDiff ℝ ∞ σ → (∀ p, σ p ∈ Icc 0 (1 + δ)) → (∀ p, ‖fderiv ℝ σ p‖ ≤ K) →
      ∀ α β : (p : ℂ × ℝ) → TangentSpace 𝓘(ℝ, ℂ × ℝ) p [⋀^Fin 1]→L[ℝ] ℝ,
      (∀ p v : ℂ × ℝ, α p ![v] = flatForm p ![v] - a * σ p * (1 - ‖p.1‖ ^ 2 / 4) * v.2 ∧
        let q : ℂ × ℝ := (f p.1, p.2 + τ p.1)
        β p ![v] = flatForm p ![v] +
          b * σ q * (1 - ‖q.1‖ ^ 2 / 4) * (v.2 + fderiv ℝ τ p.1 v.1)) →
      ∀ p : ℂ × ℝ, ‖p.1‖ < 1 → IsGrowthAt 𝓘(ℝ, ℂ × ℝ) α β (κ * (a + b)) p := by
  have hf : ContDiff ℝ ∞ f := f.contMDiff.contDiff
  have hf1 {q : ℂ} (hq : ‖q‖ < 1) : ‖f q‖ < 1 := by
    rcases le_or_gt (2 / 5) ‖q + 1 / 5‖ with h1 | h1
    · rwa [(hfτ q h1).1]
    · have h2 : ‖f q + 1 / 5‖ < 2 / 5 := by
        by_contra! h2
        rw [f.injective (hfτ _ h2).1] at h2
        linarith
      have h3 := norm_sub_norm_le (f q) (-(1 / 5))
      rw [sub_neg_eq_add] at h3
      norm_num at h2 h3
      linarith
  obtain ⟨e, he, hef⟩ : ∃ e ∈ Ioo (0 : ℝ) 1, ∀ q : ℂ, ‖q‖ ≤ 1 → 32 * e ≤ ‖q‖ ^ 2 + ‖f q‖ ^ 2 := by
    obtain ⟨q₀, -, hq₀⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMinOn ⟨0, by simp⟩
      (f := fun q => ‖q‖ ^ 2 + ‖f q‖ ^ 2) (by fun_prop)
    have h1 : 0 < ‖q₀‖ ^ 2 + ‖f q₀‖ ^ 2 := by
      rcases eq_or_ne q₀ 0 with rfl | h2
      · positivity
      · positivity
    refine ⟨min (1 / 2) ((‖q₀‖ ^ 2 + ‖f q₀‖ ^ 2) / 32), ⟨by positivity,
      (min_le_left _ _).trans_lt (by norm_num)⟩, fun q hq => ?_⟩
    have h2 := hq₀ (mem_closedBall_zero_iff.2 hq)
    have h3 := min_le_right (1 / 2) ((‖q₀‖ ^ 2 + ‖f q₀‖ ^ 2) / 32)
    simp only [mem_ofPred_eq] at h2
    linarith
  obtain ⟨F, hF⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (hf.continuous_fderiv (by simp)).continuousOn
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (hτ.continuous_fderiv (by simp)).continuousOn
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (hF 0 (by simp))
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 (by simp))
  set C := (|K| + 1) * (1 + F + L) with hC
  set M := 2 + 8 * π * (1 + L) ^ 2 * C with hM
  have hM0 : 0 < M := by positivity
  refine ⟨1 - e, by linarith [he.1], e / (4 * M), div_pos he.1 (by positivity), e / 4,
    by linarith [he.1], fun θ hθ a ha b hb σ hσ hσ1 hσK α β hαβ p hp s hs (w : ℂ × ℝ) hw hk => ?_⟩
  let A (p : ℂ × ℝ) : ℝ := σ p * (1 - ‖p.1‖ ^ 2 / 4)
  have hA : ContDiff ℝ ∞ A := by
    have h1 : ContDiff ℝ ∞ fun p : ℂ × ℝ => ‖p.1‖ ^ 2 := (contDiff_norm_sq ℝ).comp contDiff_fst
    fun_prop
  let Q (p : ℂ × ℝ) : ℂ × ℝ := (f p.1, p.2 + τ p.1)
  have hQ : ContDiff ℝ ∞ Q := (hf.comp contDiff_fst).prodMk
    (contDiff_snd.add (hτ.comp contDiff_fst))
  have hα (p v : ℂ × ℝ) : α p ![v] = flatForm p ![v] +
      -(a * A p) * (v.2 + fderiv ℝ (fun _ => (0 : ℝ)) p.1 v.1) := by
    rw [(hαβ p v).1]
    simp only [A, fderiv_fun_const, Pi.zero_apply, zero_apply]
    ring
  have hβ (p v : ℂ × ℝ) : β p ![v] = flatForm p ![v] +
      b * A (Q p) * (v.2 + fderiv ℝ τ p.1 v.1) := by
    rw [(hαβ p v).2]
    simp only [A, Q]
    ring
  have hdα (v : ℂ × ℝ) := extDeriv_flatForm_add (contDiff_const.mul hA).neg contDiff_const hα p w v
  have hdβ (v : ℂ × ℝ) := extDeriv_flatForm_add (contDiff_const.mul (hA.comp hQ)) hτ hβ p w v
  have hθ0 : 0 < θ := hθ.1
  have ha0 : 0 < a := by linarith [ha.1]
  have hb0 : 0 < b := by linarith [hb.1]
  have hθM : θ * M ≤ e / 4 := by
    have h1 := (lt_div_iff₀ (by positivity)).1 hθ.2
    linarith
  have hσ2 (p) : σ p ∈ Icc 0 2 := ⟨(hσ1 p).1, (hσ1 p).2.trans (by linarith [he.2])⟩
  have hK (p) : ‖fderiv ℝ σ p‖ ≤ |K| := (hσK p).trans (le_abs_self K)
  have hpc : p.1 ∈ closedBall 0 1 := mem_closedBall_zero_iff.2 hp.le
  have hD₁ : ‖fderiv ℝ (fun p => -(a * A p)) p‖ ≤ θ * C := by
    have h1 : HasFDerivAt (fun p => -(a * A p)) (-(a • fderiv ℝ A p)) p :=
      ((hA.differentiable (by simp) p).hasFDerivAt.const_mul a).neg
    rw [h1.fderiv, norm_neg, norm_smul, Real.norm_of_nonneg ha0.le]
    refine mul_le_mul ha.2 ?_ (norm_nonneg _) hθ0.le
    refine (norm_fderiv_mul_le hσ (hσ2 p) (hK p) hp.le).trans ?_
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  have hD₂ : ‖fderiv ℝ (fun p => b * A (Q p)) p‖ ≤ θ * C := by
    have h1 : HasFDerivAt Q ((fderiv ℝ f p.1 ∘L .fst ℝ ℂ ℝ).prod
        (.snd ℝ ℂ ℝ + fderiv ℝ τ p.1 ∘L .fst ℝ ℂ ℝ)) p :=
      ((hf.differentiable (by simp) p.1).hasFDerivAt.comp p hasFDerivAt_fst).prodMk
        (hasFDerivAt_snd.add ((hτ.differentiable (by simp) p.1).hasFDerivAt.comp p hasFDerivAt_fst))
    have h2 : HasFDerivAt (fun p => b * A (Q p)) (b • (fderiv ℝ A (Q p) ∘L _)) p :=
      ((hA.differentiable (by simp) (Q p)).hasFDerivAt.comp p h1).const_mul b
    rw [h2.fderiv, norm_smul, Real.norm_of_nonneg hb0.le]
    refine mul_le_mul hb.2 ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
      (norm_fderiv_mul_le hσ (hσ2 _) (hK _) (hf1 hp).le) ?_ (norm_nonneg _) (by positivity)))
      (norm_nonneg _) hθ0.le
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => max_le ?_ ?_
    · refine (ContinuousLinearMap.le_of_opNorm_le _ (hF _ hpc) v.1).trans ?_
      exact mul_le_mul (by linarith) (norm_fst_le v) (norm_nonneg _) (by positivity)
    · refine (norm_add_le _ _).trans ((add_le_add (norm_snd_le v)
        (ContinuousLinearMap.le_of_opNorm_le _ (hL _ hpc) v.1)).trans ?_)
      nlinarith [norm_fst_le v, norm_nonneg v]
  have hμ : 2 * θ + (1 + L) * (8 * π * (1 + L) * (θ * C)) ≤ e / 4 := by
    refine le_trans (le_of_eq ?_) hθM
    rw [hM]
    ring
  have hLC : 16 * π * L * (θ * C) ≤ 1 := by
    have h1 : 0 ≤ π * (θ * C) := by positivity
    have h2 : 2 * L ≤ (1 + L) ^ 2 := by nlinarith
    nlinarith [he.2]
  have hw1 : ‖w.1‖ ≤ 8 * π * (1 + L) * (θ * C) * |w.2| := by
    refine norm_fst_le_of_kernel hs hD₁ hD₂ (hL _ hpc) hLC fun v => ?_
    have h1 := hk v
    rw [show extDeriv 𝓘(ℝ, ℂ × ℝ) α p ![w, v] = _ from hdα v,
      show extDeriv 𝓘(ℝ, ℂ × ℝ) β p ![w, v] = _ from hdβ v] at h1
    simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, add_zero] at h1
    exact h1
  have hw2 : w.2 ≠ 0 := fun h => hw <| Prod.ext (norm_le_zero_iff.1 (by simpa [h] using hw1)) h
  have hw3 : (1 + L) * ‖w.1‖ ≤ (1 + L) * (8 * π * (1 + L) * (θ * C)) * |w.2| := by
    rw [mul_assoc (1 + L)]
    exact mul_le_mul_of_nonneg_left hw1 (by positivity)
  have hm : |(conj p.1 * w.1).im / (8 * π)| ≤ (1 + L) * (8 * π * (1 + L) * (θ * C)) * |w.2| := by
    refine le_trans ?_ hw3
    have h1 : |(conj p.1 * w.1).im| ≤ ‖w.1‖ := by
      refine (abs_im_le_norm _).trans ?_
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_of_le_one_left (norm_nonneg _) hp.le
    rw [abs_div, abs_of_pos (by positivity : 0 < 8 * π), div_le_iff₀ (by positivity)]
    have h2 : 1 ≤ 8 * π := by linarith [Real.pi_gt_three]
    have h3 : 0 ≤ L * ‖w.1‖ := by positivity
    nlinarith [norm_nonneg w.1]
  have ht : |fderiv ℝ τ p.1 w.1| ≤ (1 + L) * (8 * π * (1 + L) * (θ * C)) * |w.2| := by
    refine le_trans ?_ hw3
    refine (ContinuousLinearMap.le_of_opNorm_le _ (hL _ hpc) w.1).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hA0 (p) (hp : ‖p.1‖ < 1) : A p ∈ Icc 0 ((1 + e / 4) * (1 - ‖p.1‖ ^ 2 / 4)) := by
    have h1 : 0 ≤ 1 - ‖p.1‖ ^ 2 / 4 := by nlinarith [norm_nonneg p.1]
    exact ⟨mul_nonneg (hσ1 p).1 h1, mul_le_mul_of_nonneg_right (hσ1 p).2 h1⟩
  have hAB : a * A p + b * A (Q p) ≤ (1 + e / 4) * (1 - 2 * e) * (a + b) := by
    have h1 := mul_le_mul_of_nonneg_left (hA0 p hp).2 ha0.le
    have h2 := mul_le_mul_of_nonneg_left (hA0 (Q p) (hf1 hp)).2 hb0.le
    have h3 := hef p.1 hp.le
    have h4 : 2 * e * (a + b) ≤ a * (‖p.1‖ ^ 2 / 4) + b * (‖f p.1‖ ^ 2 / 4) := by
      have h5 := mul_le_mul_of_nonneg_right ha.1 (by positivity : 0 ≤ ‖p.1‖ ^ 2 / 4)
      have h6 := mul_le_mul_of_nonneg_right hb.1 (by positivity : 0 ≤ ‖f p.1‖ ^ 2 / 4)
      have h7 := mul_le_mul_of_nonneg_left h3 hθ0.le
      have h8 := mul_le_mul_of_nonneg_left (add_le_add ha.2 hb.2) he.1.le
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (by linarith [he.1] : 0 ≤ 1 + e / 4)
    simp only [Q] at h2 ⊢
    linarith
  have hA2 : A p ≤ 2 := (hA0 p hp).2.trans (by nlinarith [sq_nonneg ‖p.1‖, he.1, he.2])
  have hfin := growth_mem_Icc hs he ⟨ha0.le, ha.2⟩ hb0.le ⟨(hA0 p hp).1, hA2⟩
    (hA0 (Q p) (hf1 hp)).1 hw2 hm ht hμ hAB
  have h1 : α p ![w] = w.2 + (conj p.1 * w.1).im / (8 * π) - a * A p * w.2 := by
    rw [hα, flatForm_apply, fderiv_fun_const]
    simp only [Pi.zero_apply, zero_apply]
    ring
  have h2 : β p ![w] = w.2 + (conj p.1 * w.1).im / (8 * π) +
      b * A (Q p) * (w.2 + fderiv ℝ τ p.1 w.1) := by
    rw [hβ, flatForm_apply]
  have h3 : β p ![w] - α p ![w] = b * A (Q p) * (w.2 + fderiv ℝ τ p.1 w.1) + a * A p * w.2 := by
    rw [h1, h2]
    ring
  rw [h3, h1, h2]
  exact hfin

end SeibergWitten.HeegaardPlug
