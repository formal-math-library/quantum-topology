/-
A parameter for planar arcs in which they are vertical at unit speed near their ends.
-/
import Canon.Lemmas.Analysis.ReparamGluing
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.RibbonGraph.EvalLaws.PlanarArcFamily

/-!
# Planar arcs in a good parameter

An embedded arc of the unit square from the bottom to the top, vertical near its ends, is the
projection of a planar arc of the cube in a new parameter, for which `RibbonGraphB.PlanarArc` has
the family that makes it straight.

## Main results

* `Links5.Cerf.exists_isPlanarArc`.
-/

open Set Filter Function
open scoped ContDiff Topology

noncomputable section

namespace Links5.Cerf

/-- A function with a minimum over an interval at its left end and non-vanishing derivative there
increases. -/
theorem deriv_pos_of_forall_le {f : ℝ → ℝ} {f' a b : ℝ} (hab : a < b) (hf : HasDerivAt f f' a)
    (h : ∀ t ∈ Icc a b, f a ≤ f t) (h0 : f' ≠ 0) : 0 < f' := by
  have h1 : b - a ∈ posTangentConeAt (Icc a b) a :=
    sub_mem_posTangentConeAt_of_segment_subset (segment_eq_Icc hab.le).subset
  have h2 := IsLocalMinOn.hasFDerivWithinAt_nonneg
    (IsMinOn.localize (show IsMinOn f (Icc a b) a from h)) hf.hasFDerivAt.hasFDerivWithinAt h1
  refine lt_of_le_of_ne ?_ h0.symm
  have h3 : 0 ≤ (b - a) * f' := by simpa using h2
  exact nonneg_of_mul_nonneg_right h3 (sub_pos.2 hab)

/-- A function with a maximum over an interval at its right end and non-vanishing derivative there
increases. -/
theorem deriv_pos_of_forall_ge {f : ℝ → ℝ} {f' a b : ℝ} (hab : a < b) (hf : HasDerivAt f f' b)
    (h : ∀ t ∈ Icc a b, f t ≤ f b) (h0 : f' ≠ 0) : 0 < f' := by
  have h1 : HasDerivAt (fun t => -f (-t)) f' (-b) := by
    have h2 := (hf.scomp_of_eq (-b) (hasDerivAt_neg (-b)) (neg_neg b).symm).neg
    rwa [neg_one_smul, neg_neg] at h2
  exact deriv_pos_of_forall_le (neg_lt_neg hab) h1 (fun t ht => by
    simpa using h (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩) h0

/-- **An arc of the square is a planar arc of the cube in a good parameter.** -/
theorem exists_isPlanarArc {c : ℝ → ℝ × ℝ} {t₀ t₁ y₀ y₁ : ℝ} (h01 : t₀ < t₁)
    (hc : ∀ t ∈ Icc t₀ t₁, ∀ᶠ s in 𝓝 t, ContDiffAt ℝ ∞ c s) (hci : InjOn c (Icc t₀ t₁))
    (hcd : ∀ t ∈ Icc t₀ t₁, deriv c t ≠ 0) (h0 : c t₀ = (y₀, 0)) (h1 : c t₁ = (y₁, 1))
    (h0' : ∀ᶠ t in 𝓝 t₀, (c t).1 = y₀) (h1' : ∀ᶠ t in 𝓝 t₁, (c t).1 = y₁)
    (hy₀ : y₀ ∈ Ioo (0 : ℝ) 1) (hy₁ : y₁ ∈ Ioo (0 : ℝ) 1)
    (hm : ∀ t ∈ Ioo t₀ t₁, c t ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    ∃ (ξ : ℝ → ℝ) (γ : ℝ → ℝ × ℝ × ℝ), TangleB.IsIncrDiffeo ξ ∧ ξ t₀ = 0 ∧ ξ t₁ = 1 ∧
      (∀ t ∈ Icc t₀ t₁, γ (ξ t) = (1 / 2, c t)) ∧
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), RibbonGraphB.IsPlanarArc γ (1 / 2) y₀ y₁ δ := by
  have m0 : t₀ ∈ Icc t₀ t₁ := left_mem_Icc.2 h01.le
  have m1 : t₁ ∈ Icc t₀ t₁ := right_mem_Icc.2 h01.le
  have hd : ∀ t ∈ Icc t₀ t₁, HasDerivAt c (deriv c t) t := fun t ht =>
    ((hc t ht).self_of_nhds.differentiableAt (by simp)).hasDerivAt
  have hd1 : ∀ t ∈ Icc t₀ t₁, HasDerivAt (fun t => (c t).1) (deriv c t).1 t := fun t ht =>
    (hd t ht).fst
  have hd2 : ∀ t ∈ Icc t₀ t₁, HasDerivAt (fun t => (c t).2) (deriv c t).2 t := fun t ht =>
    (hd t ht).snd
  have hv : ∀ t ∈ Icc t₀ t₁, ∀ y, (∀ᶠ s in 𝓝 t, (c s).1 = y) → (deriv c t).2 ≠ 0 :=
    fun t ht y h e => hcd t ht (Prod.ext
      ((hd1 t ht).unique ((hasDerivAt_const t y).congr_of_eventuallyEq h)) e)
  have hmem : ∀ t ∈ Icc t₀ t₁, (c t).2 ∈ Icc (0 : ℝ) 1 := fun t ht => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
    · simp [h0]
    · simp [h1]
    · exact Ioo_subset_Icc_self (hm t h).2
  -- the parameter: the height near the ends
  have hp0 : 0 < deriv (fun t => (c t).2) t₀ := by
    rw [(hd2 t₀ m0).deriv]
    exact deriv_pos_of_forall_le h01 (hd2 t₀ m0) (fun t ht => by
      simpa [h0] using (hmem t ht).1) (hv t₀ m0 _ h0')
  have hp1 : 0 < deriv (fun t => (c t).2) t₁ := by
    rw [(hd2 t₁ m1).deriv]
    exact deriv_pos_of_forall_ge h01 (hd2 t₁ m1) (fun t ht => by
      simpa [h1] using (hmem t ht).2) (hv t₁ m1 _ h1')
  obtain ⟨φ, hφ, hφd, hφ0, hφ1⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_between h01
    ((hc t₀ m0).mono fun t h => contDiff_snd.contDiffAt.comp t h)
    ((hc t₁ m1).mono fun t h => contDiff_snd.contDiffAt.comp t h) (by simp [h0, h1]) hp0 hp1
  obtain ⟨ξ, hξ, hξφ⟩ := TangleB.IsIncrDiffeo.exists_extension (show t₀ - 1 ≤ t₁ + 1 by linarith)
    isOpen_univ (subset_univ _) hφ.contDiffOn fun t _ => hφd t
  have hξ0 : ∀ᶠ t in 𝓝 t₀, ξ t = (c t).2 := by
    filter_upwards [hφ0, Icc_mem_nhds (show t₀ - 1 < t₀ by linarith)
      (show t₀ < t₁ + 1 by linarith)] with t ht h using (hξφ h).trans ht
  have hξ1 : ∀ᶠ t in 𝓝 t₁, ξ t = (c t).2 := by
    filter_upwards [hφ1, Icc_mem_nhds (show t₀ - 1 < t₁ by linarith)
      (show t₁ < t₁ + 1 by linarith)] with t ht h using (hξφ h).trans ht
  have e0 : ξ t₀ = 0 := by simp [hξ0.self_of_nhds, h0]
  have e1 : ξ t₁ = 1 := by simp [hξ1.self_of_nhds, h1]
  set θ := invFun ξ
  have hθ : TangleB.IsIncrDiffeo θ := hξ.invFun
  have hθξ : ∀ t, θ (ξ t) = t := hξ.invFun_apply
  have hξθ : ∀ σ, ξ (θ σ) = σ := hξ.apply_invFun
  have hθ0 : θ 0 = t₀ := by rw [← e0, hθξ]
  have hθ1 : θ 1 = t₁ := by rw [← e1, hθξ]
  have hθm : ∀ σ ∈ Icc (0 : ℝ) 1, θ σ ∈ Icc t₀ t₁ := fun σ hσ =>
    ⟨hθ0 ▸ hθ.strictMono.monotone hσ.1, hθ1 ▸ hθ.strictMono.monotone hσ.2⟩
  -- the arc is continued to the line
  obtain ⟨χ, hχ, -, hχ1, C, hC, hCU, hχ0⟩ := Manifold.exists_contDiff_eq_one_near isCompact_Icc
    (isOpen_setOfPred_eventually_nhds (p := fun s => ContDiffAt ℝ ∞ c s)) hc
  have hχc : ContDiff ℝ ∞ fun t => χ t • c t := contDiff_iff_contDiffAt.2 fun t => by
    by_cases ht : t ∈ C
    · exact hχ.contDiffAt.smul (hCU ht).self_of_nhds
    · refine (contDiffAt_const (c := (0 : ℝ × ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds ht] with s hs
      rw [hχ0 s hs, zero_smul]
  have hχn : ∀ t ∈ Icc t₀ t₁, ∀ᶠ s in 𝓝 t, χ s = 1 := eventually_nhdsSet_iff_forall.1 hχ1
  set γ : ℝ → ℝ × ℝ × ℝ := fun σ => (1 / 2, χ (θ σ) • c (θ σ))
  have hγ : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ᶠ s in 𝓝 σ, γ s = (1 / 2, c (θ s)) := fun σ hσ => by
    filter_upwards [hθ.contDiff.continuous.continuousAt.eventually (hχn _ (hθm σ hσ))] with s hs
    simp only [γ, hs, one_smul]
  have hend : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ y, (∀ᶠ t in 𝓝 (θ σ), (c t).1 = y) →
      (∀ᶠ t in 𝓝 (θ σ), ξ t = (c t).2) → ∃ δ > 0, ∀ s, |s - σ| < δ → γ s = (1 / 2, y, s) := by
    intro σ hσ y hy hh
    have h2 : ∀ᶠ s in 𝓝 σ, γ s = (1 / 2, y, s) := by
      filter_upwards [hγ σ hσ, hθ.contDiff.continuous.continuousAt.eventually hy,
        hθ.contDiff.continuous.continuousAt.eventually hh] with s h3 h4 h5
      rw [h3, ← h4, ← hξθ s, hθξ, h5]
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 h2
    exact ⟨δ, hδ, fun s hs => h hs⟩
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨δ₀, hδ₀, hbot⟩ := hend 0 i0 y₀ (hθ0.symm ▸ h0') (hθ0.symm ▸ hξ0)
  obtain ⟨δ₁, hδ₁, htop⟩ := hend 1 i1 y₁ (hθ1.symm ▸ h1') (hθ1.symm ▸ hξ1)
  refine ⟨ξ, γ, hξ, e0, e1, fun t ht => ?_, ?_⟩
  · simp only [γ, hθξ, (hχn t ht).self_of_nhds, one_smul]
  filter_upwards [Ioo_mem_nhdsGT (lt_min (lt_min hδ₀ hδ₁) (half_pos one_pos))] with δ hδ
  have hδ0 : δ < δ₀ := hδ.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hδ1 : δ < δ₁ := hδ.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  exact {
    contDiff := contDiff_const.prodMk (hχc.comp hθ.contDiff)
    δ_pos := hδ.1
    δ_lt := hδ.2.trans_le (min_le_right _ _)
    x₀_mem := ⟨by norm_num, by norm_num⟩
    yP_mem := hy₀
    yQ_mem := hy₁
    bot := fun σ hσ => hbot σ (by rw [sub_zero]; exact hσ.trans hδ0)
    top := fun σ hσ => htop σ (hσ.trans hδ1)
    inj := fun σ hσ σ' hσ' e => by
      rw [(hγ σ hσ).self_of_nhds, (hγ σ' hσ').self_of_nhds] at e
      exact hθ.strictMono.injective (hci (hθm σ hσ) (hθm σ' hσ') e)
    imm := fun σ hσ => by
      have h2 : HasDerivAt γ (0, deriv θ σ • deriv c (θ σ)) σ :=
        HasDerivAt.congr_of_eventuallyEq ((hasDerivAt_const σ _).prodMk
          ((hd _ (hθm σ hσ)).scomp σ (hθ.hasDerivAt σ))) (hγ σ hσ)
      rw [h2.deriv]
      exact smul_ne_zero (hθ.deriv_pos σ).ne' (hcd _ (hθm σ hσ))
    mem := fun σ hσ => by
      rw [(hγ σ (Ioo_subset_Icc_self hσ)).self_of_nhds]
      have h2 := hm (θ σ) ⟨hθ0 ▸ hθ.strictMono hσ.1, hθ1 ▸ hθ.strictMono hσ.2⟩
      exact ⟨⟨⟨by norm_num, by norm_num⟩, h2.1⟩, h2.2⟩ }

end Links5.Cerf
