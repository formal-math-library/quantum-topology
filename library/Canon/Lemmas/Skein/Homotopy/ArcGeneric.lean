/-
Generic admissible arcs near a given immersed arc.
-/
import Canon.Lemmas.Skein.Homotopy.ArcMove
import Canon.Lemmas.Skein.Homotopy.GenericNodes
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Generic admissible arcs

Let `α` be an admissible reference arc of `ℝ³` and `g` an immersed arc which is `α` off a window
inside the inner window; `g` may cross itself, the reference arc and the set to be missed.  Then
arbitrarily close to `g`, together with the velocity, there is an admissible arc which is `g` off
the window and on the window misses finitely many given curves
(`Skein.Homotopy.exists_isAdmissibleArc_near`).  The arc is `g` plus a generic small cubic
polynomial curve times a weight which is positive exactly on the window.

## Main definitions and results

* `Skein.Homotopy.windowWeight`: a smooth function which is positive exactly on an open window.
* `Skein.Homotopy.exists_isAdmissibleArc_near`: generic admissible arcs near an immersed arc.
* `Skein.Homotopy.ArcChain.exists_generic_arc`: the same, in the form used for the chain of arcs.
-/

open Set Filter Topology MeasureTheory

open scoped ContDiff

noncomputable section

namespace Skein.Homotopy

/-! ### The weight of a window -/

/-- A smooth function which is positive exactly on the open window of radius `ρ` about `m`. -/
def windowWeight (m ρ s : ℝ) : ℝ :=
  expNegInvGlue (ρ ^ 2 - (s - m) ^ 2)

/-- The weight of a window is smooth. -/
theorem contDiff_windowWeight (m ρ : ℝ) : ContDiff ℝ ∞ (windowWeight m ρ) :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub ((contDiff_id.sub contDiff_const).pow 2))

/-- The weight of a window is nonnegative. -/
theorem windowWeight_nonneg (m ρ s : ℝ) : 0 ≤ windowWeight m ρ s :=
  expNegInvGlue.nonneg _

/-- The weight of a window vanishes exactly off the open window. -/
theorem windowWeight_eq_zero_iff {m ρ s : ℝ} (hρ : 0 < ρ) :
    windowWeight m ρ s = 0 ↔ ρ ≤ |s - m| := by
  rw [windowWeight, expNegInvGlue.zero_iff_nonpos, sub_nonpos, sq_le_sq, abs_of_pos hρ]

/-- Off the open window the derivative of the weight vanishes. -/
theorem deriv_windowWeight_of_le {m ρ s : ℝ} (hρ : 0 < ρ) (hs : ρ ≤ |s - m|) :
    deriv (windowWeight m ρ) s = 0 := by
  refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun y => ?_)
  rw [(windowWeight_eq_zero_iff hρ).2 hs]
  exact windowWeight_nonneg _ _ _

/-! ### Generic arcs -/

/-- **Generic admissible arcs near an immersed arc.**  Let `α` be an admissible reference arc and
`g` a smooth arc which is `α` off the window of radius `ρ₅` about `m`, inside the inner window, and
is immersed on the window of radius `r`.  Then for every `ε > 0` and all curves `Z k` of class
`C¹` there is an admissible arc `K` which is `g` off the window of radius `ρ₅`, is `ε`-close to
`g` together with its velocity, and on the window of radius `ρ₅` misses all the curves `Z k`. -/
theorem exists_isAdmissibleArc_near {m ρ₅ r₁ r : ℝ} (hρ₅ : 0 < ρ₅) (hρr : ρ₅ < r₁)
    {α : ℝ → EuclideanSpace ℝ (Fin 3)} {T : Set (EuclideanSpace ℝ (Fin 3))}
    (hα : IsAdmissibleArc m r₁ r α T α) {q : ℕ} (Y : Fin q → ℝ → EuclideanSpace ℝ (Fin 3))
    (O : Fin q → Set ℝ) (hO : ∀ j, IsOpen (O j)) (hY : ∀ j, ContDiffOn ℝ 1 (Y j) (O j))
    (hT : T ⊆ ⋃ j, Y j '' O j) {g : ℝ → EuclideanSpace ℝ (Fin 3)} (hg : ContDiff ℝ ∞ g)
    (hgα : ∀ s, ρ₅ ≤ |s - m| → g s = α s) (hdg : ∀ s, |s - m| < r → deriv g s ≠ 0) {n : ℕ}
    (Z : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) (hZ : ∀ k, ContDiff ℝ 1 (Z k)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ K : ℝ → EuclideanSpace ℝ (Fin 3), IsAdmissibleArc m r₁ r α T K ∧
      (∀ s, ρ₅ ≤ |s - m| → K s = g s) ∧
      (∀ s, ‖K s - g s‖ < ε ∧ ‖deriv K s - deriv g s‖ < ε) ∧
      ∀ k s t, |s - m| < ρ₅ → K s ≠ Z k t := by
  set χ : ℝ → ℝ := windowWeight m ρ₅ with hχ
  have hχs : ContDiff ℝ ∞ χ := contDiff_windowWeight m ρ₅
  have hχ0 : ∀ {s}, χ s = 0 ↔ ρ₅ ≤ |s - m| := windowWeight_eq_zero_iff hρ₅
  have hdχ0 : ∀ {s}, ρ₅ ≤ |s - m| → deriv χ s = 0 := deriv_windowWeight_of_le hρ₅
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hg1 : ContDiff ℝ 1 g := hg.of_le (WithTop.coe_le_coe.2 le_top)
  have hg2 : ContDiff ℝ 2 g := hg.of_le (WithTop.coe_le_coe.2 le_top)
  have hχ1 : ContDiff ℝ 1 χ := hχs.of_le (WithTop.coe_le_coe.2 le_top)
  have hχ2 : ContDiff ℝ 2 χ := hχs.of_le (WithTop.coe_le_coe.2 le_top)
  -- the velocity of the perturbed arc
  have hder : ∀ (w : Fin 4 → EuclideanSpace ℝ (Fin 3)) (s : ℝ),
      HasDerivAt (fun s' => g s' + χ s' • Generic.poly w s')
        (deriv g s + (χ s • Generic.dpoly w s + deriv χ s • Generic.poly w s)) s := by
    intro w s
    have h1 := (hg.differentiable (by simp) s).hasDerivAt
    have h2 := (hχs.differentiable (by simp) s).hasDerivAt
    exact h1.add (h2.smul (Generic.hasDerivAt_poly w s))
  -- the generic conditions
  have g1 := Generic.ae_deriv_curve_ne_zero (volume : Measure (Fin 4 → EuclideanSpace ℝ (Fin 3)))
    hg2 hχ2 (by rw [hdim]; norm_num)
  have g2 := Generic.ae_curve_ne (volume : Measure (Fin 4 → EuclideanSpace ℝ (Fin 3)))
    hg1 hχ1 (by rw [hdim]; norm_num)
  have g3 := Generic.ae_curve_ne_curve (volume : Measure (Fin 4 → EuclideanSpace ℝ (Fin 3)))
    hg1 hχ1 isOpen_univ (hα.contDiff.of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn
    (by rw [hdim]; norm_num)
  have g4 : ∀ᵐ w ∂(volume : Measure (Fin 4 → EuclideanSpace ℝ (Fin 3))), ∀ k : Fin n,
      ∀ s t : ℝ, χ s ≠ 0 → t ∈ (univ : Set ℝ) → g s + χ s • Generic.poly w s ≠ Z k t :=
    ae_all_iff.2 fun k => Generic.ae_curve_ne_curve _ hg1 hχ1 isOpen_univ (hZ k).contDiffOn
      (by rw [hdim]; norm_num)
  have g5 : ∀ᵐ w ∂(volume : Measure (Fin 4 → EuclideanSpace ℝ (Fin 3))), ∀ j : Fin q,
      ∀ s t : ℝ, χ s ≠ 0 → t ∈ O j → g s + χ s • Generic.poly w s ≠ Y j t :=
    ae_all_iff.2 fun j => Generic.ae_curve_ne_curve _ hg1 hχ1 (hO j) (hY j)
      (by rw [hdim]; norm_num)
  -- the open conditions
  have hp : Continuous fun z : (Fin 4 → EuclideanSpace ℝ (Fin 3)) × ℝ => Generic.poly z.1 z.2 :=
    (Generic.contDiff_poly (n := 0)).continuous
  have hdp : Continuous fun z : (Fin 4 → EuclideanSpace ℝ (Fin 3)) × ℝ =>
      Generic.dpoly z.1 z.2 := (Generic.contDiff_dpoly (n := 0)).continuous
  have hχc : Continuous fun z : (Fin 4 → EuclideanSpace ℝ (Fin 3)) × ℝ => χ z.2 :=
    hχs.continuous.comp continuous_snd
  have hdχc : Continuous fun z : (Fin 4 → EuclideanSpace ℝ (Fin 3)) × ℝ => deriv χ z.2 :=
    (hχs.continuous_deriv (by simp)).comp continuous_snd
  have hc1 : Continuous fun z : (Fin 4 → EuclideanSpace ℝ (Fin 3)) × ℝ =>
      ‖χ z.2 • Generic.poly z.1 z.2‖ := (hχc.smul hp).norm
  have hc2 : Continuous fun z : (Fin 4 → EuclideanSpace ℝ (Fin 3)) × ℝ =>
      ‖χ z.2 • Generic.dpoly z.1 z.2 + deriv χ z.2 • Generic.poly z.1 z.2‖ :=
    ((hχc.smul hdp).add (hdχc.smul hp)).norm
  have hp0 : ∀ s : ℝ, Generic.poly (0 : Fin 4 → EuclideanSpace ℝ (Fin 3)) s = 0 := fun s => by
    simp [Generic.poly]
  have hdp0 : ∀ s : ℝ, Generic.dpoly (0 : Fin 4 → EuclideanSpace ℝ (Fin 3)) s = 0 := fun s => by
    simp [Generic.dpoly]
  have n1 : ∀ᶠ w in 𝓝 (0 : Fin 4 → EuclideanSpace ℝ (Fin 3)), ∀ s ∈ Icc (m - ρ₅) (m + ρ₅),
      ‖χ s • Generic.poly w s‖ < ε := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
    refine hc1.continuousAt.eventually (gt_mem_nhds ?_)
    simp only [hp0, smul_zero, norm_zero]
    exact hε
  have n2 : ∀ᶠ w in 𝓝 (0 : Fin 4 → EuclideanSpace ℝ (Fin 3)), ∀ s ∈ Icc (m - ρ₅) (m + ρ₅),
      ‖χ s • Generic.dpoly w s + deriv χ s • Generic.poly w s‖ < ε := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
    refine hc2.continuousAt.eventually (gt_mem_nhds ?_)
    simp only [hp0, hdp0, smul_zero, add_zero, norm_zero]
    exact hε
  obtain ⟨V, hVn, hVo, h0V⟩ := mem_nhds_iff.1 (n1.and n2)
  obtain ⟨w, ⟨hw1, hw2, hw3, hw4, hw5⟩, hwV⟩ :=
    (Measure.dense_of_ae (g1.and (g2.and (g3.and (g4.and g5))))).exists_mem_open hVo ⟨0, h0V⟩
  obtain ⟨hn1, hn2⟩ := hVn hwV
  set K : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => g s + χ s • Generic.poly w s with hK
  have hKs : ContDiff ℝ ∞ K := by
    have h4 : ContDiff ℝ ∞ fun s : ℝ => Generic.poly w s :=
      (Generic.contDiff_poly (V := EuclideanSpace ℝ (Fin 3))).comp (f := fun s : ℝ => (w, s))
        (contDiff_const.prodMk contDiff_id)
    exact hg.add (hχs.smul h4)
  have hKg : ∀ s, ρ₅ ≤ |s - m| → K s = g s := by
    intro s hs
    simp only [hK, hχ0.2 hs, zero_smul, add_zero]
  have hKd : ∀ s, ρ₅ ≤ |s - m| → deriv K s = deriv g s := by
    intro s hs
    rw [(hder w s).deriv, hχ0.2 hs, hdχ0 hs, zero_smul, zero_smul, add_zero, add_zero]
  have hmem : ∀ s, ¬ ρ₅ ≤ |s - m| → s ∈ Icc (m - ρ₅) (m + ρ₅) := by
    intro s hs
    have h1 := abs_lt.1 (not_le.1 hs)
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  refine ⟨K, ⟨hKs, ?_, ?_, ?_, ?_⟩, hKg, fun s => ?_, ?_⟩
  · -- off the inner window
    intro s hs
    rw [hKg s (hρr.le.trans hs), hgα s (hρr.le.trans hs)]
  · -- immersed
    intro s hs
    by_cases h : ρ₅ ≤ |s - m|
    · rw [hKd s h]
      exact hdg s hs
    · exact hw1 s (fun h0 => h (hχ0.1 h0))
  · -- injective
    intro s hs s' hs' hss'
    by_cases h : ρ₅ ≤ |s - m| <;> by_cases h' : ρ₅ ≤ |s' - m|
    · rw [hKg s h, hKg s' h', hgα s h, hgα s' h'] at hss'
      exact hα.injOn hs hs' hss'
    · rw [hKg s h, hgα s h] at hss'
      exact absurd hss'.symm (hw3 s' s (fun h0 => h' (hχ0.1 h0)) (mem_univ _))
    · rw [hKg s' h', hgα s' h'] at hss'
      exact absurd hss' (hw3 s s' (fun h0 => h (hχ0.1 h0)) (mem_univ _))
    · by_contra hne
      exact hw2 s s' (fun h0 => h (hχ0.1 h0)) (fun h0 => h' (hχ0.1 h0)) hne hss'
  · -- off the set to be missed
    intro s hs hmemT
    by_cases h : ρ₅ ≤ |s - m|
    · rw [hKg s h, hgα s h] at hmemT
      exact hα.notMem s hs hmemT
    · obtain ⟨j, t', ht', e⟩ := mem_iUnion.1 (hT hmemT)
      exact hw5 j s t' (fun h0 => h (hχ0.1 h0)) ht' e.symm
  · -- close to `g`
    by_cases h : ρ₅ ≤ |s - m|
    · rw [hKg s h, hKd s h, sub_self, sub_self, norm_zero]
      exact ⟨hε, hε⟩
    · constructor
      · have h1 : K s - g s = χ s • Generic.poly w s := by
          simp only [hK, add_sub_cancel_left]
        rw [h1]
        exact hn1 s (hmem s h)
      · have h1 : deriv K s - deriv g s =
            χ s • Generic.dpoly w s + deriv χ s • Generic.poly w s := by
          rw [(hder w s).deriv, add_sub_cancel_left]
        rw [h1]
        exact hn2 s (hmem s h)
  · -- off the given curves
    intro k s t hs
    exact hw4 k s t (fun h0 => absurd (hχ0.1 h0) (not_le.2 hs)) (mem_univ _)

/-- **Generic admissible arcs near an immersed arc**, in the form used for the chain of arcs: the
arc `γ` is the reference arc `α` off a window of radius `ρ₃ < ρ₅` and is immersed on the closed
window of radius `ρ₅`; the admissible arc `K` is `α` off the window of radius `ρ₅`. -/
theorem ArcChain.exists_generic_arc {m r₁ r ρ₃ ρ₅ : ℝ} {α : ℝ → EuclideanSpace ℝ (Fin 3)}
    {T : Set (EuclideanSpace ℝ (Fin 3))} (hα : IsAdmissibleArc m r₁ r α T α) (hρ₃ : 0 < ρ₃)
    (hρ₃₅ : ρ₃ < ρ₅) (hρ₅ : ρ₅ < r₁) {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ)
    (hγα : ∀ s, ρ₃ ≤ |s - m| → γ s = α s) (hγ' : ∀ s, |s - m| ≤ ρ₅ → deriv γ s ≠ 0) {q : ℕ}
    (Y : Fin q → ℝ → EuclideanSpace ℝ (Fin 3)) (O : Fin q → Set ℝ) (hO : ∀ j, IsOpen (O j))
    (hY : ∀ j, ContDiffOn ℝ 1 (Y j) (O j)) (hT : T ⊆ ⋃ j, Y j '' O j) {n : ℕ}
    (Z : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) (hZ : ∀ i, ContDiff ℝ 1 (Z i)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ K : ℝ → EuclideanSpace ℝ (Fin 3), IsAdmissibleArc m r₁ r α T K ∧
      (∀ s, ρ₅ ≤ |s - m| → K s = α s) ∧ (∀ s, ‖K s - γ s‖ ≤ ε) ∧
      (∀ s, ‖deriv K s - deriv γ s‖ ≤ ε) ∧ ∀ s, |s - m| < ρ₅ → ∀ i x, K s ≠ Z i x := by
  have hgα : ∀ s, ρ₅ ≤ |s - m| → γ s = α s := fun s hs => hγα s (hρ₃₅.le.trans hs)
  have hdg : ∀ s, |s - m| < r → deriv γ s ≠ 0 := by
    intro s hs
    by_cases h : |s - m| ≤ ρ₅
    · exact hγ' s h
    · have h1 : γ =ᶠ[𝓝 s] α := by
        have hopen : IsOpen {s' : ℝ | ρ₃ < |s' - m|} :=
          isOpen_lt continuous_const (continuous_id.sub continuous_const).abs
        filter_upwards [hopen.mem_nhds (show ρ₃ < |s - m| by linarith [not_le.1 h])] with s' hs'
        exact hγα s' (le_of_lt hs')
      rw [h1.deriv_eq]
      exact hα.deriv_ne s hs
  obtain ⟨K, hK, hKg, hKc, hKZ⟩ := exists_isAdmissibleArc_near (hρ₃.trans hρ₃₅) hρ₅ hα Y O hO hY
    hT hγ hgα hdg Z hZ hε
  exact ⟨K, hK, fun s hs => (hKg s hs).trans (hgα s hs), fun s => (hKc s).1.le,
    fun s => (hKc s).2.le, fun s hs i x => hKZ i s x hs⟩

end Skein.Homotopy
