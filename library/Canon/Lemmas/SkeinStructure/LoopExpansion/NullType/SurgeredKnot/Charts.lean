/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.SurgeredKnot.CoreMove
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.SurgeredKnot.Window

/-!
# Changes of a knot inside a short window

Round every point of a knot there is a short window such that two knots off the cores that are
`C¹` close to it and differ only inside the window have the same value: the window lies in a box
round a core if the point is on a core, and in a box without cores otherwise.

## Main results

* `SkeinStructure.NullType.IsTurnInvariant.exists_window_eq`: the window.
-/

open Set Metric Real Function
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.NullType

variable {ι E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : ι → ℝ × ℂ → E} {F : Knot.Link 𝓘(ℝ, E) E 1 → α}

/-- The cores of open tubes form a closed set. -/
theorem IsOpenTubes.isClosed_tubeCores (hμ : IsOpenTubes μ) :
    IsClosed (Clasper.GraphClasper.tubeCores μ) := by
  have := hμ.finite
  refine isClosed_iUnion_of_finite fun x => ?_
  have hc : Continuous fun t : ℝ => μ x (t, 0) :=
    (hμ.contDiffOn x).continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
      fun t => ⟨trivial, mem_ball_self one_pos⟩
  have hper : Periodic (fun t : ℝ => μ x (t, 0)) (2 * π) := fun t =>
    (hμ.eq_iff x x (t + 2 * π, 0) ⟨trivial, mem_ball_self one_pos⟩ (t, 0)
      ⟨trivial, mem_ball_self one_pos⟩).2 ⟨rfl, rfl, Complex.exp_eq_exp_iff_exists_int.2
        ⟨1, by push_cast; ring⟩⟩
  rw [← hper.image_Icc Real.two_pi_pos 0]
  exact (isCompact_Icc.image hc).isClosed

variable [FiniteDimensional ℝ E]

/-- Every vector `w ≠ 0` of a three-dimensional space is the image of `(1, 0)` under a linear
equivalence with `ℝ × ℂ`. -/
theorem exists_continuousLinearEquiv_apply_one_zero (hE : Module.finrank ℝ E = 3) {w : E}
    (hw : w ≠ 0) : ∃ L : (ℝ × ℂ) ≃L[ℝ] E, L (1, 0) = w := by
  obtain ⟨S, hS⟩ := Submodule.exists_isCompl (Submodule.span ℝ {w})
  have hfin : Module.finrank ℝ ℂ = Module.finrank ℝ S := by
    have := Submodule.finrank_add_eq_of_isCompl hS
    rw [finrank_span_singleton hw, hE] at this
    rw [Complex.finrank_real_complex]
    omega
  refine ⟨(((LinearEquiv.toSpanNonzeroSingleton ℝ E w hw).prodCongr
    (LinearEquiv.ofFinrankEq ℂ S hfin)).trans
      (Submodule.prodEquivOfIsCompl _ _ hS)).toContinuousLinearEquiv, ?_⟩
  simp [Submodule.coe_prodEquivOfIsCompl', LinearEquiv.toSpanNonzeroSingleton_apply]

/-- **A change inside a window.** Round each point of a knot two knots off the cores which are
close to it and differ only inside a short window have the same value. -/
theorem IsTurnInvariant.exists_window_eq (hF : IsTurnInvariant μ F) (hμ : IsOpenTubes μ)
    (hE : Module.finrank ℝ E = 3) (k : Knot.Link 𝓘(ℝ, E) E 1) (t₀ : ℝ) :
    ∃ η ε : ℝ, 0 < η ∧ η < π ∧ 0 < ε ∧ ∀ T T' : Knot.Link 𝓘(ℝ, E) E 1,
      (∀ t, T 0 t ∉ Clasper.GraphClasper.tubeCores μ) →
      (∀ t, T' 0 t ∉ Clasper.GraphClasper.tubeCores μ) →
      IsClose ε (k 0) (T 0) → IsClose ε (k 0) (T' 0) →
      (∀ t, (∀ m : ℤ, η / 2 ≤ |t - t₀ - m * (2 * π)|) → T' 0 t = T 0 t) → F T = F T' := by
  have hw : deriv (k 0) t₀ ≠ 0 := k.deriv_ne_zero 0 t₀
  -- the chart and the equality of the values of two graphs in it
  obtain ⟨q, lo, hi, R, x₀, z, hq, hx₀, hR, hk, hz, hzk, hmove⟩ :
      ∃ (q : ℝ × ℂ → E) (lo hi R x₀ : ℝ) (z : ℝ × ℂ), IsChartBox q lo hi R ∧ x₀ ∈ Ioo lo hi ∧
        0 < R ∧ k 0 t₀ = q (x₀, 0) ∧ 0 < z.1 ∧ fderiv ℝ q (x₀, 0) z = deriv (k 0) t₀ ∧
        ∀ (R' a b δ : ℝ) (T T' : Knot.Link 𝓘(ℝ, E) E 1) (X X' : ℝ → ℝ) (V V' : ℝ → ℂ),
          R' ≤ R → a < b → b < a + 2 * π → 0 < δ →
          IsGraph q lo hi R' a b X V (T 0) → IsGraph q lo hi R' a b X' V' (T' 0) →
          (∀ t, T 0 t ∉ Clasper.GraphClasper.tubeCores μ) →
          (∀ t, T' 0 t ∉ Clasper.GraphClasper.tubeCores μ) →
          (∀ t ∈ Icc a b, t ≤ a + δ ∨ b - δ ≤ t → X' t = X t ∧ V' t = V t) →
          (∀ t ∈ Ioo b (a + 2 * π), T' 0 t = T 0 t) → F T = F T' := by
    by_cases hc : k 0 t₀ ∈ Clasper.GraphClasper.tubeCores μ
    · obtain ⟨i, s₀, hs₀⟩ := mem_iUnion.1 hc
      have hp : (s₀, (0 : ℂ)) ∈ univ ×ˢ ball (0 : ℂ) 1 := ⟨trivial, mem_ball_self one_pos⟩
      have hfin : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ E := by
        rw [hE, Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex]
      obtain ⟨y, hy⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin
        (f := ((fderiv ℝ (μ i) (s₀, 0) : ℝ × ℂ →L[ℝ] E) : ℝ × ℂ →ₗ[ℝ] E))).1
        (hμ.fderiv_injective i _ hp) (deriv (k 0) t₀)
      obtain ⟨σ, c, hσ, hpos⟩ : ∃ (σ : ℝ) (c : ℂ), σ ≠ 0 ∧ 0 < σ * y.1 + inner ℝ c y.2 := by
        by_cases h1 : y.1 = 0
        · refine ⟨1, y.2, one_ne_zero, ?_⟩
          rw [h1, mul_zero, zero_add, real_inner_self_eq_norm_sq]
          have : y.2 ≠ 0 := fun h2 => hw (by
            rw [← hy, show y = 0 from Prod.ext h1 h2, map_zero])
          positivity
        · exact ⟨y.1, 0, h1, by rw [inner_zero_left, add_zero]; exact mul_self_pos.2 h1⟩
      set A : ℝ × ℂ →L[ℝ] ℝ × ℂ := (σ⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℂ -
        (innerSL ℝ c).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))).prod (ContinuousLinearMap.snd ℝ ℝ ℂ)
        with hA
      have hqA : coreChart μ i c σ = μ i ∘ A := by
        funext p
        simp [coreChart, hA, div_eq_inv_mul]
      set R := min 1 (|σ| / (2 * (‖c‖ + 1)))
      have hσ' : 0 < |σ| := abs_pos.2 hσ
      have hR : 0 < R := lt_min one_pos (by positivity)
      have hsub : MapsTo A (Ioo (σ * s₀ - |σ| / 2) (σ * s₀ + |σ| / 2) ×ˢ ball 0 R)
          (univ ×ˢ ball (0 : ℂ) 1) := fun p hp =>
        ⟨trivial, ball_subset_ball (min_le_left _ _) (show p.2 ∈ ball (0 : ℂ) R from hp.2)⟩
      have hbox : IsChartBox (coreChart μ i c σ) (σ * s₀ - |σ| / 2) (σ * s₀ + |σ| / 2) R := by
        refine ⟨?_, ?_, fun p hp => ?_⟩
        · rw [hqA]
          exact (hμ.contDiffOn i).comp A.contDiff.contDiffOn hsub
        · rintro ⟨x, v⟩ hp ⟨x', v'⟩ hp' he
          obtain ⟨-, hv, hexp⟩ := (hμ.eq_iff i i ((x - inner ℝ c v) / σ, v)
            ⟨trivial, ball_subset_ball (min_le_left _ _) hp.2⟩ ((x' - inner ℝ c v') / σ, v')
            ⟨trivial, ball_subset_ball (min_le_left _ _) hp'.2⟩).1 he
          obtain rfl : v = v' := hv
          obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
          have h2 : (x - inner ℝ c v) / σ = (x' - inner ℝ c v) / σ + n * (2 * π) := by
            have := congrArg Complex.im hn
            simpa using this
          have h3 : x - x' = σ * (n * (2 * π)) := by
            field_simp at h2
            linarith
          have h4 : |x - x'| < |σ| := abs_lt.2
            ⟨by linarith [hp.1.1, hp'.1.2], by linarith [hp.1.2, hp'.1.1]⟩
          rw [h3, abs_mul, abs_mul, abs_of_pos Real.two_pi_pos] at h4
          have h5 : |(n : ℝ)| * (2 * π) < 1 := by nlinarith
          have h6 : n = 0 := by
            by_contra hne
            have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
            nlinarith [pi_gt_three]
          have : x = x' := by simpa [h6, sub_eq_zero] using h3
          rw [this]
        · have hAinj : Injective A := fun p p' h => by
            have h1 := congrArg Prod.fst h
            have h2 : p.2 = p'.2 := by simpa [hA] using congrArg Prod.snd h
            simp [hA, h2, hσ] at h1
            exact Prod.ext h1 h2
          rw [hqA, fderiv_comp p (((hμ.contDiffOn i).contDiffAt
            ((isOpen_univ.prod isOpen_ball).mem_nhds (hsub hp))).differentiableAt (by simp))
            A.differentiableAt, A.fderiv]
          exact (hμ.fderiv_injective i _ (hsub hp)).comp hAinj
      refine ⟨_, _, _, R, σ * s₀, (σ * y.1 + inner ℝ c y.2, y.2), hbox,
        ⟨by linarith, by linarith⟩, hR, ?_, hpos, ?_, ?_⟩
      · rw [← hs₀]
        simp [coreChart, hσ]
      · have hA0 : A (σ * s₀, 0) = (s₀, 0) := by simp [hA, hσ]
        rw [hqA, fderiv_comp _ (hA0 ▸ ((hμ.contDiffOn i).contDiffAt
          ((isOpen_univ.prod isOpen_ball).mem_nhds hp)).differentiableAt (by simp))
          A.differentiableAt, A.fderiv, hA0, ← hy]
        simp [hA, hσ]
      · intro R' a b δ T T' X X' V V' hR' hab hb hδ hT hT' hoff hoff' hends hout
        refine hF.eq_of_coreChart hμ ⟨hσ, ?_, ?_, hR'.trans (min_le_left _ _), hbox.mono hR'⟩
          hT hT' hab hb hδ hoff hoff' hends hout
        · nlinarith [pi_gt_three]
        · exact (norm_nonneg _).trans_lt (mem_ball_zero_iff.1 (hT.mem a ⟨le_rfl, hab.le⟩).2)
    · obtain ⟨L, hL⟩ := exists_continuousLinearEquiv_apply_one_zero hE hw
      set q : ℝ × ℂ → E := fun p => k 0 t₀ + L p
      obtain ⟨d, hd, hdsub⟩ := Metric.mem_nhds_iff.1
        ((L.continuous.const_add (k 0 t₀)).continuousAt.preimage_mem_nhds
          (show (Clasper.GraphClasper.tubeCores μ)ᶜ ∈ nhds (k 0 t₀ + L 0) by
            rw [map_zero, add_zero]; exact hμ.isClosed_tubeCores.isOpen_compl.mem_nhds hc))
      have hfd : ∀ p, fderiv ℝ q p = (L : ℝ × ℂ →L[ℝ] E) := fun p =>
        (L.hasFDerivAt.const_add _).fderiv
      have hbox : IsChartBox q (-d) d d := ⟨(contDiff_const.add L.contDiff).contDiffOn,
        ((add_right_injective _).comp L.injective).injOn, fun p _ => by rw [hfd]; exact L.injective⟩
      refine ⟨q, -d, d, d, 0, (1, 0), hbox, ⟨by linarith, hd⟩, hd, ?_, one_pos, ?_, ?_⟩
      · show k 0 t₀ = k 0 t₀ + L 0
        simp
      · rw [hfd]
        exact hL
      · intro R' a b δ T T' X X' V V' hR' hab hb hδ hT hT' hoff _ hends hout
        refine hF.eq_of_forall_box_notMem hT hT' (hbox.mono hR') hab hb hδ (fun p hp => hdsub ?_)
          hends fun t ht => ⟨hout t ht, hoff t⟩
        rw [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs]
        exact max_lt (abs_lt.2 hp.1) ((mem_ball_zero_iff.1 hp.2).trans_le hR')
  obtain ⟨R', η, ε, g, hR', hη, hηπ, hε, hwin⟩ := hq.exists_window hE k hx₀ hR hk hz hzk
  refine ⟨η, ε, hη, hηπ, hε, fun T T' hoff hoff' hT hT' heq => ?_⟩
  obtain ⟨X, V, hG, hXV⟩ := hwin T hT
  obtain ⟨X', V', hG', hXV'⟩ := hwin T' hT'
  have hfar : ∀ t, -η ≤ t - t₀ → t - t₀ ≤ 2 * π - η → (t - t₀ ≤ -(η / 2) ∨ η / 2 ≤ t - t₀) →
      T' 0 t = T 0 t := by
    intro t h1 h2 h3
    refine heq t fun m => ?_
    rcases le_or_gt 1 m with hm | hm
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      exact le_trans (by nlinarith [pi_pos]) (neg_le_abs _)
    rcases le_or_gt m (-1) with hm' | hm'
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast hm'
      exact le_trans (by nlinarith [pi_pos]) (le_abs_self _)
    obtain rfl : m = 0 := by omega
    simp only [Int.cast_zero, zero_mul, sub_zero]
    exact h3.elim (fun h => le_trans (by linarith) (neg_le_abs _))
      fun h => h.trans (le_abs_self _)
  refine hmove R' _ _ (η / 2) T T' X X' V V' hR' (by linarith) (by linarith) (half_pos hη) hG hG'
    hoff hoff' (fun t ht h => ?_) fun t ht =>
      hfar t (by linarith [ht.1]) (by linarith [ht.2]) (.inr (by linarith [ht.1]))
  have := congrArg g (hfar t (by linarith [ht.1]) (by linarith [ht.2])
    (h.imp (fun h => by linarith) fun h => by linarith))
  rw [← hXV t ht, ← hXV' t ht] at this
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

end SkeinStructure.NullType

end
