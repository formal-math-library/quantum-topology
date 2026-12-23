/-
The equation of the change of height has no solution without a change of height.
-/
import Canon.Lemmas.Published5.StraightRectangle.Vertices
import Mathlib.Analysis.Complex.PhragmenLindelof

/-!
# Uniqueness on the straight rectangle

A vector field along the straight rectangle that is tangent to its sides, vanishes at the vertices
and solves the equation linearised in the map has, for the right-hand side of a change of height,
the change zero: multiplied by the slowness it would be a function that is real on the edges and of
slow growth, hence constant.

## Main results

* `Published5.StraightRectangle.eq_of_real_edges`: functions that are real on the edges are
  constant.
* `Published5.StraightRectangle.eq_zero_of_equation`: the change of height is zero.
-/

open scoped ContDiff Real Topology
open Set Complex Filter FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FarFloer.ContactIndependence FarFloer.Signs

noncomputable section

namespace Published5.StraightRectangle

variable {h : ℝ}

/-- A holomorphic function on the strip that is real on the edges and grows more slowly than
`exp (π |t|)` is constant. -/
theorem eq_of_real_edges {H : ℂ → ℂ} (hd : DiffContOnCl ℂ H (re ⁻¹' Ioo 0 1))
    (he : ∀ z : ℂ, z.re = 0 ∨ z.re = 1 → (H z).im = 0) {c B T : ℝ} (hc : c < π)
    (hB : ∀ z : ℂ, z.re ∈ Ioo (0 : ℝ) 1 → T ≤ |z.im| → ‖H z‖ ≤ B * Real.exp (c * |z.im|)) {z w : ℂ}
    (hz : z.re ∈ Icc (0 : ℝ) 1) (hw : w.re ∈ Icc (0 : ℝ) 1) : H z = H w := by
  have hopen : IsOpen (re ⁻¹' Ioo (0 : ℝ) 1) := isOpen_Ioo.preimage continuous_re
  have hre : ∀ ε : ℂ, ε.re = 0 → ∀ w : ℂ, w.im = 0 → (ε * w).re = 0 := fun ε hε w hw => by
    simp [hε, hw]
  have key : ∀ ε : ℂ, ‖ε‖ = 1 → ε.re = 0 → ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 →
      ‖cexp (ε * H z)‖ ≤ 1 := by
    intro ε hε hε0 z hz
    have hexp : Differentiable ℂ fun w : ℂ => cexp (ε * w) := (differentiable_id.const_mul ε).cexp
    refine PhragmenLindelof.vertical_strip (a := 0) (b := 1) (f := fun z => cexp (ε * H z))
      (hexp.comp_diffContOnCl hd)
      ⟨c, by simpa using hc, B, Asymptotics.IsBigO.of_bound 1 ?_⟩ (fun z hz => ?_) (fun z hz => ?_)
      hz.1 hz.2
    · filter_upwards [mem_inf_of_right (mem_principal_self _),
        (tendsto_comap.mono_left inf_le_left).eventually (eventually_ge_atTop T)] with z hz ht
      rw [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp]
      refine Real.exp_le_exp.2 ((re_le_norm _).trans ?_)
      rw [norm_mul, hε, one_mul]
      exact hB z hz ht
    · rw [Complex.norm_exp, hre ε hε0 _ (he z (Or.inl hz)), Real.exp_zero]
    · rw [Complex.norm_exp, hre ε hε0 _ (he z (Or.inr hz)), Real.exp_zero]
  have him : ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 → (H z).im = 0 := fun z hz => by
    have h1 := key I norm_I I_re z hz
    have h2 := key (-I) (by simp) (by simp) z hz
    rw [Complex.norm_exp, Real.exp_le_one_iff] at h1 h2
    simp at h1 h2
    exact le_antisymm h2 h1
  have hderiv : EqOn (deriv H) 0 (re ⁻¹' Ioo (0 : ℝ) 1) := fun z hz => by
    have h1 := (hd.differentiableAt hopen hz).hasDerivAt
    have h2 : HasFDerivAt (fun z => imCLM (H z)) (0 : ℂ →L[ℝ] ℝ) z :=
      (hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq (eventually_of_mem (hopen.mem_nhds hz)
        fun w hw => him w (Ioo_subset_Icc_self hw))
    have h3 := (imCLM.hasFDerivAt.comp z (h1.hasFDerivAt.restrictScalars ℝ)).unique h2
    have h4 := DFunLike.congr_fun h3 1
    have h5 := DFunLike.congr_fun h3 I
    simp at h4 h5
    exact Complex.ext (by simpa using h5) (by simpa using h4)
  have hconst : ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 → H z = H (1 / 2) := fun z hz => by
    have hhalf : (1 / 2 : ℂ) ∈ re ⁻¹' Ioo (0 : ℝ) 1 := by norm_num
    have hpre : IsPreconnected (re ⁻¹' Ioo (0 : ℝ) 1) :=
      ((convex_Ioo (0 : ℝ) 1).linear_preimage reLm).isPreconnected
    have hcl : closure (re ⁻¹' Ioo (0 : ℝ) 1) = re ⁻¹' Icc 0 1 := by
      rw [Complex.closure_preimage_re, closure_Ioo zero_ne_one]
    refine EqOn.of_subset_closure (s := re ⁻¹' Ioo (0 : ℝ) 1) (t := re ⁻¹' Icc (0 : ℝ) 1)
      (f := H) (g := fun _ => H (1 / 2)) (fun w hw => ?_) (hcl ▸ hd.continuousOn) continuousOn_const
      (fun w hw => Ioo_subset_Icc_self hw) hcl.ge hz
    exact hopen.is_const_of_deriv_eq_zero hpre hd.differentiableOn hderiv hw hhalf
  rw [hconst z hz, hconst w hw]

/-- Far out the slowness grows like `exp (π |t| / 2)`. -/
theorem exists_norm_slowness_le (h : ℝ) : ∃ C T : ℝ, 0 ≤ C ∧ ∀ p ∈ strip, T ≤ |p.2| →
    ‖slowness h (pt p)‖ ≤ C * Real.exp (π / 2 * |p.2|) := by
  have key : ∀ σ : ℤˣ, ∃ C T : ℝ, 0 ≤ C ∧ ∀ p ∈ strip, T ≤ ((σ : ℤ) : ℝ) * p.2 →
      ‖slowness h (pt p)‖ ≤ C * Real.exp (π / 2 * (((σ : ℤ) : ℝ) * p.2)) := fun σ => by
    obtain ⟨l, hl, -, hK⟩ := exists_endLimit_slowness h σ
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
      hl.continuous.continuousOn
    obtain ⟨T, hT⟩ := hK.exists_norm_sub_le one_pos
    refine ⟨|M| + 1, T, by positivity, fun p hp ht => ?_⟩
    have h1 := norm_le_norm_add_norm_sub' ((Real.exp (-(π / 2 * (((σ : ℤ) : ℝ) * p.2))) : ℂ) *
      slowness h (pt p)) (l p.1)
    have h2 := (hM p.1 hp.1).trans (le_abs_self M)
    have h3 := h1.trans (add_le_add h2 (hT p hp ht))
    rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg] at h3
    rwa [inv_mul_le_iff₀ (Real.exp_pos _), mul_comm] at h3
  obtain ⟨C, T, hC, h1⟩ := key 1
  obtain ⟨C', T', hC', h2⟩ := key (-1)
  refine ⟨max C C', max (max T T') 0, hC.trans (le_max_left _ _), fun p hp ht => ?_⟩
  rcases le_total 0 p.2 with h0 | h0
  · rw [abs_of_nonneg h0] at ht ⊢
    refine (h1 p hp (by simpa using ((le_max_left _ _).trans (le_max_left _ _)).trans ht)).trans ?_
    simp only [Units.val_one, Int.cast_one, one_mul]
    gcongr
    exact le_max_left _ _
  · rw [abs_of_nonpos h0] at ht ⊢
    refine (h2 p hp (by simpa using ((le_max_right _ _).trans (le_max_left _ _)).trans ht)).trans ?_
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
    gcongr
    exact le_max_right _ _

/-- **The equation of a change of height has no solution in the map alone.** -/
theorem eq_zero_of_equation (hh : 0 < h) {a : ℝ} {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (h0 : χ 0 ≠ χ h) {ν : ℝ × ℝ → ℂ}
    (hc : ContinuousOn ν (strip \ {(0, 0), (0, h)})) (hz : ∀ k, k = 0 ∨ k = h → ν (0, k) = 0)
    (hd : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), DifferentiableAt ℝ ν p ∧
      fderiv ℝ ν p (1, 0) + I * fderiv ℝ ν p (0, 1) =
        a * I * deriv χ p.2 * (slowness h (pt p))⁻¹)
    (he : ∀ t : ℝ, (ν (1, t)).im = 0 ∧ (t < 0 → (ν (0, t)).re = 0) ∧
      (0 < t → t < h → (ν (0, t)).im = 0) ∧ (h < t → (ν (0, t)).re = 0))
    (hb : ∃ C T : ℝ, ∀ p ∈ strip, T ≤ |p.2| → ‖ν p‖ ≤ C)
    (hbc : ∀ k, k = 0 ∨ k = h → ∃ C T : ℝ, ∀ q ∈ strip, T ≤ -q.2 →
      ‖ν (cornerPoint q + (0, k))‖ ≤ C) : a = 0 := by
  set G : ℝ × ℝ → ℂ := fun p => slowness h (pt p) * ν p with hG
  set H : ℂ → ℂ := fun z => G (equivRealProdCLM z) - a * χ z.im with hH
  have hmark : ∀ k, k = 0 ∨ k = h → H (k * I) = -a * χ k := fun k hk => by
    have e : equivRealProdCLM ((k : ℂ) * I) = (0, k) := by simp
    simp only [hH, hG, e, hz k hk]
    simp
  have hGc : ContinuousOn G strip := by
    have hcorner : ∀ k, k = 0 ∨ k = h → ContinuousWithinAt G strip (0, k) := fun k hk => by
      rw [← continuousWithinAt_sdiff_self]
      have h2 : Tendsto G (𝓝[strip \ {(0, k)}] (0, k)) (𝓝 0) := by
        refine tendsto_corner (fun ε hε => ?_) subset_rfl
        obtain ⟨C, T, hC⟩ := hbc k hk
        obtain ⟨T', hT'⟩ := (endLimit_slowness_corner hh hk).exists_norm_sub_le
          (show 0 < ε / (|C| + 1) by positivity)
        refine ⟨max T T', fun q hq ht => ?_⟩
        have h3 := hT' q hq ((le_max_right _ _).trans ht)
        have h4 := (hC q hq (by simpa using (le_max_left _ _).trans ht)).trans (le_abs_self C)
        rw [sub_zero] at h3 ⊢
        rw [hG, norm_mul]
        calc _ ≤ ε / (|C| + 1) * (|C| + 1) := mul_le_mul h3 (h4.trans (by linarith))
              (norm_nonneg _) (by positivity)
          _ = ε := div_mul_cancel₀ _ (by positivity)
      rw [ContinuousWithinAt, hG]
      simpa [hz k hk] using h2
    intro p hp
    by_cases e0 : p = (0, 0)
    · exact e0 ▸ hcorner 0 (Or.inl rfl)
    by_cases e1 : p = (0, h)
    · exact e1 ▸ hcorner h (Or.inr rfl)
    have hpS : p ∈ strip \ {(0, 0), (0, h)} := ⟨hp, fun e => e.elim e0 e1⟩
    exact (((contDiffOn_slowness h).continuousOn.mul hc) p hpS).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
        ((toFinite {((0 : ℝ), (0 : ℝ)), (0, h)}).isClosed.isOpen_compl.mem_nhds hpS.2)))
  have hcd : DiffContOnCl ℂ H (re ⁻¹' Ioo 0 1) := by
    refine ⟨fun z hz => DifferentiableAt.differentiableWithinAt ?_, ?_⟩
    · have h2 : equivRealProdCLM z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨hz, mem_univ _⟩
      have h3 : equivRealProdCLM z ∈ strip \ {(0, 0), (0, h)} :=
        ⟨⟨Ioo_subset_Icc_self hz, mem_univ _⟩, fun e => by
          rcases e with e | e <;> exact hz.1.ne' (congrArg Prod.fst e)⟩
      have e : pt (equivRealProdCLM z) = z := equivRealProdCLM.symm_apply_apply z
      obtain ⟨hν, heq⟩ := hd _ h2
      have hN : HasDerivAt (slowness h) (deriv (slowness h) z) z :=
        (e ▸ analyticAt_slowness h3).differentiableAt.hasDerivAt
      have h4 : HasFDerivAt (fun z => ν (equivRealProdCLM z)) _ z :=
        hν.hasFDerivAt.comp z equivRealProdCLM.hasFDerivAt
      have h5 : HasFDerivAt (fun z : ℂ => (χ z.im : ℂ)) _ z := ofRealCLM.hasFDerivAt.comp z
        ((hχ.differentiable (by simp) z.im).hasDerivAt.hasFDerivAt.comp z imCLM.hasFDerivAt)
      have h6 : HasFDerivAt H _ z := (((hN.hasFDerivAt.restrictScalars ℝ).mul h4).sub
        (h5.const_mul (a : ℂ))).congr_of_eventuallyEq (Eventually.of_forall fun w => by
          simp only [hH, hG]
          rw [show pt (equivRealProdCLM w) = w from equivRealProdCLM.symm_apply_apply w]
          rfl)
      refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨h6.differentiableAt, ?_⟩
      rw [h6.fderiv]
      rw [e, equivRealProdCLM_apply] at heq
      have h7 : slowness h z * (fderiv ℝ ν (z.re, z.im) (1, 0) +
          I * fderiv ℝ ν (z.re, z.im) (0, 1)) = a * I * (deriv χ z.im : ℝ) := by
        rw [heq, mul_comm, inv_mul_cancel_right₀ (slowness_ne_zero h z)]
      simp
      linear_combination (-I) * h7 +
        (slowness h z * fderiv ℝ ν (z.re, z.im) (0, 1) - a * (deriv χ z.im : ℝ)) * I_sq
    · rw [Complex.closure_preimage_re, closure_Ioo zero_ne_one]
      exact (hGc.comp equivRealProdCLM.continuous.continuousOn fun z hz => ⟨hz, mem_univ _⟩).sub
        (continuous_const.mul (continuous_ofReal.comp
          (hχ.continuous.comp continuous_im))).continuousOn
  have key : H ((0 : ℝ) * I) = H (h * I) := by
    obtain ⟨C, T, hC⟩ := hb
    obtain ⟨C', T', hC0, hC'⟩ := exists_norm_slowness_le h
    obtain ⟨R, hR⟩ := hχc.isCompact.isBounded.exists_norm_le
    refine eq_of_real_edges hcd ?_ (c := π / 2) (B := C' * C) (T := max (max T T') (R + 1))
      (by linarith [Real.pi_pos]) ?_ (by simp) (by simp)
    · have him : ∀ p : ℝ × ℝ, (G p).im = 0 → (G p - a * χ p.2).im = 0 := fun p hp => by
        rw [sub_im, hp, ← ofReal_mul, ofReal_im, sub_zero]
      rintro z (hz0 | hz0)
      · have e : equivRealProdCLM z = (0, z.im) := Prod.ext hz0 rfl
        simp only [hH, e]
        refine him (0, z.im) ?_
        obtain ⟨-, h2, h3, h4⟩ := he z.im
        obtain ⟨k1, k2, k3⟩ := exists_slowness_left hh z.im
        rcases lt_trichotomy z.im 0 with ht | ht | ht
        · obtain ⟨r, -, e'⟩ := k3 ht
          simp [hG, e', h2 ht]
        · simp [hG, ht, hz 0 (Or.inl rfl)]
        rcases lt_trichotomy z.im h with ht' | ht' | ht'
        · obtain ⟨r, -, e'⟩ := k1 ht ht'
          simp [hG, e', h3 ht ht']
        · simp [hG, ht', hz h (Or.inr rfl)]
        · obtain ⟨r, -, e'⟩ := k2 ht'
          simp [hG, e', h4 ht']
      · have e : equivRealProdCLM z = (1, z.im) := Prod.ext hz0 rfl
        simp only [hH, e]
        refine him (1, z.im) ?_
        obtain ⟨r, -, e'⟩ := exists_slowness_right h z.im
        simp [hG, e', (he z.im).1]
    · intro z hz ht
      have hχ0 : χ z.im = 0 := image_eq_zero_of_notMem_tsupport fun h2 => by
        have := hR _ h2
        rw [Real.norm_eq_abs] at this
        linarith [le_max_right (max T T') (R + 1)]
      have hp : equivRealProdCLM z ∈ strip := ⟨Ioo_subset_Icc_self hz, mem_univ _⟩
      have h3 := hC' _ hp (((le_max_right _ _).trans (le_max_left _ _)).trans ht)
      have h4 := hC _ hp (((le_max_left _ _).trans (le_max_left _ _)).trans ht)
      rw [hH]
      simp only [hχ0, ofReal_zero, mul_zero, sub_zero, hG, norm_mul]
      calc _ ≤ C' * Real.exp (π / 2 * |z.im|) * C :=
            mul_le_mul h3 h4 (norm_nonneg _) (by positivity)
        _ = _ := by ring
  rw [hmark 0 (Or.inl rfl), hmark h (Or.inr rfl)] at key
  refine (mul_eq_zero.1 (?_ : a * (χ 0 - χ h) = 0)).resolve_right (sub_ne_zero.2 h0)
  exact_mod_cast (show (a : ℂ) * (χ 0 - χ h) = 0 by linear_combination -key)

end Published5.StraightRectangle

end
