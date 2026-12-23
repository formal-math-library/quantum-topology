import Canon.Other.Proofs.Lemmas.Analysis.DiscPush
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.FieldFlow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The push along a disc in a chart

A hyperbolic field of the disc, cut off near a compact set of its integral curves, flows in a
chart by diffeomorphisms of the manifold that multiply the coordinate along these curves. They
keep a side that is the disc times the line in the chart, and on the edge of the side the signs of
a function without zeros on the cylinder in the chart.

## Main results

* `Canon.DiscPush.exists_push`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Canon.DiscPush

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {M : Type*} [TopologicalSpace M]
  [T2Space M] [ChartedSpace F M]

/-- The flow of a hyperbolic field in a chart, for the time in which it multiplies the coordinate
by `k`. -/
theorem exists_push (e : OpenPartialHomeomorph (ℂ × ℝ) M)
    (he : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, F) ∞ e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, ℂ × ℝ) ∞ e.symm e.target) {σ δ : ℝ} (hδ : 0 < Real.sin δ)
    {S : Set ℂ} (hS : IsCompact S) (hSre : ∀ u ∈ S, 0 ≤ u.re) {k : ℝ} (hk : 1 ≤ k)
    (htraj : ∀ u ∈ S, ∀ c ∈ Icc 1 k, (point σ δ ((c : ℂ) * u), (0 : ℝ)) ∈ e.source)
    {h s : M → ℝ} (hs : Continuous s)
    (hh : ∀ p ∈ e.source, (0 < h (e p) ↔ ‖p.1‖ < 1) ∧ (h (e p) = 0 ↔ ‖p.1‖ = 1))
    (hs0 : ∀ p ∈ e.source, ‖p.1‖ = 1 → s (e p) ≠ 0) :
    ∃ G : M ≃ₘ^∞⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ M,
      (∀ y, (0 < h (G y) ↔ 0 < h y) ∧ (h (G y) = 0 ↔ h y = 0)) ∧
      (∀ y, h y = 0 → (0 < s (G y) ↔ 0 < s y) ∧ (s (G y) = 0 ↔ s y = 0)) ∧
      ∀ u ∈ S, G (e (point σ δ u, 0)) = e (point σ δ ((k : ℂ) * u), 0) := by
  set Tr : Set (ℂ × ℝ) :=
    (fun x : ℝ × ℂ => (point σ δ ((x.1 : ℂ) * x.2), (0 : ℝ))) '' (Icc 1 k ×ˢ S)
  have hTr : IsCompact Tr := by
    refine (isCompact_Icc.prod hS).image_of_continuousOn (ContinuousOn.prodMk ?_ continuousOn_const)
    simp only [point]
    refine continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_)
    exact den_ne_zero hδ (by
      rw [Complex.re_ofReal_mul]
      exact mul_nonneg (by linarith [hx.1.1]) (hSre _ hx.2))
  obtain ⟨χ, hχ, hχ1, hχc, hχe⟩ := exists_contDiff_bump hTr e.open_source
    (image_subset_iff.2 fun x hx => htraj x.2 hx.2 x.1 hx.1)
  set V : ℂ × ℝ → ℂ × ℝ := fun p => χ p • (field σ δ p.1, (0 : ℝ))
  have hfield : ContDiff ℝ ∞ fun p : ℂ × ℝ => field σ δ p.1 := by
    unfold field; fun_prop
  have hV : ContDiff ℝ ∞ V := hχ.smul (hfield.prodMk contDiff_const)
  have hVs : tsupport V ⊆ tsupport χ :=
    tsupport_smul_subset_left χ fun p : ℂ × ℝ => (field σ δ p.1, (0 : ℝ))
  obtain ⟨G, -, -, -, -, -, -, -, -, hGc, hkeep, hsign⟩ := exists_chartFieldFlow e he he' hV
    (hχc.of_isClosed_subset isClosed_closure hVs) (hVs.trans hχe)
  have hheight := hkeep h (fun p => 1 - ‖p.1‖ ^ 2)
    (fun p => 2 * (χ p * (Complex.exp (-(σ * Complex.I)) * p.1).im))
    ((differentiable_const _).sub (differentiable_fst.norm_sq ℝ)).differentiableOn
    (continuous_const.mul (hχ.continuous.mul
      (Complex.continuous_im.comp (continuous_const.mul continuous_fst)))).continuousOn
    (fun p hp => by
      refine ⟨(hh p hp).1.trans ?_, (hh p hp).2.trans ?_⟩
      · rw [sub_pos, pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
      · rw [sub_eq_zero, eq_comm (a := (1 : ℝ)), pow_eq_one_iff_of_nonneg (norm_nonneg _)
          two_ne_zero])
    fun p _ => by
      rw [(((hasFDerivAt_fst (𝕜 := ℝ) (E := ℂ) (F := ℝ)).norm_sq).const_sub 1).fderiv]
      have hin : inner ℝ p.1 (V p).1 = χ p * (conj p.1 * field σ δ p.1).re := by
        simp only [V, Prod.smul_fst, real_inner_smul_right, Complex.inner]
        rw [mul_comm (conj p.1)]
      simp only [neg_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', innerSL_apply_apply, smul_apply, hin,
        re_conj_mul_field, Complex.normSq_eq_norm_sq, nsmul_eq_mul, Nat.cast_ofNat]
      ring
  set Λ : ℝ := Real.log k / (2 * Real.sin δ)
  have hk2 : 2 * Real.sin δ * Λ = Real.log k := by
    simp only [Λ]; field_simp
  refine ⟨G Λ, hheight Λ, fun y hy => hsign s {z | h z = 0} hs
    (fun t x hx => (hheight t x).2.2 hx) (fun z hz hz0 => ?_) Λ y hy, fun u hu => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := hz
    exact hs0 p (hχe (hVs hp)) ((hh p (hχe (hVs hp))).2.1 hz0)
  · set c : ℝ → ℂ × ℝ := fun r => (point σ δ (Real.exp (2 * Real.sin δ * r) * u), 0)
    have hmem : ∀ r ∈ Icc 0 Λ, c r ∈ Tr := fun r hr => by
      refine ⟨(Real.exp (2 * Real.sin δ * r), u), ⟨⟨Real.one_le_exp ?_, ?_⟩, hu⟩, rfl⟩
      · exact mul_nonneg (by positivity) hr.1
      · rw [← Real.exp_log (zero_lt_one.trans_le hk), ← hk2]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hr.2 (by positivity))
    have h0 : c 0 = (point σ δ u, 0) := by simp [c]
    have h1 : c Λ = (point σ δ ((k : ℂ) * u), 0) := by
      simp only [c, hk2, Real.exp_log (zero_lt_one.trans_le hk)]
    rw [← h0, ← h1]
    refine hGc c Λ (div_nonneg (Real.log_nonneg hk) (by positivity)) ?_ fun r hr => ?_
    · simpa [h0] using htraj u hu 1 (left_mem_Icc.2 hk)
    · have hone : χ (c r) = 1 := eventually_nhdsSet_iff_forall.1 hχ1 _ (hmem r hr) |>.self_of_nhds
      refine ((hasDerivAt_point_exp hδ (hSre u hu) r).prodMk
        (hasDerivAt_const r (0 : ℝ))).congr_deriv ?_
      simp only [V, hone, one_smul]
      rfl

end Canon.DiscPush

end
