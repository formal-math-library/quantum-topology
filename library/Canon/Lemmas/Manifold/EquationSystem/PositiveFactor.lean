/-
Complex functions with the same argument differ by a smooth positive factor.
-/
import Canon.Lemmas.Analysis.DefiningQuotient
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Positive factors of complex functions

Let two smooth complex functions on a manifold have simple zeros, and let one be a positive multiple
of the other at each point.  Then the factor can be chosen as a smooth function.

## Main result

* `Manifold.exists_pos_mul_of_mfderiv`
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Manifold

/-- Functions on a vector space. -/
private theorem exists_pos_mul_of_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f g : E → ℂ} {x : E} {U : Set E} (hU : U ∈ 𝓝 x)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (hfx : Surjective (fderiv ℝ f x))
    (hgx : Surjective (fderiv ℝ g x)) (h : ∀ y ∈ U, ∃ c : ℝ, 0 < c ∧ f y = c * g y) :
    ∃ q : E → ℝ, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ q y ∧ 0 < q y ∧ f y = q y * g y := by
  -- the real part has a derivative
  have key {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f U) (hfx : Surjective (fderiv ℝ f x)) :
      ∀ᶠ y in 𝓝 x, fderiv ℝ (fun y => (f y).re) y ≠ 0 := by
    have h1 : ContDiffAt ℝ ∞ (fun y => (f y).re) x :=
      Complex.reCLM.contDiff.contDiffAt.comp x (hf.contDiffAt hU)
    refine (h1.fderiv_right (m := ∞) (by simp)).continuousAt.eventually_ne fun h2 => ?_
    obtain ⟨v, hv⟩ := hfx 1
    have h3 := ((hf.contDiffAt hU).differentiableAt (by simp)).hasFDerivAt
    have h4 := (Complex.reCLM.hasFDerivAt.comp x h3).fderiv.symm.trans h2
    have h5 := DFunLike.congr_fun h4 v
    rw [ContinuousLinearMap.comp_apply, hv] at h5
    simp at h5
  obtain ⟨W, hW, hWo, hxW⟩ := mem_nhds_iff.1 (inter_mem hU ((key hf hfx).and (key hg hgx)))
  have hre {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (fun y => (f y).re) W :=
    Complex.reCLM.contDiff.comp_contDiffOn (hf.mono fun y hy => (hW hy).1)
  have hc {y} (hy : y ∈ W) : ∃ c : ℝ, 0 < c ∧ f y = c * g y ∧ (f y).re = c * (g y).re := by
    obtain ⟨c, hc, h1⟩ := h y (hW hy).1
    exact ⟨c, hc, h1, by rw [h1, Complex.re_ofReal_mul]⟩
  obtain ⟨q, hq, hq0, hqf⟩ := DefiningQuotient.exists_contDiffOn_pos_mul hWo (hre hg) (hre hf)
    (fun y hy _ => (hW hy).2.2) (fun y hy _ => (hW hy).2.1) (fun y hy => by
      obtain ⟨c, hc, -, h1⟩ := hc hy
      rw [h1]
      exact ⟨mul_neg_of_pos_of_neg hc, fun h2 => (pos_iff_neg_of_mul_neg h2).1 hc⟩) fun y hy => by
      obtain ⟨c, hc, -, h1⟩ := hc hy
      rw [h1, mul_eq_zero_iff_left hc.ne']
  refine ⟨q, ?_⟩
  filter_upwards [hWo.mem_nhds hxW] with y hy
  have hWy := hWo.mem_nhds hy
  refine ⟨hq.contDiffAt hWy, hq0 y hy, ?_⟩
  -- the real part is not zero at points as near as one likes
  have h1 : ∃ᶠ z in 𝓝 y, (g z).re ≠ 0 := fun h1 => by
    simp only [not_not] at h1
    refine (hW hy).2.2 ?_
    have h2 : (fun z => (g z).re) =ᶠ[𝓝 y] fun _ => 0 := h1
    rw [h2.fderiv_eq, fderiv_fun_const]
    rfl
  refine tendsto_nhds_unique_of_frequently_eq (f := f) (g := fun y => (q y : ℂ) * g y)
    (hf.continuousOn.continuousAt (mem_of_superset hWy fun z hz => (hW hz).1))
    ((Complex.continuous_ofReal.continuousAt.comp (hq.continuousOn.continuousAt hWy)).mul
      (hg.continuousOn.continuousAt (mem_of_superset hWy fun z hz => (hW hz).1))) ?_
  refine (h1.and_eventually hWy).mono fun z hz => ?_
  obtain ⟨c, -, h2, h3⟩ := hc hz.2
  rw [h2, ← mul_right_cancel₀ hz.1 (h3.symm.trans (hqf z hz.2))]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {f g : M → ℂ} {x : M}

/-- **Functions with the same argument** and simple zeros differ by a smooth positive factor. -/
theorem exists_pos_mul_of_mfderiv (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f y)
    (hg : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ g y)
    (hfs : f x = 0 → Surjective (mfderiv I 𝓘(ℝ, ℂ) f x))
    (hgs : g x = 0 → Surjective (mfderiv I 𝓘(ℝ, ℂ) g x))
    (h : ∀ᶠ y in 𝓝 x, ∃ c : ℝ, 0 < c ∧ f y = c * g y) :
    ∃ q : M → ℝ, ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ q y ∧ 0 < q y ∧ f y = q y * g y := by
  obtain ⟨c, hc, hfg⟩ := h.self_of_nhds
  by_cases hx : g x = 0
  · replace hfs := hfs (by rw [hfg, hx, mul_zero])
    replace hgs := hgs hx
    set φ := extChartAt I x
    have hφ : φ.symm (φ x) = x := extChartAt_to_inv x
    obtain ⟨W, hW, hWo, hxW⟩ := mem_nhds_iff.1 (hf.and (hg.and h))
    have hO : IsOpen (φ.target ∩ φ.symm ⁻¹' W) :=
      (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x) hWo
    have hxO : φ x ∈ φ.target ∩ φ.symm ⁻¹' W := ⟨mem_extChartAt_target x, by rwa [mem_preimage, hφ]⟩
    have h1 {f : M → ℂ} (hf : ∀ y ∈ W, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f y) :
        ContDiffOn ℝ ∞ (f ∘ φ.symm) (φ.target ∩ φ.symm ⁻¹' W) := fun z hz =>
      contMDiffWithinAt_iff_contDiffWithinAt.1 ((hf _ hz.2).comp_contMDiffWithinAt z
        ((contMDiffOn_extChartAt_symm x z hz.1).mono inter_subset_left))
    have h2 {f : M → ℂ} (hf : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f x)
        (hs : Surjective (mfderiv I 𝓘(ℝ, ℂ) f x)) : Surjective (fderiv ℝ (f ∘ φ.symm) (φ x)) := by
      rwa [(hf.mdifferentiableAt (by simp)).mfderiv, I.range_eq_univ, fderivWithin_univ] at hs
    obtain ⟨q, hq⟩ := exists_pos_mul_of_fderiv (hO.mem_nhds hxO) (h1 fun y hy => (hW hy).1)
      (h1 fun y hy => (hW hy).2.1) (h2 hf.self_of_nhds hfs) (h2 hg.self_of_nhds hgs)
      fun z hz => (hW hz.2).2.2
    refine ⟨q ∘ φ, ?_⟩
    filter_upwards [(continuousAt_extChartAt x).eventually hq,
      extChartAt_source_mem_nhds (I := I) x] with y ⟨h3, h4, h5⟩ hy
    refine ⟨h3.contMDiffAt.comp y (contMDiffAt_extChartAt' ?_), h4, ?_⟩
    · rwa [← extChartAt_source I]
    · rwa [comp_apply, comp_apply, φ.left_inv hy] at h5
  · have hx' : f x ≠ 0 := by
      rw [hfg]
      exact mul_ne_zero (by exact_mod_cast hc.ne') hx
    refine ⟨fun y => ‖f y‖ / ‖g y‖, ?_⟩
    filter_upwards [hf, hg, h, hf.self_of_nhds.continuousAt.eventually_ne hx',
      hg.self_of_nhds.continuousAt.eventually_ne hx] with y h1 h2 ⟨c, hc, h3⟩ h4 h5
    have h6 : ‖f y‖ / ‖g y‖ = c := by
      rw [h3, norm_mul, Complex.norm_of_nonneg hc.le,
        mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 h5)]
    refine ⟨?_, h6 ▸ hc, by rw [h6, h3]⟩
    have h7 : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => ‖p.1‖ / ‖p.2‖) (f y, g y) :=
      ((contDiffAt_norm ℝ h4).comp (f y, g y) contDiffAt_fst).div
        ((contDiffAt_norm ℝ h5).comp (f y, g y) contDiffAt_snd) (norm_ne_zero_iff.2 h5)
    exact h7.contMDiffAt.comp y (h1.prodMk_space h2)

end Manifold
