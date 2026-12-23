/-
An arc with a tube crosses the surface at its ends.
-/
import Canon.Lemmas.Manifold3.ArcStabilisation.Tube

/-!
# The ends of an arc

An arc with a tube leaves the domain `H₁` transversally.  So a half disc whose half circle runs
along the arc leaves the domain transversally at the two ends of its diameter.

## Main results

* `Manifold3.ArcStabilisation.fderiv_pos_of_end`: the disc at the ends of its diameter.
-/

open Set Filter Function Metric Topology
open Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.ArcStabilisation

/-- A function that is not negative to the right of a zero has a non-negative derivative there. -/
private theorem deriv_nonneg {g : ℝ → ℝ} {a : ℝ} (hg : HasDerivAt g a 0) (h0 : g 0 = 0)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ g t) : 0 ≤ a := by
  by_contra! ha
  have h1 := (hasDerivAt_iff_tendsto_slope.1 hg).eventually (eventually_lt_nhds ha)
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope g 0 t < 0 :=
    nhdsWithin_mono 0 (fun t (ht : 0 < t) => ht.ne') h1
  obtain ⟨t, ht, ht0, ht1⟩ := (h2.and (Ioc_mem_nhdsGT one_pos)).exists
  rw [slope_def_field, h0, sub_zero, sub_zero] at ht
  exact ht.not_ge (div_nonneg (h t ⟨ht0.le, ht1⟩) ht0.le)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {H₁ A : Set M} {O : Set (ℝ × ℂ)} {n : ℝ × ℂ → M}

/-- **An arc with a tube crosses the surface at its ends**: a half disc along the arc leaves the
domain there. -/
theorem fderiv_pos_of_end {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hf0 : ∀ x, f x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0) (hH : ∀ x, f x ≤ 0 ↔ x ∈ H₁)
    (hn : IsArcTube H₁ A O n) {V : Set ℂ} {d : ℂ → M} (hV : IsOpen V) (hdV : halfDisc ⊆ V)
    (hd : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ d V)
    (himm : ∀ z ∈ halfDisc, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) d z))
    (hzero : ∀ z ∈ halfDisc, d z ∈ H₁ ↔ z.im = 0) (hA : d '' {z | ‖z‖ = 1 ∧ 0 ≤ z.im} = A) {z : ℂ}
    (hz : ‖z‖ = 1) (hz' : z.im = 0) : 0 < fderiv ℝ (f ∘ d) z Complex.I := by
  have hzD : z ∈ halfDisc := ⟨hz.le, hz'.ge⟩
  have hdz : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ d z := hd.contMDiffAt (hV.mem_nhds (hdV hzD))
  have hdd := hdz.mdifferentiableAt (by simp)
  obtain ⟨u, q, huq⟩ := exists_isTubeFunctions hf hf0 hH hn
    (isCompact_Icc.prod (isCompact_closedBall 0 1)) hn.subset subset_rfl
  obtain ⟨e, hes, het, rfl, he, he'⟩ :=
    exists_openPartialHomeomorph_of_injOn hn.isOpen hn.injOn hn.isLocalDiffeomorphAt
  -- the half circle
  set ζ : ℝ → ℂ := fun θ => z * (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I with hζdef
  have hζ0 : ζ 0 = z := by simp [hζdef]
  have hζ : HasDerivAt ζ Complex.I 0 :=
    (((Real.hasDerivAt_cos 0).ofReal_comp.const_mul z).add
      ((Real.hasDerivAt_sin 0).ofReal_comp.mul_const Complex.I)).congr_deriv (by simp)
  have hζm : ∀ θ ∈ Icc (0 : ℝ) 1, ζ θ ∈ {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.im} := fun θ hθ => by
    have hre : (ζ θ).re = z.re * Real.cos θ := by
      rw [hζdef, Complex.add_re, Complex.re_mul_ofReal, Complex.re_ofReal_mul, Complex.I_re,
        mul_zero, add_zero]
    have him : (ζ θ).im = Real.sin θ := by
      rw [hζdef, Complex.add_im, Complex.im_mul_ofReal, Complex.im_ofReal_mul, Complex.I_im, hz',
        zero_mul, zero_add, mul_one]
    refine ⟨?_, him ▸ Real.sin_nonneg_of_nonneg_of_le_pi hθ.1
      (hθ.2.trans (by linarith [Real.two_le_pi]))⟩
    have h1 : z.re ^ 2 = 1 := by
      have h2 := Complex.sq_norm z
      rw [hz, Complex.normSq_apply, hz'] at h2
      linarith
    have h2 : ‖ζ θ‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      linear_combination Real.cos θ ^ 2 * h1 + Real.sin_sq_add_cos_sq θ
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
  -- the disc in the coordinates of the tube
  have haxis : ∀ θ ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, d (ζ θ) = e (t, 0) := fun θ hθ => by
    have h1 : d (ζ θ) ∈ e '' (Icc 0 1 ×ˢ {0}) := by
      rw [hn.image_axis, ← hA]
      exact mem_image_of_mem d (hζm θ hθ)
    obtain ⟨⟨t, w⟩, ⟨ht, rfl⟩, h1⟩ := h1
    exact ⟨t, ht, h1.symm⟩
  have hsrc : ∀ t ∈ Icc (0 : ℝ) 1, ((t, 0) : ℝ × ℂ) ∈ e.source := fun t ht =>
    hes ▸ hn.subset ⟨ht, by simp⟩
  obtain ⟨t₀, ht₀, hdt₀⟩ := haxis 0 (by simp)
  rw [hζ0] at hdt₀
  have htar : d z ∈ e.target := hdt₀ ▸ e.map_source (hsrc t₀ ht₀)
  set c : ℝ → ℝ × ℂ := fun θ => e.symm (d (ζ θ)) with hcdef
  have hc0 : c 0 = (t₀, 0) := by
    rw [hcdef]
    simp only [hζ0]
    rw [hdt₀, e.left_inv (hsrc t₀ ht₀)]
  have hcm : ∀ θ ∈ Icc (0 : ℝ) 1, (c θ).1 ∈ Icc (0 : ℝ) 1 ∧ (c θ).2 = 0 := fun θ hθ => by
    obtain ⟨t, ht, h1⟩ := haxis θ hθ
    have h2 : c θ = (t, 0) := by
      simp only [hcdef, h1]
      exact e.left_inv (hsrc t ht)
    rw [h2]
    exact ⟨ht, rfl⟩
  have hes' : IsLocalDiffeomorphAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ e.symm (d z) :=
    isLocalDiffeomorphAt_of_symm_contMDiffOn e.symm he' he htar
  set v : ℝ × ℂ := fderiv ℝ (e.symm ∘ d) z Complex.I with hvdef
  have hv0 : v ≠ 0 := by
    have h1 := hes'.mfderivToContinuousLinearEquiv_coe (by simp)
    have h2 : v = hes'.mfderivToContinuousLinearEquiv (by simp)
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) d z Complex.I) := by
      rw [hvdef, ← mfderiv_eq_fderiv, mfderiv_comp z (hes'.mdifferentiableAt (by simp)) hdd]
      exact (DFunLike.congr_fun h1 _).symm
    rw [h2]
    intro h3
    have h4 := himm z hzD ((hes'.mfderivToContinuousLinearEquiv (by simp)).injective
      (h3.trans (map_zero _).symm) |>.trans (map_zero _).symm)
    exact Complex.I_ne_zero h4
  have hc : HasDerivAt c v 0 := by
    have h1 : DifferentiableAt ℝ (e.symm ∘ d) z :=
      (hes'.contMDiffAt.comp z hdz).contDiffAt.differentiableAt (by simp)
    exact h1.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hζ hζ0.symm
  have hc1 : HasDerivAt (fun θ => (c θ).1) v.1 0 :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := c 0)).comp_hasDerivAt (0 : ℝ) hc
  have hc2 : HasDerivAt (fun θ => (c θ).2) v.2 0 :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := c 0)).comp_hasDerivAt (0 : ℝ) hc
  have hv2 : v.2 = 0 := (uniqueDiffOn_Icc_zero_one 0 (by simp)).eq_deriv _ hc2.hasDerivWithinAt
    ((hasDerivWithinAt_const 0 (Icc 0 1) (0 : ℂ)).congr (fun θ hθ => (hcm θ hθ).2)
      (hcm 0 (by simp)).2)
  have hv1 : v.1 ≠ 0 := fun h => hv0 (Prod.ext h hv2)
  have ht01 : t₀ = 0 ∨ t₀ = 1 := by
    have h1 : d z ∈ H₁ := (hzero z hzD).2 hz'
    rw [hdt₀, hn.mem_iff _ (hes ▸ hsrc t₀ ht₀)] at h1
    exact h1.imp (fun h => le_antisymm h ht₀.1) fun h => le_antisymm ht₀.2 h
  have hpos : 0 < (1 - 2 * t₀) * v.1 := by
    rcases ht01 with h2 | h2
    · have h3 := deriv_nonneg hc1 (by rw [hc0, h2]) fun θ hθ => (hcm θ hθ).1.1
      rw [h2]
      linarith [h3.lt_of_ne hv1.symm]
    · have h3 := deriv_nonneg (hc1.const_sub 1) (by rw [hc0, h2, sub_self]) fun θ hθ =>
        sub_nonneg.2 (hcm θ hθ).1.2
      rw [h2]
      linarith [(neg_nonneg.1 h3).lt_of_ne hv1]
  -- the function of the domain along the half circle
  have hu : ∀ᶠ θ in 𝓝 (0 : ℝ), u (d (ζ θ)) = (c θ).1 * (1 - (c θ).1) := by
    have h1 : ∀ᶠ θ in 𝓝 (0 : ℝ), d (ζ θ) ∈ e.target :=
      (ContinuousAt.comp_of_eq hdz.continuousAt hζ.continuousAt hζ0).eventually
        (e.open_target.mem_nhds (by simpa [hζ0] using htar))
    have h2 := huq.eventually_eq _ (huq.subset ⟨ht₀, by simp⟩ : ((t₀, 0) : ℝ × ℂ) ∈ _)
    rw [← hc0] at h2
    filter_upwards [h1, hc.continuousAt.eventually h2] with θ h3 h4
    rw [← h4.1]
    exact congrArg u (e.right_inv h3).symm
  have hud : HasDerivAt (fun θ => u (d (ζ θ))) (fderiv ℝ (u ∘ d) z Complex.I) 0 := by
    have h1 : DifferentiableAt ℝ (u ∘ d) z :=
      (huq.contMDiff_fst.contMDiffAt.comp z hdz).contDiffAt.differentiableAt (by simp)
    exact h1.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hζ hζ0.symm
  have hur := hud.unique ((hc1.mul (hc1.const_sub 1)).congr_of_eventuallyEq hu)
  have h0 : u (d z) = 0 := by
    have h1 := hu.self_of_nhds
    rw [hζ0, hc0] at h1
    rcases ht01 with h2 | h2 <;> simp [h1, h2]
  have hs : ∀ᶠ x in 𝓝 (d z), u x ≤ 0 ↔ f x ≤ 0 :=
    .of_forall fun x => (huq.nonpos_iff x).trans (hH x).symm
  rw [← rate_mfderiv (hf.mdifferentiableAt (by simp)) hdd]
  refine rate_pos_of_sign_eq (huq.contMDiff_fst.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp)) h0 (huq.mfderiv_ne_zero _ h0) (hf0 _ (eq_zero_of_sign_eq
      (huq.contMDiff_fst.mdifferentiableAt (by simp)) hf.continuous.continuousAt h0
      (huq.mfderiv_ne_zero _ h0) hs)) hs ?_
  rw [rate_mfderiv (huq.contMDiff_fst.mdifferentiableAt (by simp)) hdd, hur, hc0]
  linarith

end Manifold3.ArcStabilisation
