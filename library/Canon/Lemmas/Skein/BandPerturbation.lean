/-
Slices of a smooth map of a product of normed spaces into a manifold, and a smooth retraction of
a finite-dimensional normed space into a ball: the tools for perturbing families of bands.
-/
import Canon.Lemmas.Skein.BandGerm
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Tools for small perturbations of families of bands

A perturbation of a family of bands is a member `Φ p` of a family of maps which depends jointly
smoothly on a parameter `p` of a normed space `P`.  This file has what such arguments use about
a smooth map `Φ` of a product `P × E₂` into a manifold: its slices `q ↦ Φ (p, q)` are smooth;
near a point at which the differential of the slice is injective, the differentials of the
slices are injective and the map `x ↦ (x.1, Φ x)` is injective.  It also has a smooth map of a
finite-dimensional normed space into a ball about `0` which is the identity near `0`: composing
with it turns a family which is defined for small parameters into one defined for all of them.

## Main results

* `Skein.contMDiff_slice_prod`, `Skein.eventually_injective_mfderiv_slice_prod`,
  `Skein.exists_nhds_injOn_prodMk_of_injective_mfderiv_slice_prod`: the slices of a smooth map
  of a product.
* `Skein.exists_contDiff_retract_ball`: the retraction into a ball.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-! ### Slices of a map of a product of normed spaces -/

omit [IsManifold I ∞ M] in
/-- The slice `q ↦ Φ (p, q)` of a smooth map of `P × E₂` is smooth. -/
theorem contMDiff_slice_prod {Φ : P × E₂ → M} (hΦ : ContMDiff 𝓘(ℝ, P × E₂) I ∞ Φ) (p : P) :
    ContMDiff 𝓘(ℝ, E₂) I ∞ fun q : E₂ => Φ (p, q) :=
  hΦ.comp (contMDiff_iff_contDiff.2 (contDiff_const.prodMk contDiff_id))

/-- The derivative of a slice of a map of `P × E₂` read in a chart of the target: it is the
derivative of the whole map restricted to the second factor. -/
theorem fderiv_extChartAt_comp_slice_prod {Φ : P × E₂ → M}
    (hΦ : ContMDiff 𝓘(ℝ, P × E₂) I ∞ Φ) (y : M) {x : P × E₂}
    (hx : Φ x ∈ (extChartAt I y).source) :
    fderiv ℝ (extChartAt I y ∘ fun q : E₂ => Φ (x.1, q)) x.2 =
      (fderiv ℝ (extChartAt I y ∘ Φ) x).comp (ContinuousLinearMap.inr ℝ P E₂) := by
  have hW : IsOpen (Φ ⁻¹' (extChartAt I y).source) :=
    isOpen_preimage_extChartAt_source hΦ.continuous y
  have hg : DifferentiableAt ℝ (extChartAt I y ∘ Φ) x :=
    ((contDiffOn_extChartAt_comp hΦ y).contDiffAt (hW.mem_nhds hx)).differentiableAt
      (by simp)
  have hι : HasFDerivAt (fun q : E₂ => (x.1, q)) (ContinuousLinearMap.inr ℝ P E₂) x.2 :=
    (hasFDerivAt_const x.1 x.2).prodMk (hasFDerivAt_id x.2)
  have hcomp : HasFDerivAt ((extChartAt I y ∘ Φ) ∘ fun q : E₂ => (x.1, q))
      ((fderiv ℝ (extChartAt I y ∘ Φ) x).comp (ContinuousLinearMap.inr ℝ P E₂)) x.2 :=
    HasFDerivAt.comp x.2 (by exact hg.hasFDerivAt) hι
  exact hcomp.fderiv

/-- Near a point where the differential of the slice is injective, the differentials of the
slices of a smooth map of `P × E₂` are injective. -/
theorem eventually_injective_mfderiv_slice_prod [FiniteDimensional ℝ E₂] {Φ : P × E₂ → M}
    (hΦ : ContMDiff 𝓘(ℝ, P × E₂) I ∞ Φ) {x₀ : P × E₂}
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, E₂) I (fun q : E₂ => Φ (x₀.1, q)) x₀.2)) :
    ∀ᶠ x in 𝓝 x₀, Function.Injective (mfderiv 𝓘(ℝ, E₂) I (fun q : E₂ => Φ (x.1, q)) x.2) := by
  set y : M := Φ x₀ with hy
  set W : Set (P × E₂) := Φ ⁻¹' (extChartAt I y).source with hWdef
  have hW : IsOpen W := isOpen_preimage_extChartAt_source hΦ.continuous y
  have hx₀ : x₀ ∈ W := mem_extChartAt_source (I := I) y
  have hg : ContDiffOn ℝ ∞ (extChartAt I y ∘ Φ) W := contDiffOn_extChartAt_comp hΦ y
  have hcont : ContinuousOn (fun x : P × E₂ =>
      (fderiv ℝ (extChartAt I y ∘ Φ) x).comp (ContinuousLinearMap.inr ℝ P E₂)) W :=
    (hg.continuousOn_fderiv_of_isOpen hW (by simp)).clm_comp continuousOn_const
  have hopen : IsOpen (W ∩ (fun x : P × E₂ =>
      (fderiv ℝ (extChartAt I y ∘ Φ) x).comp (ContinuousLinearMap.inr ℝ P E₂)) ⁻¹'
        {L : E₂ →L[ℝ] E | Function.Injective L}) :=
    hcont.isOpen_inter_preimage hW ContinuousLinearMap.isOpen_injective
  have hmem : x₀ ∈ W ∩ (fun x : P × E₂ =>
      (fderiv ℝ (extChartAt I y ∘ Φ) x).comp (ContinuousLinearMap.inr ℝ P E₂)) ⁻¹'
        {L : E₂ →L[ℝ] E | Function.Injective L} := by
    refine ⟨hx₀, ?_⟩
    rw [mem_preimage, mem_ofPred_eq, ← fderiv_extChartAt_comp_slice_prod hΦ y hx₀]
    exact (injective_mfderiv_iff_fderiv_extChartAt_comp (contMDiff_slice_prod hΦ x₀.1) y
      hx₀).1 hinj
  filter_upwards [hopen.mem_nhds hmem] with x hx
  obtain ⟨hxW, hxinj⟩ := hx
  rw [mem_preimage, mem_ofPred_eq, ← fderiv_extChartAt_comp_slice_prod hΦ y hxW] at hxinj
  exact (injective_mfderiv_iff_fderiv_extChartAt_comp (contMDiff_slice_prod hΦ x.1) y hxW).2
    hxinj

/-- Near a point where the differential of the slice is injective, a smooth map of `P × E₂`
is injective on each slice: the map `x ↦ (x.1, Φ x)` is injective on a neighbourhood. -/
theorem exists_nhds_injOn_prodMk_of_injective_mfderiv_slice_prod [FiniteDimensional ℝ P]
    [FiniteDimensional ℝ E₂] {Φ : P × E₂ → M} (hΦ : ContMDiff 𝓘(ℝ, P × E₂) I ∞ Φ)
    {x₀ : P × E₂}
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, E₂) I (fun q : E₂ => Φ (x₀.1, q)) x₀.2)) :
    ∃ U ∈ 𝓝 x₀, InjOn (fun x : P × E₂ => (x.1, Φ x)) U := by
  set y : M := Φ x₀ with hy
  have hW : IsOpen (Φ ⁻¹' (extChartAt I y).source) :=
    isOpen_preimage_extChartAt_source hΦ.continuous y
  have hx₀ : x₀ ∈ Φ ⁻¹' (extChartAt I y).source := mem_extChartAt_source (I := I) y
  have hg : HasStrictFDerivAt (extChartAt I y ∘ Φ) (fderiv ℝ (extChartAt I y ∘ Φ) x₀) x₀ :=
    ((contDiffOn_extChartAt_comp hΦ y).contDiffAt (hW.mem_nhds hx₀)).hasStrictFDerivAt (by simp)
  have hG : HasStrictFDerivAt (fun x : P × E₂ => (x.1, (extChartAt I y ∘ Φ) x))
      ((ContinuousLinearMap.fst ℝ P E₂).prod (fderiv ℝ (extChartAt I y ∘ Φ) x₀)) x₀ :=
    hasStrictFDerivAt_fst.prodMk hg
  have hslice : Function.Injective
      ((fderiv ℝ (extChartAt I y ∘ Φ) x₀).comp (ContinuousLinearMap.inr ℝ P E₂)) := by
    rw [← fderiv_extChartAt_comp_slice_prod hΦ y hx₀]
    exact (injective_mfderiv_iff_fderiv_extChartAt_comp (contMDiff_slice_prod hΦ x₀.1) y
      hx₀).1 hinj
  have hDinj : Function.Injective
      ((ContinuousLinearMap.fst ℝ P E₂).prod (fderiv ℝ (extChartAt I y ∘ Φ) x₀)) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨du, dq⟩ hw
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', Prod.mk_eq_zero]
      at hw
    obtain ⟨hdu, hw2⟩ := hw
    subst hdu
    have h0 : (fderiv ℝ (extChartAt I y ∘ Φ) x₀).comp (ContinuousLinearMap.inr ℝ P E₂) dq = 0 := by
      simpa using hw2
    have hdq : dq = 0 := by
      apply hslice
      rw [h0, map_zero]
    rw [hdq]
    rfl
  obtain ⟨U, hU, hUinj⟩ := NormalBand.exists_nhds_injOn_of_hasStrictFDerivAt hG hDinj
  refine ⟨U, hU, fun a ha b hb hab => hUinj ha hb ?_⟩
  simp only [Prod.mk.injEq] at hab ⊢
  exact ⟨hab.1, by simp only [Function.comp_apply, hab.2]⟩

/-! ### A retraction into a ball -/

variable [FiniteDimensional ℝ P]

/-- A smooth map of a finite-dimensional normed space into the ball of radius `r` about `0`
which is the identity on the closed ball of radius `r / 3`. -/
theorem exists_contDiff_retract_ball {r : ℝ} (hr : 0 < r) :
    ∃ θ : P → P, ContDiff ℝ ∞ θ ∧ (∀ p, ‖θ p‖ < r) ∧ ∀ p, ‖p‖ ≤ r / 3 → θ p = p := by
  let f : ContDiffBump (0 : P) := ⟨r / 3, r / 2, by positivity, by linarith⟩
  refine ⟨fun p => f p • p, f.contDiff.smul contDiff_id, fun p => ?_, fun p hp => ?_⟩
  · show ‖f p • p‖ < r
    by_cases h : ‖p‖ < r / 2
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg f.nonneg]
      have h1 : f p * ‖p‖ ≤ 1 * ‖p‖ := mul_le_mul_of_nonneg_right f.le_one (norm_nonneg p)
      linarith
    · have h0 : f p = 0 := f.zero_of_le_dist (by
        rw [dist_zero_right]
        exact not_lt.1 h)
      rw [h0, zero_smul, norm_zero]
      exact hr
  · have h1 : f p = 1 := f.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff]
      exact hp)
    show f p • p = p
    rw [h1, one_smul]

end Skein
