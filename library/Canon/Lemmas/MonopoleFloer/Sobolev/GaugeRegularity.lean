/-
Gauge transformations with a smooth logarithmic derivative are smooth.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.Limit

/-!
# Regularity of gauge transformations

A function to the unit circle with continuous first derivatives is smooth if its logarithmic
derivative is.  So gauge transformations between smooth connections are smooth.

## Main results

* `MonopoleFloer.contMDiff_succ_of_frameDeriv`: a function has one derivative more than its
  derivatives along a frame.
* `MonopoleFloer.contMDiff_of_im_inv_mul_frameDeriv`: functions to the unit circle.
-/

open Set Manifold
open scoped Manifold ContDiff ComplexConjugate
open FurtherProofs.MonopoleKnot (exists_ofFrameValues)

noncomputable section

namespace MonopoleFloer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A function has one derivative more than its derivatives along a frame. -/
theorem contMDiff_succ_of_frameDeriv (he : IsLocalFrameOn I E ∞ e univ) {f : M → V} {n : ℕ}
    (hf : ContMDiff I 𝓘(ℝ, V) 1 f) (h : ∀ i, ContMDiff I 𝓘(ℝ, V) n (frameDeriv e i f)) :
    ContMDiff I 𝓘(ℝ, V) (n + 1) f := fun x₀ => by
  set φ := extChartAt I x₀
  have hT : IsOpen φ.target := isOpen_extChartAt_target_of_boundaryless x₀
  obtain ⟨A, hA, hAL⟩ := exists_ofFrameValues (V := V) he x₀
  have hφ {k : ℕ} {g : M → V} (hg : ContMDiff I 𝓘(ℝ, V) k g) :
      ContDiffOn ℝ k (g ∘ φ.symm) φ.target :=
    contMDiffOn_iff_contDiffOn.1 (hg.comp_contMDiffOn
      ((contMDiffOn_extChartAt_symm (n := ∞) x₀).of_le (mod_cast le_top)))
  have h2 (y : E) (hy : y ∈ φ.target) : fderiv ℝ (f ∘ φ.symm) y =
      A y fun i => frameDeriv e i f (φ.symm y) := by
    rw [← hAL y hy (fderiv ℝ (f ∘ φ.symm) y)]
    exact congrArg (A y) (funext fun i => fderiv_comp_extChartAt_symm_chartVectorField (e i) x₀ hy
      (hf.mdifferentiableAt one_ne_zero))
  have h3 : ContDiffOn ℝ (n + 1) (f ∘ φ.symm) φ.target := by
    rw [contDiffOn_succ_iff_fderiv_of_isOpen hT]
    exact ⟨(hφ (k := 1) hf).differentiableOn one_ne_zero, by simp, ((hA.of_le
      (mod_cast le_top)).clm_apply (contDiffOn_pi.2 fun i => hφ (h i))).congr h2⟩
  have h4 := (contMDiffAt_iff_contDiffAt.2 (h3.contDiffAt (hT.mem_nhds
    (mem_extChartAt_target x₀)))).comp x₀ ((contMDiffAt_extChartAt (I := I) (x := x₀)
      (n := ∞)).of_le (mod_cast le_top))
  refine h4.congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := I) x₀] with z hz
  rw [Function.comp_apply, Function.comp_apply, φ.left_inv hz]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] [Fintype ι] in
/-- The derivatives of a function to the unit circle are multiples of `i g`. -/
theorem frameDeriv_eq_im_smul {g : M → ℂ} {x : M} (hg : MDifferentiableAt I 𝓘(ℝ, ℂ) g x)
    (h1 : ∀ x, ‖g x‖ = 1) (i : ι) :
    frameDeriv e i g x = ((g x)⁻¹ * frameDeriv e i g x).im • (Complex.I * g x) := by
  have h2 : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => conj (g y)) x :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).mdifferentiableAt.comp x hg
  have h3 : frameDeriv e i (fun y => conj (g y)) x = conj (frameDeriv e i g x) :=
    frameDeriv_clm_apply e i (Complex.conjCLE : ℂ →L[ℝ] ℂ) hg
  have h4 := frameDeriv_fun_mul e i h2 hg
  rw [show (fun y => conj (g y) * g y) = fun _ => (1 : ℂ) from funext fun y => by
    rw [Complex.conj_mul', h1 y]
    norm_num, frameDeriv_fun_const, h3] at h4
  have h5 : ((g x)⁻¹ * frameDeriv e i g x).re = 0 := by
    rw [Complex.inv_eq_conj (h1 x)]
    have h6 := congrArg Complex.re h4
    simp only [Complex.zero_re, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      at h6 ⊢
    linarith
  have h6 : (((g x)⁻¹ * frameDeriv e i g x).im : ℂ) * Complex.I = (g x)⁻¹ * frameDeriv e i g x :=
    Complex.ext (by simp [h5]) (by simp)
  have h7 : g x ≠ 0 := norm_ne_zero_iff.1 (by simp [h1])
  rw [Complex.real_smul, ← mul_assoc, h6, mul_right_comm, inv_mul_cancel₀ h7, one_mul]

/-- **Functions to the unit circle** are smooth if their logarithmic derivatives are. -/
theorem contMDiff_of_im_inv_mul_frameDeriv (he : IsLocalFrameOn I E ∞ e univ) {g : M → ℂ}
    (hg : ContMDiff I 𝓘(ℝ, ℂ) 1 g) (h1 : ∀ x, ‖g x‖ = 1)
    (h : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => ((g x)⁻¹ * frameDeriv e i g x).im) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ g := by
  refine contMDiff_infty.2 fun n => ?_
  induction n with
  | zero => exact hg.of_le (by simp)
  | succ n ih =>
    refine contMDiff_succ_of_frameDeriv he hg fun i => ?_
    exact (((h i).of_le (mod_cast le_top)).smul
      ((ContinuousLinearMap.mul ℝ ℂ Complex.I).contMDiff.comp ih)).congr fun x =>
        frameDeriv_eq_im_smul (hg.mdifferentiableAt one_ne_zero) h1 i

end MonopoleFloer
