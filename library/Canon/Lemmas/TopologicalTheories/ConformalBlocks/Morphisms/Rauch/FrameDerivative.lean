/-
The derivative of the frame exponent of a family of matrices.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Wall.Cayley
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# The derivative of the frame exponent

Where the frame argument of a differentiable family `R` of matrices is continuous, the frame
exponent is a branch of the logarithm of `det R` up to a constant, as the fourth power of the
exponential of the argument is `(det R / conj (det R))²`.  So its derivative is `tr (R⁻¹ R')`.

## Main results

* `FarTopology.ConformalBlocks.FrameCocycle.hasDerivAt_det`: Jacobi's formula.
* `FarTopology.ConformalBlocks.FrameCocycle.hasDerivAt_frameExponent`: the derivative.
-/

noncomputable section

open Complex Filter
open scoped Matrix Topology

namespace FarTopology.ConformalBlocks.FrameCocycle

variable {n : ℕ} {R : ℝ → Matrix (Fin n) (Fin n) ℂ} {R' : Matrix (Fin n) (Fin n) ℂ} {t : ℝ}

/-- **Jacobi's formula** along a differentiable family of invertible matrices. -/
theorem hasDerivAt_det (h : ∀ i j, HasDerivAt (fun τ => R τ i j) (R' i j) t)
    (hdet : (R t).det ≠ 0) :
    HasDerivAt (fun τ => (R τ).det) ((R t).det * ((R t)⁻¹ * R').trace) t := by
  have hsum : HasDerivAt (fun τ => (R τ).det) (((R t).adjugate * R').trace) t := by
    simp only [Matrix.det_apply']
    have hd := HasDerivAt.fun_sum (u := Finset.univ) fun σ (_ : σ ∈ Finset.univ) =>
      (HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin n))) fun i _ =>
        h ((σ : Equiv.Perm (Fin n)) i) i).const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ)
    refine hd.congr_deriv ?_
    have e : ∀ i, ((R t).adjugate * R') i i = ((R t).updateCol i fun a => R' a i).det := fun i => by
      rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
      rfl
    simp only [Matrix.trace, Matrix.diag, e, Matrix.det_apply', Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => ?_
    rw [smul_eq_mul, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Matrix.updateCol_self,
      mul_comm (R' _ i)]
    refine congrArg _ (congrArg (· * R' (σ i) i) (Finset.prod_congr rfl fun b hb => ?_))
    rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hb)]
  refine hsum.congr_deriv ?_
  rw [Matrix.inv_def, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, Ring.inverse_eq_inv,
    mul_inv_cancel_left₀ hdet]

/-- **The derivative of the frame exponent**, where the frame argument is continuous. -/
theorem hasDerivAt_frameExponent (h : ∀ i j, HasDerivAt (fun τ => R τ i j) (R' i j) t)
    (hdet : (R t).det ≠ 0)
    (hroot : ∀ᶠ τ in 𝓝 t, ∀ z ∈ (conjRatio (R τ)).charpoly.roots, ‖z‖ = 1)
    (harg : ContinuousAt (fun τ => frameArgument (R τ)) t) :
    HasDerivAt (fun τ => frameExponent (R τ)) (((R t)⁻¹ * R').trace) t := by
  have hd := hasDerivAt_det h hdet
  set g : ℝ → ℂ := fun τ => Complex.log ((R τ).det / (R t).det) with hgdef
  have hg : HasDerivAt g (((R t)⁻¹ * R').trace) t := by
    refine ((hd.div_const (R t).det).clog_real ?_).congr_deriv ?_
    · rw [div_self hdet]
      exact Complex.one_mem_slitPlane
    · rw [div_self hdet, div_one, mul_div_cancel_left₀ _ hdet]
  have hgt : g t = 0 := by simp [hgdef]
  refine (hg.const_add (frameExponent (R t))).congr_of_eventuallyEq ?_
  have hne : ∀ᶠ τ in 𝓝 t, (R τ).det ≠ 0 := hd.continuousAt.eventually_ne hdet
  have hφ : ContinuousAt (fun τ => frameArgument (R τ) - (g τ).im) t :=
    harg.sub (Complex.continuous_im.continuousAt.comp hg.continuousAt)
  have hclose : ∀ᶠ τ in 𝓝 t,
      |frameArgument (R τ) - (g τ).im - (frameArgument (R t) - (g t).im)| < Real.pi / 2 := by
    have := hφ.tendsto.sub_const (frameArgument (R t) - (g t).im)
    rw [sub_self] at this
    exact (this.abs).eventually (eventually_lt_nhds (by rw [abs_zero]; positivity))
  filter_upwards [hroot, hne, hclose] with τ hτ hτd hτc
  have hexp : ∀ {s : ℝ}, (∀ z ∈ (conjRatio (R s)).charpoly.roots, ‖z‖ = 1) → (R s).det ≠ 0 →
      Complex.exp (4 * ((frameArgument (R s) - (g s).im : ℝ) : ℂ) * I) =
        ((R t).det / starRingEnd ℂ (R t).det) ^ 2 := by
    intro s hs hsd
    have hq : (R s).det / (R t).det ≠ 0 := div_ne_zero hsd hdet
    have e : (4 : ℂ) * ((frameArgument (R s) - (g s).im : ℝ) : ℂ) * I =
        4 * (frameArgument (R s) : ℂ) * I - ((2 : ℕ) : ℂ) * (g s - starRingEnd ℂ (g s)) := by
      rw [Complex.sub_conj]
      push_cast
      ring
    rw [e, Complex.exp_sub, exp_four_frameArgument hs, Complex.exp_nat_mul, Complex.exp_sub,
      Complex.exp_conj, Complex.exp_log hq, map_div₀]
    have hc : starRingEnd ℂ (R s).det ≠ 0 := (_root_.map_ne_zero _).2 hsd
    have hc' : starRingEnd ℂ (R t).det ≠ 0 := (_root_.map_ne_zero _).2 hdet
    field_simp
  have hEq := (hexp hτ hτd).trans (hexp hroot.self_of_nhds hdet).symm
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hEq
  have hre : 4 * (frameArgument (R τ) - (g τ).im) =
      4 * (frameArgument (R t) - (g t).im) + (k : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im hk
    simpa using this
  have hk0 : k = 0 := by
    by_contra hk0
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    have h2 : |(k : ℝ)| * (Real.pi / 2) < Real.pi / 2 := by
      rw [← abs_of_pos (show (0 : ℝ) < Real.pi / 2 by positivity), ← abs_mul,
        abs_of_pos (show (0 : ℝ) < Real.pi / 2 by positivity)]
      refine lt_of_eq_of_lt (congrArg abs ?_) hτc
      linarith
    nlinarith [Real.pi_pos]
  have hg_re : (g τ).re = Real.log ‖(R τ).det‖ - Real.log ‖(R t).det‖ := by
    rw [hgdef, Complex.log_re, norm_div, Real.log_div (norm_ne_zero_iff.2 hτd)
      (norm_ne_zero_iff.2 hdet)]
  refine Complex.ext ?_ ?_
  · simp [frameExponent, hg_re]
  · rw [hk0, hgt] at hre
    simp [frameExponent]
    simp at hre
    linarith

/-- The frame argument is continuous at a time near which the family is that of ratios of
isotropic frames with one pairing of their rows. -/
theorem continuousAt_frameArgument (hR : ContinuousAt R t) (hdet : (R t).det ≠ 0) {k : ℕ}
    (hroot : ∀ᶠ τ in 𝓝 t, ∀ z ∈ (conjRatio (R τ)).charpoly.roots, ‖z‖ = 1)
    (hk : ∀ᶠ τ in 𝓝 t, (conjRatio (R τ)).charpoly.rootMultiplicity 1 = k)
    (hcont : ∀ᶠ τ in 𝓝 t, ContinuousAt R τ) :
    ContinuousAt (fun τ => frameArgument (R τ)) t := by
  have hne : ∀ᶠ τ in 𝓝 t, (R τ).det ≠ 0 :=
    ((continuous_id.matrix_det).continuousAt.comp hR).eventually_ne hdet
  obtain ⟨U, hUs, hUo, hUt⟩ := eventually_nhds_iff.1 (hroot.and (hk.and (hne.and hcont)))
  have hRU : Continuous fun x : U => R x :=
    continuous_iff_continuousAt.2 fun x =>
      (hUs x x.2).2.2.2.comp continuous_subtype_val.continuousAt
  have h := continuous_frameArgument (R := fun x : U => R x) (k := k)
    ((continuous_inv_of_det_ne_zero hRU fun x => (hUs x x.2).2.2.1).matrix_mul
      (hRU.matrix_map Complex.continuous_conj))
    (fun x => (hUs x x.2).1) fun x => (hUs x x.2).2.1
  exact (continuousOn_iff_continuous_domRestrict.2 h).continuousAt (hUo.mem_nhds hUt)

end FarTopology.ConformalBlocks.FrameCocycle
