/-
Vortices on the plane with given zeros.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Radial
import Canon.Lemmas.SeibergWitten.PlaneVortex.Subsolution
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Existence of vortices

For every monic polynomial `P` there is a vortex `P exp g` with a smooth real function `g`.  The
product of the radial vortices of degree one at the zeros of `P`, for a smaller constant, is a
subsolution. It is close enough to a vortex at infinity that the vortex above it has finite energy.

## Main results

* `SeibergWitten.PlaneVortex.exists_isVortex_eval`: the vortex.
-/

open Complex InnerProductSpace Laplacian MeasureTheory StableMappingClass.Moduli
open scoped ContDiff

noncomputable section

namespace SeibergWitten.PlaneVortex

variable {κ : ℝ}

/-- The curvature of the connection for which `P exp g` is holomorphic is `-Δ g`. -/
theorem curvature_realConnection {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (z : ℂ) :
    2 * (wirtinger (realConnection g) z).im = -Δ g z := by
  have h1 : ContDiff ℝ ∞ fun w => (g w : ℂ) := ofRealCLM.contDiff.comp hg
  have h2 : realConnection g = fun w => -(2 * I) * wirtingerBar (fun w => (g w : ℂ)) w :=
    funext fun w => (neg_mul _ _).symm
  have h3 : Δ (fun w => (g w : ℂ)) z = (Δ g z : ℝ) :=
    (contDiff_infty.1 hg 2).contDiffAt.laplacian_CLM_comp_left (l := ofRealCLM)
  have h4 := laplacian_eq_wirtinger (contDiff_infty.1 h1 2).contDiffAt (z := z)
  rw [← LowDimensionalTopology.TwistedHodge.wirtinger_wirtingerBar_comm (contDiff_infty.1 h1 2), h3] at h4
  rw [h2, (wirtinger_const_mul _ ((contDiff_wirtinger h1).2.differentiable (by simp) z)).1]
  have h5 := congrArg re h4
  simp at h5 ⊢
  linarith

/-- The squared norm of `a exp t`. -/
theorem norm_mul_exp_sq (a : ℂ) (t : ℝ) :
    ‖a * Real.exp t‖ ^ 2 = ‖a‖ ^ 2 * Real.exp (2 * t) := by
  rw [norm_mul, mul_pow, norm_real, Real.norm_eq_abs, Real.abs_exp, two_mul, Real.exp_add,
    sq (Real.exp _)]

/-- Sums of translates of a smooth function and their Laplacians. -/
theorem contDiff_sum_translates {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (s : Multiset ℂ) :
    ContDiff ℝ ∞ (fun z => (s.map fun a => f (z - a)).sum) ∧ ∀ z,
      Δ (fun z => (s.map fun a => f (z - a)).sum) z = (s.map fun a => Δ f (z - a)).sum := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨by simpa using contDiff_const, fun z => by simp⟩
  | cons a s ih =>
    have h1 : ContDiff ℝ ∞ fun z => f (z - a) := hf.comp (contDiff_id.sub contDiff_const)
    simp only [Multiset.map_cons, Multiset.sum_cons]
    refine ⟨h1.add ih.1, fun z => ?_⟩
    have h2 : Δ (fun z => f (z - a)) z = Δ f (z - a) := by
      simp only [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_comp_sub]
    rw [← h2, ← ih.2]
    exact (contDiff_infty.1 h1 2).contDiffAt.laplacian_add (contDiff_infty.1 ih.1 2).contDiffAt

/-- **Subsolutions** with given zeros: the products of vortices of degree one. -/
private theorem subsolution (hκ : 0 < κ) {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h : IsVortex κ (realConnection f) fun z => z * Real.exp (f z)) (s : Multiset ℂ) (z : ℂ) :
    ‖(s.map fun a => z - a).prod‖ ^ 2 * Real.exp (2 * (s.map fun a => f (z - a)).sum) ≤ 1 ∧
      κ * s.card * (‖(s.map fun a => z - a).prod‖ ^ 2 *
        Real.exp (2 * (s.map fun a => f (z - a)).sum) - 1) ≤
          Δ (fun z => (s.map fun a => f (z - a)).sum) z ∧
      1 - ‖(s.map fun a => z - a).prod‖ ^ 2 * Real.exp (2 * (s.map fun a => f (z - a)).sum) ≤
        (s.map fun a => 1 - ‖(z - a) * Real.exp (f (z - a))‖ ^ 2).sum := by
  rw [(contDiff_sum_translates hf s).2]
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have h2 (z : ℂ) : ‖z‖ ^ 2 * Real.exp (2 * f z) ≤ 1 :=
      (norm_mul_exp_sq z (f z)).symm.trans_le (pow_le_one₀ (norm_nonneg _) (h.norm_le_one z))
    have h3 (z : ℂ) : Δ f z = κ * (‖z‖ ^ 2 * Real.exp (2 * f z) - 1) := by
      have h4 := h.curvature_eq z
      rw [curvature_realConnection hf, norm_mul_exp_sq] at h4
      linarith
    obtain ⟨h5, h6, h7⟩ := ih
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons, Multiset.card_cons]
    rw [norm_mul, mul_pow, mul_add, Real.exp_add, mul_mul_mul_comm, h3, norm_mul_exp_sq]
    have h9 := h2 (z - a)
    have h10 : 0 ≤ ‖z - a‖ ^ 2 * Real.exp (2 * f (z - a)) := by positivity
    have h11 : 0 ≤ ‖(s.map fun a => z - a).prod‖ ^ 2 *
        Real.exp (2 * (s.map fun a => f (z - a)).sum) := by positivity
    set u := ‖z - a‖ ^ 2 * Real.exp (2 * f (z - a))
    set v := ‖(s.map fun a => z - a).prod‖ ^ 2 *
      Real.exp (2 * (s.map fun a => f (z - a)).sum)
    refine ⟨mul_le_one₀ h9 h11 h5, ?_, ?_⟩
    · push_cast
      have h12 : κ * s.card * (u * v - 1) ≤ κ * s.card * (v - 1) := by
        gcongr
        exact mul_le_of_le_one_left h11 h9
      have h13 : κ * (u * v - 1) ≤ κ * (u - 1) := by
        gcongr
        exact mul_le_of_le_one_right h10 h5
      linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 h9) (sub_nonneg.2 h5)]

/-- **Vortices with given zeros** exist for every monic polynomial, above the product of vortices of
degree one for a smaller constant. -/
theorem exists_isVortex_eval_of_isVortex (hκ : 0 < κ) {P : Polynomial ℂ} (hP : P.Monic)
    {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h : IsVortex (κ / (P.natDegree + 1)) (realConnection f) fun z => z * Real.exp (f z)) :
    ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧
      IsVortex κ (realConnection g) (fun z => P.eval z * Real.exp (g z)) ∧
        ∀ z, 1 - ‖P.eval z * Real.exp (g z)‖ ^ 2 ≤
          (P.roots.map fun a => 1 - ‖(z - a) * Real.exp (f (z - a))‖ ^ 2).sum := by
  have h1 (z : ℂ) : P.eval z = (P.roots.map fun a => z - a).prod :=
    (IsAlgClosed.splits P).eval_eq_prod_roots_of_monic hP z
  have h2 : P.roots.card = P.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hg₀ := subsolution (by positivity) hf h P.roots
  simp only [← h1, h2] at hg₀
  have hR (z : ℂ) (hz : (P.roots.map fun a => ‖a‖).sum + 1 ≤ ‖z‖) : P.eval z ≠ 0 := fun h => by
    have h2 := Multiset.single_le_sum (s := P.roots.map fun a => ‖a‖)
      (Multiset.forall_mem_map_iff.2 fun a _ => norm_nonneg a) ‖z‖
      (Multiset.mem_map_of_mem _ ((Polynomial.mem_roots hP.ne_zero).2 h))
    linarith
  obtain ⟨g, hg, hgg, hle', heq⟩ := exists_laplacian_eq hκ P.differentiable hR
    (contDiff_sum_translates hf P.roots).1 (fun z => (hg₀ z).1) fun z => by
      refine le_trans ?_ (hg₀ z).2.1
      refine mul_le_mul_of_nonpos_right ?_ (sub_nonpos.2 (hg₀ z).1)
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
  have hα : ContDiff ℝ ∞ fun z => P.eval z * Real.exp (g z) :=
    (P.differentiable.contDiff.restrict_scalars ℝ).mul
      (ofRealCLM.contDiff.comp (Real.contDiff_exp.comp hg))
  have hsum (z : ℂ) : 1 - ‖P.eval z * Real.exp (g z)‖ ^ 2 ≤
      (P.roots.map fun a => 1 - ‖(z - a) * Real.exp (f (z - a))‖ ^ 2).sum := by
    refine le_trans ?_ (hg₀ z).2.2
    rw [norm_mul_exp_sq]
    gcongr
    exact hgg z
  refine ⟨g, hg, ⟨(contDiff_const.mul (contDiff_wirtinger (ofRealCLM.contDiff.comp hg)).2).neg, hα,
    fun z => dbar_realConnection (hg.differentiable (by simp) z) (P.differentiable z), fun z => ?_,
    fun z => ?_, ?_⟩, hsum⟩
  · rw [curvature_realConnection hg, heq, norm_mul_exp_sq]
    ring
  · refine (sq_le_one_iff₀ (norm_nonneg _)).1 ?_
    rw [norm_mul_exp_sq]
    exact hle' z
  · have h3 : Integrable fun z =>
        (P.roots.map fun a => 1 - ‖(z - a) * Real.exp (f (z - a))‖ ^ 2).sum := by
      induction P.roots using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons]
        exact (h.integrable.comp_sub_right a).add ih
    refine h3.mono' (continuous_const.sub (hα.continuous.norm.pow 2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg]
    · exact hsum z
    · rw [norm_mul_exp_sq]
      exact sub_nonneg.2 (hle' z)

/-- **Vortices with given zeros** exist for every monic polynomial. -/
theorem exists_isVortex_eval (hκ : 0 < κ) {P : Polynomial ℂ} (hP : P.Monic) :
    ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧
      IsVortex κ (realConnection g) fun z => P.eval z * Real.exp (g z) := by
  obtain ⟨f, hf, -, h⟩ := exists_isVortex_radial (κ := κ / (P.natDegree + 1)) (by positivity) 1
  obtain ⟨g, hg, hg', -⟩ := exists_isVortex_eval_of_isVortex hκ hP hf (by simpa using h)
  exact ⟨g, hg, hg'⟩

end SeibergWitten.PlaneVortex
