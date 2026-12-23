/-
Two pairs of curves in the punctured torus and the homology of their complexes.
-/
import Canon.Lemmas.BorderedFloer.PuncturedTorus.Homotopy
import Canon.Lemmas.BorderedFloer.SineFinger
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Two pairs of curves and the homology of their complexes

The horizontal curve and its copy pushed off by the sine meet twice and cobound no annulus.  Two
maps of the lens lead from one crossing to the other, so a differential that weighs these maps has
twice the kernel of the sum of the two weights as homology.  The horizontal and the vertical curve
meet once, and no map of the lens runs along them.

## Main statements

* `StatementNotions.ModelPairs.false_of_annulus`: no annulus between the first two curves.
* `StatementNotions.ModelPairs.crossings_eq`: their crossings.
* `StatementNotions.ModelPairs.finrank_homology`: the homology, for any weights.
* `StatementNotions.ModelPairs.false_of_lens`: no map of the lens between the horizontal and the
  vertical curve.
-/

open Set Real
open scoped ContDiff Topology

noncomputable section

namespace StatementNotions.ModelPairs

open BorderedFloer BorderedFloer.PlaneArea BorderedFloer.SineFinger

/-- The function on the plane, periodic in the abscissa, whose zeros are the lattice points of
the row of height `n`. -/
def rowFunction (n : ℤ) (x : ℝ × ℝ) : ℂ :=
  Complex.exp (2 * π * Complex.I * ((x.1 : ℂ) + (x.2 : ℂ) * Complex.I)) -
    (Real.exp (-(2 * π * n)) : ℂ)

theorem rowFunction_eq (n : ℤ) (x : ℝ × ℝ) :
    rowFunction n x = (Real.exp (-(2 * π * x.2)) : ℂ) *
      Complex.exp ((2 * π * x.1 : ℝ) * Complex.I) - (Real.exp (-(2 * π * n)) : ℂ) := by
  rw [rowFunction, Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add]
  push_cast
  congr 2
  linear_combination (2 * π * x.2 : ℂ) * Complex.I_mul_I

theorem rowFunction_ne_zero {n : ℤ} {x : ℝ × ℝ} (hx : ∀ k, x ≠ latticePoint k) :
    rowFunction n x ≠ 0 := fun h => by
  rw [rowFunction_eq, sub_eq_zero] at h
  have hn := congrArg norm h
  simp only [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
    Real.norm_of_nonneg (exp_pos _).le] at hn
  have hy : x.2 = n := by
    have := Real.exp_injective hn
    nlinarith [pi_pos]
  rw [hy] at h
  have h1 : Complex.exp ((2 * π * x.1 : ℝ) * Complex.I) = 1 :=
    mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (exp_ne_zero _)) (h.trans (mul_one _).symm)
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 h1
  have hm' := congrArg Complex.im hm
  simp at hm'
  exact hx (m, n) (Prod.ext (by simp [latticePoint]; nlinarith [pi_pos]) hy)

theorem rowFunction_add (n k : ℤ) (x : ℝ × ℝ) :
    rowFunction n (x + ((k : ℝ), 0)) = rowFunction n x := by
  simp only [rowFunction_eq, Prod.fst_add, Prod.snd_add, add_zero]
  rw [show ((2 * π * (x.1 + k) : ℝ) : ℂ) * Complex.I =
    ((2 * π * x.1 : ℝ) : ℂ) * Complex.I + k * (2 * π * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The winding of a loop in the cylinder about a row: once per period above the row, none below
it, with the parametrisation of the row. -/
theorem integral_rowFunction {Z : ℝ → ℝ × ℝ} (hZ : ContDiff ℝ 1 Z) {e n : ℤ}
    (hper : Z 1 = Z 0 + ((e : ℝ), 0)) :
    ((∀ u, (Z u).2 < n) → ∫ u in (0 : ℝ)..1,
        deriv (fun u => rowFunction n (Z u)) u / rowFunction n (Z u) = 2 * π * Complex.I * e) ∧
      ((∀ u, (n : ℝ) < (Z u).2) → ∫ u in (0 : ℝ)..1,
        deriv (fun u => rowFunction n (Z u)) u / rowFunction n (Z u) = 0) := by
  let ζ : ℝ → ℂ := fun u => 2 * π * Complex.I * (((Z u).1 : ℂ) + ((Z u).2 : ℂ) * Complex.I)
  let c : ℂ := (Real.exp (-(2 * π * n)) : ℂ)
  have hw : (fun u => rowFunction n (Z u)) = fun u => Complex.exp (ζ u) - c := rfl
  have hζ : ContDiff ℝ 1 ζ := contDiff_const.mul
    ((Complex.ofRealCLM.contDiff.comp hZ.fst).add
      ((Complex.ofRealCLM.contDiff.comp hZ.snd).mul contDiff_const))
  have hdζ : ∀ u, HasDerivAt ζ (deriv ζ u) u := fun u =>
    (hζ.differentiable (by norm_num) u).hasDerivAt
  have hd : ∀ u, HasDerivAt (fun u => Complex.exp (ζ u) - c) (Complex.exp (ζ u) * deriv ζ u) u :=
    fun u => ((hdζ u).cexp).sub_const c
  have hnorm : ∀ u, ‖Complex.exp (ζ u)‖ = Real.exp (-(2 * π * (Z u).2)) := fun u => by
    rw [Complex.norm_exp]
    simp [ζ]
  have hc : ‖c‖ = Real.exp (-(2 * π * n)) := by
    simp only [c, Complex.norm_real, Real.norm_eq_abs, abs_exp]
  have hend : Complex.exp (ζ 1) = Complex.exp (ζ 0) := by
    have h1 : ζ 1 = ζ 0 + e * (2 * π * Complex.I) := by
      simp [ζ, hper]; ring
    rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hw' : ∀ u, rowFunction n (Z u) = Complex.exp (ζ u) - c := fun u => rfl
  simp only [hw', (hd _).deriv]
  constructor
  · intro hlt
    have hsmall : ∀ u, ‖c / Complex.exp (ζ u)‖ < 1 := fun u => by
      rw [norm_div, hnorm, hc, div_lt_one (exp_pos _), exp_lt_exp]
      nlinarith [hlt u, pi_pos]
    have hne : ∀ u, Complex.exp (ζ u) - c ≠ 0 := fun u h => by
      have := hsmall u
      rw [← sub_eq_zero.1 h, div_self (Complex.exp_ne_zero _), norm_one] at this
      exact lt_irrefl 1 this
    have hL : ∀ u, HasDerivAt (fun u => ζ u + Complex.log (1 + -(c / Complex.exp (ζ u))))
        (Complex.exp (ζ u) * deriv ζ u / (Complex.exp (ζ u) - c)) u := fun u => by
      have hslit : 1 + -(c / Complex.exp (ζ u)) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_of_norm_lt_one (by rw [norm_neg]; exact hsmall u)
      refine ((hdζ u).add (((((hasDerivAt_const u c).fun_div (hdζ u).cexp
        (Complex.exp_ne_zero _)).fun_neg).const_add 1).clog_real hslit)).congr_deriv ?_
      have h0 := Complex.exp_ne_zero (ζ u)
      have h1 := hne u
      rw [show 1 + -(c / Complex.exp (ζ u)) = (Complex.exp (ζ u) - c) / Complex.exp (ζ u) by
        field_simp; ring]
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hL u)
      ((((Complex.continuous_exp.comp hζ.continuous).mul (hζ.continuous_deriv le_rfl)).div
        ((Complex.continuous_exp.comp hζ.continuous).sub continuous_const) hne).intervalIntegrable
          _ _)]
    rw [hend]
    simp [ζ, hper]
    ring
  · intro hgt
    have hsmall : ∀ u, ‖Complex.exp (ζ u) / c‖ < 1 := fun u => by
      rw [norm_div, hnorm, hc, div_lt_one (exp_pos _), exp_lt_exp]
      nlinarith [hgt u, pi_pos]
    have hc0 : c ≠ 0 := by simp [c]
    have hne : ∀ u, Complex.exp (ζ u) - c ≠ 0 := fun u h => by
      have := hsmall u
      rw [sub_eq_zero.1 h, div_self hc0, norm_one] at this
      exact lt_irrefl 1 this
    have hL : ∀ u, HasDerivAt (fun u => Complex.log (1 + -(Complex.exp (ζ u) / c)))
        (Complex.exp (ζ u) * deriv ζ u / (Complex.exp (ζ u) - c)) u := fun u => by
      have hslit : 1 + -(Complex.exp (ζ u) / c) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_of_norm_lt_one (by rw [norm_neg]; exact hsmall u)
      refine (((((hdζ u).cexp).div_const c).fun_neg.const_add 1).clog_real hslit).congr_deriv ?_
      have h1 := hne u
      rw [show 1 + -(Complex.exp (ζ u) / c) = -(Complex.exp (ζ u) - c) / c by field_simp; ring]
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hL u)
      ((((Complex.continuous_exp.comp hζ.continuous).mul (hζ.continuous_deriv le_rfl)).div
        ((Complex.continuous_exp.comp hζ.continuous).sub continuous_const) hne).intervalIntegrable
          _ _)]
    simp [hend]

/-- The horizontal curve and its pushed copy cobound no annulus: their parallel lifts meet. -/
theorem false_of_annulus {f : ℝ × ℝ → ℝ × ℝ} {φ ψ : ℝ → ℝ} {p q : ℤ × ℤ} {e e' : ℤ}
    (hf : ContDiff ℝ ∞ f) (hψ : ContDiff ℝ ∞ ψ) (he : e ≠ 0)
    (hper : ∀ x u, f (x + 1, u) = f (x, u) + latticePoint q ∧ φ (x + 1) = φ x + e ∧
      ψ (x + 1) = ψ x + e')
    (himm : ∀ x, ∀ u ∈ Icc (0 : ℝ) 1,
      (fderiv ℝ f (x, u) (1, 0)).1 * (fderiv ℝ f (x, u) (0, 1)).2 -
          (fderiv ℝ f (x, u) (1, 0)).2 * (fderiv ℝ f (x, u) (0, 1)).1 ≠ 0 ∧
        ∀ k, f (x, u) ≠ latticePoint k)
    (hside : ∀ x, f (x, 0) = level (φ x) ∧ f (x, 1) = finger (ψ x) + latticePoint p) : False := by
  obtain ⟨hq, hφ1, hψ1⟩ := hper 0 0
  rw [(hside 0).1, show f (0 + 1, 0) = level (φ (0 + 1)) from (hside _).1, hφ1] at hq
  simp [level, latticePoint, Prod.ext_iff] at hq
  obtain ⟨hqe, hq2⟩ := hq
  have hqe' : (e' : ℝ) = q.1 := by
    obtain ⟨h1, -, h3⟩ := hper 0 1
    rw [(hside 0).2, (hside (0 + 1)).2, h3] at h1
    simp [finger, latticePoint, Prod.ext_iff] at h1
    linarith [h1.1]
  have hq' : latticePoint q = ((q.1 : ℝ), 0) := by simp [latticePoint, hq2]
  have hee : (e' : ℝ) = e := by rw [hqe']; linarith
  have hfe : ∀ v, f (1, v) = f (0, v) + ((q.1 : ℝ), 0) := fun v => by
    simpa [hq'] using (hper 0 v).1
  have hD : ∀ z, HasFDerivAt f (fderiv ℝ f z) z := fun z =>
    (hf.differentiable (by simp) z).hasFDerivAt
  have hline0 : ∀ (u v : ℝ), HasDerivAt (fun x : ℝ => (x, v)) ((1, 0) : ℝ × ℝ) u := fun u v =>
    HasDerivAt.prodMk (hasDerivAt_id u) (hasDerivAt_const u v)
  have hline1 : ∀ (u v : ℝ), HasDerivAt (fun x : ℝ => (u, x)) ((0, 1) : ℝ × ℝ) v := fun u v =>
    HasDerivAt.prodMk (hasDerivAt_const v u) (hasDerivAt_id v)
  have hright : ∀ v, fderiv ℝ f (1, v) (0, 1) = fderiv ℝ f (0, v) (0, 1) := fun v =>
    ((hD _).comp_hasDerivAt v (hline1 1 v)).unique
      ((((hD _).comp_hasDerivAt v (hline1 0 v)).add_const ((q.1 : ℝ), 0)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => hfe x))
  have htopd : ∀ u, fderiv ℝ f (u, 1) (1, 0) = deriv ψ u • ((1, cos (2 * π * ψ u) * (π / 4)) : ℝ × ℝ) :=
    fun u => ((hD _).comp_hasDerivAt u (hline0 u 1)).unique
      ((((hasDerivAt_finger (ψ u)).scomp u (hψ.differentiable (by simp) u).hasDerivAt).add_const
        (latticePoint p)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x => (hside x).2))
  have hin : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ k, f z ≠ latticePoint k := fun z hz =>
    (himm z.1 z.2 hz.2).2
  have hp2 : p.2 = 0 := by
    by_contra hne
    let n : ℤ := if 0 < p.2 then 1 else 0
    have hg : ContDiff ℝ 2 fun z => rowFunction n (f z) := by
      have h1 : ContDiff ℝ 2 (rowFunction n) :=
        ((contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp contDiff_fst).add
          ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const))).cexp).sub
          contDiff_const
      exact h1.comp (hf.of_le (WithTop.coe_le_coe.2 le_top))
    have h := log_boundary_integral_eq_zero hg (u₀ := 0) (u₁ := 1) (v₀ := 0) (v₁ := 1) zero_le_one
      zero_le_one fun z hz => rowFunction_ne_zero (hin z hz)
    have hgd : ∀ z, HasFDerivAt (fun z => rowFunction n (f z))
        (fderiv ℝ (fun z => rowFunction n (f z)) z) z := fun z =>
      (hg.differentiable (by norm_num) z).hasFDerivAt
    have hu : ∀ u v, fderiv ℝ (fun z => rowFunction n (f z)) (u, v) (1, 0) =
        deriv (fun u => rowFunction n (f (u, v))) u := fun u v =>
      (((hgd _).comp_hasDerivAt u (hline0 u v)).deriv).symm
    have hv : ∀ v, fderiv ℝ (fun z => rowFunction n (f z)) (1, v) (0, 1) =
        fderiv ℝ (fun z => rowFunction n (f z)) (0, v) (0, 1) := fun v =>
      ((hgd _).comp_hasDerivAt v (hline1 1 v)).unique
        (((hgd _).comp_hasDerivAt v (hline1 0 v)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x => by simp [hfe, rowFunction_add]))
    simp only [hu, hv, hfe, rowFunction_add, sub_self, sub_zero] at h
    have hZ : ∀ v, ContDiff ℝ 1 fun u => f (u, v) := fun v =>
      (hf.of_le (WithTop.coe_le_coe.2 le_top)).comp (contDiff_id.prodMk contDiff_const)
    have i0 := integral_rowFunction (hZ 0) (n := n) (hfe 0)
    have i1 := integral_rowFunction (hZ 1) (n := n) (hfe 1)
    have hb : ∀ u, (f (u, 0)).2 = 1 / 2 := fun u => by rw [(hside u).1]; rfl
    have ht : ∀ u, (f (u, 1)).2 = 1 / 2 + sin (2 * π * ψ u) / 8 + p.2 := fun u => by
      rw [(hside u).2]; rfl
    have hq0 : (q.1 : ℂ) ≠ 0 := by
      simp only [ne_eq, Int.cast_eq_zero]
      intro h0
      rw [h0] at hqe
      exact he (by exact_mod_cast (by simp at hqe ⊢; linarith : (e : ℝ) = 0))
    have hsin : ∀ u, -1 ≤ sin (2 * π * ψ u) ∧ sin (2 * π * ψ u) ≤ 1 := fun u =>
      ⟨neg_one_le_sin _, sin_le_one _⟩
    rcases lt_or_gt_of_ne hne with hp | hp
    · have hn : n = 0 := if_neg (by omega)
      have hp' : (p.2 : ℝ) ≤ -1 := by exact_mod_cast (by omega : p.2 ≤ -1)
      rw [i0.2 fun u => by rw [hb, hn]; norm_num,
        i1.1 fun u => by rw [ht, hn]; push_cast; linarith [(hsin u).2]] at h
      simp [pi_ne_zero, hq0] at h
    · have hn : n = 1 := if_pos hp
      have hp' : (1 : ℝ) ≤ p.2 := by exact_mod_cast hp
      rw [i0.1 fun u => by rw [hb, hn]; norm_num,
        i1.2 fun u => by rw [ht, hn]; push_cast; linarith [(hsin u).1]] at h
      simp [pi_ne_zero, hq0] at h
  have hcont : ContinuousOn (jacobian f) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    have h1 := hf.continuous_fderiv (by simp)
    unfold jacobian
    fun_prop
  have hsign : (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, 0 ≤ jacobian f z) ∨
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, jacobian f z ≤ 0 := by
    by_contra hh
    rw [not_or] at hh
    simp only [not_forall, not_le] at hh
    obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := hh
    obtain ⟨z, hz, hz0⟩ := (isPreconnected_Icc.prod isPreconnected_Icc).intermediate_value ha hb
      hcont ⟨ha'.le, hb'.le⟩
    exact (himm z.1 z.2 hz.2).1 hz0
  have harea : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      (∫ u in (0 : ℝ)..1, boundaryTerm f (lobeWeight σ) (1 / 2) (1, 0) (u, 1)) -
          (∫ u in (0 : ℝ)..1, boundaryTerm f (lobeWeight σ) (1 / 2) (1, 0) (u, 0)) -
        ((∫ v in (0 : ℝ)..1, boundaryTerm f (lobeWeight σ) (1 / 2) (0, 1) (1, v)) -
          ∫ v in (0 : ℝ)..1, boundaryTerm f (lobeWeight σ) (1 / 2) (0, 1) (0, v)) =
        -σ * e / 8 := fun σ hσ => by
    have h1 : ∀ v, boundaryTerm f (lobeWeight σ) (1 / 2) (0, 1) (1, v) =
        boundaryTerm f (lobeWeight σ) (1 / 2) (0, 1) (0, v) := fun v => by
      simp only [boundaryTerm, hright, hfe, Prod.fst_add, Prod.snd_add, add_zero, lobeWeight]
      rw [show 2 * π * ((f (0, v)).1 + q.1 - 1 / 2) = 2 * π * ((f (0, v)).1 - 1 / 2) + q.1 * (2 * π)
        by ring, sin_add_int_mul_two_pi]
    have h2 : ∀ u, boundaryTerm f (lobeWeight σ) (1 / 2) (1, 0) (u, 0) = 0 := fun u => by
      simp [boundaryTerm, (hside u).1, level]
    have h3 : ∀ u, HasDerivAt (fun u => lobeIntegral σ (ψ u))
        (boundaryTerm f (lobeWeight σ) (1 / 2) (1, 0) (u, 1)) u := fun u => by
      refine ((hasDerivAt_lobeIntegral hσ (ψ u)).comp u
        (hψ.differentiable (by simp) u).hasDerivAt).congr_deriv ?_
      simp only [boundaryTerm, (hside u).2, htopd, Prod.fst_add, Prod.snd_add, latticePoint, hp2,
        Int.cast_zero, add_zero, lobeWeight_finger, Prod.smul_fst, smul_eq_mul, mul_one]
      simp only [finger]
      ring
    have hc : Continuous fun u : ℝ => boundaryTerm f (lobeWeight σ) (1 / 2) (1, 0) (u, 1) :=
      (contDiff_boundaryTerm (hf.of_le (WithTop.coe_le_coe.2 le_top)) (contDiff_lobeWeight σ) _
        _).continuous.comp (by fun_prop)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => h3 u) (hc.intervalIntegrable _ _)]
    simp only [h1, h2, intervalIntegral.integral_zero, sub_self, sub_zero]
    have hψ2 : ψ 1 = ψ 0 + e := by rw [← hee]; simpa using hψ1
    have hmul : 2 * π * (ψ 0 + e) = 2 * π * ψ 0 + q.1 * (2 * π) := by
      rw [← hqe', hee]; ring
    simp only [lobeIntegral, hψ2, hmul, sin_add_int_mul_two_pi, cos_add_int_mul_two_pi]
    rw [← hqe', hee]
    field_simp
    ring
  have he0 : (e : ℝ) ≠ 0 := by exact_mod_cast he
  rcases hsign with hs | hs
  · have a1 := boundary_integral_nonneg (a := lobeWeight 1) (hf.of_le (WithTop.coe_le_coe.2 le_top))
      (contDiff_lobeWeight 1) (fun x => sq_nonneg _) (1 / 2) zero_le_one zero_le_one hs
    have a2 := boundary_integral_nonneg (a := lobeWeight (-1))
      (hf.of_le (WithTop.coe_le_coe.2 le_top)) (contDiff_lobeWeight (-1)) (fun x => sq_nonneg _)
      (1 / 2) zero_le_one zero_le_one hs
    rw [harea 1 (Or.inl rfl)] at a1
    rw [harea (-1) (Or.inr rfl)] at a2
    exact he0 (by linarith)
  · have a1 := boundary_integral_nonpos (a := lobeWeight 1) (hf.of_le (WithTop.coe_le_coe.2 le_top))
      (contDiff_lobeWeight 1) (fun x => sq_nonneg _) (1 / 2) zero_le_one zero_le_one hs
    have a2 := boundary_integral_nonpos (a := lobeWeight (-1))
      (hf.of_le (WithTop.coe_le_coe.2 le_top)) (contDiff_lobeWeight (-1)) (fun x => sq_nonneg _)
      (1 / 2) zero_le_one zero_le_one hs
    rw [harea 1 (Or.inl rfl)] at a1
    rw [harea (-1) (Or.inr rfl)] at a2
    exact he0 (by linarith)

/-- The crossings of the horizontal curve with its pushed copy. -/
theorem crossings_eq :
    {x : ℝ × ℝ | x.1 ∈ Ico 0 1 ∧ x.2 ∈ Ico 0 1 ∧ ∃ p, level x.1 = finger x.2 + latticePoint p} =
      {(0, 0), (1 / 2, 1 / 2)} := by
  ext ⟨s, t⟩
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq,
    mem_Ico]
  constructor
  · rintro ⟨⟨s0, s1⟩, ⟨t0, t1⟩, p, h⟩
    obtain ⟨hst, -, k, rfl⟩ := level_eq_finger h
    have a1 : (-1 : ℝ) < p.1 := by linarith
    have a2 : (p.1 : ℝ) < 1 := by linarith
    have b1 : -1 < p.1 := by exact_mod_cast a1
    have b2 : p.1 < 1 := by exact_mod_cast a2
    have hp : p.1 = 0 := by omega
    have c1 : (-1 : ℝ) < k := by linarith
    have c2 : (k : ℝ) < 2 := by linarith
    have d1 : -1 < k := by exact_mod_cast c1
    have d2 : k < 2 := by exact_mod_cast c2
    rw [hp, Int.cast_zero, add_zero] at hst
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact Or.inl ⟨by simp [hst], by simp⟩
    · exact Or.inr ⟨by simp [hst], by simp⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨by norm_num, by norm_num, 0, by simp [level, finger, latticePoint]⟩
    · refine ⟨by norm_num, by norm_num, 0, ?_⟩
      have : (2 : ℝ) * π * 2⁻¹ = π := by ring
      simp [level, finger, latticePoint, this]

/-- They cross transversely. -/
theorem cross_ne_zero {s t : ℝ} {p : ℤ × ℤ} (h : level s = finger t + latticePoint p) :
    (deriv level s).1 * (deriv finger t).2 - (deriv level s).2 * (deriv finger t).1 ≠ 0 := by
  obtain ⟨-, -, k, rfl⟩ := level_eq_finger h
  rw [(hasDerivAt_level s).deriv, (hasDerivAt_finger _).deriv]
  simp [show 2 * π * ((k : ℝ) / 2) = k * π by ring, cos_int_mul_pi, pi_ne_zero]
  exact zpow_ne_zero k (by norm_num)

/-- A differential that maps one copy of `V` to a second by `T` squares to zero, and its homology
has twice the dimension of the kernel of `T`. -/
theorem finrank_homology_of_split {K V M : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup M] [Module K M] (T : V →ₗ[K] V) (E : M ≃ₗ[K] V × V)
    (d : M →ₗ[K] M) (hd : ∀ v, E (d v) = (0, T (E v).1)) :
    d ∘ₗ d = 0 ∧ Module.finrank K (LinearMap.ker d ⧸
      (LinearMap.range d).submoduleOf (LinearMap.ker d)) =
        2 * Module.finrank K (LinearMap.ker T) := by
  have : FiniteDimensional K M := E.symm.finiteDimensional
  have hdd : ∀ v, d (d v) = 0 := fun v => E.injective (by simp [hd])
  have hle : LinearMap.range d ≤ LinearMap.ker d := by
    rintro _ ⟨v, rfl⟩
    exact hdd v
  have hrange : LinearMap.range d =
      (LinearMap.range T).map (E.symm.toLinearMap ∘ₗ LinearMap.inr K V V) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      exact ⟨T (E v).1, ⟨_, rfl⟩, E.injective (by simp [hd])⟩
    · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨E.symm (u, 0), E.injective (by simp [hd])⟩
  have hr : Module.finrank K (LinearMap.range d) = Module.finrank K (LinearMap.range T) := by
    rw [hrange]
    exact (Submodule.equivMapOfInjective _
      (fun a b e => by simpa using e) _).finrank_eq.symm
  refine ⟨LinearMap.ext hdd, ?_⟩
  have hq := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range d).submoduleOf (LinearMap.ker d))
  rw [(Submodule.submoduleOfEquivOfLe hle).finrank_eq] at hq
  have h1 := d.finrank_range_add_finrank_ker
  have h2 := T.finrank_range_add_finrank_ker
  have h3 : Module.finrank K M = Module.finrank K V + Module.finrank K V :=
    E.finrank_eq.trans Module.finrank_prod
  omega

open Classical in
/-- The homology of the complex of the two crossings.  Let the coefficient from `x` to `y` of a
differential be the sum of the weights `w n` over the maps of the lens from `x` to the translate of
`y` by `n`.  There are two such maps, so the homology has twice the dimension of the kernel of the
sum of their weights. -/
theorem finrank_homology {P : Type*} [Fintype P] {X : Set (ℝ × ℝ)}
    (hX : X = {(0, 0), (1 / 2, 1 / 2)}) {B : ℝ → ℝ → ℝ → ℝ → Prop}
    (hB : ∀ s s' t t', B s s' t t' ↔ ∃ (f : ℝ × ℝ → ℝ × ℝ) (φ ψ : ℝ → ℝ) (p : ℤ × ℤ),
      ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ ψ ∧
      φ (-1) = s ∧ φ 1 = s' ∧ ψ (-1) = t ∧ ψ 1 = t' ∧
      (∀ z ∈ {z : ℝ × ℝ | |z.2| ≤ (1 - z.1 ^ 2) / 2},
        0 < (fderiv ℝ f z (1, 0)).1 * (fderiv ℝ f z (0, 1)).2 -
            (fderiv ℝ f z (1, 0)).2 * (fderiv ℝ f z (0, 1)).1 ∧
          ∀ q, f z ≠ latticePoint q) ∧
      ∀ u ∈ Icc (-1 : ℝ) 1, f (u, -((1 - u ^ 2) / 2)) = level (φ u) ∧
        f (u, (1 - u ^ 2) / 2) = finger (ψ u) + latticePoint p)
    (w : ℤ × ℤ → Matrix P P (ZMod 2)) (hI : Fin 1 × Fin 1 → Fintype X)
    {M : Fin 1 × Fin 1 → Matrix (X × P) (X × P) (ZMod 2)}
    (hM : ∀ i x y, M i x y = ∑ᶠ n : ℤ × ℤ, if B (x.1 : ℝ × ℝ).1 ((y.1 : ℝ × ℝ).1 + n.1)
      (x.1 : ℝ × ℝ).2 ((y.1 : ℝ × ℝ).2 + n.2) then w n x.2 y.2 else 0)
    {d : (((_ : Fin 1 × Fin 1) × (X × P)) → ZMod 2) →ₗ[ZMod 2]
      (((_ : Fin 1 × Fin 1) × (X × P)) → ZMod 2)}
    (hd : d = letI := hI; (Matrix.blockDiagonal' M).vecMulLinear) :
    d ∘ₗ d = 0 ∧ Module.finrank (ZMod 2) (LinearMap.ker d ⧸
      (LinearMap.range d).submoduleOf (LinearMap.ker d)) =
        2 * Module.finrank (ZMod 2) (LinearMap.ker (w (0, 0) + w (-1, -1)).vecMulLinear) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let x₀ : X := ⟨(0, 0), by simp [hX]⟩
  let x₁ : X := ⟨(1 / 2, 1 / 2), by simp [hX]⟩
  have hx : ∀ x : X, x = x₀ ∨ x = x₁ := by
    rintro ⟨x, h⟩
    rw [hX] at h
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have ne01 : x₀ ≠ x₁ := fun h => by simpa [x₀, x₁] using congrArg (fun z => z.1.1) h
  have entry : ∀ i x y p q, M i (x, p) (y, q) =
      if x = x₀ ∧ y = x₁ then (w (0, 0) + w (-1, -1)) p q else 0 := fun i x y p q => by
    rw [hM]
    by_cases hxy : x = x₀ ∧ y = x₁
    · obtain ⟨rfl, rfl⟩ := hxy
      rw [if_pos ⟨rfl, rfl⟩]
      exact finsum_two (P := B) hB fun n => w n p q
    · rw [if_neg hxy]
      refine finsum_eq_zero_of_forall_eq_zero fun n => if_neg fun h => hxy ?_
      obtain ⟨f, φ, ψ, p, hf, -, hψ, h1, h2, h3, h4, hdet, hside⟩ := (hB _ _ _ _).1 h
      rcases hx x with rfl | rfl
      · refine ⟨rfl, ?_⟩
        rcases hx y with rfl | rfl
        · rcases (bigon_classification (k := 0) (j := 2 * n.2) (by norm_num [x₀])
            (by simp [x₀]) hf hψ h1 h2 h3 h4 hdet hside).2.2 with e | e <;> omega
        · rfl
      · exact absurd (bigon_classification (k := 1) (j := (if y = x₀ then 0 else 1) + 2 * n.2)
          (by norm_num [x₁]) (by
            rcases hx y with rfl | rfl
            · simp [x₀]
            · simp [x₀, x₁]; ring) hf hψ h1 h2 h3 h4 hdet hside).2.1 Int.not_even_one
  let E : (((_ : Fin 1 × Fin 1) × (X × P)) → ZMod 2) ≃ₗ[ZMod 2] (P → ZMod 2) × (P → ZMod 2) :=
    { toFun := fun v => (fun p => v ⟨(0, 0), (x₀, p)⟩, fun p => v ⟨(0, 0), (x₁, p)⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun u b => if b.2.1 = x₀ then u.1 b.2.2 else u.2 b.2.2
      left_inv := fun v => by
        ext ⟨i, z, p⟩
        obtain rfl : i = (0, 0) := Subsingleton.elim _ _
        rcases hx z with rfl | rfl <;> simp [ne01.symm]
      right_inv := fun u => by ext p <;> simp [ne01.symm] }
  refine finrank_homology_of_split _ E _ fun v => ?_
  have key : ∀ (z : X) (q : P), d v ⟨(0, 0), (z, q)⟩ =
      if z = x₁ then Matrix.vecMul (fun p => v ⟨(0, 0), (x₀, p)⟩) (w (0, 0) + w (-1, -1)) q
        else 0 := fun z q => by
    let eB : X × P ≃ ((_ : Fin 1 × Fin 1) × (X × P)) :=
      { toFun := fun x => ⟨(0, 0), x⟩
        invFun := fun x => x.2
        left_inv := fun _ => rfl
        right_inv := fun ⟨i, x⟩ => by obtain rfl : i = (0, 0) := Subsingleton.elim _ _; rfl }
    have : Fintype X := hI (0, 0)
    rw [hd]
    simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct]
    refine (@Fintype.sum_equiv _ _ _ _ (_) _ eB _ _ fun _ => rfl).symm.trans ?_
    rw [Fintype.sum_prod_type]
    have h1 : ∀ (x : X) (p : P), Matrix.blockDiagonal' M (eB (x, p)) ⟨(0, 0), (z, q)⟩ =
        if x = x₀ ∧ z = x₁ then (w (0, 0) + w (-1, -1)) p q else 0 := fun x p =>
      (Matrix.blockDiagonal'_apply_eq M (0, 0) (x, p) (z, q)).trans (entry _ _ _ _ _)
    simp only [h1]
    rw [Finset.sum_eq_single x₀ (fun x _ hx => by simp [hx])
      fun h => absurd (Finset.mem_univ _) h]
    by_cases hz : z = x₁ <;> simp [hz, eB]
  exact Prod.ext (funext fun p => (key x₀ p).trans (if_neg ne01))
    (funext fun p => (key x₁ p).trans (if_pos rfl))

/-- The homology of a differential that vanishes has the elements of the basis as dimension. -/
theorem finrank_homology_of_eq_zero {B : Type*} [Finite B]
    {d : (B → ZMod 2) →ₗ[ZMod 2] (B → ZMod 2)} (hd : d = 0) :
    Module.finrank (ZMod 2) (LinearMap.ker d ⧸
      (LinearMap.range d).submoduleOf (LinearMap.ker d)) = Nat.card B := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fintype B := Fintype.ofFinite B
  have hq := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range d).submoduleOf (LinearMap.ker d))
  rw [(Submodule.submoduleOfEquivOfLe (by simp [hd])).finrank_eq] at hq
  have hr : Module.finrank (ZMod 2) (LinearMap.range d) = 0 := by
    rw [hd, LinearMap.range_zero, finrank_bot]
  have hk : Module.finrank (ZMod 2) (LinearMap.ker d) = Nat.card B := by
    rw [hd, LinearMap.ker_zero, finrank_top, Module.finrank_fintype_fun_eq_card,
      Nat.card_eq_fintype_card]
  omega

/-- The vertical curve through the centre of the square. -/
def upright (t : ℝ) : ℝ × ℝ := (1 / 2, 1 / 2 + t)

/-- The velocity of the vertical curve is vertical. -/
theorem hasDerivAt_upright (t : ℝ) : HasDerivAt upright (0, 1) t :=
  HasDerivAt.prodMk (hasDerivAt_const t (1 / 2 : ℝ)) ((hasDerivAt_id t).const_add (1 / 2 : ℝ))

/-- The vertical curve is immersed in the punctured torus. -/
theorem isImmersed_upright : IsImmersedCurve upright := by
  refine ⟨⟨by unfold upright; fun_prop, ⟨(0, 1), fun t => by simp [upright, latticePoint]; ring⟩,
    fun t p e => ?_⟩, by unfold upright; fun_prop, fun t => by simp [(hasDerivAt_upright t).deriv]⟩
  have h : (1 / 2 : ℝ) = p.1 := congrArg Prod.fst e
  have : (2 * p.1 : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * p.1 = 1)
  omega

/-- No strip has its sides along the horizontal and the vertical curve. -/
theorem false_of_upright_annulus {f : ℝ × ℝ → ℝ × ℝ} {φ ψ : ℝ → ℝ} {p q : ℤ × ℤ} {e e' : ℤ} (he : e ≠ 0)
    (hper : ∀ x u, f (x + 1, u) = f (x, u) + latticePoint q ∧ φ (x + 1) = φ x + e ∧
      ψ (x + 1) = ψ x + e')
    (hside : ∀ x, f (x, 0) = level (φ x) ∧ f (x, 1) = upright (ψ x) + latticePoint p) : False := by
  obtain ⟨h1, hφ, -⟩ := hper 0 0
  obtain ⟨h2, -, -⟩ := hper 0 1
  rw [(hside _).1, (hside _).1, hφ] at h1
  rw [(hside _).2, (hside _).2] at h2
  simp [level, upright, latticePoint, Prod.ext_iff] at h1 h2
  rw [h2.1] at h1
  exact he (by exact_mod_cast (by linarith [h1] : (e : ℝ) = 0))

/-- The horizontal and the vertical curve meet once in a period. -/
theorem mem_crossing_iff {x : ℝ × ℝ} :
    x ∈ {x : ℝ × ℝ | x.1 ∈ Ico 0 1 ∧ x.2 ∈ Ico 0 1 ∧
      ∃ p, level x.1 = upright x.2 + latticePoint p} ↔ x = (0, 0) := by
  constructor
  · rintro ⟨⟨s0, s1⟩, ⟨t0, t1⟩, ⟨a, b⟩, e⟩
    simp [level, upright, latticePoint] at e
    obtain ⟨h1, h2⟩ := e
    have a1 : -1 < a := by exact_mod_cast (by linarith : (-1 : ℝ) < a)
    have a2 : a < 1 := by exact_mod_cast (by linarith : (a : ℝ) < 1)
    have b1 : -1 < b := by exact_mod_cast (by linarith : (-1 : ℝ) < b)
    have b2 : b < 1 := by exact_mod_cast (by linarith : (b : ℝ) < 1)
    obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    simp at h1 h2
    exact Prod.ext (by simpa using h1) (by simpa using h2)
  · rintro rfl
    exact ⟨by norm_num, by norm_num, 0, by simp [level, upright, latticePoint]⟩

/-- No map of the lens runs along the horizontal and the vertical curve. -/
theorem false_of_lens {f : ℝ × ℝ → ℝ × ℝ} {φ ψ : ℝ → ℝ} {p : ℤ × ℤ} (hf : ContDiff ℝ ∞ f)
    (hφ : ContDiff ℝ ∞ φ)
    (hdet : ∀ z ∈ {z : ℝ × ℝ | |z.2| ≤ (1 - z.1 ^ 2) / 2},
      0 < (fderiv ℝ f z (1, 0)).1 * (fderiv ℝ f z (0, 1)).2 -
          (fderiv ℝ f z (1, 0)).2 * (fderiv ℝ f z (0, 1)).1 ∧
        ∀ q, f z ≠ latticePoint q)
    (hside : ∀ u ∈ Icc (-1 : ℝ) 1, f (u, -((1 - u ^ 2) / 2)) = level (φ u) ∧
      f (u, (1 - u ^ 2) / 2) = upright (ψ u) + latticePoint p) : False := by
  simp only [show ∀ u : ℝ, -((1 - u ^ 2) / 2) = (u ^ 2 - 1) / 2 from fun u => by ring] at hside
  have e1 := hside (-1) (by norm_num)
  have e2 := hside 1 (by norm_num)
  norm_num at e1 e2
  have k1 := congrArg Prod.fst (e1.1.symm.trans e1.2)
  have k2 := congrArg Prod.fst (e2.1.symm.trans e2.2)
  simp [level, upright, latticePoint] at k1 k2
  obtain ⟨u, hu, hu'⟩ := exists_deriv_eq_zero (f := φ) (a := -1) (b := 1) (by norm_num)
    hφ.continuous.continuousOn (by rw [k1, k2])
  have hline : HasDerivAt (fun x : ℝ => (x, (x ^ 2 - 1) / 2)) ((1, u) : ℝ × ℝ) u :=
    HasDerivAt.prodMk (hasDerivAt_id u)
      ((((hasDerivAt_pow 2 u).sub_const 1).div_const 2).congr_deriv (by simp))
  have z : HasDerivAt (fun x => level (φ x)) (0 : ℝ × ℝ) u := by
    have := (hasDerivAt_level (φ u)).scomp u (hφ.differentiable (by simp) u).hasDerivAt
    simpa [hu', Function.comp_def] using this
  have e3 := ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u hline).unique
    (z.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hu)
      fun x hx => (hside x (Ioo_subset_Icc_self hx)).1))
  have hlens : ((u, (u ^ 2 - 1) / 2) : ℝ × ℝ) ∈ {z : ℝ × ℝ | |z.2| ≤ (1 - z.1 ^ 2) / 2} := by
    simp only [mem_ofPred_eq, abs_le]
    constructor <;> nlinarith [hu.1, hu.2]
  rw [show ((1, u) : ℝ × ℝ) = (1, 0) + u • (0, 1) by simp, map_add, map_smul,
    add_eq_zero_iff_eq_neg] at e3
  have hd := (hdet _ hlens).1
  simp only [e3, Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hd
  linarith

/-- A curve that does not meet itself and moves over a period is pulled tight. -/
theorem isPulledTight_of_selfIntersections_eq_empty {c : DecoratedCurve} {p : ℤ × ℤ} (hp : p ≠ 0)
    (hc : ∀ t, c.curve (t + 1) = c.curve t + latticePoint p)
    (h : selfIntersections c.curve = ∅) : c.IsPulledTight := by
  refine ⟨fun x ⟨F, r, hF, hcl, h0, h1⟩ => hp ?_, fun γ' _ _ => by simp [h]⟩
  obtain ⟨q, hq⟩ := PuncturedTorus.exists_displacement hF fun u hu => (hcl u hu).1
  have a := hq 0 (left_mem_Icc.2 zero_le_one) 0
  have b := hq 1 (right_mem_Icc.2 zero_le_one) 0
  rw [h0, hc 0] at a
  rw [h1, h1, left_eq_add] at b
  exact PuncturedTorus.latticePoint_injective
    ((add_left_cancel a).trans (b.trans PuncturedTorus.latticePoint_zero.symm))

/-- The horizontal curve, with any local system, is pulled tight. -/
theorem isPulledTight_of_curve_eq_level {c : DecoratedCurve} (hc : c.curve = level) :
    c.IsPulledTight := by
  refine isPulledTight_of_selfIntersections_eq_empty (p := (1, 0)) (by simp)
    (fun t => by simp [hc, level, latticePoint]; ring) (eq_empty_iff_forall_notMem.2 ?_)
  rintro x ⟨h0, h1, h2, p, h⟩
  have h' := congrArg Prod.fst h
  simp [hc, level, latticePoint] at h'
  have b1 : -1 < p.1 := by exact_mod_cast (by linarith : (-1 : ℝ) < p.1)
  have b2 : p.1 < 0 := by exact_mod_cast (by linarith : (p.1 : ℝ) < 0)
  omega

/-- Its copy pushed off by the sine, with any local system, is pulled tight. -/
theorem isPulledTight_of_curve_eq_finger {c : DecoratedCurve} (hc : c.curve = finger) :
    c.IsPulledTight := by
  refine isPulledTight_of_selfIntersections_eq_empty (p := (1, 0)) (by simp)
    (fun t => by simp [hc, finger, latticePoint, mul_add, sin_add_two_pi]; ring)
    (eq_empty_iff_forall_notMem.2 ?_)
  rintro x ⟨h0, h1, h2, p, h⟩
  have h' := congrArg Prod.fst h
  simp [hc, finger, latticePoint] at h'
  have b1 : -1 < p.1 := by exact_mod_cast (by linarith : (-1 : ℝ) < p.1)
  have b2 : p.1 < 0 := by exact_mod_cast (by linarith : (p.1 : ℝ) < 0)
  omega

/-- The vertical curve, with any local system, is pulled tight. -/
theorem isPulledTight_of_curve_eq_upright {c : DecoratedCurve} (hc : c.curve = upright) :
    c.IsPulledTight := by
  refine isPulledTight_of_selfIntersections_eq_empty (p := (0, 1)) (by simp)
    (fun t => by simp [hc, upright, latticePoint]; ring) (eq_empty_iff_forall_notMem.2 ?_)
  rintro x ⟨h0, h1, h2, p, h⟩
  have h' := congrArg Prod.snd h
  simp [hc, upright, latticePoint] at h'
  have b1 : -1 < p.2 := by exact_mod_cast (by linarith : (-1 : ℝ) < p.2)
  have b2 : p.2 < 0 := by exact_mod_cast (by linarith : (p.2 : ℝ) < 0)
  omega

/-- A matrix of rank three of order seven. -/
def seven : GL (Fin 3) (ZMod 2) :=
  ⟨!![0, 0, 1; 1, 0, 1; 0, 1, 0], !![1, 1, 0; 0, 0, 1; 1, 0, 0], by decide, by decide⟩

open scoped Kronecker in
/-- The tensor square of the matrix of order seven fixes no vector. -/
theorem rank_seven : (seven.val ⊗ₖ seven.val + 1).rank = 9 := by
  have h : (seven.val ⊗ₖ seven.val + 1) *
      ((seven.val ⊗ₖ seven.val) ^ 5 + (seven.val ⊗ₖ seven.val) ^ 3 + seven.val ⊗ₖ seven.val) = 1 := by
    decide +kernel
  rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2
    (Matrix.isUnit_det_of_right_inverse h))]
  simp

/-- A matrix whose kernel has dimension zero kills no vector but zero. -/
theorem eq_zero_of_finrank_ker {P : Type*} [Fintype P] {A : Matrix P P (ZMod 2)}
    (h : Module.finrank (ZMod 2) (LinearMap.ker A.vecMulLinear) = 0) {v : P → ZMod 2}
    (hv : Matrix.vecMul v A = 0) : v = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h' := Submodule.finrank_eq_zero.1 h
  exact (Submodule.mem_bot _).1 (h' ▸ (LinearMap.mem_ker.2 hv : v ∈ LinearMap.ker A.vecMulLinear))

end StatementNotions.ModelPairs
