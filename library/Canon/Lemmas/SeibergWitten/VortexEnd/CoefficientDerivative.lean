/-
The coefficients of a field change along an end with many sheets as the linearised equation says.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.LowerBound
import Canon.Lemmas.SeibergWitten.VortexEnd.CoefficientSections
import Canon.Lemmas.SeibergWitten.VortexEnd.HessianSquares

/-!
# The derivative of the coefficients

`VortexEnd.Hessian` has the coefficients of a field near an end with many sheets. They are functions
on the cylinder, and the operator `∂₁ + i ∂₂` takes them to functions that are bounded by the
linearised equation.

## Main results

* `SeibergWitten.VortexEnd.coefficientPart_eq_integral`: the coefficients in terms of the linearised
  equation.
* `SeibergWitten.VortexEnd.IsSheets.wirtingerBar_coefficientPart`: their derivative.
* `SeibergWitten.VortexEnd.IsSheets.exists_norm_wirtingerBar_le`: its size.
-/

open Complex MeasureTheory Polynomial SeibergWitten.PlaneVortex StableMappingClass.Moduli Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.VortexEnd

/-- The connection of a real function becomes trivial after division by its exponential. -/
theorem wirtingerBar_exp_neg_mul {g : ℂ → ℝ} {u : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℝ g z)
    (hu : DifferentiableAt ℝ u z) : 2 * wirtingerBar (fun w => Real.exp (-g w) * u w) z =
      Real.exp (-g z) * dbar (realConnection g) u z := by
  have h1 : DifferentiableAt ℝ (fun w => (g w : ℂ)) z := ofRealCLM.differentiableAt.comp z hg
  have h2 := (wirtinger_exp (h1.const_mul (-1))).2
  rw [(wirtinger_const_mul (-1) h1).2] at h2
  have h3 := wirtinger_mul (h1.const_mul (-1)).cexp hu
  simp only [neg_one_mul] at h2 h3
  simp only [ofReal_exp, ofReal_neg]
  rw [h3.2, h2, dbar, realConnection]
  linear_combination (-2 * exp (-g z) * wirtingerBar (fun w => (g w : ℂ)) z * u z) * I_sq

/-- **The coefficients** of a field in terms of the linearised equation. -/
theorem coefficientPart_eq_integral (κ : ℝ) {P : ℂ[X]} {g : ℂ → ℝ} {n k : ℕ}
    {x : ℂ → EuclideanSpace ℂ (Fin 2)} (hg : ContDiff ℝ ∞ g) (hP : P.Monic)
    (hn : X ^ (P.natDegree - n) ∣ P) (hf : ContDiff ℝ ∞ (partQuotient P g n k))
    (hx : ContDiff ℝ ∞ x) (hc : HasCompactSupport x) :
    Integrable (fun z => I * √(2 * κ) * ((P /ₘ X ^ (P.natDegree - k)).eval z * x z 0) +
        partQuotient P g n k z * (Real.exp (-g z) *
          linearised κ (realConnection g) (fun w => P.eval w * Real.exp (g w)) x z 1)) ∧
      coefficientPart κ P g (partCutoff P g n k) k x =
        ∫ z, (I * √(2 * κ) * ((P /ₘ X ^ (P.natDegree - k)).eval z * x z 0) +
          partQuotient P g n k z * (Real.exp (-g z) *
            linearised κ (realConnection g) (fun w => P.eval w * Real.exp (g w)) x z 1)) := by
  rw [coefficientPart_eq hg hP hn]
  set Q := P /ₘ X ^ (P.natDegree - k)
  set f := partQuotient P g n k
  have he : ContDiff ℝ ∞ fun z => (Real.exp (-g z) : ℂ) := ofRealCLM.contDiff.comp hg.neg.exp
  set F : ℂ → ℂ := fun z => f z * (Real.exp (-g z) * x z 1) with hF
  have hFs : ContDiff ℝ ∞ F := hf.mul (he.mul (contDiff_apply hx 1))
  have hFc : HasCompactSupport F := (hasCompactSupport_apply hc 1).mul_left.mul_left
  have h1 (z : ℂ) : (Q.eval z - P.eval z * f z) * (I * √(2 * κ) * x z 0) -
      2 * wirtingerBar f z * (Real.exp (-g z) * x z 1) = (I * √(2 * κ) * (Q.eval z * x z 0) +
        f z * (Real.exp (-g z) * linearised κ (realConnection g)
          (fun w => P.eval w * Real.exp (g w)) x z 1)) - 2 * wirtingerBar F z := by
    have h3 := wirtingerBar_exp_neg_mul (hg.differentiable (by simp) z)
      ((contDiff_apply hx 1).differentiable (by simp) z)
    have h4 : (Real.exp (-g z) : ℂ) * Real.exp (g z) = 1 := by
      rw [← ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ofReal_one]
    rw [hF, (wirtinger_mul (hf.differentiable (by simp) z)
      ((he.mul (contDiff_apply hx 1)).differentiable (by simp) z)).2]
    simp only [linearised, Matrix.cons_val_one, Matrix.cons_val_zero]
    linear_combination f z * h3 + (I * √(2 * κ) * x z 0 * P.eval z * f z) * h4
  have hP' : ContDiff ℝ ∞ fun w => P.eval w * (Real.exp (g w) : ℂ) :=
    (P.differentiable.contDiff.restrict_scalars ℝ).mul (ofRealCLM.contDiff.comp hg.exp)
  have hL := contDiff_linearised (κ := κ) (q := realConnection g) (contDiff_const.mul
    (contDiff_wirtinger (f := fun w => (g w : ℂ)) (ofRealCLM.contDiff.comp hg)).2).neg hP' hx
  have h2 := ((contDiff_const (c := I * √(2 * κ))).mul
    ((Q.differentiable.contDiff.restrict_scalars ℝ).mul (contDiff_apply hx 0))).add
      (hf.mul (he.mul (contDiff_apply hL 1))) |>.continuous.integrable_of_hasCompactSupport
        (μ := volume) ((hasCompactSupport_apply hc 0).mul_left.mul_left.add
          (hasCompactSupport_apply (hasCompactSupport_linearised hc) 1).mul_left.mul_left)
  refine ⟨h2, ?_⟩
  simp only [h1]
  rw [integral_sub h2 (((contDiff_wirtinger hFs).2.continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_wirtinger hFc).2).const_mul 2), integral_const_mul,
    (integral_wirtinger_eq_zero (hFs.of_le (by simp)) hFc).2, mul_zero, sub_zero]

variable {κ ρ τ φ S ε μ : ℝ} {m n k : ℕ} {a : Fin m → ℂ → ℂ} {g : ℂ → ℂ → ℝ}
  {x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)} {b : ℂ}

/-- **The derivative of the coefficients** in terms of the linearised equation. -/
theorem IsSheets.wirtingerBar_coefficientPart (ha : IsSheets τ φ S a)
    (hg : IsNearPotential κ ρ τ φ S ε (sheetPolynomial ρ a) g) (hr : HasRate μ S a n)
    (hx : IsEndField τ φ S 1 m x) (hy : IsEndField τ φ S 0 (m + 1) y) (hy0 : ∀ b z, y b z 1 = 0)
    (hb : S < b.re) (k : ℕ) :
    2 * wirtingerBar (fun c => coefficientPart κ (sheetPolynomial ρ a c) (g c)
        (partCutoff (sheetPolynomial ρ a c) (g c) n k) k (x c)) b =
      coefficientPart κ (sheetPolynomial ρ a b) (g b)
        (partCutoff (sheetPolynomial ρ a b) (g b) n k) k
          (hessianFirst κ ρ (sheetPolynomial ρ a) g x y b) +
      ∫ z, 2 * wirtingerBar (fun c => partQuotient (sheetPolynomial ρ a c) (g c) n k z) b *
        (Real.exp (-g b z) * linearised κ (realConnection (g b))
          (endSection (sheetPolynomial ρ a) g b) (x b) z 1) := by
  have h := ha.isEndPair hg
  obtain ⟨hf, -⟩ := ha.contDiffOn_partQuotient (ρ := ρ) hg.contDiffOn n k
  obtain ⟨hq, hq'⟩ := ha.eval_divByMonic ρ (m - k)
  have hP := monic_sheetPolynomial ρ a
  have hn {b : ℂ} (hb : S < b.re) := hr.X_pow_dvd ρ hb
  set P := sheetPolynomial ρ a
  set f : ℂ → ℂ → ℂ := fun b => partQuotient (P b) (g b) n k
  set α := endSection P g
  set L : ℂ → ℂ → EuclideanSpace ℂ (Fin 2) := fun b =>
    linearised κ (realConnection (g b)) (α b) (x b)
  have hL : IsEndField τ φ S 0 (m + 1) L := h.isEndField_linearised hx
  have hF : IsEndField τ φ S 1 m (hessianFirst κ ρ P g x y) :=
    (h.isEndField_adjointLinearised hy).smul_add (h.isEndField_base hx).2 ρ
  have h1 {c : ℂ} (hc : S < c.re) {x : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)}
      (hx : IsEndField τ φ S 1 m x) := coefficientPart_eq_integral (k := k) κ
    (contDiff_fiber hg.contDiffOn hc) (hP c).1 ((hP c).2.symm ▸ hn hc) (contDiff_fiber hf hc)
    (contDiff_fiber hx.contDiff.contDiffOn hc) (hx.hasEndSupport.hasCompactSupport c)
  simp only [(hP _).2] at h1
  -- the integrand
  set U : ℂ × ℂ → ℂ := fun p => I * √(2 * κ) * ((P p.1 /ₘ X ^ (m - k)).eval p.2 * x p.1 p.2 0) +
    f p.1 p.2 * (Real.exp (-g p.1 p.2) * L p.1 p.2 1) with hU
  have s1 : HasEndSupport S U := by
    obtain ⟨S', N, hS, h0⟩ := hx.hasEndSupport.map₂ hL.hasEndSupport (F := Prod.mk) rfl
    refine ⟨S', N, hS, fun p hp => ?_⟩
    obtain ⟨h2, h3⟩ := Prod.mk.inj (h0 p hp)
    simp [hU, h2, h3]
  have he : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => (Real.exp (-g p.1 p.2) : ℂ)) {p | S < p.1.re} :=
    ofRealCLM.contDiff.comp_contDiffOn hg.contDiffOn.neg.exp
  have hL1 := (contDiff_component hL.contDiff 1).contDiffOn (s := {p | S < p.1.re})
  have hx0 := (contDiff_component hx.contDiff 0).contDiffOn (s := {p | S < p.1.re})
  have c1 : ContDiff ℝ ∞ U :=
    s1.contDiff ((contDiffOn_const.mul (hq.mul hx0)).add (hf.mul (he.mul hL1)))
  have h2 : (fun c => coefficientPart κ (P c) (g c) (partCutoff (P c) (g c) n k) k (x c)) =ᶠ[𝓝 b]
      fun c => ∫ z, U (c, z) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hb] with c hc
    exact (h1 hc hx).2
  rw [(wirtinger_congr h2).2, (s1.wirtinger_integral c1 b).2, (h1 hb hF).2]
  set Q := P b /ₘ X ^ (m - k)
  have hY : ContDiff ℝ ∞ fun z => Q.eval z * y b z 0 :=
    (Q.differentiable.contDiff.restrict_scalars ℝ).mul
      (contDiff_apply (contDiff_fiber hy.contDiff.contDiffOn hb) 0)
  have hYc : HasCompactSupport fun z => Q.eval z * y b z 0 :=
    (hasCompactSupport_apply (hy.hasEndSupport.hasCompactSupport b) 0).mul_left
  have h3 (z : ℂ) : 2 * wirtingerBar (fun c => U (c, z)) b =
      (I * √(2 * κ) * (Q.eval z * hessianFirst κ ρ P g x y b z 0) + f b z *
        (Real.exp (-g b z) * linearised κ (realConnection (g b)) (α b)
          (hessianFirst κ ρ P g x y b) z 1)) +
      2 * wirtingerBar (fun c => f c z) b * (Real.exp (-g b z) * L b z 1) +
      I * √(2 * κ) * ρ * 2 * wirtingerBar (fun z => Q.eval z * y b z 0) z := by
    have hY0 : y b = fun z => !₂[y b z 0, 0] := funext fun z => by
      ext i
      fin_cases i
      · rfl
      · exact hy0 b z
    have h4 : linearised κ (realConnection (g b)) (α b) (hessianFirst κ ρ P g x y b) z 1 =
        dbar (realConnection fun c => g c z) (fun c => L c z 1) b := by
      have h4 := (h.adjointLinearised_gauge (κ := κ) (f := fun b z => y b z 0)
        (contDiff_component hy.contDiff 0).contDiffOn hb z).2
      have h5 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 1)
        (h.linearised_baseBar (κ := κ) hx.contDiff hb z)
      have h6 : hessianFirst κ ρ P g x y b = baseBar g x b + (ρ : ℂ) •
          adjointLinearised κ (realConnection (g b)) (α b) (y b) := add_comm _ _
      rw [← hY0] at h4
      rw [h6, linearised_add_smul (contDiff_fiber (h.isEndField_base hx).2.contDiff.contDiffOn hb)
        (contDiff_fiber (h.isEndField_adjointLinearised hy).contDiff.contDiffOn hb), PiLp.add_apply,
        PiLp.smul_apply, h4, smul_zero, add_zero, h5]
      exact sub_zero _
    have e1 := (differentiableAt_fiber_base (f := fun b z => (P b /ₘ X ^ (m - k)).eval z) hq hb z).2
    have e2 := (differentiableAt_fiber_base (f := fun b z => x b z 0) hx0 hb z).2
    have e3 := (differentiableAt_fiber_base (f := f) hf hb z).2
    have e4 := (differentiableAt_fiber_base (f := fun b z => (Real.exp (-g b z) : ℂ) * L b z 1)
      (he.mul hL1) hb z).2
    have e5 := wirtingerBar_exp_neg_mul (differentiableAt_fiber_base hg.contDiffOn hb z).2
      (differentiableAt_fiber_base (f := fun b z => L b z 1) hL1 hb z).2
    have e6 : wirtingerBar (fun z => Q.eval z * y b z 0) z =
        Q.eval z * wirtingerBar (fun z => y b z 0) z := by
      rw [(wirtinger_mul (Q.differentiableAt.restrictScalars ℝ) (differentiableAt_fiber_base
        (f := fun b z => y b z 0) (contDiff_component hy.contDiff 0).contDiffOn hb z).1).2,
        (wirtinger_of_differentiableAt Q.differentiableAt).2, zero_mul, zero_add]
    have e7 : hessianFirst κ ρ P g x y b z 0 = ρ * (-(2 * wirtingerBar (fun w => y b w 0) z) +
        I * √(2 * κ) * conj (α b z) * y b z 1) + 2 * wirtingerBar (fun c => x c z 0) b := rfl
    rw [(wirtinger_add ((e1.fun_mul e2).const_mul _) (e3.fun_mul e4)).2,
      (wirtinger_const_mul _ (e1.fun_mul e2)).2, (wirtinger_mul e1 e2).2, (wirtinger_mul e3 e4).2,
      (hq' b z hb).1, h4, e6, e7, hy0]
    linear_combination (f b z) * e5
  have i1 := (h1 hb hF).1
  have i2 : Integrable fun z => 2 * wirtingerBar (fun c => f c z) b *
      (Real.exp (-g b z) * L b z 1) :=
    ((contDiff_const.mul (contDiff_fiber (contDiffOn_wirtinger_fiber (isOpen_end S) hf).2.2 hb)).mul
      ((contDiff_fiber he hb).mul
        (contDiff_fiber hL1 hb))).continuous.integrable_of_hasCompactSupport
          (hasCompactSupport_apply (hL.hasEndSupport.hasCompactSupport b) 1).mul_left.mul_left
  have i3 := ((contDiff_wirtinger hY).2.continuous.integrable_of_hasCompactSupport (μ := volume)
    (hasCompactSupport_wirtinger hYc).2).const_mul (I * √(2 * κ) * ρ * 2)
  simp only [h3]
  refine (integral_add (i1.fun_add i2) i3).trans ?_
  rw [integral_add i1 i2, integral_const_mul,
    (integral_wirtinger_eq_zero (hY.of_le (by simp)) hYc).2, mul_zero, add_zero]

/-- **The size of the derivative** of the coefficients. -/
theorem IsSheets.exists_norm_wirtingerBar_le (ha : IsSheets τ φ S a) (hκ : 0 < κ)
    (hr : HasRate μ S a n) :
    ∃ K ε S' : ℝ, 0 < ε ∧ S ≤ S' ∧ ∀ (ρ R : ℝ) (g : ℂ → ℂ → ℝ)
      (x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)) (b : ℂ) (k : ℕ), 1 ≤ ρ → S' ≤ R →
      IsNearPotential κ ρ τ φ R ε (sheetPolynomial ρ a) g → IsEndField τ φ R 1 m x →
      IsEndField τ φ R 0 (m + 1) y → (∀ b z, y b z 1 = 0) → R < b.re → k < m →
        (‖2 * wirtingerBar (fun c => coefficientPart κ (sheetPolynomial ρ a c) (g c)
            (partCutoff (sheetPolynomial ρ a c) (g c) n k) k (x c)) b‖ /
              (1 + ρ * Real.exp (-(μ * b.re))) ^ min k n) ^ 2 ≤
          K * ∫ z, (‖hessianFirst κ ρ (sheetPolynomial ρ a) g x y b z‖ ^ 2 +
            ‖hessianSecond κ ρ (sheetPolynomial ρ a) g x y b z‖ ^ 2) := by
  obtain ⟨D₀, hD₀⟩ := ha.exists_forall_slow hκ
  obtain ⟨ε, S', hε, hS, h⟩ := hD₀ (1 / 8) (by norm_num)
  obtain ⟨Z, C, hZ, h0, h0'⟩ := hr
  obtain ⟨C₁, hC₁, h1⟩ := exists_norm_coefficientPart_le hκ m |C|
  obtain ⟨C₂, hC₂, h2⟩ := exists_norm_sq_cutoff_comp_le hκ m |C|
  obtain ⟨A, hA, hA'⟩ := exists_integral_one_sub_le hκ m
  refine ⟨2 * (C₁ + 8 * C₂ * A), ε, S', hε, hS,
    fun ρ R g x y b k hρ hR hg hx hy hy0 hb hk => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hSR := hS.trans hR
  have ha' := ha.mono hSR
  have hr : HasRate μ R a n := ⟨Z, C, hZ, fun i hi b hb => h0 i hi b (hSR.trans_lt hb),
    fun i hi b hb => h0' i hi b (hSR.trans_lt hb)⟩
  have hp := ha'.isEndPair hg
  have hn := hr.X_pow_dvd ρ hb
  obtain ⟨hf, hf'⟩ := ha'.contDiffOn_partQuotient (ρ := ρ) hg.contDiffOn n k
  obtain ⟨hP, hm⟩ := monic_sheetPolynomial ρ a b
  have hh (z : ℂ) := h ρ R g b z hρ hR hg hb
  have h3 (z : ℂ) (hz : (sheetPolynomial ρ a b).eval z = 0) :
      ‖z‖ ≤ |C| * (ρ * Real.exp (-(μ * b.re))) := by
    simp only [sheetPolynomial, eval_prod, eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff,
      Finset.mem_univ, true_and, sub_eq_zero] at hz
    obtain ⟨i, rfl⟩ := hz
    rw [norm_mul, norm_real, Real.norm_of_nonneg hρ0.le, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hρ0.le
    by_cases hi : i ∈ Z
    · exact (h0' i hi b (hSR.trans_lt hb)).2.trans
        (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
    · rw [h0 i hi b (hSR.trans_lt hb), norm_zero]
      positivity
  rw [ha'.wirtingerBar_coefficientPart hg hr hx hy hy0 hb k]
  set P := sheetPolynomial ρ a
  set D := ρ * Real.exp (-(μ * b.re))
  have hF : IsEndField τ φ R 1 m (hessianFirst κ ρ P g x y) :=
    (hp.isEndField_adjointLinearised hy).smul_add (hp.isEndField_base hx).2 ρ
  have hG : IsEndField τ φ R 0 (m + 1) (hessianSecond κ ρ P g x y) :=
    (hp.isEndField_linearised hx).smul_add (hp.isEndField_base hy).1 ρ
  have hL {k l : ℤ} {x : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)} (hx : IsEndField τ φ R k l x) :
      MemLp (x b) 2 := (contDiff_fiber hx.contDiff.contDiffOn
    hb).continuous.memLp_of_hasCompactSupport (hx.hasEndSupport.hasCompactSupport b)
  have h4 := h1 (n := n) hP hm hn (by positivity) h3 (contDiff_fiber hg.contDiffOn hb)
    (fun z => (hh z).1) hk.le (hL hF)
  -- the term from the movement of the zeros
  set w : ℂ → EuclideanSpace ℂ (Fin 2) := fun z => !₂[0, conj ((ρ : ℂ)⁻¹ * (2 *
    (wirtingerBar (fun c => partQuotient (P c) (g c) n k z) b * Real.exp (-g b z))))]
  have hws : Continuous w := (contDiff_pair contDiff_const (conjCLE.contDiff.comp
    (contDiff_const.mul (contDiff_const.mul ((contDiff_fiber (contDiffOn_wirtinger_fiber
      (f := fun b => partQuotient (P b) (g b) n k) (isOpen_end R) hf).2.2 hb).mul
        (ofRealCLM.contDiff.comp (contDiff_fiber hg.contDiffOn hb).neg.exp)))))).continuous
  have h5 (z : ℂ) : ‖w z‖ ^ 2 ≤ 8 * C₂ * ((1 + D) ^ min k n) ^ 2 *
      (1 - ‖(P b).eval z * Real.exp (potential κ (P b) z)‖ ^ 2) := by
    have h5 : 0 ≤ 1 - ‖(P b).eval z * Real.exp (potential κ (P b) z)‖ ^ 2 := sub_nonneg.2
      (pow_le_one₀ (norm_nonneg _) ((potential_spec hκ hP).2.norm_le_one z))
    have h6 : ‖w z‖ ^ 2 = 4 / ρ ^ 2 *
        ‖wirtingerBar (fun c => (partCutoff (P c) (g c) n k z : ℂ)) b *
          ((P b /ₘ X ^ (m - k)).eval z / (P b).eval z) * Real.exp (-g b z)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, ← hf' b z hb]
      change ‖(0 : ℂ)‖ ^ 2 + ‖conj _‖ ^ 2 = _
      rw [norm_zero, RCLike.norm_conj, norm_mul, norm_mul 2, norm_inv, norm_real, norm_ofNat,
        Real.norm_of_nonneg hρ0.le]
      ring
    rw [h6]
    obtain hkn | hkn := lt_or_ge k n
    · have h7 := h2 hP hm hn (by positivity : 0 ≤ D) h3 hk.le hkn (hh z).1.1
        (β := fun c => endSection P g c z) rfl
        (differentiableAt_fiber_base hp.contDiffOn_section hb z).2 (hh z).2.2.1
      simp only [partCutoff_of_lt hkn, min_eq_left hkn.le]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have h8 : 0 ≤ C₂ * ((1 + D) ^ k) ^ 2 *
        (1 - ‖(P b).eval z * Real.exp (potential κ (P b) z)‖ ^ 2) := by positivity
      have h9 := mul_le_mul_of_nonneg_left (one_le_pow₀ hρ : 1 ≤ ρ ^ 2) h8
      have h10 := (le_add_of_nonneg_left (sq_nonneg _)).trans h7
      simp only [endSection] at h10
      linarith
    · simp only [partCutoff_of_le hkn]
      have h7 : wirtingerBar (fun _ => (cutoff z : ℂ)) b = 0 := by simp [wirtingerBar]
      rw [h7, zero_mul, zero_mul, norm_zero, zero_pow two_ne_zero, mul_zero]
      positivity
  obtain ⟨l1, l2⟩ := memLp_of_norm_sq_le (potential_spec hκ hP).2 hws h5
  have h6 : ∫ z, 2 * wirtingerBar (fun c => partQuotient (P c) (g c) n k z) b *
      (Real.exp (-g b z) * linearised κ (realConnection (g b)) (endSection P g b) (x b) z 1) =
      ∫ z, inner ℂ (w z) (hessianSecond κ ρ P g x y b z) := by
    refine integral_congr_ae (.of_forall fun z => ((PiLp.inner_apply _ _).trans ?_).symm)
    have h6 : hessianSecond κ ρ P g x y b z 1 = ρ * linearised κ (realConnection (g b))
        (endSection P g b) (x b) z 1 + (2 * wirtinger (fun c => y c z 1) b -
          I * conj (realConnection (fun c => g c z) b) * y b z 1) := rfl
    rw [Fin.sum_univ_two, RCLike.inner_apply, RCLike.inner_apply, h6]
    simp only [hy0, (wirtinger_zero b).1]
    change _ * conj (0 : ℂ) + _ * conj (conj _) = _
    rw [conj_conj, map_zero]
    have := ofReal_ne_zero.2 hρ0.ne'
    field_simp
    ring
  have h7 := norm_integral_inner_sq_le l1 (hL hG)
  rw [← h6] at h7
  have h8 := l2.trans (mul_le_mul_of_nonneg_left (hA' hP hm) (by positivity))
  rw [div_pow, div_le_iff₀ (by positivity), integral_add ((hL hF).integrable_norm_pow two_ne_zero)
    ((hL hG).integrable_norm_pow two_ne_zero)]
  have h9 : 0 ≤ ∫ z, ‖hessianFirst κ ρ P g x y b z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
  have h10 : 0 ≤ ∫ z, ‖hessianSecond κ ρ P g x y b z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
  have h11 := h7.trans (mul_le_mul_of_nonneg_right h8 h10)
  have h12 {u v : ℂ} {s t : ℝ} (hu : ‖u‖ ^ 2 ≤ s) (hv : ‖v‖ ^ 2 ≤ t) :
      ‖u + v‖ ^ 2 ≤ 2 * (s + t) := by
    have h13 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
    linarith [sq_nonneg (‖u‖ - ‖v‖)]
  refine (h12 h4 h11).trans ?_
  have h13 : 0 ≤ ((1 + D) ^ min k n) ^ 2 * (C₁ * (∫ z, ‖hessianSecond κ ρ P g x y b z‖ ^ 2) +
      8 * C₂ * A * ∫ z, ‖hessianFirst κ ρ P g x y b z‖ ^ 2) := by positivity
  linarith

end SeibergWitten.VortexEnd
