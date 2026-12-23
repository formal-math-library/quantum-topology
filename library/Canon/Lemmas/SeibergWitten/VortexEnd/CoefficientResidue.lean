/-
The coefficients of a zero mode are the coefficients of its polynomial.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.CoefficientSections

/-!
# The coefficients of a zero mode

A zero mode of a vortex is given by a polynomial. We show that the integrals of `VortexEnd.Hessian`
are the coefficients of this polynomial, up to the factor `-2 π`: they are residues at infinity.

## Main results

* `SeibergWitten.VortexEnd.integral_wirtingerBar_div_of_tendsto`: the formula of Cauchy and Pompeiu
  for a function with a limit at infinity.
* `SeibergWitten.VortexEnd.coefficientPart_eq_coeff`: the coefficients of a zero mode.
-/

open Complex Filter MeasureTheory Polynomial SeibergWitten.PlaneVortex StableMappingClass.Moduli
open Topology
open scoped ContDiff Real

noncomputable section

namespace SeibergWitten.VortexEnd

/-- **The formula of Cauchy and Pompeiu** for a function with a limit at infinity. -/
theorem integral_wirtingerBar_div_of_tendsto {f : ℂ → ℂ} {c : ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport (wirtingerBar f)) (h : Tendsto f (cocompact ℂ) (𝓝 c)) :
    ∫ z, wirtingerBar f z / z = π * (c - f 0) := by
  have hσ := (contDiff_wirtinger hf).2
  obtain ⟨hu, hub⟩ := MeasurableRiemann.contDiff_cauchyTransform hσ hc
  have h0 := MeasurableRiemann.cauchyTransform_apply (wirtingerBar f) 0
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  have hu0 : Tendsto (MeasurableRiemann.cauchyTransform (wirtingerBar f)) (cocompact ℂ) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_atTop_add_const_right _ (-R)
      tendsto_norm_cocompact_atTop).const_div_atTop (π⁻¹ * ∫ z, ‖wirtingerBar f z‖))
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop R] with z hz
    exact MeasurableRiemann.norm_cauchyTransform_le (hσ.continuous.integrable_of_hasCompactSupport
      hc) (ae_of_all _ fun w hw => image_eq_zero_of_notMem_tsupport fun h1 =>
        hw.not_ge (mem_closedBall_zero_iff.1 (hR h1))) hz
  set u := MeasurableRiemann.cauchyTransform (wirtingerBar f)
  have hd : Differentiable ℂ fun z => f z + -1 * u z := fun z => by
    have h1 := hf.differentiable (by simp) z
    have h2 := hu.differentiable (by simp) z
    refine differentiableAt_of_wirtingerBar_eq_zero (h1.add (h2.const_mul _)) ?_
    rw [(wirtinger_add h1 (h2.const_mul _)).2, (wirtinger_const_mul _ h2).2, hub]
    ring
  have h1 := congrFun (hd.eq_const_of_tendsto_cocompact (h.add (hu0.const_mul (-1)))) 0
  simp only [h0, zero_sub, div_neg, integral_neg, mul_zero, add_zero, Function.const_apply] at h1
  rw [← h1]
  field_simp
  ring

variable {κ : ℝ} {P R : ℂ[X]} {m n k : ℕ} {g : ℂ → ℝ} {y : ℂ → EuclideanSpace ℂ (Fin 2)}

/-- The quotients of `P` and `R` by a power of `X` give the quotient of `R` by `P` up to an error
that is small at infinity. -/
theorem degree_mul_divByMonic_sub_lt (hm : P.natDegree = m) (hk : k < m) (hR : R.degree < m) :
    (X * (P /ₘ X ^ (m - k) * R - R /ₘ X ^ (m - k) * P) - C (R.coeff (m - 1 - k)) * P).degree <
      (m : WithBot ℕ) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = k + (j + 1) := ⟨m - k - 1, by omega⟩
  have e1 : k + (j + 1) - k = j + 1 := by omega
  have e2 : k + (j + 1) - 1 - k = j := by omega
  rw [e1, e2]
  have hX {p q : ℂ[X]} {a b : ℕ} (hp : p.degree < a) (hq : q.degree < b) :
      (X * p * q).degree < ((a + b : ℕ) : WithBot ℕ) := by
    rcases eq_or_ne p 0 with rfl | hp0
    · simp
    rcases eq_or_ne q 0 with rfl | hq0
    · simp
    rw [← natDegree_lt_iff_degree_lt hp0] at hp
    rw [← natDegree_lt_iff_degree_lt hq0] at hq
    rw [← natDegree_lt_iff_degree_lt (mul_ne_zero (mul_ne_zero X_ne_zero hp0) hq0),
      natDegree_mul (mul_ne_zero X_ne_zero hp0) hq0, natDegree_mul X_ne_zero hp0, natDegree_X]
    omega
  have h1 := modByMonic_add_div P (X ^ (j + 1))
  have h2 := modByMonic_add_div R (X ^ (j + 1))
  have h3 (P : ℂ[X]) : (P %ₘ X ^ (j + 1)).degree < ((j + 1 : ℕ) : WithBot ℕ) :=
    (degree_modByMonic_lt P (monic_X_pow _)).trans_eq (degree_X_pow _)
  have hQ : (P /ₘ X ^ (j + 1)).degree < ((k + 1 : ℕ) : WithBot ℕ) :=
    (degree_lt_iff_coeff_zero _ _).2 fun i hi => by
      rw [coeff_divByMonic_X_pow, coeff_eq_zero_of_natDegree_lt (by omega)]
  have hT : (R /ₘ X ^ (j + 1)).degree < k := (degree_lt_iff_coeff_zero _ _).2 fun i hi => by
    rw [coeff_divByMonic_X_pow]
    exact (degree_lt_iff_coeff_zero _ _).1 hR _ (by omega)
  have hs : (R %ₘ X ^ (j + 1) - C (R.coeff j) * X ^ j).degree < (j : WithBot ℕ) :=
    (degree_lt_iff_coeff_zero _ _).2 fun i hi => by
      rw [coeff_sub, coeff_C_mul, coeff_X_pow]
      rcases hi.eq_or_lt with rfl | hi
      · have h4 := congrArg (coeff · j) h2
        simp only [coeff_add, coeff_X_pow_mul', if_neg j.not_succ_le_self, add_zero] at h4
        rw [h4, if_pos rfl, mul_one, sub_self]
      · rw [(degree_lt_iff_coeff_zero _ _).1 (h3 R) i hi, if_neg hi.ne', mul_zero, sub_zero]
  have e3 : k + 1 + j = k + (j + 1) := by omega
  have h4 := hX hQ hs
  have h5 := hX hT (h3 P)
  have h6 : (P %ₘ X ^ (j + 1)).degree < ((k + (j + 1) : ℕ) : WithBot ℕ) :=
    (h3 P).trans_le (by exact_mod_cast Nat.le_add_left _ _)
  rw [e3] at h4
  rw [← mem_degreeLT] at h4 h5 h6 ⊢
  have h7 := sub_mem (sub_mem h4 h5) (Submodule.smul_mem _ (R.coeff j) h6)
  convert h7 using 1
  rw [smul_eq_C_mul]
  linear_combination C (R.coeff j) * h1 - X * (P /ₘ X ^ (j + 1)) * h2 + X * (R /ₘ X ^ (j + 1)) * h1

/-- The cut-off functions are one far away. -/
theorem eventually_partCutoff_eq (hκ : 0 < κ) (hP : P.Monic) (hg : ContDiff ℝ ∞ g)
    (hgk : ∀ z, |g z - potential κ P z| ≤ 1 / 8) (n k : ℕ) : ∀ᶠ z in cocompact ℂ,
      partCutoff P g n k z = 1 ∧ wirtingerBar (fun w => (partCutoff P g n k w : ℂ)) z = 0 := by
  obtain ⟨C, -, h1⟩ := exists_norm_wirtingerBar_cutoff_comp_le
  obtain h | h := lt_or_ge k n
  · rw [partCutoff_of_lt h]
    have h2 := ((potential_spec hκ hP).2.tendsto_norm hκ).pow 2
    rw [one_pow] at h2
    filter_upwards [h2.eventually_const_lt (show (8 / 9 : ℝ) < 1 by norm_num)] with z hz
    have h3 : 1 / 2 ≤ ‖P.eval z * (Real.exp (g z) : ℂ)‖ ^ 2 := by
      by_contra! h3
      linarith [one_le_of_norm_sq_lt (hgk z) h3]
    have h4 : DifferentiableAt ℝ (fun w => P.eval w * (Real.exp (g w) : ℂ)) z :=
      (P.differentiableAt.restrictScalars ℝ).fun_mul
        (ofRealCLM.differentiableAt.comp z (hg.differentiable (by simp) z).exp)
    exact ⟨cutoff_eq_one h3, (h1 h4).2 (.inr h3)⟩
  · rw [partCutoff_of_le h]
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop 1] with z hz
    have h3 : 1 / 2 ≤ ‖z‖ ^ 2 := by nlinarith
    exact ⟨cutoff_eq_one h3, (h1 (β := id) differentiableAt_id).2 (.inr h3)⟩

theorem contDiff_partQuotient (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (partQuotient P g n k) := by
  obtain h | h := lt_or_ge k n
  · convert (contDiff_cutoff_mul_div hg P (P /ₘ X ^ (P.natDegree - k))).1 using 2 with z
    rw [partQuotient, if_pos h, partCutoff_of_lt h]
  · convert (contDiff_cutoff_mul_inv_pow (P.natDegree - k)).1 using 2 with z
    rw [partQuotient, if_neg h.not_gt, partCutoff_of_le h]

/-- The quotients are not cut off far away. -/
theorem eventually_partQuotient (hκ : 0 < κ) (hP : P.Monic) (hn : X ^ (P.natDegree - n) ∣ P)
    (hg : ContDiff ℝ ∞ g) (hgk : ∀ z, |g z - potential κ P z| ≤ 1 / 8) (k : ℕ) :
    ∀ᶠ z in cocompact ℂ, P.eval z ≠ 0 ∧
      P.eval z * partQuotient P g n k z = (P /ₘ X ^ (P.natDegree - k)).eval z ∧
        wirtingerBar (partQuotient P g n k) z = 0 := by
  have h1 {P : ℂ[X]} (hP : P ≠ 0) : ∀ᶠ z in cocompact ℂ, P.eval z ≠ 0 :=
    (finite_setOfPred_isRoot hP).isCompact.compl_mem_cocompact
  have h2 : P /ₘ X ^ (P.natDegree - k) ≠ 0 := by
    rw [Ne, divByMonic_eq_zero_iff (monic_X_pow _), degree_X_pow, degree_eq_natDegree hP.ne_zero]
    exact_mod_cast (Nat.sub_le _ _).not_gt
  filter_upwards [h1 hP.ne_zero, h1 h2, eventually_partCutoff_eq hκ hP hg hgk n k]
    with z h3 h4 ⟨h5, h6⟩
  obtain ⟨h7, h8⟩ := partQuotient_spec (k := k) hg hn z
  rw [h5, ofReal_one, one_mul] at h7
  exact ⟨h3, h7, by rw [h8 h4, h6, zero_mul]⟩

/-- **The coefficients of a zero mode** are residues at infinity. -/
theorem coefficientPart_eq_coeff {γ : ℂ → ℂ} (hκ : 0 < κ) (hP : P.Monic) (hm : P.natDegree = m)
    (hn : X ^ (m - n) ∣ P) (hk : k < m) (hR : R.degree < m) (hg : ContDiff ℝ ∞ g)
    (hgk : ∀ z, |g z - potential κ P z| ≤ 1 / 8) (hγ : ContDiff ℝ ∞ γ)
    (hy : ∀ z, I * √(2 * κ) * y z 0 = 2 * wirtingerBar γ z ∧
      Real.exp (-g z) * y z 1 = R.eval z + P.eval z * γ z) :
    coefficientPart κ P g (partCutoff P g n k) k y = -(2 * π) * R.coeff (m - 1 - k) := by
  have h1 := degree_mul_divByMonic_sub_lt hm hk hR
  subst hm
  rw [coefficientPart_eq hg hP hn]
  have hf := contDiff_partQuotient (P := P) (n := n) (k := k) hg
  set f := partQuotient P g n k
  have hd (P : ℂ[X]) : ContDiff ℝ ∞ fun z => P.eval z :=
    (P.differentiable.contDiff (n := ∞)).restrict_scalars ℝ
  set Q := P /ₘ X ^ (P.natDegree - k)
  set T := R /ₘ X ^ (P.natDegree - k)
  set F : ℂ → ℂ := fun z => Q.eval z * γ z + T.eval z + -1 * ((P.eval z * γ z + R.eval z) * f z)
    with hF
  have hFs : ContDiff ℝ ∞ F := (((hd Q).mul hγ).add (hd T)).add
    (contDiff_const.mul ((((hd P).mul hγ).add (hd R)).mul hf))
  have hFb (z : ℂ) : wirtingerBar F z = (Q.eval z - P.eval z * f z) * wirtingerBar γ z -
      (R.eval z + P.eval z * γ z) * wirtingerBar f z := by
    have d1 (P : ℂ[X]) := P.differentiable.differentiableAt (x := z)
    have d2 (P : ℂ[X]) := (d1 P).restrictScalars ℝ
    have d3 := hf.differentiable (by simp) z
    have d4 := hγ.differentiable (by simp) z
    have d5 := ((d2 P).fun_mul d4).fun_add (d2 R)
    have d6 := (d2 Q).fun_mul d4
    rw [hF, (wirtinger_add (d6.fun_add (d2 T)) ((d5.fun_mul d3).const_mul _)).2,
      (wirtinger_add d6 (d2 T)).2, (wirtinger_mul (d2 Q) d4).2,
      (wirtinger_const_mul _ (d5.fun_mul d3)).2, (wirtinger_mul d5 d3).2,
      (wirtinger_add ((d2 P).fun_mul d4) (d2 R)).2, (wirtinger_mul (d2 P) d4).2,
      (wirtinger_of_differentiableAt (d1 P)).2, (wirtinger_of_differentiableAt (d1 Q)).2,
      (wirtinger_of_differentiableAt (d1 R)).2, (wirtinger_of_differentiableAt (d1 T)).2]
    ring
  have h2 (z : ℂ) : wirtingerBar (fun z => z * F z) z = z * wirtingerBar F z := by
    have d1 : DifferentiableAt ℂ (fun z : ℂ => z) z := differentiableAt_id
    rw [(wirtinger_mul (d1.restrictScalars ℝ) (hFs.differentiable (by simp) z)).2,
      (wirtinger_of_differentiableAt d1).2, zero_mul, zero_add]
  have h3 := eventually_partQuotient hκ hP hn hg hgk k
  have h4 : HasCompactSupport (wirtingerBar fun z => z * F z) := by
    rw [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact]
    filter_upwards [h3] with z ⟨_, h5, h6⟩
    rw [h2, hFb, h5, h6, sub_self, zero_mul, mul_zero, sub_zero, mul_zero, Pi.zero_apply]
  have h5 : Tendsto (fun z => z * F z) (cocompact ℂ) (𝓝 (-R.coeff (P.natDegree - 1 - k))) := by
    have h6 := (isLittleO_cobounded_of_degree_lt (h1.trans_eq
      (degree_eq_natDegree hP.ne_zero).symm)).tendsto_div_nhds_zero
    rw [Metric.cobounded_eq_cocompact] at h6
    have h7 := (h6.add_const (R.coeff (P.natDegree - 1 - k))).neg
    rw [zero_add] at h7
    refine h7.congr' (h3.mono fun z ⟨h8, h9, _⟩ => ?_)
    simp only [hF, eval_sub, eval_mul, eval_X, eval_C]
    field_simp
    linear_combination (z * (P.eval z * γ z + R.eval z)) * h9
  have h6 := integral_wirtingerBar_div_of_tendsto (contDiff_fun_id.mul hFs) h4 h5
  rw [zero_mul, sub_zero, mul_neg] at h6
  rw [neg_mul, mul_assoc, ← mul_neg, ← h6, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℂ))] with z hz
  rw [h2, hFb, mul_div_cancel_left₀ _ hz, (hy z).1, (hy z).2]
  ring

end SeibergWitten.VortexEnd
