/-
The linearised vortex equation and polynomials.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.LowerBound
import Canon.Lemmas.SeibergWitten.PlaneVortex.ModeSize
import Canon.Lemmas.SeibergWitten.VortexEnd.ModeGauge

/-!
# The linearised vortex equation and polynomials

The linearised vortex equation is bounded below off the variations of the vortex along polynomials,
and its adjoint is bounded below.  The constants depend on the degree of the vortex only, and the
section may be close to a vortex instead.

## Main results

* `SeibergWitten.VortexEnd.exists_norm_integral_inner_polynomialMode_le`: scalar products with zero
  modes.
* `SeibergWitten.VortexEnd.exists_integral_norm_sq_le`: the lower bounds.
-/

open Complex MeasureTheory Polynomial SeibergWitten.PlaneVortex StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.VortexEnd

variable {κ : ℝ} {P R : ℂ[X]} {m : ℕ} {g k : ℂ → ℝ} {x : ℂ → EuclideanSpace ℂ (Fin 2)}

/-- The variations are homogeneous in the polynomial. -/
theorem mode_smul (c : ℂ) (P R : ℂ[X]) (g : ℂ → ℝ) (z : ℂ) :
    mode κ P g (c • R) z = c • mode κ P g R z := by
  ext i
  fin_cases i <;> simp [mode] <;> ring

/-- The scalar product with a variation, for polynomials of any size. -/
theorem norm_integral_inner_mode_le {N M : ℝ} (hN : ∀ R : ℂ[X], R.degree < m →
      (∀ z, ‖R.eval z‖ * Real.exp (k z) ≤ 1) → ‖∫ z, inner ℂ (mode κ P g R z) (x z)‖ ≤ N)
    (hR : R.degree < m) (hM : ∀ z, ‖R.eval z‖ * Real.exp (k z) ≤ M) :
    ‖∫ z, inner ℂ (mode κ P g R z) (x z)‖ ≤ M * N := by
  have hM0 : 0 ≤ M := (by positivity : (0 : ℝ) ≤ _).trans (hM 0)
  rcases hM0.eq_or_lt with h | h
  · have h1 : R = 0 := Polynomial.funext fun z => by
      have h2 := hM z
      rw [← h] at h2
      simpa using nonpos_of_mul_nonpos_left h2 (Real.exp_pos _)
    have h2 (z : ℂ) : mode κ P g R z = 0 := by
      have h3 := mode_smul (κ := κ) 0 P R g z
      rwa [zero_smul, zero_smul, ← h1] at h3
    simp [h2, ← h]
  · have h1 := hN (((M : ℂ)⁻¹) • R) ((degree_smul_le _ _).trans_lt hR) fun z => by
      rw [eval_smul, smul_eq_mul, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hM0, mul_assoc,
        inv_mul_le_iff₀ h, mul_one]
      exact hM z
    simp only [mode_smul, inner_smul_left, integral_const_mul, norm_mul, norm_conj, norm_inv,
      norm_real, Real.norm_of_nonneg hM0] at h1
    rwa [inv_mul_le_iff₀ h] at h1

/-- **The scalar product with a zero mode** is bounded by those with the variations of `P exp g` and
by the linearised equation. -/
theorem exists_norm_integral_inner_polynomialMode_le (hκ : 0 < κ) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {P R : ℂ[X]} {g : ℂ → ℝ} {ε N : ℝ} {x : ℂ → EuclideanSpace ℂ (Fin 2)}, P.Monic →
      P.natDegree = m → R.degree < m → ContDiff ℝ ∞ g → ε ≤ 1 / 8 →
      (∀ z, |g z - potential κ P z| ≤ ε) → ContDiff ℝ ∞ x → HasCompactSupport x →
      (∀ R : ℂ[X], R.degree < m → (∀ z, ‖R.eval z‖ * Real.exp (potential κ P z) ≤ 1) →
        ‖∫ z, inner ℂ (mode κ P g R z) (x z)‖ ≤ N) →
      ‖∫ z, inner ℂ (polynomialMode κ (fun z => potential κ P z) P R z) (x z)‖ ^ 2 ≤
        C * (N ^ 2 + ε ^ 2 * (∫ z, ‖x z‖ ^ 2) +
          ∫ z, ‖linearised κ (realConnection (potential κ P))
            (fun w => P.eval w * Real.exp (potential κ P w)) x z‖ ^ 2) *
          ∫ z, ‖polynomialMode κ (fun z => potential κ P z) P R z‖ ^ 2 := by
  obtain ⟨A, hA, hγ⟩ := exists_norm_variation_le hκ m
  obtain ⟨C₁, hC₁, hM⟩ := exists_norm_eval_mul_exp_le_sqrt hκ m
  obtain ⟨B, hB, hu⟩ := exists_integral_one_sub_le hκ m
  refine ⟨3 * (C₁ ^ 2 + 36 * C₁ ^ 2 * B + (2 / κ + 9 * (A + 3) ^ 2 / (2 * κ) * C₁ ^ 2 * B)),
    by positivity, fun {P R g ε N x} hP hm hR hg hε hgk hx hc hN => ?_⟩
  have hR' : R.degree < P.degree := by rwa [degree_eq_natDegree hP.ne_zero, hm]
  obtain ⟨hk, hv⟩ := potential_spec hκ hP
  have hu' := hu hP hm
  have hq := hv.contDiff_connection
  have hα := hv.contDiff_section
  set k := potential κ P
  set e := polynomialMode κ (fun z => k z) P R
  have he : e ∈ zeroModes κ _ _ := hv.polynomialMode_mem_zeroModes hκ hP hR'
    (ofRealCLM.contDiff.comp hk) fun z => by rw [ofReal_exp]
  have hei : Integrable fun z => ‖e z‖ ^ 2 := he.2.1.integrable_norm_pow two_ne_zero
  set E := ∫ z, ‖e z‖ ^ 2
  have hE : 0 ≤ E := integral_nonneg fun z => sq_nonneg _
  obtain ⟨M, hM0, hME, hRM⟩ : ∃ M, 0 ≤ M ∧ M ^ 2 = C₁ ^ 2 * E ∧
      ∀ z, ‖R.eval z‖ * Real.exp (k z) ≤ M :=
    ⟨C₁ * √E, by positivity, by rw [mul_pow, Real.sq_sqrt hE], hM hP hm hR'⟩
  have hγM (z : ℂ) : ‖variation κ P R z‖ ≤ A * M := by
    refine le_of_forall_pos_le_add fun t ht => ?_
    have h1 := (hγ hP hm hR' (show 0 < M + t / (A + 1) by positivity)
      (fun z => (hRM z).trans (le_add_of_nonneg_right (by positivity))) z).1
    have h2 : A * (t / (A + 1)) ≤ t := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hy : ContDiff ℝ ∞ fun z => (!₂[modeGauge κ P g R z, 0] : EuclideanSpace ℂ (Fin 2)) :=
    contDiff_pair (contDiff_modeGauge hκ hP hR' hg) contDiff_const
  set y : ℂ → EuclideanSpace ℂ (Fin 2) := fun z => !₂[modeGauge κ P g R z, 0]
  set r : ℂ → EuclideanSpace ℂ (Fin 2) := fun z => !₂[0, (1 - cutoff (P.eval z * Real.exp (g z))) *
        (R.eval z * Real.exp (k z) - R.eval z * Real.exp (g z))]
  have hge {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (P : ℂ[X]) :
      ContDiff ℝ ∞ fun z => P.eval z * Real.exp (g z) :=
    ((P.differentiable.contDiff (n := ∞)).restrict_scalars ℝ).mul (ofRealCLM.contDiff.comp hg.exp)
  have hr : Continuous r := (contDiff_pair contDiff_const ((contDiff_const.sub
    (ofRealCLM.contDiff.comp (contDiff_cutoff.comp (hge hg P)))).mul
      ((hge hk R).sub (hge hg R)))).continuous
  have hy2 (z : ℂ) : ‖y z‖ ^ 2 ≤ 2 / κ * ‖e z‖ ^ 2 + 9 * (A + 3) ^ 2 / (2 * κ) * M ^ 2 *
      (1 - ‖P.eval z * Real.exp (k z)‖ ^ 2) := by
    have h1 : ‖y z‖ ^ 2 = ‖modeGauge κ P g R z‖ ^ 2 := by
      simp [y, EuclideanSpace.norm_sq_eq]
    exact h1.trans_le (norm_sq_modeGauge_le hκ hM0 (hRM z) (hγM z) ((hgk z).trans hε)
      (hv.norm_le_one z))
  have hr2 (z : ℂ) : ‖r z‖ ^ 2 ≤ 36 * ε ^ 2 * M ^ 2 *
      (1 - ‖P.eval z * Real.exp (k z)‖ ^ 2) := by
    have h0 : 0 ≤ 1 - ‖P.eval z * Real.exp (k z)‖ ^ 2 :=
      sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) (hv.norm_le_one z))
    have h1 : ‖r z‖ ^ 2 = (1 - cutoff (P.eval z * Real.exp (g z))) ^ 2 *
        ‖R.eval z * Real.exp (g z) - R.eval z * Real.exp (k z)‖ ^ 2 := by
      have h2 : ‖(1 - cutoff (P.eval z * Real.exp (g z)) : ℂ)‖ ^ 2 =
          (1 - cutoff (P.eval z * Real.exp (g z))) ^ 2 := by
        rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, sq_abs]
      rw [← h2, ← mul_pow, norm_sub_rev (R.eval z * _), ← norm_mul, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two]
      simp [r]
    rw [h1]
    rcases le_or_gt (1 / 2) (‖P.eval z * Real.exp (g z)‖ ^ 2) with h2 | h2
    · rw [cutoff_eq_one h2, sub_self, zero_pow two_ne_zero, zero_mul]
      positivity
    · have h3 := cutoff_mem (P.eval z * Real.exp (g z))
      have h4 : ‖R.eval z * Real.exp (g z) - R.eval z * Real.exp (k z)‖ ≤ 2 * ε * M := by
        refine (norm_exp_sub_exp_le (hgk z) (by linarith) (R.eval z)).trans ?_
        have h5 := (abs_nonneg _).trans (hgk z)
        rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        gcongr
        exact hRM z
      calc _ ≤ 1 * (2 * ε * M) ^ 2 := by
            gcongr
            exact pow_le_one₀ (by linarith [h3.2]) (by linarith [h3.1])
        _ ≤ (2 * ε * M) ^ 2 * (9 * (1 - ‖P.eval z * Real.exp (k z)‖ ^ 2)) := by
            rw [one_mul]
            exact le_mul_of_one_le_right (sq_nonneg _) (one_le_of_norm_sq_lt ((hgk z).trans hε) h2)
        _ = _ := by ring
  have hyi := (hei.const_mul (2 / κ)).add
    (hv.integrable.const_mul (9 * (A + 3) ^ 2 / (2 * κ) * M ^ 2))
  have hri := hv.integrable.const_mul (36 * ε ^ 2 * M ^ 2)
  have hyL : MemLp y 2 := (memLp_two_iff_integrable_sq_norm hy.continuous.aestronglyMeasurable).2
    (hyi.mono' (hy.continuous.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hy2 z))
  have hrL : MemLp r 2 := (memLp_two_iff_integrable_sq_norm hr.aestronglyMeasurable).2
    (hri.mono' (hr.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hr2 z))
  have hxL : MemLp x 2 := hx.continuous.memLp_of_hasCompactSupport hc
  have hY : ∫ z, ‖y z‖ ^ 2 ≤ (2 / κ + 9 * (A + 3) ^ 2 / (2 * κ) * C₁ ^ 2 * B) * E := by
    refine (integral_mono (hyL.integrable_norm_pow two_ne_zero) hyi hy2).trans ?_
    rw [integral_add' (hei.const_mul _) (hv.integrable.const_mul _), integral_const_mul,
      integral_const_mul, hME]
    have h1 := mul_le_mul_of_nonneg_left hu'
      (show 0 ≤ 9 * (A + 3) ^ 2 / (2 * κ) * (C₁ ^ 2 * E) by positivity)
    linarith
  have hRr : ∫ z, ‖r z‖ ^ 2 ≤ 36 * C₁ ^ 2 * B * ε ^ 2 * E := by
    refine (integral_mono (hrL.integrable_norm_pow two_ne_zero) hri hr2).trans ?_
    rw [integral_const_mul, hME]
    have h1 := mul_le_mul_of_nonneg_left hu' (show 0 ≤ 36 * ε ^ 2 * (C₁ ^ 2 * E) by positivity)
    linarith
  have hLx : MemLp (linearised κ (realConnection k) (fun w => P.eval w * Real.exp (k w)) x) 2 :=
    (contDiff_linearised hq hα hx).continuous.memLp_of_hasCompactSupport
      (hasCompactSupport_linearised hc)
  have h1 := norm_integral_inner_mode_le (κ := κ) (k := k) hN hR hRM
  have h2 : ‖∫ z, inner ℂ (adjointLinearised κ (realConnection k)
      (fun w => P.eval w * Real.exp (k w)) y z) (x z)‖ ^ 2 ≤
        (∫ z, ‖linearised κ (realConnection k) (fun w => P.eval w * Real.exp (k w)) x z‖ ^ 2) *
          ∫ z, ‖y z‖ ^ 2 := by
    refine le_trans (le_of_eq ?_) (norm_integral_inner_sq_le hLx hyL)
    rw [integral_inner_linearised hq hα hx hy (.inl hc), ← norm_conj, ← integral_conj]
    simp only [inner_conj_symm]
  have h3 := norm_integral_inner_sq_le hrL hxL
  have h4 : ∫ z, inner ℂ (e z) (x z) = (∫ z, inner ℂ (mode κ P g R z) (x z)) +
      (∫ z, inner ℂ (adjointLinearised κ (realConnection k)
        (fun w => P.eval w * Real.exp (k w)) y z) (x z)) + ∫ z, inner ℂ (r z) (x z) := by
    have h5 (z : ℂ) : e z = mode κ P g R z + adjointLinearised κ (realConnection k)
        (fun w => P.eval w * Real.exp (k w)) y z + r z := polynomialMode_eq hκ hP hR' hg z
    have h6 := (contDiff_adjointLinearised (κ := κ) hq hα hy).continuous
    have h7 : Continuous (mode κ P g R) := ((he.1.continuous.sub h6).sub hr).congr fun z => by
      rw [Pi.sub_apply, Pi.sub_apply, h5]
      abel
    have hi {f : ℂ → EuclideanSpace ℂ (Fin 2)} (hf : Continuous f) :
        Integrable fun z => inner ℂ (f z) (x z) :=
      (hf.inner hx.continuous).integrable_of_hasCompactSupport
        (hc.mono fun z (hz : inner ℂ (f z) (x z) ≠ 0) h0 => hz (by rw [h0, inner_zero_right]))
    rw [← integral_add (hi h7) (hi h6), ← integral_add ((hi h7).fun_add (hi h6)) (hi hr)]
    simp only [h5, inner_add_left]
  rw [h4]
  have h5 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [mul_pow, hME] at h5
  set X := ∫ z, ‖x z‖ ^ 2
  set D := ∫ z, ‖linearised κ (realConnection k) (fun w => P.eval w * Real.exp (k w)) x z‖ ^ 2
  have hX : 0 ≤ X := integral_nonneg fun z => sq_nonneg _
  have hD : 0 ≤ D := integral_nonneg fun z => sq_nonneg _
  have h6 := h2.trans (mul_le_mul_of_nonneg_left hY hD)
  have h7 := h3.trans (mul_le_mul_of_nonneg_right hRr hX)
  have h8 (a b c : ℂ) : ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
    have h9 := pow_le_pow_left₀ (norm_nonneg _) (norm_add₃_le (a := a) (b := b) (c := c)) 2
    linarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]
  refine (h8 _ _ _).trans ?_
  set K := 2 / κ + 9 * (A + 3) ^ 2 / (2 * κ) * C₁ ^ 2 * B
  have h9 : 0 ≤ 3 * E * ((36 * C₁ ^ 2 * B + K) * N ^ 2 + (C₁ ^ 2 + K) * (ε ^ 2 * X) +
      (C₁ ^ 2 + 36 * C₁ ^ 2 * B) * D) := by positivity
  linarith

/-- **The linearised vortex equation and polynomials**: near a vortex of degree `m` the adjoint is
bounded below, and so is the equation itself off the variations along polynomials. -/
theorem exists_integral_norm_sq_le {κ : ℝ} (hκ : 0 < κ) (m : ℕ) :
    ∃ K ε : ℝ, 0 < ε ∧ ∀ {P : ℂ[X]} {g : ℂ → ℝ}, P.Monic → P.natDegree = m → ContDiff ℝ ∞ g →
      (∀ z, |g z - potential κ P z| ≤ ε ∧ ‖fderiv ℝ (fun w => g w - potential κ P w) z‖ ≤ ε) →
        ∀ x : ℂ → EuclideanSpace ℂ (Fin 2), ContDiff ℝ ∞ x → HasCompactSupport x →
          ∫ z, ‖x z‖ ^ 2 ≤ K * ∫ z, ‖adjointLinearised κ (realConnection g)
            (fun w => P.eval w * Real.exp (g w)) x z‖ ^ 2 ∧
          ∀ N : ℝ, (∀ R : ℂ[X], R.degree < m →
              (∀ z, ‖R.eval z‖ * Real.exp (potential κ P z) ≤ 1) →
                ‖∫ z, inner ℂ (mode κ P g R z) (x z)‖ ≤ N) →
            ∫ z, ‖x z‖ ^ 2 ≤ K * ((∫ z, ‖linearised κ (realConnection g)
              (fun w => P.eval w * Real.exp (g w)) x z‖ ^ 2) + N ^ 2) := by
  obtain ⟨B, hB, hu⟩ := exists_integral_one_sub_le hκ m
  obtain ⟨c₁, hc₁, h₁⟩ := exists_le_adjointLinearised hκ B
  obtain ⟨c₂, hc₂, h₂⟩ := exists_le_linearised hκ B
  obtain ⟨C, hC, hle⟩ := exists_norm_integral_inner_polynomialMode_le hκ m
  set L := (2 * √(2 * κ) + 1) * 2
  set Q := 2 * L ^ 2 * (1 + C) + C
  have hQ : 0 ≤ Q := by positivity
  set c := min c₁ c₂
  have hc : 0 < c := lt_min hc₁ hc₂
  refine ⟨4 * (1 + C) / c, min (1 / 8) (c / (2 * (Q + 1))), lt_min (by norm_num) (by positivity),
    fun {P g} hP hm hg hgk x hx hxc => ?_⟩
  have hε : min (1 / 8) (c / (2 * (Q + 1))) ≤ 1 / 8 := min_le_left _ _
  have hε' : min (1 / 8) (c / (2 * (Q + 1))) * (2 * (Q + 1)) ≤ c :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hε0 : 0 < min (1 / 8) (c / (2 * (Q + 1))) := lt_min (by norm_num) (by positivity)
  set ε := min (1 / 8) (c / (2 * (Q + 1)))
  obtain ⟨hk, hv⟩ := potential_spec hκ hP
  have hd : ContDiff ℝ ∞ fun z => P.eval z :=
    (P.differentiable.contDiff (n := ∞)).restrict_scalars ℝ
  have hqg : ContDiff ℝ ∞ (realConnection g) :=
    (contDiff_const.mul (contDiff_wirtinger (ofRealCLM.contDiff.comp hg)).2).neg
  have hαg : ContDiff ℝ ∞ fun w => P.eval w * Real.exp (g w) :=
    hd.mul (ofRealCLM.contDiff.comp hg.exp)
  have hsub (z : ℂ) := norm_linearised_sub_le (κ := κ) (z := z) (ε := 2 * ε)
    (q := realConnection g) (q' := realConnection (potential κ P))
    (α := fun w => P.eval w * Real.exp (g w))
    (α' := fun w => P.eval w * Real.exp (potential κ P w)) x
    ((norm_realConnection_sub_le (hg.differentiable (by simp) z)
      (hk.differentiable (by simp) z)).trans (mul_le_mul_of_nonneg_left (hgk z).2 zero_le_two))
    ((norm_exp_sub_exp_le (hgk z).1 (by linarith) (P.eval z)).trans
      (mul_le_of_le_one_right (by positivity) (hv.norm_le_one z)))
  have hxL : MemLp x 2 := hx.continuous.memLp_of_hasCompactSupport hxc
  have hX : 0 ≤ ∫ z, ‖x z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
  have hεQ : ε ^ 2 * Q * (∫ z, ‖x z‖ ^ 2) ≤ c / 2 * ∫ z, ‖x z‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ hX
    nlinarith
  have hcX {c' t : ℝ} (h : c ≤ c') (h0 : 0 ≤ t) : c * t ≤ c' * t := mul_le_mul_of_nonneg_right h h0
  have hgr := integral_mono (hxL.integrable_norm_pow two_ne_zero)
    (integrable_graph hv.contDiff_connection hx hxc) fun z => (by
      dsimp only
      linarith [sq_nonneg ‖wirtinger (fun w => x w 0) z‖,
        sq_nonneg ‖wirtingerBar (fun w => x w 0) z‖,
        sq_nonneg ‖del (realConnection (potential κ P)) (fun w => x w 1) z‖,
        sq_nonneg ‖dbar (realConnection (potential κ P)) (fun w => x w 1) z‖] :
      ‖x z‖ ^ 2 ≤ ‖x z‖ ^ 2 + ‖wirtinger (fun w => x w 0) z‖ ^ 2 +
        ‖wirtingerBar (fun w => x w 0) z‖ ^ 2 +
        ‖del (realConnection (potential κ P)) (fun w => x w 1) z‖ ^ 2 +
        ‖dbar (realConnection (potential κ P)) (fun w => x w 1) z‖ ^ 2)
  have hLQ : 2 * (L * ε) ^ 2 * (∫ z, ‖x z‖ ^ 2) * (1 + C) + C * (ε ^ 2 * ∫ z, ‖x z‖ ^ 2) =
      ε ^ 2 * Q * ∫ z, ‖x z‖ ^ 2 := by
    simp only [Q]
    ring
  constructor
  · have h3 := h₁ hv (hu hP hm) x hx hxc
    have h4 := integral_norm_sq_le_of_sub_le (δ := L * ε)
      ((contDiff_adjointLinearised (κ := κ) hv.contDiff_connection hv.contDiff_section
        hx).continuous.memLp_of_hasCompactSupport (hasCompactSupport_adjointLinearised hxc))
      ((contDiff_adjointLinearised (κ := κ) hqg hαg hx).continuous.memLp_of_hasCompactSupport
        (hasCompactSupport_adjointLinearised hxc)) hxL
      fun z => (hsub z).2.trans_eq (by simp only [L]; ring)
    have h5 : 0 ≤ ∫ z, ‖adjointLinearised κ (realConnection g)
      (fun w => P.eval w * Real.exp (g w)) x z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
    have h6 := mul_le_mul_of_nonneg_left hgr hc₁.le
    have h7 := hcX (min_le_left c₁ c₂) hX
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    have h8 : 0 ≤ 2 * (L * ε) ^ 2 * (∫ z, ‖x z‖ ^ 2) * C + C * (ε ^ 2 * ∫ z, ‖x z‖ ^ 2) := by
      positivity
    have h9 := mul_nonneg hC h5
    linarith
  · intro N hN
    have h4 := integral_norm_sq_le_of_sub_le (δ := L * ε)
      ((contDiff_linearised (κ := κ) hv.contDiff_connection hv.contDiff_section
        hx).continuous.memLp_of_hasCompactSupport (hasCompactSupport_linearised hxc))
      ((contDiff_linearised (κ := κ) hqg hαg hx).continuous.memLp_of_hasCompactSupport
        (hasCompactSupport_linearised hxc)) hxL
      fun z => (hsub z).1.trans_eq (by simp only [L]; ring)
    have h5 : 0 ≤ ∫ z, ‖linearised κ (realConnection g)
      (fun w => P.eval w * Real.exp (g w)) x z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
    have h6 : 0 ≤ ∫ z, ‖linearised κ (realConnection (potential κ P))
      (fun w => P.eval w * Real.exp (potential κ P w)) x z‖ ^ 2 :=
        integral_nonneg fun z => sq_nonneg _
    have h3 := h₂ hv (hu hP hm) hx hxc (show 0 ≤ C * (N ^ 2 + ε ^ 2 * (∫ z, ‖x z‖ ^ 2) +
        ∫ z, ‖linearised κ (realConnection (potential κ P))
          (fun w => P.eval w * Real.exp (potential κ P w)) x z‖ ^ 2) by positivity) fun e he => by
      obtain ⟨R, hR, rfl⟩ := hv.exists_eq_polynomialMode hκ hP (u := fun z => potential κ P z)
        (ofRealCLM.contDiff.comp hk) (fun z => by rw [ofReal_exp]) he
      exact hle hP hm (by rwa [degree_eq_natDegree hP.ne_zero, hm] at hR) hg hε
        (fun z => (hgk z).1) hx hxc hN
    have h7 := mul_le_mul_of_nonneg_left hgr hc₂.le
    have h8 := hcX (min_le_right c₁ c₂) hX
    have h9 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ 1 + C by positivity)
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    have h10 : 0 ≤ (2 + C) * N ^ 2 := by positivity
    linarith

end SeibergWitten.VortexEnd
