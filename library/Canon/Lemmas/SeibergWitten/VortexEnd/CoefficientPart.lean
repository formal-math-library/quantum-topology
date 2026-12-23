/-
Fields on a plane are bounded by the linearised vortex equation and by their coefficients.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.CoefficientResidue
import Canon.Lemmas.SeibergWitten.VortexEnd.Slices
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Fields on a plane and their coefficients

The linearised equation of a vortex is bounded below off its zero modes. A zero mode is given by a
polynomial, whose coefficients are integrals, see `VortexEnd.CoefficientResidue`. So a field is
bounded by the linearised equation and by finitely many integrals. The constant is the same for all
vortices of one degree with a given number of zeros that are not at the origin.

## Main results

* `SeibergWitten.VortexEnd.exists_integral_norm_sub_le`: a field is close to a zero mode.
* `SeibergWitten.VortexEnd.exists_integral_norm_sq_le_of_parts`: the bound.
-/

open Complex Filter MeasureTheory Polynomial SeibergWitten.PlaneVortex StableMappingClass.Moduli
open Topology
open scoped ContDiff Real

noncomputable section

namespace SeibergWitten.VortexEnd

variable {κ : ℝ} {P R : ℂ[X]} {m n : ℕ} {g : ℂ → ℝ} {x y : ℂ → EuclideanSpace ℂ (Fin 2)}

/-- A field is close to a zero mode if its image under the linearised equation is small. -/
theorem exists_integral_norm_sub_le (hκ : 0 < κ) (A : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {q α : ℂ → ℂ},
    IsVortex κ q α → ∫ z, (1 - ‖α z‖ ^ 2) ≤ A → ∀ {x : ℂ → EuclideanSpace ℂ (Fin 2)},
      ContDiff ℝ ∞ x → HasCompactSupport x → ∃ e ∈ zeroModes κ q α,
        ∫ z, ‖x z - e z‖ ^ 2 ≤ C * ∫ z, ‖linearised κ q α x z‖ ^ 2 := by
  obtain ⟨C, hC, hle⟩ := exists_norm_testMap_le hκ A
  refine ⟨C ^ 2, sq_nonneg C, fun {q α} h hA x hx hc => ?_⟩
  have hq := h.contDiff_connection
  have hα := h.contDiff_section
  have hx2 : MemLp x 2 := hx.continuous.memLp_of_hasCompactSupport hc
  have hf2 : MemLp (linearised κ q α x) 2 := (contDiff_linearised hq hα hx).continuous
    |>.memLp_of_hasCompactSupport (hasCompactSupport_linearised hc)
  obtain ⟨v, w, hvw, hv, hw, -⟩ := LinearMap.exists_add_eq_of_norm_le hC.le (hle h hA)
    (x := hx2.toLp x) (f := hf2.toLp _) fun y =>
      (inner_toLp hx2 (memLp_adjointLinearised hq hα y)).trans ((integral_inner_linearised hq hα hx
        y.contDiff (.inl hc)).symm.trans (inner_toLp hf2 (memLp_test y)).symm)
  obtain ⟨e, he, hwe⟩ := exists_mem_zeroModes hq hα (Lp.memLp w) fun y hy hy' => by
    have h1 := inner_toLp (Lp.memLp w) (memLp_adjointLinearised (κ := κ) hq hα
      ⟨y, hy, hy', Set.subset_univ _⟩)
    rw [Lp.toLp_coeFn] at h1
    exact h1.symm.trans (hw _)
  refine ⟨e, he, ?_⟩
  have h1 := pow_le_pow_left₀ (norm_nonneg v) hv 2
  rw [mul_pow, norm_toLp_sq] at h1
  refine (norm_toLp_sq (hx2.sub he.2.1)).symm.trans_le (le_trans (le_of_eq ?_) h1)
  rw [eq_sub_of_add_eq hvw, MemLp.toLp_sub hx2 he.2.1,
    Lp.ext (he.2.1.coeFn_toLp.trans hwe.symm)]

/-- The variations are small if the polynomial is. -/
theorem exists_integral_norm_sq_polynomialMode_le (hκ : 0 < κ) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {P R : ℂ[X]} {K : ℝ}, P.Monic → P.natDegree = m → R.degree < P.degree → 0 ≤ K →
      (∀ z, ‖R.eval z‖ * Real.exp (potential κ P z) ≤ K) →
        ∫ z, ‖polynomialMode κ (fun z => potential κ P z) P R z‖ ^ 2 ≤ C * K ^ 2 := by
  obtain ⟨c, B, hc, hB, h⟩ := exists_norm_sq_polynomialMode_le hκ m
  refine ⟨B * (m * ∫ z : ℂ, Real.exp (-c * ‖z‖)), by positivity,
    fun {P R K} hP hm hR hK hRK => ?_⟩
  obtain ⟨hg, hv⟩ := potential_spec hκ hP
  have hu : ContDiff ℝ ∞ fun z => (potential κ P z : ℂ) := ofRealCLM.contDiff.comp hg
  have hα (z : ℂ) : P.eval z * (Real.exp (potential κ P z) : ℂ) =
      P.eval z * exp (potential κ P z) := by rw [ofReal_exp]
  obtain ⟨a, ha, -⟩ := exists_roots_eq hP hm
  have hi (i : Fin m) : Integrable fun z => Real.exp (-c * ‖z - a i‖) :=
    (AndersenKashaev.integrable_exp_neg_mul_norm (volume : Measure ℂ) hc).comp_sub_right (a i)
  have he := (hv.polynomialMode_mem_zeroModes hκ hP hR hu hα).2.1.integrable_norm_pow two_ne_zero
  refine ge_of_tendsto (f := fun t => B * (m * ∫ z : ℂ, Real.exp (-c * ‖z‖)) * t ^ 2)
    ((Continuous.tendsto (by fun_prop) K).mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[>] K) _) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  refine (integral_mono he ((integrable_finsetSum Finset.univ fun i _ => hi i).const_mul
    (B * t ^ 2)) fun z => ?_).trans_eq ?_
  · refine (h hv hP hm hu hα hR (hK.trans_lt ht) (fun z => ?_) z).trans_eq ?_
    · rw [norm_mul, norm_exp, ofReal_re]
      exact (hRK z).trans (le_of_lt ht)
    · rw [ha, Multiset.map_map]
      rfl
  · rw [integral_const_mul, integral_finsetSum _ fun i _ => hi i, Finset.sum_congr rfl fun i _ =>
      integral_sub_right_eq_self (fun w : ℂ => Real.exp (-c * ‖w‖)) (a i)]
    simp
    ring

/-- The coefficients of a difference. -/
theorem coefficientPart_sub (hκ : 0 < κ) (hP : P.Monic) (hn : X ^ (P.natDegree - n) ∣ P)
    (hg : ContDiff ℝ ∞ g) (hgk : ∀ z, |g z - potential κ P z| ≤ 1 / 8) (k : ℕ) (hx : Continuous x)
    (hy : Continuous y) : coefficientPart κ P g (partCutoff P g n k) k (fun z => x z - y z) =
      coefficientPart κ P g (partCutoff P g n k) k x -
        coefficientPart κ P g (partCutoff P g n k) k y := by
  have h1 := contDiff_partQuotient (P := P) (n := n) (k := k) hg
  have h2 := eventually_partQuotient hκ hP hn hg hgk k
  have h3 {x : ℂ → EuclideanSpace ℂ (Fin 2)} (hx : Continuous x) : Integrable fun z =>
      ((P /ₘ X ^ (P.natDegree - k)).eval z - P.eval z * partQuotient P g n k z) *
          (I * √(2 * κ) * x z 0) -
        2 * wirtingerBar (partQuotient P g n k) z * (Real.exp (-g z) * x z 1) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · have h4 (i : Fin 2) : Continuous fun z => x z i := (PiLp.continuous_apply 2 _ i).comp hx
      have h5 := (contDiff_wirtinger h1).2.continuous
      have h6 := h1.continuous
      have h7 := hg.continuous
      have h8 (P : ℂ[X]) : Continuous fun z => P.eval z := P.continuous
      exact (((h8 _).sub ((h8 P).mul h6)).mul (continuous_const.mul (h4 0))).sub
        ((continuous_const.mul h5).mul ((ofRealCLM.continuous.comp h7.neg.rexp).mul (h4 1)))
    · rw [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact]
      filter_upwards [h2] with z ⟨_, h4, h5⟩
      rw [h4, h5, sub_self, zero_mul, mul_zero, zero_mul, sub_self, Pi.zero_apply]
  rw [coefficientPart_eq hg hP hn, coefficientPart_eq hg hP hn, coefficientPart_eq hg hP hn,
    ← integral_sub (h3 hx) (h3 hy)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [PiLp.sub_apply]
  ring

/-- A polynomial is bounded by its coefficients. -/
private theorem norm_eval_mul_le {M E : ℝ} {W : ℕ → ℝ} (hR : R.degree < m) (hW : ∀ k, 0 < W k) {z : ℂ}
    (h : ∀ k < m, W k * (‖z‖ ^ (m - 1 - k) * E) ≤ M) (hE : 0 ≤ E) :
    ‖R.eval z‖ * E ≤ M * ∑ k ∈ Finset.range m, ‖R.coeff (m - 1 - k)‖ / W k := by
  have h1 : R.eval z = ∑ k ∈ Finset.range m, R.coeff (m - 1 - k) * z ^ (m - 1 - k) := by
    rw [Finset.sum_range_reflect (fun j => R.coeff j * z ^ j)]
    rcases eq_or_ne R 0 with rfl | hR0
    · simp
    · exact eval_eq_sum_range' ((natDegree_lt_iff_degree_lt hR0).2 hR) z
  rw [h1, Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hE).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [norm_mul, norm_pow, mul_div_assoc', le_div_iff₀ (hW k)]
  calc _ = W k * (‖z‖ ^ (m - 1 - k) * E) * ‖R.coeff (m - 1 - k)‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (h k (Finset.mem_range.1 hk)) (norm_nonneg _)

/-- A field close to a given zero mode whose coefficients are those of the polynomial. -/
theorem exists_coefficientPart_eq {ε : ℝ} (hκ : 0 < κ) (hP : P.Monic) (hm : P.natDegree = m)
    (hn : X ^ (m - n) ∣ P) (hR : R.degree < m) (hg : ContDiff ℝ ∞ g) (hε : ε ≤ 1 / 8)
    (hgk : ∀ z, |g z - potential κ P z| ≤ ε) :
    ∃ y : ℂ → EuclideanSpace ℂ (Fin 2), ContDiff ℝ ∞ y ∧
      (∀ z, ‖y z - polynomialMode κ (fun z => potential κ P z) P R z‖ ≤
        2 * ε * ‖polynomialMode κ (fun z => potential κ P z) P R z‖) ∧
      ∀ k < m, coefficientPart κ P g (partCutoff P g n k) k y = -(2 * π) * R.coeff (m - 1 - k) := by
  have hR' : R.degree < P.degree := by rwa [degree_eq_natDegree hP.ne_zero, hm]
  have hk := (potential_spec hκ hP).1
  have he := contDiff_polynomialMode hκ hP hR' (ofRealCLM.contDiff.comp hk)
  set e := polynomialMode κ (fun z => (potential κ P z : ℂ)) P R
  refine ⟨fun z => !₂[e z 0, (Real.exp (g z - potential κ P z) : ℂ) * e z 1],
    contDiff_pair (contDiff_apply he 0)
      ((ofRealCLM.contDiff.comp (hg.sub hk).exp).mul (contDiff_apply he 1)),
    fun z => ?_, fun k hk => coefficientPart_eq_coeff hκ hP hm hn hk hR hg
      (fun z => (hgk z).trans hε) (contDiff_variation hκ hP hR') fun z => ⟨?_, ?_⟩⟩
  · have h1 := Real.abs_exp_sub_one_le ((hgk z).trans (hε.trans (by norm_num)))
    have h2 := (abs_nonneg _).trans (hgk z)
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    change ‖e z 0 - e z 0‖ ^ 2 + ‖(Real.exp (g z - potential κ P z) : ℂ) * e z 1 - e z 1‖ ^ 2 ≤ _
    rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_add, ← sub_one_mul, ← ofReal_one,
      ← ofReal_sub, norm_mul, norm_real]
    gcongr
    · exact h1.trans (mul_le_mul_of_nonneg_left (hgk z) zero_le_two)
    · exact PiLp.norm_apply_le _ _
  · have h1 : I * (√(2 * κ) : ℂ) ≠ 0 :=
      mul_ne_zero I_ne_zero (ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by positivity)))
    change I * √(2 * κ) * (2 / (I * √(2 * κ)) * wirtingerBar (variation κ P R) z) = _
    rw [← mul_assoc, mul_div_cancel₀ _ h1]
  · have h1 : (Real.exp (-g z) : ℂ) * (Real.exp (g z - potential κ P z) *
        exp (potential κ P z)) = 1 := by
      rw [← ofReal_exp, ← ofReal_mul, ← ofReal_mul, ← Real.exp_add, ← Real.exp_add]
      simp
    change (Real.exp (-g z) : ℂ) * (Real.exp (g z - potential κ P z) *
      ((R.eval z + P.eval z * variation κ P R z) * exp (potential κ P z))) = _
    linear_combination (R.eval z + P.eval z * variation κ P R z) * h1

/-- A zero mode is bounded by the coefficients of a nearby field. -/
theorem exists_integral_norm_sq_zeroMode_le (hκ : 0 < κ) (m n : ℕ) (M : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {P : ℂ[X]} {g : ℂ → ℝ} {D ε : ℝ} {x e : ℂ → EuclideanSpace ℂ (Fin 2)}, P.Monic →
      P.natDegree = m → X ^ (m - n) ∣ P → 0 ≤ D → (∀ z, P.eval z = 0 → ‖z‖ ≤ M * D) →
      (∀ k < m, ∀ z, (1 + D) ^ min k n * (‖z‖ ^ (m - 1 - k) * Real.exp (potential κ P z)) ≤ M) →
      ContDiff ℝ ∞ g → ε ≤ 1 / 8 →
      (∀ z, |g z - potential κ P z| ≤ ε ∧ ‖fderiv ℝ (fun w => g w - potential κ P w) z‖ ≤ ε) →
      ContDiff ℝ ∞ x → HasCompactSupport x → e ∈ zeroModes κ (realConnection (potential κ P))
        (fun w => P.eval w * Real.exp (potential κ P w)) →
        ∫ z, ‖e z‖ ^ 2 ≤ C * (∑ k ∈ Finset.range m,
          (‖coefficientPart κ P g (partCutoff P g n k) k x‖ / (1 + D) ^ min k n) ^ 2 +
            (∫ z, ‖x z - e z‖ ^ 2) + ε ^ 2 * ∫ z, ‖e z‖ ^ 2) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_norm_coefficientPart_le hκ m M
  obtain ⟨C₂, hC₂, h2⟩ := exists_integral_norm_sq_polynomialMode_le hκ m
  refine ⟨C₂ * M ^ 2 * m * (2 + m * (16 * C₁)), by positivity,
    fun {P g D ε x e} hP hm hn hD h0 hM hg hε hgk hx hxc he => ?_⟩
  obtain ⟨hk, hv⟩ := potential_spec hκ hP
  have hu : ContDiff ℝ ∞ fun z => (potential κ P z : ℂ) := ofRealCLM.contDiff.comp hk
  obtain ⟨R, hR, rfl⟩ := hv.exists_eq_polynomialMode hκ hP hu (fun z => by rw [ofReal_exp]) he
  have hR' : R.degree < m := by rwa [degree_eq_natDegree hP.ne_zero, hm] at hR
  have hk8 (z : ℂ) : |g z - potential κ P z| ≤ 1 / 8 := (hgk z).1.trans hε
  obtain ⟨y, hy, hye, hyk⟩ := exists_coefficientPart_eq hκ hP hm hn hR' hg hε fun z => (hgk z).1
  set e := polynomialMode κ (fun z => (potential κ P z : ℂ)) P R
  have hxL : MemLp x 2 := hx.continuous.memLp_of_hasCompactSupport hxc
  have hyL : MemLp y 2 := by
    refine he.2.1.of_le_mul (c := 2) hy.continuous.aestronglyMeasurable (.of_forall fun z => ?_)
    have h3 := norm_le_norm_add_norm_sub' (y z) (e z)
    have h4 := mul_le_mul_of_nonneg_right hε (norm_nonneg (e z))
    linarith [hye z, norm_nonneg (e z)]
  have h3 (k : ℕ) (hk : k < m) : (‖R.coeff (m - 1 - k)‖ / (1 + D) ^ min k n) ^ 2 ≤
      2 * (‖coefficientPart κ P g (partCutoff P g n k) k x‖ / (1 + D) ^ min k n) ^ 2 +
        2 * C₁ * ∫ z, ‖x z - y z‖ ^ 2 := by
    have h4 : ‖coefficientPart κ P g (partCutoff P g n k) k fun z => x z - y z‖ ^ 2 ≤
        C₁ * ((1 + D) ^ min k n) ^ 2 * ∫ z, ‖x z - y z‖ ^ 2 :=
      h1 hP hm hn hD h0 hg (fun z => ⟨hk8 z, (hgk z).2.trans hε⟩) hk.le (hxL.sub hyL)
    have h5 := coefficientPart_sub hκ hP (by rwa [hm]) hg hk8 k hx.continuous hy.continuous
    rw [hyk k hk] at h5
    have hW : 0 < (1 + D) ^ min k n := by positivity
    set a := coefficientPart κ P g (partCutoff P g n k) k x
    have h6 : ‖R.coeff (m - 1 - k)‖ ≤ ‖a‖ + ‖a - -(2 * π) * R.coeff (m - 1 - k)‖ := by
      have h7 := norm_le_norm_add_norm_sub a (-(2 * π) * R.coeff (m - 1 - k))
      rw [norm_mul, norm_neg, norm_mul, norm_real, norm_ofNat,
        Real.norm_of_nonneg Real.pi_pos.le] at h7
      nlinarith [norm_nonneg (R.coeff (m - 1 - k)), Real.pi_gt_three]
    rw [← h5] at h6
    rw [div_pow, div_pow, div_le_iff₀ (by positivity), add_mul, mul_assoc,
      div_mul_cancel₀ _ (by positivity)]
    have h7 := pow_le_pow_left₀ (norm_nonneg _) h6 2
    linarith [two_mul_le_add_sq ‖a‖ ‖coefficientPart κ P g (partCutoff P g n k) k
      (fun z => x z - y z)‖]
  have h4 : ∫ z, ‖x z - y z‖ ^ 2 ≤ 2 * (∫ z, ‖x z - e z‖ ^ 2) + 2 * (2 * ε) ^ 2 * ∫ z, ‖e z‖ ^ 2 :=
    integral_norm_sq_le_of_sub_le (hxL.sub hyL) (hxL.sub he.2.1) he.2.1 fun z => by
      simpa using hye z
  have h5 := h2 hP hm hR (K := |M| * ∑ k ∈ Finset.range m, ‖R.coeff (m - 1 - k)‖ /
    (1 + D) ^ min k n) (by positivity) fun z => norm_eval_mul_le hR' (fun k => by positivity)
      (fun k hk => (hM k hk z).trans (le_abs_self M)) (Real.exp_pos _).le
  have h6 := (sq_sum_le_card_mul_sum_sq (s := Finset.range m)
    (f := fun k => ‖R.coeff (m - 1 - k)‖ / (1 + D) ^ min k n)).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => h3 k (Finset.mem_range.1 hk))
        (Nat.cast_nonneg _))
  rw [Finset.card_range, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at h6
  have hJ : 0 ≤ ∫ z, ‖x z - e z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
  have hE : 0 ≤ ∫ z, ‖e z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
  set S := ∑ k ∈ Finset.range m,
    (‖coefficientPart κ P g (partCutoff P g n k) k x‖ / (1 + D) ^ min k n) ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ => sq_nonneg _
  rw [mul_pow, sq_abs] at h5
  refine h5.trans ?_
  calc _ ≤ C₂ * (M ^ 2 * (m * (2 * S + m * (2 * C₁ * (2 * (∫ z, ‖x z - e z‖ ^ 2) +
        2 * (2 * ε) ^ 2 * ∫ z, ‖e z‖ ^ 2))))) := by
        gcongr
        exact h6.trans (by gcongr)
    _ ≤ _ := by
        have h7 : 0 ≤ C₂ * M ^ 2 * m * (2 * ((∫ z, ‖x z - e z‖ ^ 2) + ε ^ 2 * ∫ z, ‖e z‖ ^ 2) +
          m * (16 * C₁ * S + 12 * C₁ * ∫ z, ‖x z - e z‖ ^ 2)) := by positivity
        linarith

/-- **A field on a plane** is bounded by the linearised vortex equation and by its coefficients. -/
theorem exists_integral_norm_sq_le_of_parts (hκ : 0 < κ) (m n : ℕ) (M : ℝ) :
    ∃ K ε : ℝ, 0 < ε ∧ ∀ {P : ℂ[X]} {g : ℂ → ℝ} {D : ℝ}, P.Monic → P.natDegree = m →
      X ^ (m - n) ∣ P → 0 ≤ D → (∀ z, P.eval z = 0 → ‖z‖ ≤ M * D) →
      (∀ k < m, ∀ z, (1 + D) ^ min k n * (‖z‖ ^ (m - 1 - k) * Real.exp (potential κ P z)) ≤ M) →
      ContDiff ℝ ∞ g →
      (∀ z, |g z - potential κ P z| ≤ ε ∧ ‖fderiv ℝ (fun w => g w - potential κ P w) z‖ ≤ ε) →
      ∀ x : ℂ → EuclideanSpace ℂ (Fin 2), ContDiff ℝ ∞ x → HasCompactSupport x →
        ∫ z, ‖x z‖ ^ 2 ≤ K * ((∫ z, ‖linearised κ (realConnection g)
            (fun w => P.eval w * Real.exp (g w)) x z‖ ^ 2) +
          ∑ k ∈ Finset.range m,
            (‖coefficientPart κ P g (partCutoff P g n k) k x‖ / (1 + D) ^ min k n) ^ 2) := by
  obtain ⟨A, -, hA⟩ := exists_integral_one_sub_le hκ m
  obtain ⟨C₁, hC₁, h1⟩ := exists_integral_norm_sub_le hκ A
  obtain ⟨C, hC, h2⟩ := exists_integral_norm_sq_zeroMode_le hκ m n M
  set L := (2 * √(2 * κ) + 1) * 2 with hL
  set K := 2 * C₁ + 4 * C * C₁ + 4 * C
  have hK : 0 ≤ K := by positivity
  refine ⟨4 * K, (8 + 2 * C + 4 * L ^ 2 * K)⁻¹, by positivity,
    fun {P g D} hP hm hPn hD h0 hM hg hgk x hx hxc => ?_⟩
  obtain ⟨ε, hε0, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ ε = (8 + 2 * C + 4 * L ^ 2 * K)⁻¹ :=
    ⟨_, by positivity, rfl⟩
  rw [← hε] at hgk
  obtain ⟨hk, hv⟩ := potential_spec hκ hP
  have hε1 : ε * (8 + 2 * C + 4 * L ^ 2 * K) = 1 := by
    rw [hε]
    exact inv_mul_cancel₀ (by positivity)
  have hε8 : ε ≤ 1 / 8 := by
    have h3 : 0 ≤ ε * (2 * C + 4 * L ^ 2 * K) := by positivity
    linarith
  have hεC : ε ^ 2 * C ≤ 1 / 2 := by
    have h3 : 0 ≤ ε * (8 + 4 * L ^ 2 * K) := by positivity
    nlinarith [mul_nonneg hε0.le hC]
  have hεK : ε ^ 2 * (2 * L ^ 2 * K) ≤ 1 / 2 := by
    have h3 : 0 ≤ ε * (8 + 2 * C) := by positivity
    have h4 : 0 ≤ ε * (2 * L ^ 2 * K) := by positivity
    nlinarith
  obtain ⟨e, he, hxe⟩ := h1 hv (hA hP hm) hx hxc
  have h3 := h2 hP hm hPn hD h0 hM hg hε8 hgk hx hxc he
  have hxL : MemLp x 2 := hx.continuous.memLp_of_hasCompactSupport hxc
  have h4 : ∫ z, ‖x z‖ ^ 2 ≤ 2 * (∫ z, ‖x z - e z‖ ^ 2) + 2 * 1 ^ 2 * ∫ z, ‖e z‖ ^ 2 :=
    integral_norm_sq_le_of_sub_le hxL (hxL.sub he.2.1) he.2.1 fun z => by simp
  have hqg : ContDiff ℝ ∞ (realConnection g) :=
    (contDiff_const.mul (contDiff_wirtinger (ofRealCLM.contDiff.comp hg)).2).neg
  have hαg : ContDiff ℝ ∞ fun w => P.eval w * Real.exp (g w) :=
    ((P.differentiable.contDiff (n := ∞)).restrict_scalars ℝ).mul (ofRealCLM.contDiff.comp hg.exp)
  have h5 := integral_norm_sq_le_of_sub_le (δ := L * ε)
    ((contDiff_linearised (κ := κ) hv.contDiff_connection hv.contDiff_section
      hx).continuous.memLp_of_hasCompactSupport (hasCompactSupport_linearised hxc))
    ((contDiff_linearised (κ := κ) hqg hαg hx).continuous.memLp_of_hasCompactSupport
      (hasCompactSupport_linearised hxc)) hxL fun z =>
        (norm_linearised_sub_le (ε := 2 * ε) x ((norm_realConnection_sub_le
          (hg.differentiable (by simp) z) (hk.differentiable (by simp) z)).trans
            (mul_le_mul_of_nonneg_left (hgk z).2 zero_le_two))
          ((norm_exp_sub_exp_le (hgk z).1 (by linarith) (P.eval z)).trans
            (mul_le_of_le_one_right (by positivity) (hv.norm_le_one z)))).1.trans_eq
              (by simp only [L]; ring)
  have hS := Finset.sum_nonneg fun k (_ : k ∈ Finset.range m) =>
    sq_nonneg (‖coefficientPart κ P g (partCutoff P g n k) k x‖ / (1 + D) ^ min k n)
  have h0 (y : ℂ → EuclideanSpace ℂ (Fin 2)) : 0 ≤ ∫ z, ‖y z‖ ^ 2 :=
    integral_nonneg fun z => sq_nonneg _
  have h6 := mul_le_mul_of_nonneg_right hεC (h0 e)
  have h7 := mul_le_mul_of_nonneg_left hxe hC
  have h8 := mul_le_mul_of_nonneg_left h5 hK
  have h9 := mul_le_mul_of_nonneg_right hεK (h0 x)
  have h10 := mul_nonneg hC (h0 (linearised κ (realConnection (potential κ P))
    (fun w => P.eval w * Real.exp (potential κ P w)) x))
  have h11 := mul_nonneg hK hS
  have h12 := mul_nonneg (show 0 ≤ 2 * C₁ + 4 * C * C₁ by positivity) hS
  simp only [K] at h8 h9 h11 ⊢
  linarith

end SeibergWitten.VortexEnd
