/-
The frame exponent of a matrix of periods as a value of a continuous logarithm.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Wall.Argument

/-!
# The frame exponent as a continuous branch

Let `R` be an invertible complex matrix such that the eigenvalues of `T = R⁻¹ R̄` have norm one, and
stretch the imaginary parts of its entries by `t ≥ 1`.  The determinant is then `det R` times the
product of the numbers `(1 + t) / 2 + ((1 - t) / 2) λ` over the eigenvalues `λ` of `T`, and these
have positive real parts.  So a continuous logarithm of the determinant, up to multiples of
`π i / 2`, has an imaginary part with a limit as `t` grows, and the one for which this limit is zero
takes at `t = 1` the value `frameExponent R`.

## Main statements

* `Supplements.det_stretched`: the determinant of the stretched matrix.
* `Supplements.exists_continuousOn_iff_eq_frameExponent`: the frame exponent is the value at `1`
  of the continuous logarithm with imaginary part tending to zero.
-/

noncomputable section

open Complex Filter FarTopology.ConformalBlocks FarTopology.ConformalBlocks.FrameCocycle
open scoped Topology

namespace Supplements

/-- The factor of an eigenvalue of norm one in the determinant of the stretched matrix has positive
real part. -/
theorem re_stretchedFactor_pos {z : ℂ} (hz : ‖z‖ = 1) {t : ℝ} (ht : 1 ≤ t) :
    0 < ((1 + t) / 2 + (1 - t) / 2 * z : ℂ).re := by
  have h : z.re ≤ 1 := hz ▸ Complex.re_le_norm z
  have e : ((1 + t) / 2 + (1 - t) / 2 * z : ℂ) =
      (((1 + t) / 2 : ℝ) : ℂ) + (((1 - t) / 2 : ℝ) : ℂ) * z := by push_cast; ring
  rw [e, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]
  nlinarith

/-- For `z ≠ 1` of norm one the real part of `1 - z` is positive. -/
theorem re_one_sub_pos {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) : 0 < (1 - z).re := by
  have h : z.re ≤ 1 := hz ▸ Complex.re_le_norm z
  rw [Complex.sub_re, Complex.one_re, sub_pos]
  refine lt_of_le_of_ne h fun h0 => h1 (Complex.ext h0 (Complex.abs_re_eq_norm.1 ?_))
  rw [h0, hz, abs_one]

/-- For `z ≠ 1` of norm one the angle of `1 - z` is half that of `-z`. -/
theorem arg_one_sub {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) :
    Complex.arg (1 - z) = Complex.arg (-z) / 2 := by
  have hne : 1 - z ≠ 0 := sub_ne_zero.2 h1.symm
  have habs := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (re_one_sub_pos hz h1)))
  have h := Complex.arg_mul hne hne ⟨by linarith [habs.1], by linarith [habs.2]⟩
  have hconj : starRingEnd ℂ z * z = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz, one_pow,
      Complex.ofReal_one]
  have e : (1 - z) * (1 - z) = (Complex.normSq (1 - z) : ℂ) * -z := by
    rw [Complex.normSq_eq_conj_mul_self, map_sub, map_one]
    linear_combination (z - 1) * hconj
  rw [e, Complex.arg_real_mul _ (Complex.normSq_pos.2 hne)] at h
  linarith

/-- The angle of the factor of an eigenvalue `z` of norm one tends to half the angle of `-z`, or to
zero when `z = 1`. -/
theorem tendsto_arg_stretchedFactor {z : ℂ} (hz : ‖z‖ = 1) :
    Tendsto (fun t : ℝ => Complex.arg ((1 + t) / 2 + (1 - t) / 2 * z)) atTop
      (𝓝 ((if z = 1 then 0 else Complex.arg (-z)) / 2)) := by
  by_cases h : z = 1
  · subst h
    have e : ∀ t : ℝ, ((1 + t) / 2 + (1 - t) / 2 * 1 : ℂ) = 1 := fun t => by ring
    simp only [e, Complex.arg_one, if_true, zero_div]
    exact tendsto_const_nhds
  · rw [if_neg h, ← arg_one_sub hz h]
    have hlim : Tendsto (fun t : ℝ => (1 - z) + ((t⁻¹ : ℝ) : ℂ) * (1 + z)) atTop (𝓝 (1 - z)) := by
      have h0 : Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
      rw [Complex.ofReal_zero] at h0
      simpa using (tendsto_const_nhds (x := 1 - z)).add (h0.mul_const (1 + z))
    refine ((Complex.continuousAt_arg (Or.inl (re_one_sub_pos hz h))).tendsto.comp hlim).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
    have e : ((1 + t) / 2 + (1 - t) / 2 * z : ℂ) =
        ((t / 2 : ℝ) : ℂ) * ((1 - z) + ((t⁻¹ : ℝ) : ℂ) * (1 + z)) := by
      push_cast
      field_simp
      ring
    rw [e, Complex.arg_real_mul _ (half_pos ht)]
    rfl

variable {n : ℕ}

/-- The determinant of `a + b T` is the product of the numbers `a + b λ` over the eigenvalues. -/
theorem det_smul_one_add_smul (T : Matrix (Fin n) (Fin n) ℂ) (a b : ℂ) :
    (a • (1 : Matrix (Fin n) (Fin n) ℂ) + b • T).det =
      (T.charpoly.roots.map fun z => a + b * z).prod := by
  have hcard : T.charpoly.roots.card = n := by
    rw [← (IsAlgClosed.splits T.charpoly).natDegree_eq_card_roots,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  by_cases hb : b = 0
  · subst hb
    simp [hcard]
  · have h1 : a • (1 : Matrix (Fin n) (Fin n) ℂ) + b • T =
        (-b) • (Matrix.scalar (Fin n) (-a / b) - T) := by
      rw [smul_sub, neg_smul b T, sub_neg_eq_add, Matrix.scalar_apply,
        ← Matrix.smul_one_eq_diagonal, smul_smul, neg_mul_comm, neg_div, neg_neg,
        mul_div_cancel₀ a hb]
    have h2 : ∀ m : Multiset ℂ, (-b) ^ m.card * (m.map fun z => -a / b - z).prod =
        (m.map fun z => a + b * z).prod := by
      intro m
      rw [← Multiset.prod_replicate, ← Multiset.map_const', ← Multiset.prod_map_mul]
      refine congrArg Multiset.prod (Multiset.map_congr rfl fun z _ => ?_)
      field_simp
      ring
    rw [h1, Matrix.det_smul, ← Matrix.eval_charpoly,
      (IsAlgClosed.splits T.charpoly).eval_eq_prod_roots_of_monic (Matrix.charpoly_monic T),
      Fintype.card_fin, ← h2, hcard]

variable {R : Matrix (Fin n) (Fin n) ℂ}

/-- **The determinant of the stretched matrix**: `det R` times the product of the factors of the
eigenvalues of `R⁻¹ R̄`. -/
theorem det_stretched (hR : R.det ≠ 0) (t : ℝ) :
    (Matrix.of fun i j => (⟨(R i j).re, t * (R i j).im⟩ : ℂ)).det =
      R.det * ((R⁻¹ * R.map (starRingEnd ℂ)).charpoly.roots.map
        fun z => ((1 + t) / 2 + (1 - t) / 2 * z : ℂ)).prod := by
  rw [← det_smul_one_add_smul, ← Matrix.det_mul, mul_add, Matrix.mul_smul, Matrix.mul_smul,
    mul_one, Matrix.mul_nonsing_inv_cancel_left R _ (isUnit_iff_ne_zero.2 hR)]
  congr 1
  ext i j
  apply Complex.ext <;> simp <;> ring

/-- The exponential of four times the frame exponent is the fourth power of the determinant. -/
theorem exp_four_mul_frameExponent (hR : R.det ≠ 0)
    (hroot : ∀ z ∈ (R⁻¹ * R.map (starRingEnd ℂ)).charpoly.roots, ‖z‖ = 1) :
    Complex.exp (4 * frameExponent R) = R.det ^ 4 := by
  have h : (‖R.det‖ : ℂ) ^ 2 = R.det * starRingEnd ℂ R.det := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hc : starRingEnd ℂ R.det ≠ 0 := (map_ne_zero _).2 hR
  have e : 4 * frameExponent R =
      ((4 : ℕ) : ℂ) * (Real.log ‖R.det‖ : ℂ) + 4 * (frameArgument R : ℂ) * I := by
    rw [frameExponent]
    push_cast
    ring
  rw [e, Complex.exp_add, exp_four_frameArgument hroot, Complex.exp_nat_mul, ← Complex.ofReal_exp,
    Real.exp_log (norm_pos_iff.2 hR), show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h]
  field_simp

/-- **The frame exponent as a continuous branch.**  Let the eigenvalues of `R⁻¹ R̄` have norm one.
Then `frameExponent R` is the value at `1` of the continuous function `f` on `[1, ∞)` for which
`exp (4 f t)` is the fourth power of the determinant of `R` with imaginary parts stretched by `t`
and the imaginary part of `f` tends to zero. -/
theorem exists_continuousOn_iff_eq_frameExponent (hR : R.det ≠ 0)
    (hroot : ∀ z ∈ (R⁻¹ * R.map (starRingEnd ℂ)).charpoly.roots, ‖z‖ = 1) {L : ℂ} :
    (∃ f : ℝ → ℂ, ContinuousOn f (Set.Ici 1) ∧
      (∀ t : ℝ, 1 ≤ t → Complex.exp (4 * f t) =
        (Matrix.of fun i j => (⟨(R i j).re, t * (R i j).im⟩ : ℂ)).det ^ 4) ∧
      Tendsto (fun t => (f t).im) atTop (𝓝 0) ∧ f 1 = L) ↔ L = frameExponent R := by
  set m := (R⁻¹ * R.map (starRingEnd ℂ)).charpoly.roots with hm
  set F : ℝ → ℂ := fun t =>
    frameExponent R + (m.map fun z => Complex.log ((1 + t) / 2 + (1 - t) / 2 * z)).sum with hF
  have hcont : ContinuousOn F (Set.Ici 1) := by
    refine continuousOn_const.add fun t ht => tendsto_multiset_sum m fun z hz => ?_
    refine ContinuousWithinAt.clog (Continuous.continuousWithinAt (by fun_prop))
      (Or.inl (re_stretchedFactor_pos (hroot z hz) ht))
  have hexp : ∀ t : ℝ, 1 ≤ t → Complex.exp (4 * F t) =
      (Matrix.of fun i j => (⟨(R i j).re, t * (R i j).im⟩ : ℂ)).det ^ 4 := by
    intro t ht
    rw [det_stretched hR, mul_pow, ← exp_four_mul_frameExponent hR hroot, hF, mul_add,
      Complex.exp_add]
    congr 1
    rw [show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, Complex.exp_nat_mul, Complex.exp_multiset_sum,
      Multiset.map_map]
    refine congrArg (fun p : Multiset ℂ => p.prod ^ 4) (Multiset.map_congr rfl fun z hz => ?_)
    refine Complex.exp_log fun h => ?_
    have := re_stretchedFactor_pos (hroot z hz) ht
    rw [h] at this
    exact lt_irrefl _ this
  have hlim : Tendsto (fun t => (F t).im) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := frameArgument R)).add
      (tendsto_multiset_sum m fun z hz => tendsto_arg_stretchedFactor (hroot z hz))
    have h0 : frameArgument R + (m.map fun z => (if z = 1 then 0 else Complex.arg (-z)) / 2).sum =
        0 := by
      rw [frameArgument, ← hm, Multiset.sum_map_div]
      ring
    rw [h0] at h
    refine h.congr fun t => ?_
    have him : (m.map fun z => Complex.log ((1 + t) / 2 + (1 - t) / 2 * z)).sum.im =
        (m.map fun z => Complex.arg ((1 + t) / 2 + (1 - t) / 2 * z)).sum := by
      rw [← Complex.coe_imAddGroupHom, map_multiset_sum, Multiset.map_map]
      exact congrArg Multiset.sum (Multiset.map_congr rfl fun z _ => Complex.log_im _)
    simp [hF, him, frameExponent]
  have hone : F 1 = frameExponent R := by
    simp [hF]
  constructor
  · rintro ⟨f, hf, hfe, hfl, rfl⟩
    have hint : ∀ t : ℝ, 1 ≤ t → ∃ k : ℤ, f t - F t = k * ((Real.pi / 2 : ℝ) * I) := by
      intro t ht
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((hfe t ht).trans (hexp t ht).symm)
      exact ⟨k, by push_cast; linear_combination hk / 4⟩
    set φ : ℝ → ℝ := fun t => (f t - F t).im / (Real.pi / 2) with hφ
    have hφc : ContinuousOn φ (Set.Ici 1) :=
      (Complex.continuous_im.comp_continuousOn (hf.sub hcont)).div_const _
    have hval : ∀ (t : ℝ) (k : ℤ), f t - F t = k * ((Real.pi / 2 : ℝ) * I) → φ t = k := by
      intro t k h
      change (f t - F t).im / (Real.pi / 2) = k
      rw [h, ← Complex.ofReal_intCast, Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.I_im,
        mul_one, mul_div_cancel_right₀ _ (half_pos Real.pi_pos).ne']
    have hmaps : Set.MapsTo φ (Set.Ici 1) (Set.range ((↑) : ℤ → ℝ)) := by
      intro t ht
      obtain ⟨k, hk⟩ := hint t ht
      exact ⟨k, (hval t k hk).symm⟩
    have hφl : Tendsto φ atTop (𝓝 0) := by
      simpa [hφ] using (hfl.sub hlim).div_const (Real.pi / 2)
    have h0 : φ 1 = 0 := by
      refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hφl
      exact (eventually_ge_atTop 1).mono fun t ht => isPreconnected_Ici.constant_of_mapsTo
        Int.isClosedEmbedding_coe_real.isInducing.isDiscrete_range hφc hmaps Set.self_mem_Ici ht
    obtain ⟨k, hk⟩ := hint 1 le_rfl
    have hk0 : k = 0 := Int.cast_eq_zero.1 ((hval 1 k hk).symm.trans h0)
    rw [← hone, ← sub_eq_zero, hk, hk0, Int.cast_zero, zero_mul]
  · rintro rfl
    exact ⟨F, hcont, hexp, hlim, hone⟩

end Supplements
