/-
The velocity of a squashed height.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.SquashMaps

/-!
# The velocity of a squashed height

The squashed height is homogeneous of degree one in width and height, and next to the seam it is
flat.  So if width and height move at most like their square roots, so does the squashed height.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.hasFDerivAt_signedSquash`: the derivative.
* `QuantisationTheory.BVBFV.ClusterLimit.exists_squashVelocity_le`: the bound.
-/

open Filter Set Function
open scoped Topology ContDiff
open QuantisationTheory.BVBFV.SeamRegularisation

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

/-- The squashed height is homogeneous in width and height. -/
theorem signedSquash_eq_mul (ε a : ℝ) : signedSquash ε a = ε * signedSquash 1 (a / ε) := by
  simp only [signedSquash, squashHeight, neg_div, div_one]
  ring

theorem contDiff_signedSquash_one : ContDiff ℝ ∞ (signedSquash 1) :=
  contDiffOn_univ.1 (contDiffOn_signedSquash.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    fun _ _ => ⟨zero_lt_one (α := ℝ), trivial⟩)

/-- The derivatives of the squashed height of width one are at most multiples of its square
root, next to the seam. -/
theorem exists_deriv_signedSquash_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ q : ℝ,
    |signedSquash 1 q - q * deriv (signedSquash 1) q| ≤ K * √|signedSquash 1 q| ∧
      (|q| ≤ 4 → |deriv (signedSquash 1) q| ≤ K * √|signedSquash 1 q|) ∧
      (4 < |q| → deriv (signedSquash 1) q = 1) := by
  set f : ℝ → ℝ := fun q => squashHeight 1 q 0 with hf
  have hflat : IsFlat univ f :=
    isFlat_squashHeight.comp (φ := fun q : ℝ => ((1 : ℝ), q, (0 : ℝ))) isOpen_univ
      (isOpen_lt continuous_const continuous_fst)
      (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)).contDiffOn fun _ _ => zero_lt_one (α := ℝ)
  have hd : ∀ q, DifferentiableAt ℝ f q := fun q =>
    (hflat.1.contDiffAt univ_mem).differentiableAt (by simp)
  choose C hC using fun q : ℝ =>
    decays_zero.1 ((decays_succ.1 (hflat.2.2 1)).2 1) q trivial (1 / 2) one_half_pos
  obtain ⟨T, -, hT⟩ := (isCompact_Icc (a := (-4 : ℝ)) (b := 4)).elim_nhds_subcover
    (fun q => {z | (∀ _ : Unit, 0 < f z) → |fderiv ℝ f z 1| ≤
      C q * ∏ _i : Unit, f z ^ ((1 : ℝ) - 1 / 2)}) fun q _ => hC q
  set K₀ := ∑ q ∈ T, |C q|
  have hK₀ : 0 ≤ K₀ := Finset.sum_nonneg fun q _ => abs_nonneg _
  have hbound : ∀ q ∈ Icc (-4 : ℝ) 4, |deriv f q| ≤ K₀ * √(f q) := fun q hq => by
    rcases (hflat.2.1 q trivial).eq_or_lt with h0 | h0
    · rw [IsLocalMin.deriv_eq_zero (Eventually.of_forall fun z =>
        h0.symm.trans_le (hflat.2.1 z trivial)), abs_zero]
      positivity
    · obtain ⟨c, hc, hqc⟩ := mem_iUnion₂.1 (hT hq)
      have h := hqc fun _ => h0
      rw [← fderiv_apply_one_eq_deriv, Real.sqrt_eq_rpow]
      refine h.trans ?_
      rw [Finset.univ_unique, Finset.prod_singleton, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
        (Finset.single_le_sum (fun p _ => abs_nonneg (C p)) hc)) (Real.rpow_nonneg h0.le _)
  have hS : ∀ q, signedSquash 1 q = f q - f (-q) := fun q => rfl
  have hzero : ∀ q, f q = 0 ∨ f (-q) = 0 := fun q => by
    rcases le_total q 0 with h | h
    · exact Or.inl (squashHeight_of_nonpos one_pos h)
    · exact Or.inr (squashHeight_of_nonpos one_pos (neg_nonpos.2 h))
  have hle : ∀ q, f q ≤ |signedSquash 1 q| ∧ f (-q) ≤ |signedSquash 1 q| := fun q => by
    have h1 : 0 ≤ f q := hflat.2.1 q trivial
    have h2 : 0 ≤ f (-q) := hflat.2.1 (-q) trivial
    rcases hzero q with h | h <;> simp [hS, h, abs_of_nonneg, h1, h2]
  have hlin : ∀ q, 4 < |q| → deriv (signedSquash 1) q = 1 := fun q hq => by
    have h : signedSquash 1 =ᶠ[𝓝 q] id := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hq] with z hz
      exact signedSquash_of_le_abs one_pos (by linarith [show 4 < |z| from hz])
    rw [h.deriv_eq, deriv_id]
  have hnear : ∀ q, |q| ≤ 4 →
      |deriv (signedSquash 1) q| ≤ 2 * K₀ * √|signedSquash 1 q| := fun q hq => by
    have hm : q ∈ Icc (-4 : ℝ) 4 := abs_le.1 hq
    have hm' : -q ∈ Icc (-4 : ℝ) 4 := abs_le.1 (by rwa [abs_neg])
    have hder : deriv (signedSquash 1) q = deriv f q + deriv f (-q) := by
      rw [show signedSquash 1 = fun q => f q - f (-q) from funext hS]
      refine (((hd q).hasDerivAt.sub ((hd (-q)).hasDerivAt.comp q
        ((hasDerivAt_id q).neg))).deriv).trans ?_
      simp
    rw [hder]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add ((hbound q hm).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (hle q).1) hK₀)) ((hbound _ hm').trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (hle q).2) hK₀))).trans (le_of_eq (by ring))
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-4 : ℝ)) (b := 4)).exists_bound_of_continuousOn
    contDiff_signedSquash_one.continuous.continuousOn
  refine ⟨2 * K₀ + √|M| + 8 * K₀, by positivity, fun q => ⟨?_, fun hq => ?_, hlin q⟩⟩
  · rcases le_or_gt |q| 4 with hq | hq
    · have h1 : |signedSquash 1 q| ≤ √|M| * √|signedSquash 1 q| := by
        rw [← Real.sqrt_mul (abs_nonneg M)]
        refine Real.le_sqrt_of_sq_le ?_
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right ((hM q (abs_le.1 hq)).trans (le_abs_self M))
          (abs_nonneg _)
      have h2 : |q * deriv (signedSquash 1) q| ≤ 8 * K₀ * √|signedSquash 1 q| := by
        rw [abs_mul]
        exact (mul_le_mul hq (hnear q hq) (abs_nonneg _) (by norm_num)).trans (le_of_eq (by ring))
      nlinarith [abs_sub (signedSquash 1 q) (q * deriv (signedSquash 1) q),
        mul_nonneg hK₀ (Real.sqrt_nonneg |signedSquash 1 q|)]
    · rw [hlin q hq, signedSquash_of_le_abs one_pos (by linarith), mul_one, sub_self, abs_zero]
      positivity
  · exact (hnear q hq).trans (mul_le_mul_of_nonneg_right
      (by linarith [Real.sqrt_nonneg |M|]) (Real.sqrt_nonneg _))

/-- The derivative of the squashed height at width `σ`. -/
theorem hasFDerivAt_signedSquash {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (a : Z →L[ℝ] ℝ) {w : Z} {σ : ℝ} (hσ : σ ≠ 0) :
    HasFDerivAt (fun q : Z × ℝ => signedSquash q.2 (a q.1))
      ((signedSquash 1 (a w / σ) - a w / σ * deriv (signedSquash 1) (a w / σ)) •
          ContinuousLinearMap.snd ℝ Z ℝ +
        deriv (signedSquash 1) (a w / σ) • a.comp (ContinuousLinearMap.fst ℝ Z ℝ)) (w, σ) := by
  have hsnd : HasFDerivAt (fun q : Z × ℝ => q.2) (ContinuousLinearMap.snd ℝ Z ℝ) (w, σ) :=
    hasFDerivAt_snd
  have hfst : HasFDerivAt (fun q : Z × ℝ => a q.1) (a.comp (ContinuousLinearMap.fst ℝ Z ℝ))
      (w, σ) := a.hasFDerivAt.comp (w, σ) hasFDerivAt_fst
  have hq := hfst.mul ((hasDerivAt_inv hσ).comp_hasFDerivAt (w, σ) hsnd)
  have h := hsnd.mul
    (((contDiff_signedSquash_one.differentiable (by simp)) (a w / σ)).hasDerivAt.comp_hasFDerivAt
      (w, σ) (f := fun q : Z × ℝ => a q.1 * q.2⁻¹) (by exact hq))
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)).congr_fderiv ?_
  · show signedSquash q.2 (a q.1) = q.2 * signedSquash 1 (a q.1 * q.2⁻¹)
    rw [signedSquash_eq_mul, div_eq_mul_inv]
  · refine ContinuousLinearMap.ext fun v => ?_
    simp [div_eq_mul_inv]
    field_simp
    ring

/-- **The velocity of a squashed height** is at most a multiple of its square root, when those of
height and width are of theirs. -/
theorem exists_squashVelocity_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (a : Z →L[ℝ] ℝ) (w : Z) (σ A : ℝ) (v : Z × ℝ), 0 < σ → 0 ≤ A →
      |v.2| ≤ A * √σ → |a v.1| ≤ A * √|a w| →
        |fderiv ℝ (fun q : Z × ℝ => signedSquash q.2 (a q.1)) (w, σ) v| ≤
          K * A * √|signedSquash σ (a w)| := by
  obtain ⟨K₀, hK₀, hK⟩ := exists_deriv_signedSquash_le
  refine ⟨K₀ + 2 * K₀ + 1, by positivity, fun {Z} _ _ a w σ A v hσ hA hs hv => ?_⟩
  rw [(hasFDerivAt_signedSquash a hσ.ne').fderiv, signedSquash_eq_mul σ, abs_mul, abs_of_pos hσ,
    Real.sqrt_mul hσ.le]
  set q := a w / σ with hq
  obtain ⟨h1, h2, h3⟩ := hK q
  set m := √|signedSquash 1 q| with hm
  have hm0 : 0 ≤ m := Real.sqrt_nonneg _
  have hfirst : |(signedSquash 1 q - q * deriv (signedSquash 1) q) * v.2| ≤
      K₀ * A * (√σ * m) := by
    rw [abs_mul]
    exact (mul_le_mul h1 hs (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have hsecond : |deriv (signedSquash 1) q * a v.1| ≤ (2 * K₀ + 1) * A * (√σ * m) := by
    have hqa : √|a w| = √σ * √|q| := by
      rw [← Real.sqrt_mul hσ.le, hq, abs_div, abs_of_pos hσ, mul_div_cancel₀ _ hσ.ne']
    rw [abs_mul]
    rcases le_or_gt |q| 4 with h | h
    · have h4 : √|q| ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by linarith)
      have hv' : |a v.1| ≤ A * (2 * √σ) := hv.trans (mul_le_mul_of_nonneg_left (by
        rw [hqa, mul_comm 2]; exact mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg _)) hA)
      refine (mul_le_mul (h2 h) hv' (abs_nonneg _) (by positivity)).trans ?_
      nlinarith [mul_nonneg hA (mul_nonneg (Real.sqrt_nonneg σ) hm0)]
    · rw [h3 h, abs_one, one_mul]
      refine hv.trans ?_
      rw [hqa, hm, signedSquash_of_le_abs one_pos (by linarith), mul_assoc]
      exact le_mul_of_one_le_left (by positivity) (by linarith)
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_fst', smul_eq_mul]
  exact ((abs_add_le _ _).trans (add_le_add hfirst hsecond)).trans (le_of_eq (by ring))

end QuantisationTheory.BVBFV.ClusterLimit

end
