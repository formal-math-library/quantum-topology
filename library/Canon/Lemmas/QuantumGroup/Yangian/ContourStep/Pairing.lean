/-
The pairing of two series in inverse powers as a contour integral.
-/
import Canon.Lemmas.QuantumGroup.GTL.Tensor.PairValue
import Canon.Lemmas.QuantumGroup.QuantumAffine.ContourStep.Moments

/-!
# The pairing of two series as a contour integral

Let `L` be the derivative of the series `∑ t r z ^ (-r-1)` near infinity, with finitely many
singularities in the plane.  The integral of `L z` times the value at `z + y` of a second series,
along closed curves that enclose all singularities of `L`, is for large `y` the pairing
`GTL.pairValue` of the two series, up to the sign.

## Main results

* `QuantumGroup.GTL.eventually_sum_curveIntegral_mul_logVal`
-/

noncomputable section

open Filter Topology MeasureTheory Checks.PathResidues QuantumGroup.QuantumAffine.ContourStep

namespace QuantumGroup.GTL

/-- **The sum of the series in inverse powers**, outside the disc. -/
theorem hasSum_logVal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {t : ℕ → E} {D r : ℝ} (hr : 0 ≤ r) (ht : ∀ q, ‖t q‖ ≤ D * r ^ q) {y : ℂ} (hy : r < ‖y‖) :
    HasSum (fun q => (y ^ (q + 1))⁻¹ • t q) (logVal t y) :=
  (Summable.of_norm_bounded ((summable_geometric_of_lt_one (div_nonneg hr (norm_nonneg y))
    ((div_lt_one (hr.trans_lt hy)).2 hy)).mul_left _)
      fun q => norm_inv_pow_smul_le ht (hr.trans_lt hy) le_rfl 1 q).hasSum

/-- The growth of a geometric sequence. -/
private theorem norm_geomSeq_le {z : ℂ} {D r : ℝ} (hD : 0 ≤ D) (hz : ‖z‖ ≤ r) (hzD : ‖z‖ ≤ D)
    (p : ℕ) : ‖geomSeq z p‖ ≤ D * r ^ p := by
  rw [geomSeq, norm_smul, norm_inv, norm_pow, pow_succ']
  have h1 : ‖(p : ℂ) + 1‖⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ ?_
    rw [← Nat.cast_add_one, Complex.norm_natCast]
    exact_mod_cast Nat.le_add_left 1 p
  exact (mul_le_of_le_one_left (by positivity) h1).trans (by gcongr)

/-- The pairing of a geometric sequence with another one. -/
theorem pairValue_geomSeq {t : ℕ → ℂ} {D r : ℝ} (hr : 0 ≤ r) (ht : ∀ q, ‖t q‖ ≤ D * r ^ q)
    {z y : ℂ} (hz : ‖z‖ ≤ r) (hzD : ‖z‖ ≤ D) (hy : 4 * r < ‖y‖) :
    HasSum (fun x : ℕ × ℕ => pairKernel x.1 x.2 • (y ^ (x.1 + x.2 + 2))⁻¹ •
      (geomSeq z x.1 * t x.2)) (logVal t (y + z) - logVal t y) := by
  have hs := hasSum_pairValue (t := geomSeq z) (t' := t) hr
    (norm_geomSeq_le (nonneg_of_norm_le_mul_pow ht) hz hzD) ht hy
  have hv (a : ℂ) (ha : ‖a‖ ≤ r) :
      HasSum (fun q => ((y + a) ^ (q + 1))⁻¹ • t q) (logVal t (y + a)) := by
    refine hasSum_logVal hr ht ?_
    have := norm_sub_norm_le y (-a)
    rw [sub_neg_eq_add, norm_neg] at this
    linarith
  have h0 := hv 0 (by simpa using hr)
  rw [add_zero] at h0
  refine ((hv z hz).sub h0).unique
    (((Equiv.prodComm ℕ ℕ).hasSum_iff.2 hs).prod_fiberwise fun q => ?_) ▸ hs
  rw [← sub_smul]
  refine ((hasSum_pairKernel_mul_pow (y := y) (a := z) (by linarith) q).smul_const
    (t q)).congr_fun fun p => ?_
  simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, geomSeq, smul_eq_mul]
  ring

/-- **Integrals of translated series in the inverse variable.** -/
theorem eventually_hasSum_curveIntegral_logVal {a b : ℂ} {γ : Path a b} (hγ : IsContour γ)
    {f : ℂ → ℂ} (hf : ∀ u, ContinuousAt f (γ u)) {t : ℕ → ℂ} {D r : ℝ} (hr : 0 < r)
    (ht : ∀ q, ‖t q‖ ≤ D * r ^ q) : ∀ᶠ y in cocompact ℂ, HasSum
      (fun x : ℕ × ℕ => pairKernel x.1 x.2 * (y ^ (x.1 + x.2 + 2))⁻¹ * ((x.1 : ℂ) + 1)⁻¹ * t x.2 *
        ∫ᶜ z in γ, form (fun z => f z * z ^ (x.1 + 1)) z)
      (∫ᶜ z in γ, form (fun z => f z * (logVal t (z + y) - logVal t y)) z) := by
  obtain ⟨M, hM⟩ := (isCompact_univ (X := unitInterval)).exists_bound_of_continuousOn
    (f := γ) (map_continuous γ).continuousOn
  have hD := nonneg_of_norm_le_mul_pow ht
  set R := max r M
  set E := max D M
  have hR : 0 < R := hr.trans_le (le_max_left r M)
  have hE : 0 ≤ E := hD.trans (le_max_left D M)
  have ht' (q : ℕ) : ‖t q‖ ≤ E * R ^ q := (ht q).trans (by
    gcongr
    exacts [le_max_left D M, le_max_left r M])
  set e : C(ℝ, ℂ) := γ.extend
  have hmem {u : ℝ} (hu : u ∈ Set.uIoc (0 : ℝ) 1) : u ∈ Set.Icc (0 : ℝ) 1 := by
    rw [Set.uIoc_of_le zero_le_one] at hu
    exact Set.Ioc_subset_Icc_self hu
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop (4 * R)] with y hy
  have hz {u : ℝ} (hu : u ∈ Set.uIoc (0 : ℝ) 1) : ‖e u‖ ≤ M := by
    rw [γ.extend_apply (hmem hu)]
    exact hM _ trivial
  have hy0 : 0 < ‖y‖ := lt_trans (by positivity) hy
  have hgeo := summable_geometric_of_lt_one (show 0 ≤ 4 * R / ‖y‖ by positivity)
    ((div_lt_one hy0).2 hy)
  have hc := (hgeo.mul_of_nonneg hgeo (fun _ => by positivity) fun _ => by positivity).mul_left
    (4 * E ^ 2 * (‖y‖ ^ 2)⁻¹)
  have hcont (x : ℕ × ℕ) : Continuous fun z : ℂ =>
      pairKernel x.1 x.2 • (y ^ (x.1 + x.2 + 2))⁻¹ • (geomSeq z x.1 * t x.2) := by
    unfold geomSeq
    fun_prop
  have key := intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun (x : ℕ × ℕ) u => (f (e u) * (pairKernel x.1 x.2 • (y ^ (x.1 + x.2 + 2))⁻¹ •
      (geomSeq (e u) x.1 * t x.2))) * deriv e u)
    (f := fun u => (f (e u) * (logVal t (y + e u) - logVal t y)) * deriv e u) (μ := volume)
    (a := 0) (b := 1)
    (fun x u => ‖f (e u) * deriv e u‖ * (4 * E ^ 2 * (‖y‖ ^ 2)⁻¹ *
      ((4 * R / ‖y‖) ^ x.1 * (4 * R / ‖y‖) ^ x.2)))
    (fun x => (intervalIntegrable_iff.1 (hγ.intervalIntegrable (F := fun z => f z *
      (pairKernel x.1 x.2 • (y ^ (x.1 + x.2 + 2))⁻¹ • (geomSeq z x.1 * t x.2))) fun u =>
        (hf u).mul (hcont x).continuousAt)).aestronglyMeasurable)
    (fun x => .of_forall fun u hu => ?_) (.of_forall fun u _ => hc.mul_left _)
    (by
      simp only [tsum_mul_left]
      exact ((hγ.intervalIntegrable hf).norm).mul_const _)
    (.of_forall fun u hu => ((pairValue_geomSeq hR.le ht' ((hz hu).trans (le_max_right r M))
      ((hz hu).trans (le_max_right D M)) hy).mul_left _).mul_right _)
  · refine Eq.mp ?_ key
    congr 1
    · funext x
      rw [curveIntegral_eq_intervalIntegral_deriv, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      simp only [form, e, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, geomSeq]
      ring
    · refine ((curveIntegral_eq_intervalIntegral_deriv _ _).trans ?_).symm
      refine intervalIntegral.integral_congr fun u _ => ?_
      simp only [form, e, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, add_comm]
  · rw [mul_right_comm, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_pairKernel_smul_le hR.le (norm_geomSeq_le hE
      ((hz hu).trans (le_max_right r M)) ((hz hu).trans (le_max_right D M))) ht' y x.1 x.2)
      (norm_nonneg _)

/-- **The pairing as a contour integral**: closed curves that enclose all singularities of the
derivative of the first series. -/
theorem eventually_sum_curveIntegral_mul_logVal {ι : Type*} [Fintype ι] {a : ι → ℂ}
    {γ : ∀ j, Path (a j) (a j)} {A B Q : Set ℂ} (h : Encloses γ A B) (hQ : Q.Finite) (hQA : Q ⊆ A)
    {L G : ℂ → ℂ} (hL : ∀ z ∉ Q, DifferentiableAt ℂ L z) (hL' : ∀ p ∈ Q, MeromorphicAt L p) {R : ℝ}
    {t t' : ℕ → ℂ} (hG : ∀ z : ℂ, R < ‖z‖ → HasDerivAt G (L z) z ∧
      HasSum (fun r => (z ^ (r + 1))⁻¹ * t r) (G z)) {D r : ℝ} (hr : 0 < r)
    (ht : ∀ q, ‖t q‖ ≤ D * r ^ q) (ht' : ∀ q, ‖t' q‖ ≤ D * r ^ q) : ∀ᶠ y in cocompact ℂ,
    (2 * Real.pi * Complex.I)⁻¹ * ∑ j, ∫ᶜ z in γ j, form (fun z => L z * logVal t' (z + y)) z =
      -pairValue t t' y := by
  have hm (m : ℕ) := sum_curveIntegral_mul_pow h hQ hQA hL hL' (c := fun m => t (m - 1)) hG m
  have hc (j u) : ContinuousAt L (γ j u) :=
    (hL _ fun hu => h.notMem j u (.inl (hQA hu))).continuousAt
  obtain ⟨M, hM0, hM⟩ : ∃ M, 0 ≤ M ∧ ∀ j u, ‖γ j u‖ ≤ M := by
    have h1 (j) := (isCompact_univ (X := unitInterval)).exists_bound_of_continuousOn
      (f := γ j) (map_continuous (γ j)).continuousOn
    choose M hM using h1
    exact ⟨∑ j, |M j|, Finset.sum_nonneg fun j _ => abs_nonneg _, fun j u =>
      (hM j u trivial).trans ((le_abs_self _).trans
        (Finset.single_le_sum (fun j _ => abs_nonneg (M j)) (Finset.mem_univ j)))⟩
  filter_upwards [eventually_all.2 fun j => eventually_hasSum_curveIntegral_logVal (h.isContour j)
    (hc j) hr ht', tendsto_norm_cocompact_atTop.eventually_gt_atTop (4 * r + M)] with y hy hyr
  have hlog (j u) : ContinuousAt (fun z => logVal t' (z + y)) (γ j u) := by
    have h1 : r < ‖γ j u + y‖ := by
      have := norm_sub_norm_le y (-γ j u)
      rw [sub_neg_eq_add, norm_neg, add_comm y] at this
      linarith [hM j u]
    exact ContinuousAt.comp (f := fun z => z + y) (analyticAt_logVal hr ht' h1).continuousAt
      (by fun_prop)
  have h1 := (hasSum_sum fun j (_ : j ∈ Finset.univ) => hy j).mul_left (2 * Real.pi * Complex.I)⁻¹
  have h2 := (hasSum_pairValue hr.le ht ht' (y := y) (by linarith)).neg
  have h3 := h1.unique (h2.congr_fun fun x => ?_)
  · rw [← h3]
    have h4 (j) : ∫ᶜ z in γ j, form (fun z => L z * (logVal t' (z + y) - logVal t' y)) z =
        (∫ᶜ z in γ j, form (fun z => L z * logVal t' (z + y)) z) -
          logVal t' y * ∫ᶜ z in γ j, form (fun z => L z * z ^ 0) z := by
      rw [← curveIntegral_const_mul, ← curveIntegral_fun_sub
        ((h.isContour j).curveIntegrable fun u => (hc j u).fun_mul (hlog j u))
        ((h.isContour j).curveIntegrable fun u => continuousAt_const.fun_mul
          ((hc j u).fun_mul (continuous_pow 0).continuousAt))]
      refine congrArg (fun ω : ℂ → ℂ →L[ℂ] ℂ => ∫ᶜ z in γ j, ω z) (funext fun z => ?_)
      refine ContinuousLinearMap.ext fun w => ?_
      simp only [form, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul]
      ring
    have h5 := hm 0
    simp only [h4]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub, mul_left_comm _ (logVal t' y), h5]
    simp
  · have h4 := hm (x.1 + 1)
    have h5 : (x.1 : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero x.1
    simp only [← Finset.mul_sum, smul_eq_mul]
    rw [mul_left_comm, h4]
    push_cast
    field_simp

end QuantumGroup.GTL
