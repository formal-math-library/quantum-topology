/-
Powers of the distance to a straight knot and of the height as weights.
-/
import Canon.Lemmas.Analysis.DiracSystem.Garding
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.Cutoff

/-!
# Powers of the distance and of the height as weights

The Clifford relations bound the derivatives of a field by the symbols applied to them, and so in
a weight `R ^ α y ^ β` by its image under the formal adjoint and by the field itself.

## Main definitions

* `KapustinWitten.KnotEstimate.axisWeight`: the weight `R ^ α y ^ β`.

## Main results

* `KapustinWitten.KnotEstimate.System.integral_inner_op`: integration by parts.
* `KapustinWitten.KnotEstimate.System.integral_weight_fderiv_le`: the bound of the derivatives.
-/

open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KapustinWitten.KnotEstimate

/-- The weight `R ^ α y ^ β`. -/
def axisWeight (α β : ℝ) (z : Coord) : ℝ := axisDist z ^ α * z 3 ^ β

/-- It is positive on the half space. -/
theorem axisWeight_pos (α β : ℝ) {z : Coord} (hz : 0 < z 3) : 0 < axisWeight α β z :=
  mul_pos (Real.rpow_pos_of_pos (axisDist_pos hz).1 α) (Real.rpow_pos_of_pos hz β)

/-- It is smooth on the half space. -/
theorem contDiffOn_axisWeight (α β : ℝ) : ContDiffOn ℝ ∞ (axisWeight α β) upperFour := by
  have hR : ContDiffOn ℝ ∞ axisDist upperFour := by
    refine ContDiffOn.sqrt ?_ fun z hz => ?_
    · exact ((((contDiff_apply ℝ ℝ (1 : Fin 4)).pow 2).add ((contDiff_apply ℝ ℝ (2 : Fin 4)).pow
        2)).add ((contDiff_apply ℝ ℝ (3 : Fin 4)).pow 2)).contDiffOn
    · rw [← axisDist_sq]
      exact pow_ne_zero 2 (axisDist_pos hz).1.ne'
  exact (hR.rpow_const_of_ne fun z hz => (axisDist_pos hz).1.ne').mul
    ((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn.rpow_const_of_ne fun z hz => ne_of_gt hz)

/-- Its derivative is at most a multiple of its quotient by the height. -/
theorem norm_fderiv_axisWeight_le (α β : ℝ) {z : Coord} (hz : 0 < z 3) :
    ‖fderiv ℝ (axisWeight α β) z‖ ≤ (4 * |α| + |β|) * axisWeight α β z / z 3 := by
  obtain ⟨M, hM, -, -, hle⟩ := hasFDerivAt_axisDist hz
  obtain ⟨hR, hyR⟩ := axisDist_pos hz
  have hMn : ‖M‖ ≤ 4 := by
    have h := opNorm_sq_le_sum M
    have : ∑ i, ‖M (Pi.single i 1)‖ ^ 2 ≤ 4 := (Finset.sum_le_sum fun i _ =>
      pow_le_one₀ (norm_nonneg _) (hle i)).trans (by simp)
    nlinarith [norm_nonneg M]
  have htn : ‖coordHeight‖ ≤ 1 := coordHeight.opNorm_le_bound zero_le_one fun v => by
    simpa using norm_le_pi_norm v 3
  set A := axisDist z ^ α with hA
  set B := z 3 ^ β with hB
  have hA0 : 0 < A := Real.rpow_pos_of_pos hR α
  have hB0 : 0 < B := Real.rpow_pos_of_pos hz β
  have h : fderiv ℝ (axisWeight α β) z =
      A • ((β * (B / z 3)) • coordHeight) + B • ((α * (A / axisDist z)) • M) := by
    rw [hA, hB, ← Real.rpow_sub_one hR.ne', ← Real.rpow_sub_one hz.ne']
    exact ((hM.rpow_const (p := α) (Or.inl hR.ne')).fun_mul
      (NahmPole.hasFDerivAt_weight coordHeight β hz)).fderiv
  rw [h, axisWeight, ← hA, ← hB]
  refine (norm_add_le _ _).trans ?_
  simp only [smul_smul, norm_smul, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hA0,
    abs_of_pos hB0, abs_of_pos hR, abs_of_pos hz]
  have h1 : A * (|β| * (B / z 3)) * ‖coordHeight‖ ≤ A * (|β| * (B / z 3)) :=
    mul_le_of_le_one_right (by positivity) htn
  have h2 : B * (|α| * (A / axisDist z)) * ‖M‖ ≤ B * (|α| * (A / z 3)) * 4 := by
    gcongr
  exact (add_le_add h1 h2).trans_eq (by ring)

end KapustinWitten.KnotEstimate

namespace KapustinWitten.KnotEstimate.System

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (S : System F)

/-- A smooth field supported in a compact subset of the half space times a function smooth
there is smooth. -/
theorem contDiff_smul_of_tsupport {φ : Coord → ℝ} (hφ : ContDiffOn ℝ ∞ φ upperFour)
    {v : Coord → F} (hv : ContDiff ℝ ∞ v) (hvt : tsupport v ⊆ upperFour) :
    ContDiff ℝ ∞ fun z => φ z • v z := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z ∈ tsupport v
  · exact (hφ.contDiffAt (isOpen_upperFour.mem_nhds (hvt hz))).smul hv.contDiffAt
  · refine contDiffAt_const (c := (0 : F)).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with w hw
    simp [hw]

/-- **Integration by parts.** -/
theorem integral_inner_op {u v : Coord → F} (hu : ContDiff ℝ ∞ u) (hus : HasCompactSupport u)
    (hut : tsupport u ⊆ upperFour) (hv : ContDiff ℝ ∞ v) :
    ∫ z, ⟪S.op u z, v z⟫ = ∫ z, ⟪u z, S.opAdj v z⟫ := by
  have hd : ∀ {w : Coord → F}, ContDiff ℝ ∞ w → ∀ i : Fin 4,
      Continuous fun z => fderiv ℝ w z (Pi.single i 1) := fun hw i =>
    (hw.continuous_fderiv (by simp)).clm_apply continuous_const
  have hint : ∀ {f : Coord → ℝ}, ContinuousOn f upperFour → (∀ z ∉ tsupport u, f z = 0) →
      Integrable f := fun hf h0 => by
    obtain ⟨h1, h2⟩ := continuous_of_zero_off hus hut hf h0
    exact h1.integrable_of_hasCompactSupport h2
  set a : Fin 4 → F →L[ℝ] F := fun i => S.adjointSystem.allSymbol i
  have hB : ∀ z, ⟪S.zero (Fin.tail z) (u z), v z⟫ = ⟪u z, S.zero (Fin.tail z) (v z)⟫ := fun z => by
    by_cases hz : z ∈ upperFour
    · exact S.symm _ (tail_mem_upperThree hz) _ _
    · simp [image_eq_zero_of_notMem_tsupport fun h => hz (hut h)]
  have hl : ∀ z, ⟪S.op u z, v z⟫ = (∑ i, ⟪fderiv ℝ u z (Pi.single i 1), a i (v z)⟫) +
      ⟪u z, S.zero (Fin.tail z) (v z)⟫ := fun z => by
    simp only [op_eq_sum, inner_add_left, sum_inner, S.inner_allSymbol, hB, a]
  have hr : ∀ z, ⟪u z, S.opAdj v z⟫ =
      (∑ i, -⟪u z, a i (fderiv ℝ v z (Pi.single i 1))⟫) + ⟪u z, S.zero (Fin.tail z) (v z)⟫ :=
    fun z => by
      rw [S.opAdj_eq_neg, op_eq_sum, show S.adjointSystem.zero = fun x => -S.zero x from rfl,
        inner_neg_right, inner_add_right, inner_sum, neg_apply, inner_neg_right, neg_add, neg_neg,
        Finset.sum_neg_distrib]
  have iB : Integrable fun z => ⟪u z, S.zero (Fin.tail z) (v z)⟫ :=
    hint (hu.continuous.continuousOn.inner ((S.contDiffOn_zero.continuousOn.comp
        (f := (Fin.tail : Coord → Fin 3 → ℝ)) (Continuous.continuousOn
          (continuous_pi fun i => continuous_apply i.succ)) fun z hz => hz).clm_apply
      hv.continuous.continuousOn)) fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz]
  have il : ∀ i : Fin 4, Integrable fun z => ⟪fderiv ℝ u z (Pi.single i 1), a i (v z)⟫ := fun i =>
    hint ((hd hu i).inner ((a i).continuous.comp hv.continuous)).continuousOn
      fun z hz => by simp [fderiv_of_notMem_tsupport ℝ hz]
  have ir : ∀ i : Fin 4, Integrable fun z => -⟪u z, a i (fderiv ℝ v z (Pi.single i 1))⟫ :=
    fun i => (hint (hu.continuous.inner ((a i).continuous.comp (hd hv i))).continuousOn
      fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz]).neg
  simp only [hl, hr]
  rw [integral_add (integrable_finsetSum _ fun i _ => il i) iB,
    integral_add (integrable_finsetSum _ fun i _ => ir i) iB,
    integral_finsetSum _ fun i _ => il i, integral_finsetSum _ fun i _ => ir i]
  refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)
  rw [integral_neg, DiracSystem.integral_inner_fderiv_eq (μ := volume) (B := fun _ => a i)
    (hu.of_le (by simp)) (hv.of_le (by simp)) contDiff_const hus]
  simp

/-- The derivatives have the `L²` norm of the symbols applied to them. -/
theorem integral_sum_sq_fderiv {u : Coord → F} (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u) :
    ∫ z, ∑ i, ‖fderiv ℝ u z (Pi.single i 1)‖ ^ 2 =
      ∫ z, ‖∑ i, S.allSymbol i (fderiv ℝ u z (Pi.single i 1))‖ ^ 2 := by
  rw [DiracSystem.integral_norm_sq_eq (μ := volume)
    (show ContDiff ℝ 2 u from hu.of_le (WithTop.coe_le_coe.2 le_top)) hs
    (fun i : Fin 4 => (Pi.single i 1 : Coord)) (a := fun i _ => S.allSymbol i)
    (B := fun i j _ => S.adjointSystem.allSymbol i ∘L S.allSymbol j)
    (G := fun i j _ => if i = j then 1 else 0)
    (fun i j _ p q => by rw [S.inner_allSymbol, ContinuousLinearMap.comp_apply])
    (fun i j => contDiff_const) (fun i j => contDiff_const) fun i j _ => by
      ext p
      simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, S.adjointSystem_allSymbol,
        S.allSymbolAdj_allSymbol]
      split_ifs <;> simp]
  simp

/-- A perturbation of the formal adjoint vanishes off the support of the field. -/
theorem eq_zero_off_of_perturbation {η : ℝ} {v g : Coord → F}
    (hg : ∀ z, ‖g z - S.opAdj v z‖ ≤ η * (‖fderiv ℝ v z‖ + ‖v z‖ / z 3)) {z : Coord}
    (hz : z ∉ tsupport v) : v z = 0 ∧ fderiv ℝ v z = 0 ∧ g z = 0 := by
  refine ⟨image_eq_zero_of_notMem_tsupport hz, fderiv_of_notMem_tsupport ℝ hz, ?_⟩
  simpa [S.opAdj_eq_neg, S.adjointSystem.op_eq_zero hz, image_eq_zero_of_notMem_tsupport hz,
    fderiv_of_notMem_tsupport ℝ hz] using hg z

/-- The system of a weighted field, in terms of the formal adjoint of the field. -/
theorem adjointSystem_op_smul {φ : Coord → ℝ} (hφ : ContDiffOn ℝ ∞ φ upperFour) {v : Coord → F}
    (hv : ContDiff ℝ ∞ v) {z : Coord} (hz : z ∈ upperFour) :
    S.adjointSystem.op (fun y => φ y • v y) z = -(φ z • S.opAdj v z) +
      ∑ i, fderiv ℝ φ z (Pi.single i 1) • S.adjointSystem.allSymbol i (v z) := by
  rw [S.adjointSystem.op_smul ((hφ.contDiffAt (isOpen_upperFour.mem_nhds hz)).differentiableAt
    (by simp)) (hv.differentiable (by simp) z), S.opAdj_eq_neg, smul_neg, neg_neg]

/-- Three squares. -/
theorem sq_add_three_le (p q r : ℝ) : (p + q + r) ^ 2 ≤ 3 * (p ^ 2 + q ^ 2 + r ^ 2) := by
  nlinarith [sq_nonneg (p - q), sq_nonneg (p - r), sq_nonneg (q - r)]

/-- The weighted squares of a field, of its derivative and of a perturbation of its image are
integrable, as is a combination of them. -/
theorem integrable_weighted {η : ℝ} {v g : Coord → F} (hv : ContDiff ℝ ∞ v)
    (hvs : HasCompactSupport v) (hvt : tsupport v ⊆ upperFour) (hgc : Continuous g)
    (hg : ∀ z, ‖g z - S.opAdj v z‖ ≤ η * (‖fderiv ℝ v z‖ + ‖v z‖ / z 3)) (α β : ℝ) :
    (Integrable fun z => (axisWeight α β z * ‖v z‖ / z 3) ^ 2) ∧
    (Integrable fun z => (axisWeight α β z * ‖fderiv ℝ v z‖) ^ 2) ∧
    ∀ a d : ℝ,
      Integrable (fun z => 3 * ((axisWeight α β z * ‖g z‖) ^ 2 +
        a * (axisWeight α β z * ‖fderiv ℝ v z‖) ^ 2 +
          d * (axisWeight α β z * ‖v z‖ / z 3) ^ 2)) ∧
      ∫ z, 3 * ((axisWeight α β z * ‖g z‖) ^ 2 + a * (axisWeight α β z * ‖fderiv ℝ v z‖) ^ 2 +
          d * (axisWeight α β z * ‖v z‖ / z 3) ^ 2) =
        3 * ((∫ z, (axisWeight α β z * ‖g z‖) ^ 2) +
          a * (∫ z, (axisWeight α β z * ‖fderiv ℝ v z‖) ^ 2) +
            d * ∫ z, (axisWeight α β z * ‖v z‖ / z 3) ^ 2) := by
  have hsq : ∀ {f : Coord → ℝ}, ContinuousOn f upperFour → (∀ z ∉ tsupport v, f z = 0) →
      Integrable fun z => f z ^ 2 := fun hf h0 => by
    obtain ⟨h1, h2⟩ := continuous_of_zero_off hvs hvt (hf.pow 2) fun z hz => by simp [h0 z hz]
    exact h1.integrable_of_hasCompactSupport h2
  have hwc : ContinuousOn (axisWeight α β) upperFour := (contDiffOn_axisWeight α β).continuousOn
  have i0 : Integrable fun z => (axisWeight α β z * ‖g z‖) ^ 2 :=
    hsq (hwc.mul hgc.norm.continuousOn)
      fun z hz => by simp [(S.eq_zero_off_of_perturbation hg hz).2.2]
  have i1 : Integrable fun z => (axisWeight α β z * ‖v z‖ / z 3) ^ 2 :=
    hsq ((hwc.mul hv.continuous.norm.continuousOn).div (continuous_apply 3).continuousOn
      fun z hz => ne_of_gt hz) fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz]
  have i2 : Integrable fun z => (axisWeight α β z * ‖fderiv ℝ v z‖) ^ 2 :=
    hsq (hwc.mul (hv.continuous_fderiv (by simp)).norm.continuousOn)
      fun z hz => by simp [fderiv_of_notMem_tsupport ℝ hz]
  refine ⟨i1, i2, fun a d => ?_⟩
  have h := i0.add (i2.const_mul a)
  refine ⟨(h.add (i1.const_mul d)).const_mul _, ?_⟩
  rw [integral_const_mul, integral_add (f := fun z => (axisWeight α β z * ‖g z‖) ^ 2 +
      a * (axisWeight α β z * ‖fderiv ℝ v z‖) ^ 2)
    (g := fun z => d * (axisWeight α β z * ‖v z‖ / z 3) ^ 2) h (i1.const_mul d),
    integral_add i0 (i2.const_mul a), integral_const_mul, integral_const_mul]

/-- The derivative in the weight `(α, β)`, by the Clifford relations. -/
theorem integral_weight_fderiv_le {Cb : ℝ} (hCb : ∀ x ∈ upperThree, ‖S.zero x‖ ≤ Cb / x 2)
    {η α β m : ℝ} (hη : η ≤ 1) (hm : 4 * |α| + |β| ≤ m) {v g : Coord → F}
    (hv : ContDiff ℝ ∞ v) (hvs : HasCompactSupport v) (hvt : tsupport v ⊆ upperFour)
    (hgc : Continuous g)
    (hg : ∀ z, ‖g z - S.opAdj v z‖ ≤ η * (‖fderiv ℝ v z‖ + ‖v z‖ / z 3)) :
    ∫ z, (axisWeight α β z * ‖fderiv ℝ v z‖) ^ 2 ≤
      24 * (∫ z, (axisWeight α β z * ‖g z‖) ^ 2) +
        24 * η ^ 2 * (∫ z, (axisWeight α β z * ‖fderiv ℝ v z‖) ^ 2) +
          (24 * (|Cb| + (4 * m + 1)) ^ 2 + 2 * m ^ 2) *
            ∫ z, (axisWeight α β z * ‖v z‖ / z 3) ^ 2 := by
  obtain ⟨i1, i2, iA⟩ := S.integrable_weighted hv hvs hvt hgc hg α β
  set w := axisWeight α β
  set u : Coord → F := fun z => w z • v z
  have hu : ContDiff ℝ ∞ u := contDiff_smul_of_tsupport (contDiffOn_axisWeight _ _) hv hvt
  have hus : HasCompactSupport u := hvs.smul_left
  have hut : tsupport u ⊆ upperFour := (tsupport_smul_subset_right w v).trans hvt
  have hd : ∀ z ∈ upperFour, ‖fderiv ℝ w z‖ ≤ m * w z / z 3 := fun z hz =>
    (norm_fderiv_axisWeight_le _ _ hz).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hm (axisWeight_pos _ _ hz).le) (le_of_lt hz))
  have hsum : Integrable fun z => ∑ i, ‖fderiv ℝ u z (Pi.single i 1)‖ ^ 2 :=
    integrable_finsetSum _ fun i _ => (((hu.continuous_fderiv (by simp)).clm_apply
      continuous_const).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hus fun z hz => by simp [fderiv_of_notMem_tsupport ℝ hz])
  have hT : (∫ z, ∑ i, ‖fderiv ℝ u z (Pi.single i 1)‖ ^ 2) ≤
      3 * ((∫ z, (w z * ‖g z‖) ^ 2) + η ^ 2 * (∫ z, (w z * ‖fderiv ℝ v z‖) ^ 2) +
        (|Cb| + (4 * m + 1)) ^ 2 * ∫ z, (w z * ‖v z‖ / z 3) ^ 2) := by
    rw [S.adjointSystem.integral_sum_sq_fderiv hu hus, ← (iA _ _).2]
    refine integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _) (iA _ _).1
      (ae_of_all _ fun z => ?_)
    dsimp only
    by_cases hz : z ∈ upperFour
    · have hy : (0 : ℝ) < z 3 := hz
      have hw : 0 < w z := axisWeight_pos _ _ hz
      have hB : ‖S.zero (Fin.tail z) (u z)‖ ≤ |Cb| / z 3 * (w z * ‖v z‖) := by
        rw [show w z * ‖v z‖ = ‖u z‖ by simp [u, norm_smul, abs_of_pos hw]]
        refine ((S.zero _).le_opNorm _).trans (mul_le_mul_of_nonneg_right
          ((hCb _ (tail_mem_upperThree hz)).trans ?_) (norm_nonneg _))
        exact div_le_div_of_nonneg_right (le_abs_self _) hy.le
      have hgb : ‖S.opAdj v z‖ ≤ ‖g z‖ + η * (‖fderiv ℝ v z‖ + ‖v z‖ / z 3) :=
        (norm_le_norm_add_norm_sub' _ (g z)).trans
          (add_le_add le_rfl ((norm_sub_rev _ _).trans_le (hg z)))
      have e : S.adjointSystem.op u z + S.zero (Fin.tail z) (u z) =
          ∑ i, S.adjointSystem.allSymbol i (fderiv ℝ u z (Pi.single i 1)) := by
        simp [op_eq_sum, adjointSystem]
      refine (pow_le_pow_left₀ (norm_nonneg _) ?_ 2).trans ((sq_add_three_le (w z * ‖g z‖)
        (η * (w z * ‖fderiv ℝ v z‖))
        ((|Cb| + (4 * m + 1)) * (w z * ‖v z‖ / z 3))).trans_eq (by ring))
      rw [← e, S.adjointSystem_op_smul (contDiffOn_axisWeight _ _) hv hz]
      refine norm_add₃_le.trans ((add_le_add (add_le_add (le_of_eq (norm_neg _))
        (S.adjointSystem.norm_sum_allSymbol_le _ _)) hB).trans ?_)
      rw [norm_smul, Real.norm_of_nonneg hw.le]
      refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hgb hw.le)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hd z hz) zero_le_four)
          (norm_nonneg _))) le_rfl).trans ?_
      have hp : 0 ≤ w z * ‖v z‖ / z 3 := by positivity
      linear_combination mul_le_mul_of_nonneg_right hη hp
    · obtain ⟨h0, h1, h2⟩ := S.eq_zero_off_of_perturbation hg fun h' => hz (hvt h')
      simp [h0, h1, h2, fderiv_of_notMem_tsupport ℝ fun h' => hz (hut h')]
  calc ∫ z, (w z * ‖fderiv ℝ v z‖) ^ 2
      ≤ ∫ z, (8 * (∑ i, ‖fderiv ℝ u z (Pi.single i 1)‖ ^ 2) +
          2 * m ^ 2 * (w z * ‖v z‖ / z 3) ^ 2) := by
        refine integral_mono i2 ((hsum.const_mul _).add (i1.const_mul _)) fun z => ?_
        dsimp only
        by_cases hz : z ∈ upperFour
        · have hw : 0 < w z := axisWeight_pos _ _ hz
          have hA : w z * ‖fderiv ℝ v z‖ ≤ ‖fderiv ℝ u z‖ + m * (w z * ‖v z‖ / z 3) := by
            have he : w z • fderiv ℝ v z = fderiv ℝ u z - (fderiv ℝ w z).smulRight (v z) := by
              rw [fderiv_fun_smul (((contDiffOn_axisWeight α β).contDiffAt
                (isOpen_upperFour.mem_nhds hz)).differentiableAt (by simp))
                (hv.differentiable (by simp) z), add_sub_cancel_right]
            rw [show w z * ‖fderiv ℝ v z‖ = ‖w z • fderiv ℝ v z‖ by
              rw [norm_smul, Real.norm_of_nonneg hw.le], he]
            refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
            rw [ContinuousLinearMap.norm_smulRight_apply]
            exact (mul_le_mul_of_nonneg_right (hd z hz) (norm_nonneg _)).trans_eq (by ring)
          nlinarith [pow_le_pow_left₀ (mul_nonneg hw.le (norm_nonneg _)) hA 2,
            opNorm_sq_le_sum (fderiv ℝ u z),
            sq_nonneg (‖fderiv ℝ u z‖ - m * (w z * ‖v z‖ / z 3))]
        · simp only [fderiv_of_notMem_tsupport ℝ fun h' => hz (hvt h'), norm_zero, mul_zero, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
          exact add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => sq_nonneg _))
            (mul_nonneg (by positivity) (sq_nonneg _))
    _ = 8 * (∫ z, ∑ i, ‖fderiv ℝ u z (Pi.single i 1)‖ ^ 2) +
          2 * m ^ 2 * ∫ z, (w z * ‖v z‖ / z 3) ^ 2 := by
        rw [integral_add (hsum.const_mul _) (i1.const_mul _), integral_const_mul,
          integral_const_mul]
    _ ≤ _ := by linear_combination 8 * hT

variable [FiniteDimensional ℝ F]

/-- The two bounds absorb the perturbation. -/
theorem add_le_of_absorb {I₀ I₁ I₂ c b m η : ℝ} (hI0 : 0 ≤ I₀) (hI1 : 0 ≤ I₁) (hI2 : 0 ≤ I₂)
    (hc : 0 ≤ c) (hb : 0 ≤ b) (hm : 0 ≤ m)
    (hη : (c + 24 + b * c) * (1 + m) * η ^ 2 ≤ 1 / 2)
    (h1 : I₁ ≤ c * (I₀ + η ^ 2 * I₂ + η ^ 2 * m * I₁))
    (h2 : I₂ ≤ 24 * I₀ + 24 * η ^ 2 * I₂ + b * I₁) :
    I₁ + I₂ ≤ 2 * ((c + 24 + b * c) * (1 + m)) * I₀ := by
  set L := I₁ + I₂
  have hm2 : I₂ + m * I₁ ≤ (1 + m) * L := by nlinarith [mul_nonneg hm hI2]
  have hm3 : I₂ ≤ (1 + m) * L := by nlinarith [mul_nonneg hm hI1, mul_nonneg hm hI2]
  have h1' : I₁ ≤ c * (I₀ + η ^ 2 * ((1 + m) * L)) :=
    h1.trans (mul_le_mul_of_nonneg_left
      (by linarith [mul_le_mul_of_nonneg_left hm2 (sq_nonneg η)]) hc)
  have hP : 0 ≤ c + 24 + b * c := by positivity
  have h5 : (c + 24 + b * c) * I₀ ≤ (c + 24 + b * c) * (1 + m) * I₀ :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hP (le_add_of_nonneg_right hm)) hI0
  linear_combination 2 * h1' +
    2 * (mul_le_mul_of_nonneg_left h1' hb) + 2 * h2 +
    48 * (mul_le_mul_of_nonneg_left hm3 (sq_nonneg η)) +
    2 * h5 + 2 * (mul_le_mul_of_nonneg_right hη (show 0 ≤ L from add_nonneg hI1 hI2))

end KapustinWitten.KnotEstimate.System

end
