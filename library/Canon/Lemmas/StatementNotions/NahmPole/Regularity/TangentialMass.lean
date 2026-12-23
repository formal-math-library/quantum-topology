/-
Weighted masses of the derivatives along the boundary of a constrained system.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.GainRates

/-!
# Masses of the derivatives along the boundary

A difference of order `p ≥ 1` along the boundary gains `p - 1 / 2`.  Hence the quotient
`s ^ (-j) Δ_s ^ j U` changes by a family of gain `1 / 2` when the step is doubled, so its mass is
bounded along a dyadic sequence of steps, and by Fatou's lemma that of the derivative of order `j`,
its limit, is finite.

## Main results

* `KapustinWitten.StatementNotions.IsConstrainedSystem.weightMass_dirIter_ne_top`: the finiteness.
-/

open MeasureTheory Set Filter Topology Finset
open scoped ContDiff RealInnerProductSpace fwdDiff ENNReal

noncomputable section

namespace KapustinWitten.StatementNotions

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {Ω : Set Coord} {ε : ℝ} {A P : F →L[ℝ] F}
  {a : Fin 3 → Coord → F →L[ℝ] F} {L : Coord → F →L[ℝ] F} {Q : F →L[ℝ] F →L[ℝ] F}
  {f U : Coord → F} {K : Set Coord}

/-- The change of the difference quotient of order `j` when the step is doubled gains `1 / 2`. -/
theorem IsConstrainedSystem.isGain_quotient_sub (h : IsConstrainedSystem Ω ε A P a L Q f U)
    {w : Coord} (hw : w 3 = 0) (j : ℕ) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    IsGain (ε / 2 - 1) (1 / 2) K fun s z =>
      ‖(s ^ j)⁻¹ • Δ_[s • w]^[j] U z - ((2 * s) ^ j)⁻¹ • Δ_[(2 * s) • w]^[j] U z‖ := by
  have g : ∀ l ∈ range j, IsGain (ε / 2 - 1) (1 / 2) K fun s z =>
      ((2 : ℝ) ^ (j - (l + 1)) * j.choose (l + 1) * ((2 : ℝ) ^ j)⁻¹) * s ^ (-(j : ℝ)) *
        ‖Δ_[s • w]^[j + (l + 1)] U z‖ := fun l _ => by
    refine ((h.isGain_order hw (by omega : 1 ≤ j + (l + 1)) hK hKΩ).const_mul _ _).of_le ?_
    push_cast
    linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  refine (IsGain.sum hK.measurableSet _ g).mono hK.measurableSet ?_
  have h2 : Tendsto (fun s : ℝ => 2 * s) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun s hs =>
      show (0 : ℝ) < 2 * s from mul_pos two_pos hs⟩
    simpa using ((continuous_const_mul (2 : ℝ)).tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  filter_upwards [h.eventually_contDiffAt hK hKΩ hw j,
    h2.eventually (h.eventually_contDiffAt hK hKΩ hw j), eventually_mem_nhdsWithin]
    with s hsd hsd2 hs0
  refine ⟨fun z hz => (((hsd z hz).2.continuousAt.const_smul _).sub
    ((hsd2 z hz).2.continuousAt.const_smul _)).norm.continuousWithinAt, fun z hz => ?_⟩
  have hs : 0 < s := hs0
  rw [abs_norm]
  refine le_trans ?_ (le_abs_self _)
  have e : ((2 * s) ^ j)⁻¹ • Δ_[(2 * s) • w]^[j] U z = (s ^ j)⁻¹ • Δ_[s • w]^[j] U z +
      ∑ l ∈ range j, ((2 : ℝ) ^ (j - (l + 1)) * j.choose (l + 1) * ((2 * s) ^ j)⁻¹) •
        Δ_[s • w]^[j + (l + 1)] U z := by
    rw [mul_comm 2 s, mul_smul, two_smul, smul_add, fwdDiff_iter_double, Finset.smul_sum,
      Finset.sum_range_succ']
    simp only [← Int.cast_smul_eq_zsmul ℝ, smul_smul, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
      Int.cast_natCast, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero]
    rw [add_comm]
    congr 1
    · congr 1
      rw [mul_pow]
      field_simp
    · exact Finset.sum_congr rfl fun l _ => by rw [mul_comm]
  rw [e, sub_add_cancel_left, norm_neg]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun l _ => ?_))
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_neg hs.le,
    Real.rpow_natCast, mul_pow, mul_inv]
  ring

/-- The difference quotient tends to the derivative. -/
theorem IsConstrainedSystem.tendsto_quotient (h : IsConstrainedSystem Ω ε A P a L Q f U)
    (w : Coord) (j : ℕ) {z : Coord} (hz : z ∈ Ω ∩ upperPart) :
    Tendsto (fun s : ℝ => (s ^ j)⁻¹ • Δ_[s • w]^[j] U z) (𝓝[>] 0) (𝓝 (dirIter w j U z)) := by
  have hO := h.isOpen.inter isOpen_upperPart
  set B := ‖dirIter w (j + 1) U z‖ + 1
  have hline : ContinuousAt (fun r : ℝ => z + r • w) 0 := by fun_prop
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ),
      z + r • w ∈ Ω ∩ upperPart ∧ ‖dirIter w (j + 1) U (z + r • w)‖ ≤ B := by
    have hc := ((NahmPole.contDiffAt_tangentialDeriv (v := fun _ : Unit => w) (h.contDiffAt hz)
      (List.replicate (j + 1) ())).continuousAt.norm)
    refine (hline.eventually (p := fun y => y ∈ Ω ∩ upperPart) ?_).and
      (hline.eventually (p := fun y => ‖dirIter w (j + 1) U y‖ ≤ B) ?_)
    · simpa using hO.mem_nhds hz
    · simpa using hc.eventually (ge_mem_nhds (lt_add_one _))
  obtain ⟨r₀, hr₀, hr⟩ := Metric.eventually_nhds_iff.1 hev
  have hb0 : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ‖(s ^ j)⁻¹ • Δ_[s • w]^[j] U z - dirIter w j U z‖ ≤ j * B * s := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < r₀ / (j + 1) by positivity)] with s hs
    have hmem : ∀ r ∈ Set.Icc 0 (0 + j * s), z + r • w ∈ Ω ∩ upperPart ∧
        ‖dirIter w (j + 1) U (z + r • w)‖ ≤ B := fun r hr' => by
      refine hr ?_
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hr'.1]
      have := (lt_div_iff₀ (show (0 : ℝ) < j + 1 by positivity)).1 hs.2
      linarith [hr'.2, hs.1]
    have h1 := norm_fwdDiff_iter_sub_le hs.1.le j (fun p r => dirIter w p U (z + r • w)) 0
      (fun p _ r hr' => hasDerivAt_dirIter (h.contDiffAt (hmem r hr').1) p)
      (fun r hr' => (hmem r hr').2)
    have e0 : (fun r : ℝ => dirIter w 0 U (z + r • w)) = fun r => U (z + r • w) := rfl
    simp only [e0, zero_smul, add_zero, ← fwdDiff_iter_line] at h1
    have hsj : (0 : ℝ) < s ^ j := pow_pos hs.1 j
    calc ‖(s ^ j)⁻¹ • Δ_[s • w]^[j] U z - dirIter w j U z‖
        = (s ^ j)⁻¹ * ‖Δ_[s • w]^[j] U z - s ^ j • dirIter w j U z‖ := by
          rw [← abs_of_pos (inv_pos.2 hsj), ← Real.norm_eq_abs, ← norm_smul, smul_sub, smul_smul,
            inv_mul_cancel₀ hsj.ne', one_smul]
          rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hsj)]
      _ ≤ (s ^ j)⁻¹ * (j * (s ^ (j + 1) * B)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hsj.le)
      _ = j * B * s := by
          rw [pow_succ]
          field_simp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun s => norm_nonneg _) hb0 ?_
  simpa using ((continuous_const_mul ((j : ℝ) * B)).tendsto (0 : ℝ)).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))

/-- **Finite masses** of the derivatives along the boundary. -/
theorem IsConstrainedSystem.weightMass_dirIter_ne_top (h : IsConstrainedSystem Ω ε A P a L Q f U)
    {w : Coord} (hw : w 3 = 0) (j : ℕ) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    weightMass (ε / 2 - 1) K (dirIter w j U) ≠ ⊤ := by
  set lam := ε / 2 - 1
  set q : ℝ → Coord → F := fun s z => (s ^ j)⁻¹ • Δ_[s • w]^[j] U z
  obtain ⟨C, hC0, hC⟩ := h.isGain_quotient_sub hw j hK hKΩ
  obtain ⟨Cu, -, hCu⟩ := h.exists_fwdDiff_dirIter_bound hK hKΩ hw hw j 0
  obtain ⟨s₁, hs₁, hev⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1
    (hC.and (hCu.and (h.eventually_contDiffAt hK hKΩ hw j)))
  set s₀ := s₁ / 2
  set t : ℕ → ℝ := fun n => s₀ * (1 / 2) ^ n
  have hs₀ : 0 < s₀ := half_pos hs₁
  have ht : ∀ n, t n ∈ Set.Ioo 0 s₁ := fun n =>
    ⟨mul_pos hs₀ (by positivity), lt_of_le_of_lt (mul_le_of_le_one_right hs₀.le
      (pow_le_one₀ (by norm_num) (by norm_num))) (half_lt_self hs₁)⟩
  have hcont : ∀ n, ContinuousOn (q (t n)) (K ∩ upperPart) := fun n z hz =>
    (((hev (ht n)).2.2 z hz).2.continuousAt.const_smul _).continuousWithinAt
  have hE0 : weightMass lam K (q (t 0)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (weightMass_mono hK.measurableSet
      (g := fun z => (((t 0) ^ j)⁻¹ * Cu) * z 3 ^ (3 * ε / 4 - 1)) fun z hz => ?_)
    · rw [weightMass_const_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (weightMass_rpow_ne_top hK (by simp only [lam]; linarith [h.exponent]))
    · have := (hev (ht 0)).2.1 z hz
      simp only [pow_zero, one_mul, dirIter, List.replicate_zero,
        NahmPole.tangentialDeriv] at this
      refine le_trans ?_ (le_abs_self _)
      rw [mul_assoc, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.2 (pow_nonneg (ht 0).1.le j))]
      exact mul_le_mul_of_nonneg_left this (inv_nonneg.2 (pow_nonneg (ht 0).1.le j))
  set E₀ := (weightMass lam K (q (t 0))).toReal
  set D := C * s₀
  have hD : 0 ≤ D := mul_nonneg hC0 hs₀.le
  have hbd : ∀ n, weightMass lam K (q (t n)) ≤ ENNReal.ofReal
      (Real.exp (4 * (1 - (3 / 4) ^ n)) * (E₀ + 4 * D * (1 - (3 / 4) ^ n))) := by
    intro n
    induction n with
    | zero => simp [E₀, ENNReal.ofReal_toReal hE0]
    | succ n ih =>
      set r : ℝ := (3 / 4) ^ n
      have hr0 : 0 < r := by positivity
      have hr1 : r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hd : weightMass lam K (fun z => q (t (n + 1)) z - q (t n) z) ≤
          ENNReal.ofReal (C * t (n + 1)) := by
        have h1 := (hev (ht (n + 1))).1.2
        rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at h1
        refine le_trans (weightMass_mono hK.measurableSet fun z _ => le_of_eq ?_) h1
        rw [norm_norm, show 2 * t (n + 1) = t n by simp only [t, pow_succ]; ring]
      refine (le_of_eq_of_le (congrArg (weightMass lam K) (funext fun z =>
        (add_sub_cancel (q (t n) z) (q (t (n + 1)) z)).symm))
        (weightMass_add_le_of_pos hK.measurableSet (hcont n) _ hr0)).trans ?_
      refine (add_le_add (mul_le_mul_right ih _) (mul_le_mul_right hd _)).trans ?_
      have hB : 0 ≤ Real.exp (4 * (1 - r)) * (E₀ + 4 * D * (1 - r)) :=
        mul_nonneg (Real.exp_pos _).le (add_nonneg ENNReal.toReal_nonneg
          (mul_nonneg (by positivity) (by linarith)))
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (mul_nonneg (by positivity) hB)
          (mul_nonneg (by positivity) (mul_nonneg hC0 (ht (n + 1)).1.le))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp : (1 + r) * Real.exp (4 * (1 - r)) ≤ Real.exp (4 * (1 - r * (3 / 4))) := by
        rw [show 4 * (1 - r * (3 / 4)) = r + 4 * (1 - r) by ring, Real.exp_add]
        exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp r]) (Real.exp_pos _).le
      have hsmall : (1 + r⁻¹) * (C * t (n + 1)) ≤ D * r := by
        have hp : (1 / 2 : ℝ) ^ n ≤ r * r := by
          simp only [r, ← mul_pow]
          exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
        have h3 : (1 + r⁻¹) * ((1 / 2 : ℝ) ^ n * (1 / 2)) ≤ r := by
          calc (1 + r⁻¹) * ((1 / 2 : ℝ) ^ n * (1 / 2)) ≤ (2 * r⁻¹) * (r * r * (1 / 2)) := by
                have : 1 ≤ r⁻¹ := one_le_inv₀ hr0 |>.2 hr1
                gcongr
                linarith
            _ = r := by field_simp
        calc (1 + r⁻¹) * (C * t (n + 1)) = D * ((1 + r⁻¹) * ((1 / 2 : ℝ) ^ n * (1 / 2))) := by
              simp only [D, t, pow_succ]; ring
          _ ≤ D * r := mul_le_mul_of_nonneg_left h3 hD
      have he1 : 1 ≤ Real.exp (4 * (1 - r * (3 / 4))) := Real.one_le_exp (by linarith)
      have h4 := mul_le_mul_of_nonneg_right hexp (add_nonneg
        (ENNReal.toReal_nonneg (a := weightMass lam K (q (t 0))))
        (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * D) (by linarith : 0 ≤ 1 - r)))
      have h5 := mul_le_mul_of_nonneg_right he1 (mul_nonneg hD hr0.le)
      rw [pow_succ]
      simp only [E₀] at h4 ⊢
      linarith
  set B := Real.exp 4 * (E₀ + 4 * D)
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := B)) ?_
  set S := K ∩ upperPart
  have hS : MeasurableSet S := hK.measurableSet.inter isOpen_upperPart.measurableSet
  set g : ℕ → Coord → ℝ≥0∞ := fun n z =>
    ENNReal.ofReal (z 3 ^ (-2 * lam - 1) * ‖q (t n) z‖ ^ 2)
  have hmeas : ∀ n, AEMeasurable (g n) (volume.restrict S) := fun n =>
    ((((continuous_apply 3).continuousOn.rpow_const fun z hz => Or.inl (ne_of_gt hz.2)).mul
      ((hcont n).norm.pow 2)).aemeasurable hS).ennreal_ofReal
  have htend : Tendsto t atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => (ht n).1⟩
    simpa [t] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul s₀
  calc weightMass lam K (dirIter w j U) = ∫⁻ z in S, liminf (fun n => g n z) atTop :=
        setLIntegral_congr_fun hS fun z hz => by
          refine (Tendsto.liminf_eq ?_).symm
          exact ENNReal.tendsto_ofReal ((((h.tendsto_quotient w j
            ⟨hKΩ hz.1, hz.2⟩).comp htend).norm.pow 2).const_mul _)
    _ ≤ liminf (fun n => ∫⁻ z in S, g n z) atTop := lintegral_liminf_le' hmeas
    _ ≤ ENNReal.ofReal B := by
        refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => (hbd n).trans
          (ENNReal.ofReal_le_ofReal ?_))
        have hr0 : (0 : ℝ) ≤ (3 / 4) ^ n := by positivity
        have hr1 : (3 / 4 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        refine mul_le_mul (Real.exp_le_exp.2 (by linarith))
          (add_le_add le_rfl (mul_le_of_le_one_right (by positivity) (by linarith)))
          (add_nonneg ENNReal.toReal_nonneg (mul_nonneg (by positivity) (by linarith)))
          (Real.exp_pos _).le

end KapustinWitten.StatementNotions

end
