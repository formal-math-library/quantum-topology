/-
The weighted inequality at a pole for a system known after a symmetric projection.
-/
import Canon.Lemmas.Analysis.NahmPole.CutoffEstimate
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.WeightMass

/-!
# The constrained inequality at a pole

Let `P` be symmetric and fix `A u`.  Then the pairing of `∂_y u + y⁻¹ A u + ∑ a_j ∂_j u` with
`A u` sees only its image under `P`, so the weighted mass of `u`, when finite, is bounded by that
of `y` times this image.  No bound on first derivatives and no Clifford relations are used.

## Main results

* `KapustinWitten.StatementNotions.exists_constrained_estimate`: the inequality.
-/

open MeasureTheory Filter Topology Set NahmPole
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace KapustinWitten.StatementNotions

variable {F : Type*} [NormedAddCommGroup F] {lam : ℝ} {K : Set Coord}

/-- A continuous function of finite mass has an integrable density. -/
theorem integrableOn_of_weightMass_ne_top (hK : MeasurableSet K) {v : Coord → F}
    (hv : ContinuousOn v (K ∩ upperPart)) (h : weightMass lam K v ≠ ∞) :
    IntegrableOn (fun z => z 3 ^ (-2 * lam - 1) * ‖v z‖ ^ 2) (K ∩ upperPart) := by
  have hm := hK.inter isOpen_upperPart.measurableSet
  have hc : ContinuousOn (fun z : Coord => z 3 ^ (-2 * lam - 1)) (K ∩ upperPart) :=
    (continuous_apply 3).continuousOn.rpow_const fun z hz => Or.inl (ne_of_gt hz.2)
  refine ⟨(hc.mul (hv.norm.pow 2)).aestronglyMeasurable hm, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_mem hm).mono fun z hz =>
    mul_nonneg (Real.rpow_nonneg (le_of_lt hz.2) _) (sq_nonneg _))]
  exact lt_top_iff_ne_top.2 h

/-- The mass of a continuous function of finite mass is the integral of the density. -/
theorem weightMass_eq_ofReal (hK : MeasurableSet K) {v : Coord → F}
    (hv : ContinuousOn v (K ∩ upperPart)) (h : weightMass lam K v ≠ ∞) :
    weightMass lam K v =
      ENNReal.ofReal (∫ z in K ∩ upperPart, z 3 ^ (-2 * lam - 1) * ‖v z‖ ^ 2) :=
  (ofReal_integral_eq_lintegral_ofReal (integrableOn_of_weightMass_ne_top hK hv h)
    ((ae_restrict_mem (hK.inter isOpen_upperPart.measurableSet)).mono fun _ hz =>
      mul_nonneg (Real.rpow_nonneg (le_of_lt hz.2) _) (sq_nonneg _))).symm

variable [InnerProductSpace ℝ F]

/-- **The constrained inequality.** -/
theorem exists_constrained_estimate {A P : F →L[ℝ] F} (hA : ∀ p q, ⟪A p, q⟫ = ⟪p, A q⟫)
    (hm : ∀ p, ‖p‖ ≤ ‖A p‖) (hP : ∀ p q, ⟪P p, q⟫ = ⟪p, P q⟫)
    {a : Fin 3 → Coord → F →L[ℝ] F} (ha : ∀ j, ContDiff ℝ 1 (a j))
    (haA : ∀ j z p q, ⟪A (a j z p), q⟫ = ⟪p, A (a j z q)⟫) (hlam : |lam| < 1)
    (hK : IsCompact K) :
    ∃ δ > (0 : ℝ), ∃ η > (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Coord → F) (G : Coord → ℝ),
      (∀ z ∈ upperPart, ContDiffAt ℝ 1 u z) → (∀ z, u z ≠ 0 → z ∈ K ∧ z 3 ≤ δ) →
      (∀ z ∈ upperPart, P (A (u z)) = A (u z)) → ContinuousOn G (K ∩ upperPart) →
      (∀ z ∈ K ∩ upperPart, z 3 * ‖P (poleSystem
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3) (Pi.single 3 1)
        (fun j : Fin 3 => Pi.single j.castSucc 1) A a u z)‖ ≤ G z + η * ‖u z‖) →
      weightMass lam K u ≠ ∞ →
        weightMass lam K u ≤ ENNReal.ofReal C * weightMass lam K G := by
  set t : Coord →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3
  set e : Coord := Pi.single 3 1
  set v : Fin 3 → Coord := fun j => Pi.single j.castSucc 1
  have hte : t e = 1 := by simp [t, e]
  have htv : ∀ j, t (v j) = 0 := fun j =>
    Pi.single_eq_of_ne (show (3 : Fin 4) ≠ j.castSucc from (Fin.castSucc_lt_last j).ne') 1
  obtain ⟨L, hL0, hL, hLz⟩ := exists_bound_deriv_smoothTransition
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (f := fun z => ∑ j, ‖fderiv ℝ (a j) z (v j)‖)
    (continuous_finsetSum _ fun j _ =>
      (((ha j).continuous_fderiv one_ne_zero).clm_apply continuous_const).norm).continuousOn
  set k₀ := 1 - |lam| with hk₀
  have hk₀p : 0 < k₀ := by linarith
  set κ := k₀ / (4 * (‖A‖ + 1))
  have hκ : 0 < κ := by positivity
  set δ := κ / (|M| + 1) with hδ
  set k := 1 * (1 - |lam|) - ‖A‖ * (|M| * δ + κ) with hk
  have hkp : 0 < k := by
    have h1 : |M| * δ ≤ κ := by
      rw [hδ, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg M]
    have h2 : (‖A‖ + 1) * κ = k₀ / 4 := by
      simp only [κ]
      field_simp
    nlinarith [norm_nonneg A]
  set c₀ := 2 * L * ‖P‖ with hc₀
  refine ⟨δ, by positivity, κ, hκ, 2 * (‖A‖ / k) ^ 2 + 1, by positivity,
    fun u G hu hsupp hPA hG hPu hfin => ?_⟩
  rcases eq_or_ne (weightMass lam K G) ∞ with hGtop | hGtop
  · rw [hGtop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  set S := K ∩ upperPart with hS
  have hSm : MeasurableSet S := hK.measurableSet.inter isOpen_upperPart.measurableSet
  have cu : ContinuousOn u S := fun z hz => (hu z hz.2).continuousAt.continuousWithinAt
  set N : Coord → ℝ := fun z => z 3 ^ (-2 * lam - 1) * ‖u z‖ ^ 2
  set Q : Coord → ℝ := fun z => z 3 ^ (-2 * lam - 1) * ‖G z‖ ^ 2
  have iN : IntegrableOn N S := integrableOn_of_weightMass_ne_top hK.measurableSet cu hfin
  have iQ : IntegrableOn Q S := integrableOn_of_weightMass_ne_top hK.measurableSet hG hGtop
  rw [weightMass_eq_ofReal hK.measurableSet cu hfin, weightMass_eq_ofReal hK.measurableSet hG hGtop,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  show ∫ z in S, N z ≤ (2 * (‖A‖ / k) ^ 2 + 1) * ∫ z in S, Q z
  set χ := poleCutoff t
  set near : ℕ → Set Coord := fun n => {z | ((n : ℝ) + 1) * z 3 ≤ 2}
  set R : ℕ → Coord → ℝ := fun n => (near n).indicator N
  have hnm : ∀ n, MeasurableSet (near n) := fun n =>
    (isClosed_le (continuous_const.mul (continuous_apply 3)) continuous_const).measurableSet
  have hNn : ∀ z ∈ S, 0 ≤ N z := fun z hz =>
    mul_nonneg (Real.rpow_nonneg (le_of_lt hz.2) _) (sq_nonneg _)
  have hχ01 : ∀ n z, 0 ≤ χ n z ∧ χ n z ≤ 1 := fun n z =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have key : ∀ n, ∫ z in S, χ n z ^ 2 * N z ≤
      (‖A‖ / k) ^ 2 * ∫ z in S, (2 * Q z + 2 * c₀ ^ 2 * R n z) := by
    intro n
    set U : Coord → F := fun z => χ n z • u z with hU
    have hn1 : (0 : ℝ) < n + 1 := by positivity
    have hzero : ∀ z, χ n z ≠ 0 → 1 / ((n : ℝ) + 1) ≤ z 3 := fun z hz => by
      by_contra hle
      refine hz (Real.smoothTransition.zero_of_nonpos ?_)
      have h2 := (lt_div_iff₀ hn1).1 (not_le.1 hle)
      show ((n : ℝ) + 1) * z 3 - 1 ≤ 0
      linarith
    have hUsupp : tsupport U ⊆ K ∩ {z | z 3 ≤ δ ∧ 1 / ((n : ℝ) + 1) ≤ z 3} := by
      refine closure_minimal (fun z hz => ?_) (hK.isClosed.inter ((isClosed_le
        (continuous_apply 3) continuous_const).inter (isClosed_le continuous_const
          (continuous_apply 3))))
      simp only [hU, Function.mem_support, ne_eq, smul_eq_zero, not_or] at hz
      exact ⟨(hsupp z hz.2).1, (hsupp z hz.2).2, hzero z hz.1⟩
    have hUt : ∀ z ∈ tsupport U, 0 < t z := fun z hz =>
      lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) (hUsupp hz).2.2
    have hUcs : HasCompactSupport U :=
      HasCompactSupport.of_support_subset_isCompact hK
        ((subset_tsupport U).trans fun z hz => (hUsupp hz).1)
    have hUS : ∀ z ∈ tsupport U, z ∈ S := fun z hz => ⟨(hUsupp hz).1, hUt z hz⟩
    have hUc : ContDiff ℝ 1 U := contDiff_iff_contDiffAt.2 fun z => by
      by_cases hz : z ∈ tsupport U
      · exact (contDiff_poleCutoff t n (k := 1)).contDiffAt.smul (hu z (hUt z hz))
      · exact (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
          (notMem_tsupport_iff_eventuallyEq.1 hz)
    set c := -2 * lam
    set X : Coord → ℝ := fun z => t z ^ c * ⟪poleSystem t e v A a U z, A (U z)⟫
    set Y : Coord → ℝ := fun z => t z ^ (c - 1) * (‖A (U z)‖ ^ 2 + lam * ⟪U z, A (U z)⟫) -
      t z ^ c * (1 / 2) * ∑ j, ⟪U z, A (fderiv ℝ (a j) z (v j) (U z))⟫
    set N' : Coord → ℝ := fun z => t z ^ (c - 1) * ‖U z‖ ^ 2
    have cw : ∀ r : ℝ, ∀ z, 0 < t z → ContinuousAt (fun y => t y ^ r) z := fun r z hz =>
      (hasFDerivAt_weight t r hz).continuousAt
    have cU := hUc.continuous
    have iN' : Integrable N' := integrable_of_support hUcs hUt
      (fun z hz => (cw _ z hz).mul (cU.norm.pow 2).continuousAt)
      fun z hz => by simp [N', image_eq_zero_of_notMem_tsupport hz]
    have iX : Integrable X := integrable_of_support hUcs hUt
      (fun z hz => (cw _ z hz).mul ((continuousAt_poleSystem hUc ha hz).inner
        (A.continuous.comp cU).continuousAt))
      fun z hz => by simp [X, image_eq_zero_of_notMem_tsupport hz]
    have iY : Integrable Y := integrable_of_support hUcs hUt
      (fun z hz => ((cw _ z hz).mul ((((A.continuous.comp cU).norm.pow 2).add
        (continuous_const.mul (cU.inner (A.continuous.comp cU)))).continuousAt)).sub
        (((cw _ z hz).mul continuousAt_const).mul (continuous_finsetSum _ fun j _ =>
          cU.inner (A.continuous.comp ((((ha j).continuous_fderiv one_ne_zero).clm_apply
            continuous_const).clm_apply cU))).continuousAt))
      fun z hz => by simp [Y, image_eq_zero_of_notMem_tsupport hz]
    have hid : ∫ z, X z = ∫ z, Y z := integral_pairing_eq hte htv hA ha haA hUc hUcs hUt lam
    have hpt : ∀ z ∈ S, k / 2 * N' z + X z - Y z ≤
        ‖A‖ ^ 2 / (2 * k) * (2 * Q z + 2 * c₀ ^ 2 * R n z) := by
      intro z hz
      have hT : 0 < z 3 := hz.2
      have hR0 : 0 ≤ R n z := indicator_apply_nonneg fun _ => hNn z hz
      have hQ0 : 0 ≤ Q z := mul_nonneg (Real.rpow_nonneg hT.le _) (sq_nonneg _)
      by_cases hzU : z ∈ tsupport U
      · obtain ⟨-, hzδ, -⟩ := hUsupp hzU
        set ρ : ℝ := |G z| + (if z ∈ near n then c₀ * ‖u z‖ else 0)
        have hsys : poleSystem t e v A a U z =
            χ n z • poleSystem t e v A a u z + fderiv ℝ (χ n) z e • u z := by
          have d := fun w => congrArg (fun T => T w)
            (fderiv_fun_smul ((contDiff_poleCutoff t n (k := 1)).differentiable one_ne_zero z)
              ((hu z hz.2).differentiableAt one_ne_zero))
          simp only [poleSystem, hU]
          rw [show fderiv ℝ (fun y => χ n y • u y) z e = _ from d e]
          simp only [show ∀ j, fderiv ℝ (fun y => χ n y • u y) z (v j) = _ from fun j => d (v j)]
          simp [fderiv_poleCutoff, htv, χ, smul_add, Finset.smul_sum, smul_comm (t z)⁻¹]
          abel
        have hder : z 3 * |fderiv ℝ (χ n) z e| ≤ if z ∈ near n then 2 * L else 0 := by
          rw [show fderiv ℝ (χ n) z e = _ from fderiv_poleCutoff t n z e, hte, mul_one,
            show t z = z 3 from rfl]
          split_ifs with hnear
          · rw [abs_mul, abs_of_pos hn1]
            calc z 3 * (|deriv Real.smoothTransition (((n : ℝ) + 1) * z 3 - 1)| * ((n : ℝ) + 1))
                = |deriv Real.smoothTransition (((n : ℝ) + 1) * z 3 - 1)| *
                    (((n : ℝ) + 1) * z 3) := by ring
              _ ≤ L * 2 := mul_le_mul (hL _) hnear (by positivity) hL0
              _ = 2 * L := mul_comm _ _
          · have hgt : ¬ ((n : ℝ) + 1) * z 3 ≤ 2 := hnear
            rw [hLz _ (Or.inr (by linarith [not_le.1 hgt]))]
            simp
        have hPU : z 3 * ‖P (poleSystem t e v A a U z)‖ ≤ ρ + κ * ‖U z‖ := by
          have hb := hPu z hz
          have h1 : z 3 * ‖χ n z • P (poleSystem t e v A a u z)‖ ≤ |G z| + κ * ‖U z‖ := by
            rw [hU, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ01 n z).1]
            calc z 3 * (χ n z * ‖P (poleSystem t e v A a u z)‖)
                = χ n z * (z 3 * ‖P (poleSystem t e v A a u z)‖) := by ring
              _ ≤ χ n z * (|G z| + κ * ‖u z‖) := mul_le_mul_of_nonneg_left
                  (hb.trans (add_le_add (le_abs_self _) le_rfl)) (hχ01 n z).1
              _ ≤ _ := by
                  rw [mul_add]
                  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (hχ01 n z).2)
                    (le_of_eq (by ring))
          have h2 : z 3 * ‖fderiv ℝ (χ n) z e • P (u z)‖ ≤
              if z ∈ near n then c₀ * ‖u z‖ else 0 := by
            rw [norm_smul, Real.norm_eq_abs, ← mul_assoc]
            refine (mul_le_mul hder (P.le_opNorm _) (norm_nonneg _) ?_).trans_eq ?_
            · split_ifs <;> positivity
            · split_ifs <;> simp [hc₀, mul_assoc]
          rw [hsys, map_add, map_smul, map_smul]
          refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hT.le).trans ?_
          rw [mul_add]
          linarith [add_le_add h1 h2]
        have hPAU : P (A (U z)) = A (U z) := by simp [hU, hPA z hz.2]
        have hX : ⟪poleSystem t e v A a U z, A (U z)⟫ ≤
            (ρ / z 3 + κ * (z 3)⁻¹ * ‖U z‖) * (‖A‖ * ‖U z‖) := by
          rw [← hPAU, ← hP]
          refine (real_inner_le_norm _ _).trans (mul_le_mul ?_ (A.le_opNorm _) (norm_nonneg _) ?_)
          · rw [div_eq_mul_inv, mul_right_comm, ← add_mul, ← div_eq_mul_inv, le_div_iff₀ hT,
              mul_comm]
            exact hPU
          · have h0 : 0 ≤ ρ := add_nonneg (abs_nonneg _) (by split_ifs <;> positivity)
            positivity
        have hSum : |∑ j, ⟪U z, A (fderiv ℝ (a j) z (v j) (U z))⟫| ≤
            ‖A‖ * |M| * ‖U z‖ ^ 2 := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ j, |⟪U z, A (fderiv ℝ (a j) z (v j) (U z))⟫|
              ≤ ∑ j, ‖U z‖ * (‖A‖ * (‖fderiv ℝ (a j) z (v j)‖ * ‖U z‖)) :=
                Finset.sum_le_sum fun j _ => (abs_real_inner_le_norm _ _).trans
                  (mul_le_mul_of_nonneg_left ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left
                    ((fderiv ℝ (a j) z (v j)).le_opNorm _) (norm_nonneg _))) (norm_nonneg _))
            _ = ‖A‖ * (∑ j, ‖fderiv ℝ (a j) z (v j)‖) * ‖U z‖ ^ 2 := by
                rw [Finset.mul_sum, Finset.sum_mul]
                exact Finset.sum_congr rfl fun j _ => by ring
            _ ≤ _ := by
                gcongr
                exact ((Real.le_norm_self _).trans (hM z hz.1)).trans (le_abs_self _)
        have main := pointwise_pole_le (p := ‖A (U z)‖) (q := ⟪U z, A (U z)⟫) hT hzδ
          (norm_nonneg (U z)) (norm_nonneg A) (abs_nonneg M) hlam.le
          (by simpa using hm (U z)) (abs_real_inner_le_norm _ _) hSum hX hk hkp
        have hρ2 : z 3 ^ (c - 1) * (z 3 * (ρ / z 3)) ^ 2 ≤ 2 * Q z + 2 * c₀ ^ 2 * R n z := by
          rw [mul_div_cancel₀ _ hT.ne']
          refine (mul_le_mul_of_nonneg_left add_sq_le (Real.rpow_nonneg hT.le _)).trans_eq ?_
          by_cases hnear : z ∈ near n <;>
            simp [Q, R, N, c, hnear, indicator_of_mem, indicator_of_notMem, mul_pow, sq_abs] <;>
            ring
        have hw1 : t z ^ c = z 3 ^ (c - 1) * z 3 := by
          show z 3 ^ c = _
          rw [← Real.rpow_add_one hT.ne']
          ring_nf
        have hmain := mul_le_mul_of_nonneg_left main (Real.rpow_nonneg hT.le (c - 1))
        have hρ3 := mul_le_mul_of_nonneg_left hρ2
          (show 0 ≤ ‖A‖ ^ 2 / (2 * k) by positivity)
        simp only [N', X, Y, hw1, show t z ^ (c - 1) = z 3 ^ (c - 1) from rfl] at hmain hρ3 ⊢
        linarith
      · simp [N', X, Y, image_eq_zero_of_notMem_tsupport hzU]
        positivity
    have hoff : ∀ f : Coord → ℝ, (∀ z ∉ tsupport U, f z = 0) → ∫ z in S, f z = ∫ z, f z :=
      fun f hf => setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz =>
        hf z fun h => hz (hUS z h)
    have iR : IntegrableOn (fun z => 2 * Q z + 2 * c₀ ^ 2 * R n z) S :=
      (iQ.const_mul 2).add ((iN.indicator (hnm n)).const_mul (2 * c₀ ^ 2))
    have hint := setIntegral_mono_on
      (((iN'.const_mul (k / 2)).add iX).sub iY).integrableOn (iR.const_mul (‖A‖ ^ 2 / (2 * k)))
      hSm hpt
    simp only [Pi.sub_apply, Pi.add_apply] at hint
    rw [hoff _ fun z hz => by simp [N', X, Y, image_eq_zero_of_notMem_tsupport hz],
      integral_sub (f := fun z => k / 2 * N' z + X z) ((iN'.const_mul (k / 2)).add iX) iY,
      integral_add (iN'.const_mul (k / 2)) iX, integral_const_mul, hid, add_sub_cancel_right,
      integral_const_mul] at hint
    have hNN : ∫ z in S, χ n z ^ 2 * N z = ∫ z, N' z := by
      rw [← hoff N' fun z hz => by simp [N', image_eq_zero_of_notMem_tsupport hz]]
      refine setIntegral_congr_fun hSm fun z _ => ?_
      simp only [N', N, hU, c, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      rw [show t z = z 3 from rfl]
      ring
    rw [hNN]
    calc ∫ z, N' z = 2 / k * (k / 2 * ∫ z, N' z) := by field_simp
      _ ≤ 2 / k * (‖A‖ ^ 2 / (2 * k) * ∫ z in S, (2 * Q z + 2 * c₀ ^ 2 * R n z)) := by gcongr
      _ = _ := by field_simp
  have hev : ∀ z ∈ S, ∀ᶠ n : ℕ in atTop, 2 < ((n : ℝ) + 1) * z 3 := fun z hz => by
    have hy : 0 < z 3 := hz.2
    obtain ⟨m, hm⟩ := exists_nat_gt (2 / z 3)
    filter_upwards [eventually_ge_atTop m] with n hn
    have : (m : ℝ) ≤ n := Nat.cast_le.2 hn
    rw [div_lt_iff₀ hy] at hm
    nlinarith
  have hae : ∀ᵐ z ∂volume.restrict S, z ∈ S := ae_restrict_mem hSm
  have hlimN : Tendsto (fun n => ∫ z in S, χ n z ^ 2 * N z) atTop (𝓝 (∫ z in S, N z)) := by
    refine tendsto_integral_of_dominated_convergence N (fun n => ?_) iN (fun n => ?_) ?_
    · exact ((contDiff_poleCutoff t n (k := 1)).continuous.pow 2).aestronglyMeasurable.mul iN.1
    · filter_upwards [hae] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hNn z hz))]
      exact mul_le_of_le_one_left (hNn z hz) (pow_le_one₀ (hχ01 n z).1 (hχ01 n z).2)
    · filter_upwards [hae] with z hz
      refine tendsto_nhds_of_eventually_eq ((hev z hz).mono fun n hn => ?_)
      have h1 : χ n z = 1 := Real.smoothTransition.one_of_one_le
        (show (1 : ℝ) ≤ ((n : ℝ) + 1) * z 3 - 1 by linarith)
      simp [h1]
  have hlimR : Tendsto (fun n => ∫ z in S, (2 * Q z + 2 * c₀ ^ 2 * R n z)) atTop
      (𝓝 (∫ z in S, 2 * Q z)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => 2 * Q z + 2 * c₀ ^ 2 * N z)
      (fun n => ((iQ.const_mul 2).add ((iN.indicator (hnm n)).const_mul (2 * c₀ ^ 2))).1)
      ((iQ.const_mul 2).add (iN.const_mul _)) (fun n => ?_) ?_
    · filter_upwards [hae] with z hz
      have hQ0 : 0 ≤ Q z := mul_nonneg (Real.rpow_nonneg (le_of_lt hz.2) _) (sq_nonneg _)
      have hR0 : 0 ≤ R n z := indicator_apply_nonneg fun _ => hNn z hz
      have hRN : R n z ≤ N z := indicator_apply_le' (fun _ => le_rfl) fun _ => hNn z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      gcongr
    · filter_upwards [hae] with z hz
      refine tendsto_nhds_of_eventually_eq ((hev z hz).mono fun n hn => ?_)
      simp [R, indicator_of_notMem (show z ∉ near n from fun h => not_lt.2 h hn)]
  have := le_of_tendsto_of_tendsto' hlimN (hlimR.const_mul ((‖A‖ / k) ^ 2)) key
  rw [integral_const_mul] at this
  have hQ0 : 0 ≤ ∫ z in S, Q z := setIntegral_nonneg hSm fun z hz =>
    mul_nonneg (Real.rpow_nonneg (le_of_lt hz.2) _) (sq_nonneg _)
  linarith

end KapustinWitten.StatementNotions

end
