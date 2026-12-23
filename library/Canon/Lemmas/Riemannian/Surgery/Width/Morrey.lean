/-
Morrey's inequality for maps of the plane, and compactness in the uniform topology.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Morrey's inequality on the plane

For a continuously differentiable map `u` of the plane and `p > 2`, the difference of the values
at two points at distance `r` is at most a constant times `r ^ (1 - 2 / p)` times the `L^p` norm
of the derivative on the disc of radius `r` about one of them.  Hence a bounded sequence of maps
with bounded `L^p` norms of the derivative has a subsequence that converges uniformly on a disc.

* `Riemannian.Width.norm_sub_le_of_setIntegral_rpow_le`: Morrey's inequality.
* `Riemannian.Width.exists_subseq_tendstoUniformlyOn`: the compactness statement.
-/

open MeasureTheory Set Filter Metric Complex
open scoped Topology

namespace Riemannian.Width

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A convex combination towards a point of a closed disc stays in it. -/
theorem add_smul_sub_mem_closedBall {x a w : ℂ} {r t : ℝ} (hx : x ∈ closedBall a r)
    (hw : w ∈ closedBall a r) (ht : t ∈ Icc (0 : ℝ) 1) : x + t • (w - x) ∈ closedBall a r := by
  exact (convex_closedBall a r).add_smul_sub_mem hx hw ht

/-- The mean of a non-negative function over a contracted disc is controlled by its `L^p` norm. -/
theorem setIntegral_comp_contraction_le {g : ℂ → ℝ} (hg : Continuous g) (hg0 : ∀ z, 0 ≤ g z)
    {a x : ℂ} {r t p K : ℝ} (hx : x ∈ closedBall a r) (ht : t ∈ Ioc (0 : ℝ) 1) (hp : 1 ≤ p)
    (hK : 0 < K)
    (hΦ : ∫ z in closedBall a r, g z ^ p ≤ K ^ p * volume.real (closedBall a r)) :
    ∫ w in closedBall a r, g (x + t • (w - x)) ≤
      2 * K * volume.real (closedBall a r) * t ^ (-(2 / p)) := by
  set B := closedBall a r
  have hB : IsCompact B := isCompact_closedBall a r
  have hp0 : 0 < p := by linarith
  have hgp : Continuous fun z => g z ^ p := hg.rpow_const fun z => Or.inr hp0.le
  have hφ : Continuous fun w : ℂ => x + t • (w - x) := by fun_prop
  -- the change of variable
  have hscale : ∫ w in B, g (x + t • (w - x)) ^ p ≤ t ^ (-(2 : ℝ)) * ∫ z in B, g z ^ p := by
    calc ∫ w in B, g (x + t • (w - x)) ^ p
        = ∫ w, B.indicator (fun w => g (x + t • (w - x)) ^ p) w :=
          (integral_indicator hB.measurableSet).symm
      _ ≤ ∫ w, B.indicator (fun z => g z ^ p) (x + t • (w - x)) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun w => ?_) ?_
            (Eventually.of_forall fun w => ?_)
          · exact indicator_nonneg (fun _ _ => Real.rpow_nonneg (hg0 _) _) _
          · have hi : Integrable (B.indicator fun z => g z ^ p) :=
              (hgp.continuousOn.integrableOn_compact hB).integrable_indicator hB.measurableSet
            exact ((hi.comp_add_left x).comp_smul ht.1.ne').comp_sub_right x
          · by_cases hw : w ∈ B
            · have hm : x + t • (w - x) ∈ B := add_smul_sub_mem_closedBall hx hw ⟨ht.1.le, ht.2⟩
              simp only [indicator_of_mem hw, indicator_of_mem hm, le_refl]
            · simp only [indicator_of_notMem hw]
              exact indicator_nonneg (fun _ _ => Real.rpow_nonneg (hg0 _) _) _
      _ = t ^ (-(2 : ℝ)) * ∫ z in B, g z ^ p := by
          rw [integral_sub_right_eq_self (fun v => B.indicator (fun z => g z ^ p) (x + t • v)) x,
            Measure.integral_comp_smul_of_nonneg volume
              (fun v => B.indicator (fun z => g z ^ p) (x + v)) t (hR := ht.1.le),
            integral_add_left_eq_self (fun v => B.indicator (fun z => g z ^ p) v),
            integral_indicator hB.measurableSet, Complex.finrank_real_complex, smul_eq_mul,
            Real.rpow_neg ht.1.le, Real.rpow_two]
  -- Young's inequality with the parameter `K t ^ (-2 / p)`
  set l := K * t ^ (-(2 / p))
  have hl : 0 < l := mul_pos hK (Real.rpow_pos_of_pos ht.1 _)
  have hlp : l ^ p = K ^ p * t ^ (-(2 : ℝ)) := by
    rw [Real.mul_rpow hK.le (Real.rpow_nonneg ht.1.le _), ← Real.rpow_mul ht.1.le, neg_mul,
      div_mul_cancel₀ _ hp0.ne']
  have hy : ∀ w, g (x + t • (w - x)) ≤ l + l ^ (1 - p) * g (x + t • (w - x)) ^ p := by
    intro w
    set s := g (x + t • (w - x))
    have hs : 0 ≤ s := hg0 _
    rcases le_total s l with h | h
    · linarith [mul_nonneg (Real.rpow_nonneg hl.le (1 - p)) (Real.rpow_nonneg hs p)]
    · have h1 : l ^ (p - 1) ≤ s ^ (p - 1) := Real.rpow_le_rpow hl.le h (by linarith)
      have h2 : l ^ (1 - p) * l ^ (p - 1) = 1 := by
        rw [← Real.rpow_add hl]
        simp
      have h3 : s ^ p = s ^ (p - 1) * s := by
        rw [← Real.rpow_add_one (hl.trans_le h).ne']
        ring_nf
      have : s ≤ l ^ (1 - p) * s ^ p := by
        calc s = l ^ (1 - p) * l ^ (p - 1) * s := by rw [h2, one_mul]
          _ ≤ l ^ (1 - p) * s ^ (p - 1) * s := by gcongr
          _ = l ^ (1 - p) * s ^ p := by rw [h3, mul_assoc]
      linarith
  have hi1 : IntegrableOn (fun w => g (x + t • (w - x))) B :=
    (hg.comp hφ).continuousOn.integrableOn_compact hB
  have hi2 : IntegrableOn (fun w => g (x + t • (w - x)) ^ p) B :=
    (hgp.comp hφ).continuousOn.integrableOn_compact hB
  have hc : IntegrableOn (fun _ => l) B := integrableOn_const hB.measure_lt_top.ne
  calc ∫ w in B, g (x + t • (w - x))
      ≤ ∫ w in B, (l + l ^ (1 - p) * g (x + t • (w - x)) ^ p) :=
        setIntegral_mono_on hi1 (hc.add (hi2.const_mul _)) hB.measurableSet fun w _ => hy w
    _ = l * volume.real B + l ^ (1 - p) * ∫ w in B, g (x + t • (w - x)) ^ p := by
        rw [integral_add hc (hi2.const_mul _), setIntegral_const, smul_eq_mul, integral_const_mul,
          mul_comm (volume.real B) l]
    _ ≤ l * volume.real B + l ^ (1 - p) * (t ^ (-(2 : ℝ)) * (K ^ p * volume.real B)) := by
        have := hscale.trans (mul_le_mul_of_nonneg_left hΦ (Real.rpow_nonneg ht.1.le _))
        gcongr
    _ = l * volume.real B + l ^ (1 - p) * l ^ p * volume.real B := by rw [hlp]; ring
    _ = 2 * K * volume.real B * t ^ (-(2 / p)) := by
        rw [← Real.rpow_add hl, sub_add_cancel, Real.rpow_one]
        simp only [l]
        ring

/-- The integral of the derivative along segments, integrated over a disc. -/
theorem setIntegral_intervalIntegral_fderiv_le {u : ℂ → V} (hu : ContDiff ℝ 1 u) {a x : ℂ}
    {r p K : ℝ} (hx : x ∈ closedBall a r) (hp : 2 < p) (hK : 0 < K)
    (hΦ : ∫ z in closedBall a r, ‖fderiv ℝ u z‖ ^ p ≤ K ^ p * volume.real (closedBall a r)) :
    ∫ w in closedBall a r, ∫ t in (0 : ℝ)..1, ‖fderiv ℝ u (x + t • (w - x))‖ ≤
      2 * K * volume.real (closedBall a r) * (p / (p - 2)) := by
  set B := closedBall a r
  have hg : Continuous fun z => ‖fderiv ℝ u z‖ := (hu.continuous_fderiv one_ne_zero).norm
  have hF : Continuous fun q : ℝ × ℂ => ‖fderiv ℝ u (x + q.1 • (q.2 - x))‖ :=
    hg.comp (by fun_prop)
  have hint : Integrable (Function.uncurry fun (w : ℂ) (t : ℝ) =>
      ‖fderiv ℝ u (x + t • (w - x))‖)
      ((volume.restrict B).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact ((hF.comp continuous_swap).continuousOn.integrableOn_compact
      ((isCompact_closedBall a r).prod isCompact_Icc)).mono_set
      (prod_mono Subset.rfl Ioc_subset_Icc_self)
  have hexp : -1 < -(2 / p) := by
    have : 2 / p < 1 := (div_lt_one (by linarith)).2 hp
    linarith
  simp only [intervalIntegral.integral_of_le zero_le_one]
  rw [integral_integral_swap hint]
  calc ∫ t in Ioc (0 : ℝ) 1, ∫ w in B, ‖fderiv ℝ u (x + t • (w - x))‖
      ≤ ∫ t in Ioc (0 : ℝ) 1, 2 * K * volume.real B * t ^ (-(2 / p)) := by
        refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun t ht =>
          setIntegral_comp_contraction_le hg (fun z => norm_nonneg _) hx ht (by linarith) hK hΦ
        · exact hint.integral_prod_right
        · exact ((intervalIntegral.intervalIntegrable_rpow' hexp).1).const_mul _
    _ = 2 * K * volume.real B * (p / (p - 2)) := by
        rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
          integral_rpow (Or.inl hexp), Real.one_rpow,
          Real.zero_rpow (by linarith : -(2 / p) + 1 ≠ 0)]
        rw [sub_zero, show -(2 / p) + 1 = (p - 2) / p by field_simp; ring, one_div_div]

/-- The difference of two values is at most the integral of the derivative on the segment. -/
theorem norm_sub_le_mul_intervalIntegral_norm_fderiv [CompleteSpace V] {u : ℂ → V}
    (hu : ContDiff ℝ 1 u) (x w : ℂ) :
    ‖u w - u x‖ ≤ ‖w - x‖ * ∫ t in (0 : ℝ)..1, ‖fderiv ℝ u (x + t • (w - x))‖ := by
  have hline : Continuous fun t : ℝ => x + t • (w - x) := by fun_prop
  have hc : Continuous fun t : ℝ => fderiv ℝ u (x + t • (w - x)) :=
    (hu.continuous_fderiv one_ne_zero).comp hline
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => u (x + t • (w - x)))
      (fderiv ℝ u (x + t • (w - x)) (w - x)) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => x + t • (w - x)) (w - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (w - x)).const_add x
    exact ((hu.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t h1
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun t _ => hd t)
    ((hc.clm_apply continuous_const).intervalIntegrable _ _)
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at hh
  rw [← hh, ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  refine intervalIntegral.integral_mono_on zero_le_one
    ((hc.clm_apply continuous_const).norm.intervalIntegrable _ _)
    ((hc.norm.const_mul _).intervalIntegrable _ _) fun t _ => ?_
  rw [mul_comm]
  exact (fderiv ℝ u (x + t • (w - x))).le_opNorm _

/-- **Morrey's inequality** on the plane. -/
theorem norm_sub_le_of_setIntegral_rpow_le [CompleteSpace V] {u : ℂ → V} (hu : ContDiff ℝ 1 u)
    {p Λ : ℝ} (hp : 2 < p) (hΛ : 0 < Λ) (x y : ℂ)
    (hΦ : ∫ z in closedBall x ‖y - x‖, ‖fderiv ℝ u z‖ ^ p ≤ Λ) :
    ‖u y - u x‖ ≤ 6 * (p / (p - 2)) * Λ ^ (1 / p) * ‖y - x‖ ^ (1 - 2 / p) := by
  set r := ‖y - x‖
  set q := p / (p - 2)
  have hq : 0 ≤ q := div_nonneg (by linarith) (by linarith)
  rcases eq_or_ne y x with rfl | hne
  · simp only [sub_self, norm_zero]
    positivity
  have hr : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set B := closedBall x r
  have hvol : r ^ 2 ≤ volume.real B := by
    rw [measureReal_def, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr.le]
    refine le_mul_of_one_le_right (sq_nonneg r) ?_
    simpa using (show (1 : ℝ) ≤ Real.pi by linarith [Real.two_le_pi])
  have hV : 0 < volume.real B := (pow_pos hr 2).trans_le hvol
  set K := (Λ / r ^ 2) ^ (1 / p)
  have hK : 0 < K := Real.rpow_pos_of_pos (div_pos hΛ (pow_pos hr 2)) _
  have hΦ' : ∫ z in B, ‖fderiv ℝ u z‖ ^ p ≤ K ^ p * volume.real B := by
    rw [← Real.rpow_mul (div_pos hΛ (pow_pos hr 2)).le, one_div_mul_cancel (by linarith),
      Real.rpow_one]
    refine hΦ.trans ?_
    calc Λ = Λ / r ^ 2 * r ^ 2 := (div_mul_cancel₀ _ (pow_pos hr 2).ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hvol (by positivity)
  have hyB : y ∈ B := by simp [B, r, dist_eq_norm]
  have hxB : x ∈ B := mem_closedBall_self hr.le
  have hcont : ∀ c : ℂ, Continuous fun w : ℂ =>
      ∫ t in (0 : ℝ)..1, ‖fderiv ℝ u (c + t • (w - c))‖ := fun c =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun w t => ‖fderiv ℝ u (c + t • (w - c))‖)
      ((hu.continuous_fderiv one_ne_zero).norm.comp
        (by fun_prop : Continuous fun q : ℂ × ℝ => c + q.2 • (q.1 - c))) _ _
  have hint : IntegrableOn (fun w : ℂ =>
      r * (∫ t in (0 : ℝ)..1, ‖fderiv ℝ u (x + t • (w - x))‖) +
        2 * r * ∫ t in (0 : ℝ)..1, ‖fderiv ℝ u (y + t • (w - y))‖) B :=
    (((hcont x).const_mul r).add ((hcont y).const_mul (2 * r))).continuousOn.integrableOn_compact
      (isCompact_closedBall x r)
  have hle : ∫ w in B, (r * (∫ t in (0 : ℝ)..1, ‖fderiv ℝ u (x + t • (w - x))‖) +
      2 * r * ∫ t in (0 : ℝ)..1, ‖fderiv ℝ u (y + t • (w - y))‖) ≤
      6 * K * q * r * volume.real B := by
      rw [integral_add (((hcont x).const_mul r).continuousOn.integrableOn_compact
          (isCompact_closedBall x r)) (((hcont y).const_mul (2 * r)).continuousOn.integrableOn_compact
          (isCompact_closedBall x r)), integral_const_mul, integral_const_mul]
      calc _ ≤ r * (2 * K * volume.real B * q) + 2 * r * (2 * K * volume.real B * q) :=
            add_le_add
              (mul_le_mul_of_nonneg_left (setIntegral_intervalIntegral_fderiv_le hu hxB hp hK hΦ')
                hr.le)
              (mul_le_mul_of_nonneg_left (setIntegral_intervalIntegral_fderiv_le hu hyB hp hK hΦ')
                (by positivity))
        _ = _ := by ring
  obtain ⟨w, hw, hmean⟩ : ∃ w ∈ B, r * (∫ t in (0 : ℝ)..1, ‖fderiv ℝ u (x + t • (w - x))‖) +
      2 * r * (∫ t in (0 : ℝ)..1, ‖fderiv ℝ u (y + t • (w - y))‖) ≤ 6 * K * q * r := by
    have hμ : volume B ≠ 0 := fun h => hV.ne' (by simp [measureReal_def, h])
    obtain ⟨w, hw, h⟩ := exists_le_setAverage hμ (isCompact_closedBall x r).measure_lt_top.ne hint
    refine ⟨w, hw, h.trans ?_⟩
    rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hV]
    exact hle.trans_eq (mul_comm _ _)
  calc ‖u y - u x‖ ≤ ‖u w - u x‖ + ‖u w - u y‖ := by
        rw [add_comm, norm_sub_rev (u w) (u y)]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ r * (∫ t in (0 : ℝ)..1, ‖fderiv ℝ u (x + t • (w - x))‖) +
          2 * r * ∫ t in (0 : ℝ)..1, ‖fderiv ℝ u (y + t • (w - y))‖ := by
        have hwx : ‖w - x‖ ≤ r := mem_closedBall_iff_norm.1 hw
        refine add_le_add
          ((norm_sub_le_mul_intervalIntegral_norm_fderiv hu x w).trans ?_)
          ((norm_sub_le_mul_intervalIntegral_norm_fderiv hu y w).trans ?_)
        · exact mul_le_mul_of_nonneg_right hwx
            (intervalIntegral.integral_nonneg zero_le_one fun t _ => norm_nonneg _)
        · refine mul_le_mul_of_nonneg_right ?_
            (intervalIntegral.integral_nonneg zero_le_one fun t _ => norm_nonneg _)
          calc ‖w - y‖ ≤ ‖w - x‖ + ‖x - y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ 2 * r := by rw [norm_sub_rev x y]; linarith
    _ ≤ 6 * K * q * r := hmean
    _ = 6 * q * Λ ^ (1 / p) * r ^ (1 - 2 / p) := by
        have : K * r = Λ ^ (1 / p) * r ^ (1 - 2 / p) := by
          simp only [K]
          rw [Real.rpow_sub hr, Real.rpow_one, Real.div_rpow hΛ.le (sq_nonneg r), ← Real.rpow_natCast,
            ← Real.rpow_mul hr.le]
          rw [show ((2 : ℕ) : ℝ) * (1 / p) = 2 / p by push_cast; ring]
          ring
        linear_combination (6 * q) * this

/-- **Compactness.** A bounded sequence of continuously differentiable maps of the plane into a
finite dimensional space with bounded `L^p` norm of the derivative on each disc, `p > 2`, has a
subsequence that converges uniformly on a disc. -/
theorem exists_subseq_tendstoUniformlyOn [FiniteDimensional ℝ V] {u : ℕ → ℂ → V}
    (hu : ∀ k, ContDiff ℝ 1 (u k)) {p Λ C R : ℝ} (hp : 2 < p) (hΛ : 0 < Λ)
    (hC : ∀ k, ∀ z ∈ closedBall (0 : ℂ) R, ‖u k z‖ ≤ C)
    (hΦ : ∀ k, ∫ z in closedBall (0 : ℂ) (3 * R), ‖fderiv ℝ (u k) z‖ ^ p ≤ Λ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : ℂ → V, ContinuousOn f (closedBall 0 R) ∧
      TendstoUniformlyOn (fun k => u (φ k)) f atTop (closedBall 0 R) := by
  set B := closedBall (0 : ℂ) R
  have : CompactSpace B := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 R)
  set F : ℕ → BoundedContinuousFunction B V := fun k =>
    BoundedContinuousFunction.mkOfCompact ⟨fun z => u k z, (hu k).continuous.comp continuous_subtype_val⟩
  have hA : IsCompact (closure (range F)) := by
    refine BoundedContinuousFunction.arzela_ascoli (closedBall (0 : V) C)
      (isCompact_closedBall 0 C) (range F) (fun f z hf => ?_) ?_
    · obtain ⟨k, rfl⟩ := hf
      simpa [F] using hC k z z.2
    · refine Metric.equicontinuous_of_continuity_modulus
        (fun d => 6 * (p / (p - 2)) * Λ ^ (1 / p) * d ^ (1 - 2 / p)) ?_ _ fun a b f => ?_
      · have : 0 < 1 - 2 / p := by
          have : 2 / p < 1 := (div_lt_one (by linarith)).2 hp
          linarith
        have h := ((Real.continuousAt_rpow_const 0 (1 - 2 / p) (Or.inr this.le)).tendsto).const_mul
          (6 * (p / (p - 2)) * Λ ^ (1 / p))
        rwa [Real.zero_rpow this.ne', mul_zero] at h
      · obtain ⟨_, k, rfl⟩ := f
        show dist (u k a) (u k b) ≤ _
        rw [Subtype.dist_eq, dist_comm (u k a), dist_eq_norm, dist_eq_norm]
        refine (norm_sub_le_of_setIntegral_rpow_le (hu k) hp hΛ a b ?_).trans_eq ?_
        · refine (setIntegral_mono_set ?_ (Eventually.of_forall fun z => ?_)
            (Eventually.of_forall ?_)).trans (hΦ k)
          · exact (((hu k).continuous_fderiv one_ne_zero).norm.rpow_const fun z =>
              Or.inr (by linarith)).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
          · exact Real.rpow_nonneg (norm_nonneg _) _
          · show closedBall (a : ℂ) ‖(b : ℂ) - a‖ ⊆ closedBall 0 (3 * R)
            refine closedBall_subset_closedBall' ?_
            have ha : ‖(a : ℂ)‖ ≤ R := mem_closedBall_zero_iff.1 a.2
            have hb : ‖(b : ℂ)‖ ≤ R := mem_closedBall_zero_iff.1 b.2
            rw [dist_zero_right]
            linarith [norm_sub_le (b : ℂ) a]
        · rw [norm_sub_rev (b : ℂ) a]
  obtain ⟨g, -, φ, hφ, hlim⟩ := hA.tendsto_subseq (x := F) fun k => subset_closure (mem_range_self k)
  classical
  refine ⟨φ, hφ, fun z => if h : z ∈ B then g ⟨z, h⟩ else 0, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert g.continuous using 1
    funext z
    exact dif_pos z.2
  · rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    convert BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 hlim using 1
    · rfl
    · funext z
      exact dif_pos z.2

end Riemannian.Width
