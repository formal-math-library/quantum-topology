/-
The size of the polynomial of a zero mode.
-/
import Canon.Lemmas.Analysis.DiracSystem.Mollify
import Canon.Lemmas.Kleinian.PoincareSeries.MeanValue
import Canon.Lemmas.SeibergWitten.PlaneVortex.DbarBound
import Canon.Lemmas.SeibergWitten.PlaneVortex.PolynomialMode
import Canon.Lemmas.SeibergWitten.PlaneVortex.PotentialSize

/-!
# The size of the polynomial of a zero mode

The zero modes of a vortex `P exp g` are its variations along polynomials `R` of smaller degree.
The size of `R exp g` is bounded by the square mean of the zero mode, with a constant that depends
on the degree of `P` only.  For this we write the function `γ` of the variation as the Cauchy
transform of its derivative `∂̄`, which is a component of the zero mode.

## Main results

* `SeibergWitten.PlaneVortex.IsVortex.exists_eq_polynomialMode`: all zero modes are variations.
* `SeibergWitten.PlaneVortex.exists_norm_eval_mul_exp_le_sqrt`: the size of the polynomial.
* `SeibergWitten.PlaneVortex.exists_integral_one_sub_le`: the integral of the curvature.
-/

open Complex Filter MeasureTheory Metric Polynomial StableMappingClass.Moduli Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.PlaneVortex

variable {κ : ℝ} {P R : ℂ[X]} {m : ℕ}

/-- A monic polynomial is the product of its linear factors. -/
theorem exists_roots_eq (hP : P.Monic) (hm : P.natDegree = m) :
    ∃ a : Fin m → ℂ, P.roots = Finset.univ.val.map a ∧ P = ∏ i, (X - C (a i)) := by
  obtain ⟨l, hl⟩ := Quot.exists_rep P.roots
  have h1 : P.roots = (l : Multiset ℂ) := hl.symm
  have h2 := (IsAlgClosed.splits P).natDegree_eq_card_roots
  rw [h1, Multiset.coe_card, hm] at h2
  subst h2
  have h3 : P.roots = Finset.univ.val.map l.get := by rw [h1, Fin.univ_val_map, List.ofFn_get]
  refine ⟨l.get, h3, ((IsAlgClosed.splits P).eq_prod_roots_of_monic hP).trans ?_⟩
  rw [h3, Multiset.map_map]
  rfl

/-- The variations of a vortex tend to zero at infinity. -/
theorem tendsto_variation (hκ : 0 < κ) (hP : P.Monic) (hR : R.degree < P.degree) :
    Tendsto (variation κ P R) (cocompact ℂ) (𝓝 0) := by
  obtain ⟨A, -, hA⟩ := exists_norm_variation_le hκ P.natDegree
  obtain ⟨K, hK⟩ := exists_norm_eval_mul_exp_le hκ hP hR
  have h1 := fun z => (hA hP rfl hR (lt_max_of_lt_right one_pos : 0 < max K 1)
    (fun z => le_max_of_le_left (by simpa using hK z)) z).2
  have h2 := (potential_spec hκ hP).2.tendsto_norm hκ
  have h3 := (isLittleO_cobounded_of_degree_lt hR).tendsto_div_nhds_zero
  rw [Metric.cobounded_eq_cocompact] at h3
  have h4 := ((((h2.pow 2).const_sub 1).sqrt.const_mul (A * max K 1)).div h2 one_ne_zero).add
    h3.norm
  rw [one_pow, sub_self, Real.sqrt_zero, mul_zero, zero_div, norm_zero, add_zero] at h4
  refine squeeze_zero_norm' ?_ h4
  filter_upwards [h2.eventually_const_lt one_half_lt_one] with z hz
  have h5 : 0 < ‖P.eval z * Real.exp (potential κ P z)‖ := by linarith
  have h6 : P.eval z ≠ 0 := fun h6 => by simp [h6] at h5
  have h7 : variation κ P R z = (R.eval z + P.eval z * variation κ P R z) *
      Real.exp (potential κ P z) / (P.eval z * Real.exp (potential κ P z)) -
        R.eval z / P.eval z := by
    have h8 : (Real.exp (potential κ P z) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos _).ne'
    field_simp
    ring
  rw [h7]
  refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
  rw [norm_div]
  exact div_le_div_of_nonneg_right (h1 z) h5.le

/-- A function with a bound that decays fast has small integral if it is small in square mean. -/
theorem integral_le_of_le_sq {f H : ℂ → ℝ} {K l M : ℝ} (hf : Continuous f) (hf0 : ∀ z, 0 ≤ f z)
    (hH : Continuous H) (hH0 : ∀ z, H z ∈ Set.Icc 0 M) (hi : Integrable H) (hK : 0 ≤ K) (hl : 0 < l)
    (hfH : ∀ z, f z ≤ K * H z ^ 2) :
    Integrable f ∧ ∫ z, f z ≤ l * K * (∫ z, H z) + l⁻¹ * √((∫ z, H z) * M) * √(∫ z, f z ^ 2) := by
  have hM : 0 ≤ M := (hH0 0).1.trans (hH0 0).2
  have i1 : Integrable f := by
    refine (hi.const_mul (K * M)).mono' hf.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (hf0 z), mul_assoc]
    refine (hfH z).trans (mul_le_mul_of_nonneg_left ?_ hK)
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hH0 z).2 (hH0 z).1
  have hHM : ∀ᵐ z, ‖H z‖ ≤ M := ae_of_all _ fun z => by
    rw [Real.norm_of_nonneg (hH0 z).1]
    exact (hH0 z).2
  have i2 : Integrable fun z => H z * f z := i1.bdd_mul hH.aestronglyMeasurable hHM
  have i3 : Integrable fun z => f z ^ 2 := by
    simp only [sq]
    refine i1.bdd_mul (c := K * M ^ 2) hf.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (hf0 z)]
    exact (hfH z).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hH0 z).1 (hH0 z).2 2) hK)
  have i4 : Integrable fun z => H z * f z ^ 2 := i3.bdd_mul hH.aestronglyMeasurable hHM
  refine ⟨i1, ?_⟩
  have h1 : ∫ z, H z * f z ≤ √((∫ z, H z) * M) * √(∫ z, f z ^ 2) := by
    rw [← Real.sqrt_mul (mul_nonneg (integral_nonneg fun z => (hH0 z).1) hM)]
    refine Real.le_sqrt_of_sq_le
      ((DiracSystem.sq_integral_mul_le (fun z => (hH0 z).1) hi i2 i4).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((integral_mono i4 (i3.const_mul M) fun z =>
      mul_le_mul_of_nonneg_right (hH0 z).2 (sq_nonneg _)).trans_eq (integral_const_mul _ _))
        (integral_nonneg fun z => (hH0 z).1)
  calc ∫ z, f z ≤ ∫ z, (l * K * H z + l⁻¹ * (H z * f z)) := by
        refine integral_mono i1 ((hi.const_mul _).add (i2.const_mul _)) fun z => ?_
        have h2 := mul_nonneg (mul_nonneg hl.le hK) (hH0 z).1
        rcases le_total (f z) (l * K * H z) with h3 | h3
        · exact le_add_of_le_of_nonneg h3
            (mul_nonneg (inv_pos.2 hl).le (mul_nonneg (hH0 z).1 (hf0 z)))
        · refine le_add_of_nonneg_of_le h2 ((le_inv_mul_iff₀ hl).2 ?_)
          linarith [mul_le_mul_of_nonneg_left (hfH z) hl.le, mul_le_mul_of_nonneg_left h3 (hH0 z).1]
    _ = l * K * (∫ z, H z) + l⁻¹ * ∫ z, H z * f z := by
        rw [integral_add (hi.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul]
    _ ≤ _ := by
        rw [mul_assoc l⁻¹]
        gcongr

/-- The variations of a vortex are bounded by their derivative in square mean, up to a small
multiple of the size of the polynomial. -/
theorem exists_norm_variation_le_sqrt (hκ : 0 < κ) (m : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {P R : ℂ[X]} {K : ℝ}, P.Monic → P.natDegree = m → R.degree < P.degree → 0 < K →
      (∀ z, ‖R.eval z‖ * Real.exp (potential κ P z) ≤ K) → ∀ z,
        ‖variation κ P R z‖ ≤ δ * K + C * √(∫ w, ‖wirtingerBar (variation κ P R) w‖ ^ 2) := by
  obtain ⟨c, B, hc, hB, hle⟩ := exists_norm_sq_variation_le hκ m
  have hJ : 0 ≤ ∫ w : ℂ, Real.exp (-(c / 4) * ‖w‖) := integral_nonneg fun w => (Real.exp_pos _).le
  set J := ∫ w : ℂ, Real.exp (-(c / 4) * ‖w‖)
  obtain ⟨C, hC, h⟩ := exists_norm_le_integral_wirtingerBar
    (show 0 < δ / (2 * (√B * m ^ 2 + 1)) by positivity)
  have hl : 0 < δ / (2 * (C * (√B * (m * J)) + 1)) := by positivity
  set l := δ / (2 * (C * (√B * (m * J)) + 1))
  refine ⟨C * (l⁻¹ * √(m * J * m)), by positivity, fun {P R K} hP hm hR hK hRK z => ?_⟩
  obtain ⟨a, ha, -⟩ := exists_roots_eq hP hm
  have hγ := contDiff_variation hκ hP hR
  set H : ℂ → ℝ := fun z => ∑ i, Real.exp (-(c / 4) * ‖z - a i‖)
  have hH0 (z : ℂ) : 0 ≤ H z := Finset.sum_nonneg fun i _ => (Real.exp_pos _).le
  have hHm (z : ℂ) : H z ≤ m := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans_eq (by simp)
    exact Real.exp_le_one_iff.2 (by
      have := norm_nonneg (z - a i)
      nlinarith)
  have hHi (i : Fin m) : Integrable fun z => Real.exp (-(c / 4) * ‖z - a i‖) :=
    (AndersenKashaev.integrable_exp_neg_mul_norm (volume : Measure ℂ)
      (show 0 < c / 4 by positivity)).comp_sub_right (a i)
  have hHJ : ∫ z, H z = m * J := by
    rw [integral_finsetSum _ fun i _ => hHi i, Finset.sum_congr rfl fun i _ =>
      integral_sub_right_eq_self (fun w : ℂ => Real.exp (-(c / 4) * ‖w‖)) (a i)]
    simp [J]
  have hfH (z : ℂ) : ‖wirtingerBar (variation κ P R) z‖ ≤ √B * K * H z ^ 2 := by
    refine le_of_sq_le_sq ((hle hP hm hR hK hRK z).2.trans ?_) (by positivity)
    rw [ha, Multiset.map_map, mul_pow, mul_pow, Real.sq_sqrt hB]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∑ i, Real.exp (-c * ‖z - a i‖) = ∑ i, (Real.exp (-(c / 4) * ‖z - a i‖) ^ 2) ^ 2 :=
          Finset.sum_congr rfl fun i _ => by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
            congr 1
            push_cast
            ring
      _ ≤ (∑ i, Real.exp (-(c / 4) * ‖z - a i‖) ^ 2) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => sq_nonneg _
      _ ≤ (H z ^ 2) ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => sq_nonneg _)
          (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => (Real.exp_pos _).le) 2
  obtain ⟨h1, h2⟩ := integral_le_of_le_sq (l := l) (M := m)
    (contDiff_wirtinger hγ).2.continuous.norm (fun z => norm_nonneg _) (by fun_prop)
    (fun z => ⟨hH0 z, hHm z⟩) (integrable_finsetSum _ fun i _ => hHi i) (by positivity) hl hfH
  rw [hHJ] at h2
  have h3 := h hγ (tendsto_variation hκ hP hR) ((integrable_norm_iff
    (contDiff_wirtinger hγ).2.continuous.aestronglyMeasurable).1 h1) (fun z => (hfH z).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hH0 z) (hHm z) 2) (by positivity))) z
  have h4 := mul_le_mul_of_nonneg_left h2 hC
  have h5 {x : ℝ} (hx : 0 ≤ x) : δ / (2 * (x + 1)) * x ≤ δ / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have h6 := mul_le_mul_of_nonneg_right (h5 (x := √B * m ^ 2) (by positivity)) hK.le
  have h7 := mul_le_mul_of_nonneg_right (h5 (x := C * (√B * (m * J))) (by positivity)) hK.le
  simp only [l] at h4 ⊢
  linarith

/-- The potentials of vortices change slowly. -/
theorem exists_exp_potential_le_mul (hκ : 0 < κ) (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {P : ℂ[X]} {z w : ℂ},
    P.Monic → P.natDegree = m → w ∈ ball z 1 →
      Real.exp (potential κ P z) ≤ C * Real.exp (potential κ P w) := by
  obtain ⟨K, hK⟩ := exists_exp_potential_le hκ m
  refine ⟨K ^ 2 * 2 ^ m + 1, by positivity, fun {P z w} hP hm hw => ?_⟩
  obtain ⟨a, -, ha⟩ := exists_roots_eq hP hm
  have h1 := (hK a z).2
  have h2 := (hK a w).1
  rw [← ha] at h1 h2
  have h3 : ∏ i, (1 + ‖w - a i‖) ≤ 2 ^ m * ∏ i, (1 + ‖z - a i‖) := by
    have h4 : (2 : ℝ) ^ m = ∏ _i : Fin m, 2 := by simp
    rw [h4, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun i _ => by positivity) fun i _ => ?_
    have h5 := norm_sub_le_norm_sub_add_norm_sub w z (a i)
    rw [mem_ball_iff_norm] at hw
    linarith [norm_nonneg (z - a i)]
  have hz := Real.exp_pos (potential κ P z)
  have hw := Real.exp_pos (potential κ P w)
  have hK0 : 0 ≤ K := (by positivity : (0 : ℝ) ≤ _).trans h1
  set ez := Real.exp (potential κ P z)
  set ew := Real.exp (potential κ P w)
  calc ez ≤ ez * (K * (ew * ∏ i, (1 + ‖w - a i‖))) := le_mul_of_one_le_right hz.le h2
    _ ≤ ez * (K * (ew * (2 ^ m * ∏ i, (1 + ‖z - a i‖)))) := by gcongr
    _ = ez * (∏ i, (1 + ‖z - a i‖)) * (K * 2 ^ m * ew) := by ring
    _ ≤ K * (K * 2 ^ m * ew) := by gcongr
    _ ≤ (K ^ 2 * 2 ^ m + 1) * ew := by linarith

/-- The square of the norm of a zero mode. -/
theorem norm_sq_polynomialMode (hκ : 0 < κ) (u : ℂ → ℂ) (P R : ℂ[X]) (z : ℂ) :
    ‖polynomialMode κ u P R z‖ ^ 2 = 2 / κ * ‖wirtingerBar (variation κ P R) z‖ ^ 2 +
      ‖(R.eval z + P.eval z * variation κ P R z) * exp (u z)‖ ^ 2 := by
  have h1 : ‖(2 / (I * √(2 * κ)) : ℂ)‖ ^ 2 = 2 / κ := by
    rw [norm_div, norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      div_pow, Real.sq_sqrt (by positivity), norm_ofNat]
    field_simp
  rw [← h1, ← mul_pow, ← norm_mul, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  rfl

/-- **The size of the polynomial of a zero mode** is bounded by the zero mode in square mean, with a
constant that depends on the degree only. -/
theorem exists_norm_eval_mul_exp_le_sqrt (hκ : 0 < κ) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {P R : ℂ[X]}, P.Monic → P.natDegree = m → R.degree < P.degree → ∀ z,
      ‖R.eval z‖ * Real.exp (potential κ P z) ≤
        C * √(∫ w, ‖polynomialMode κ (fun z => potential κ P z) P R w‖ ^ 2) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_exp_potential_le_mul hκ m
  obtain ⟨C₂, hC₂, h2⟩ := exists_norm_variation_le_sqrt hκ m (show 0 < 1 / (2 * C₁) by positivity)
  refine ⟨2 * C₁ * (1 + C₂ * √(κ / 2)), by positivity, fun {P R} hP hm hR z => ?_⟩
  obtain ⟨hg, hα⟩ := potential_spec hκ hP
  set e := polynomialMode κ (fun z => potential κ P z) P R
  have he : e ∈ zeroModes κ _ _ := hα.polynomialMode_mem_zeroModes hκ hP hR
    (ofRealCLM.contDiff.comp hg) fun z => by rw [ofReal_exp]
  set E := √(∫ w, ‖e w‖ ^ 2)
  have hi : Integrable fun w => ‖e w‖ ^ 2 := he.2.1.integrable_norm_pow two_ne_zero
  have h3 : √(∫ w, ‖wirtingerBar (variation κ P R) w‖ ^ 2) ≤ √(κ / 2) * E := by
    rw [← Real.sqrt_mul (by positivity), ← integral_const_mul]
    refine Real.sqrt_le_sqrt (integral_mono_of_nonneg (ae_of_all _ fun w => sq_nonneg _)
      (hi.const_mul _) (ae_of_all _ fun w => ?_))
    have h4 := norm_sq_polynomialMode hκ (fun z => potential κ P z) P R w
    have h5 : κ / 2 * (2 / κ * ‖wirtingerBar (variation κ P R) w‖ ^ 2) =
        ‖wirtingerBar (variation κ P R) w‖ ^ 2 := by field_simp
    dsimp only
    rw [h4, mul_add, h5]
    exact le_add_of_nonneg_right (by positivity)
  have hv (z : ℂ) : volume.real (ball z 1) = Real.pi := by
    rw [measureReal_def, Complex.volume_ball]
    simp
  have h4 (z : ℂ) : IntegrableOn (fun w => ‖e w‖) (ball z 1) ∧
      ∫ w in ball z 1, ‖e w‖ ≤ Real.pi * E := by
    have h5 : IntegrableOn (fun w => ‖e w‖) (ball z 1) :=
      (he.1.continuous.norm.continuousOn.integrableOn_compact (isCompact_closedBall z 1)).mono_set
        ball_subset_closedBall
    refine ⟨h5, le_of_sq_le_sq ?_ (by positivity)⟩
    have h6 := DiracSystem.sq_integral_mul_le (ν := volume.restrict (ball z 1)) (h := fun _ => 1)
      (f := fun w => ‖e w‖) (fun _ => zero_le_one) (integrableOn_const measure_ball_lt_top.ne)
      (by simpa only [one_mul] using h5.integrable) (by simpa only [one_mul] using hi.restrict)
    simp only [one_mul, setIntegral_const, hv, smul_eq_mul, mul_one] at h6
    rw [mul_pow, Real.sq_sqrt (integral_nonneg fun w => sq_nonneg _)]
    refine h6.trans (mul_le_mul (by nlinarith [Real.two_le_pi])
      (setIntegral_le_integral hi (ae_of_all _ fun w => sq_nonneg _))
      (integral_nonneg fun w => sq_nonneg _) (by positivity))
  -- the main estimate
  have h5 {K : ℝ} (hK : 0 < K) (hRK : ∀ z, ‖R.eval z‖ * Real.exp (potential κ P z) ≤ K) (z : ℂ) :
      ‖R.eval z‖ * Real.exp (potential κ P z) ≤ K / 2 + C₁ * (1 + C₂ * √(κ / 2)) * E := by
    have h6 := Kleinian.PoincareSeries.mul_norm_le_setIntegral_norm (c := z)
      R.differentiable.differentiableOn one_pos
    have h7 (w : ℂ) (hw : w ∈ ball z 1) : Real.exp (potential κ P z) * ‖R.eval w‖ ≤
        C₁ * (‖e w‖ + (1 / (2 * C₁) * K + C₂ * (√(κ / 2) * E))) := by
      have h8 : R.eval w * Real.exp (potential κ P w) = e w 1 -
          P.eval w * Real.exp (potential κ P w) * variation κ P R w := by
        change _ = (R.eval w + P.eval w * variation κ P R w) * exp (potential κ P w) - _
        rw [ofReal_exp]
        ring
      have h9 : ‖R.eval w‖ * Real.exp (potential κ P w) ≤ ‖e w‖ + ‖variation κ P R w‖ := by
        have h10 := congrArg norm h8
        rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h10
        rw [h10]
        refine (norm_sub_le _ _).trans (add_le_add (PiLp.norm_apply_le (e w) 1) ?_)
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hα.norm_le_one w)
      calc _ ≤ C₁ * Real.exp (potential κ P w) * ‖R.eval w‖ :=
            mul_le_mul_of_nonneg_right (h1 hP hm hw) (norm_nonneg _)
        _ = C₁ * (‖R.eval w‖ * Real.exp (potential κ P w)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (h9.trans (add_le_add_right ((h2 hP hm hR hK hRK w).trans
            (add_le_add_right (mul_le_mul_of_nonneg_left h3 hC₂) _)) _)) hC₁.le
    have h8 : Real.exp (potential κ P z) * ∫ w in ball z 1, ‖R.eval w‖ ≤
        C₁ * (Real.pi * E + Real.pi * (1 / (2 * C₁) * K + C₂ * (√(κ / 2) * E))) := by
      have i1 : IntegrableOn (fun _ => 1 / (2 * C₁) * K + C₂ * (√(κ / 2) * E)) (ball z 1) :=
        integrableOn_const measure_ball_lt_top.ne
      rw [← integral_const_mul]
      refine (setIntegral_mono_on ?_ (((h4 z).1.add i1).const_mul C₁) measurableSet_ball
        h7).trans ?_
      · exact ((R.continuous.norm.const_mul _).continuousOn.integrableOn_compact
          (isCompact_closedBall z 1)).mono_set ball_subset_closedBall
      · rw [integral_const_mul, integral_add' (h4 z).1 i1, setIntegral_const, hv, smul_eq_mul]
        gcongr
        exact (h4 z).2
    have h9 := mul_le_mul_of_nonneg_left h6 (Real.exp_pos (potential κ P z)).le
    refine le_of_mul_le_mul_left ((h9.trans h8).trans' (by linarith) |>.trans_eq ?_) Real.pi_pos
    field_simp
    ring
  obtain ⟨K, hK⟩ := exists_norm_eval_mul_exp_le hκ hP hR
  have hb : BddAbove (Set.range fun z => ‖R.eval z‖ * Real.exp (potential κ P z)) :=
    ⟨K, by
      rintro _ ⟨w, rfl⟩
      simpa using hK w⟩
  have h6 := le_ciSup hb
  refine (h6 z).trans ?_
  rcases le_or_gt (⨆ z, ‖R.eval z‖ * Real.exp (potential κ P z)) 0 with h7 | h7
  · exact h7.trans (by positivity)
  · have h8 := ciSup_le (h5 h7 h6)
    linarith

/-- The integral of the curvature of a vortex is bounded by its degree. -/
theorem exists_integral_one_sub_le (hκ : 0 < κ) (m : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ {P : ℂ[X]},
    P.Monic → P.natDegree = m → ∫ z, (1 - ‖P.eval z * Real.exp (potential κ P z)‖ ^ 2) ≤ A := by
  obtain ⟨c, C, hc, hC, h⟩ := exists_one_sub_norm_sq_le hκ m
  refine ⟨m * (C * ∫ z : ℂ, Real.exp (-c * ‖z‖)), by positivity, fun {P} hP hm => ?_⟩
  obtain ⟨hg, hv⟩ := potential_spec hκ hP
  obtain ⟨a, ha, -⟩ := exists_roots_eq hP hm
  have hi (i : Fin m) : Integrable fun z => C * Real.exp (-c * ‖z - a i‖) :=
    ((AndersenKashaev.integrable_exp_neg_mul_norm (volume : Measure ℂ) hc).comp_sub_right
      (a i)).const_mul C
  refine (integral_mono hv.integrable (integrable_finsetSum Finset.univ fun i _ => hi i)
    fun z => ?_).trans_eq ?_
  · refine (h hv hP hm (u := fun z => potential κ P z) (ofRealCLM.contDiff.comp hg)
      (fun z => by rw [ofReal_exp]) z).trans_eq ?_
    rw [ha, Multiset.map_map]
    rfl
  · rw [integral_finsetSum _ fun i _ => hi i, Finset.sum_congr rfl fun i _ =>
      integral_sub_right_eq_self (fun w : ℂ => C * Real.exp (-c * ‖w‖)) (a i), integral_const_mul]
    simp

/-- Every zero mode of a vortex is a variation. -/
theorem IsVortex.exists_eq_polynomialMode {q α u : ℂ → ℂ} {e : ℂ → EuclideanSpace ℂ (Fin 2)}
    (h : IsVortex κ q α) (hκ : 0 < κ) (hP : P.Monic) (hu : ContDiff ℝ ∞ u)
    (hα : ∀ z, α z = P.eval z * exp (u z)) (he : e ∈ zeroModes κ q α) :
    ∃ R : ℂ[X], R.degree < P.degree ∧ e = polynomialMode κ u P R := by
  obtain ⟨b, hb⟩ := h.exists_basis_polynomialMode hκ hP hu hα
  have hd (j : Fin P.natDegree) : (X ^ (j : ℕ) : ℂ[X]).degree < P.degree := by
    rw [degree_X_pow, degree_eq_natDegree hP.ne_zero]
    exact_mod_cast j.2
  have h1 (s : Finset (Fin P.natDegree)) : ∃ R : ℂ[X], R.degree < P.degree ∧
      ((∑ j ∈ s, b.repr ⟨e, he⟩ j • b j : zeroModes κ q α) : ℂ → EuclideanSpace ℂ (Fin 2)) =
        polynomialMode κ u P R := by
    induction s using Finset.induction_on with
    | empty =>
      have h0 : (0 : ℂ[X]).degree < P.degree := by
        rw [degree_zero]
        exact bot_lt_iff_ne_bot.2 (degree_ne_bot.2 hP.ne_zero)
      refine ⟨0, h0, ?_⟩
      have h2 := h.polynomialMode_smul hκ hP hu hα h0 0
      rw [zero_smul, zero_smul] at h2
      rw [h2, Finset.sum_empty]
      rfl
    | insert j s hj ih =>
      obtain ⟨R, hR, h2⟩ := ih
      refine ⟨R + b.repr ⟨e, he⟩ j • X ^ (j : ℕ), (degree_add_le _ _).trans_lt
        (max_lt hR ((degree_smul_le _ _).trans_lt (hd j))), ?_⟩
      rw [h.polynomialMode_add_smul hκ hP hu hα hR (hd j), ← h2, ← hb, Finset.sum_insert hj,
        add_comm]
      rfl
  obtain ⟨R, hR, h2⟩ := h1 Finset.univ
  rw [b.sum_repr] at h2
  exact ⟨R, hR, h2⟩

end SeibergWitten.PlaneVortex
