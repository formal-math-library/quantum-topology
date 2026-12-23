/-
The bounded solutions of a small varying term depend continuously on the term in the sup norm.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.VaryingGreen

/-!
# Continuity in the varying term

The difference of the solutions for two small terms solves the equation with the difference of the
terms applied to one of them.  Divided by the eigenvalues its weighted squares are small, so each
coefficient is small, and the coefficients of high modes are small by the energy of either
solution.  So the operators of solutions are close in norm although the terms are of first order.

## Main results

* `FarTopology.InstantonClosed.Cylinder.IsVaryingSolution.energy_le`: every bounded solution has
  bounded energy.
* `FarTopology.InstantonClosed.Cylinder.exists_pos_norm_sub_le`: continuity in the term.
-/

open Filter Topology Set Real MeasureTheory
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {b : HilbertBasis ι ℝ H} {lam : ι → ℝ} {μ : ℝ} (hμ : 0 < μ) (hlam : ∀ k, μ ≤ |lam k|)
  (hfin : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k|)

namespace IsVaryingSolution

variable {Q Q' : ℝ → ι → H} {ε : ℝ} {f : ℝ →ᵇ H} {v v' : ℝ →ᵇ H}

include hμ hlam hfin in
/-- **Energy.**  Every bounded solution has bounded energy at each time. -/
theorem energy_le [CompleteSpace H] (hv : IsVaryingSolution b lam Q f v)
    (hQ : IsSmallTerm b lam Q ε) (hε : 16 * ε ^ 2 ≤ 1) (t : ℝ) (G : Finset ι) :
    ∑ k ∈ G, |lam k| * ⟪b k, v t⟫ ^ 2 ≤ exp (μ / 2) * (64 * ‖f‖ ^ 2 / μ) := by
  obtain ⟨u, hu, huE⟩ := exists_varyingSolution hQ hε hμ hlam hfin f
  have h := hv.add (hu.smul (-1))
  have h0 : v - u = 0 := IsVaryingSolution.eq_zero (v := v - u)
    (by simpa [sub_eq_add_neg] using h) hQ hε hμ hlam hfin
  rw [sub_eq_zero.1 h0]
  exact huE t G

include hμ hlam hfin in
/-- The bound of a solution. -/
theorem norm_le [CompleteSpace H] (hv : IsVaryingSolution b lam Q f v)
    (hQ : IsSmallTerm b lam Q ε) (hε : 16 * ε ^ 2 ≤ 1) :
    ‖v‖ ≤ √(exp (μ / 2) * 64 / μ ^ 2) * ‖f‖ := by
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun t => ?_
  refine norm_le_of_sum_sq_le (b := b) (by positivity) fun G => ?_
  rw [mul_pow, sq_sqrt (by positivity)]
  have h := hv.energy_le hμ hlam hfin hQ hε t G
  have h' : μ * ∑ k ∈ G, ⟪b k, v t⟫ ^ 2 ≤ exp (μ / 2) * (64 * ‖f‖ ^ 2 / μ) := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (hlam k) (sq_nonneg _)).trans h
  rw [mul_comm, ← le_div_iff₀ hμ] at h'
  exact h'.trans_eq (by ring)

include hμ hlam hfin in
/-- **Each coefficient of the difference is small** with the difference of the terms. -/
theorem sq_sub_le (hv : IsVaryingSolution b lam Q f v) (hv' : IsVaryingSolution b lam Q' f v')
    (hQ' : IsSmallTerm b lam Q' ε) (hε : 64 * ε ^ 2 ≤ 1) {δ : ℝ}
    (hD : IsSmallTerm b lam (fun t k => Q' t k - Q t k) δ) (k : ι) (t₀ : ℝ) :
    ⟪b k, v' t₀ - v t₀⟫ ^ 2 ≤ |lam k| * (exp (μ / 2) * (192 / μ) * δ ^ 2 * ‖v‖ ^ 2) := by
  have hk0 : ∀ k, lam k ≠ 0 := fun k => abs_pos.1 (hμ.trans_le (hlam k))
  have hσ : 0 < μ / 2 := by positivity
  obtain ⟨Fn, -, hFn, -⟩ := exists_exhaustion hfin
  set w := energyWeight (μ / 2)
  set d : ℝ →ᵇ H := v' - v with hd
  set g : ι → ℝ → ℝ := fun j t =>
    -(⟪Q' t j, d t⟫ / lam j + ⟪Q' t j - Q t j, v t⟫ / lam j) with hg
  have hdd : ∀ j t, HasDerivAt (fun s => ⟪b j, d s⟫ / lam j)
      (g j t - 0 - lam j * (⟪b j, d t⟫ / lam j)) t := fun j t => by
    simp only [hd, BoundedContinuousFunction.coe_sub, Pi.sub_apply, inner_sub_right]
    exact (((hv' j t).fun_sub (hv j t)).div_const (lam j)).congr_deriv (by
      simp only [hg, hd, BoundedContinuousFunction.coe_sub, Pi.sub_apply, inner_sub_left,
        inner_sub_right]
      field_simp [hk0 j]
      ring)
  have hgc : ∀ j, Continuous (g j) := fun j =>
    (((((hQ'.continuous j).inner d.continuous)).div_const _).add
      ((((hD.continuous j).inner v.continuous)).div_const _)).neg
  have hwd : ∀ t₀, Continuous fun t => w t₀ t * ‖d t‖ ^ 2 := fun t₀ =>
    (continuous_energyWeight _ _).mul (d.continuous.norm.pow 2)
  have hgs : ∀ t (G : Finset ι), ∑ j ∈ G, g j t ^ 2 ≤
      2 * ε ^ 2 * ‖d t‖ ^ 2 + 2 * δ ^ 2 * ‖v‖ ^ 2 := fun t G => by
    have h1 := hQ'.sum_inner_div_sq_le hk0 t G (d t)
    have h2 := hD.sum_inner_div_sq_le hk0 t G (v t)
    have h3 : δ ^ 2 * ‖v t‖ ^ 2 ≤ δ ^ 2 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (v.norm_coe_le_norm t) 2) (sq_nonneg δ)
    have h4 : ∑ j ∈ G, g j t ^ 2 ≤ 2 * ∑ j ∈ G, (⟪Q' t j, d t⟫ / lam j) ^ 2 +
        2 * ∑ j ∈ G, (⟪Q' t j - Q t j, v t⟫ / lam j) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [hg]
      nlinarith [sq_nonneg (⟪Q' t j, d t⟫ / lam j - ⟪Q' t j - Q t j, v t⟫ / lam j)]
    linarith
  set Y := δ ^ 2 * (2 / (μ / 2)) * ‖v‖ ^ 2 with hY
  -- from a bound of the weighted squares of the difference to energy
  have hstep : ∀ Z, (∀ t₀ p q, p ≤ q → ∫ t in p..q, w t₀ t * ‖d t‖ ^ 2 ≤ Z) →
      ∀ (F : Finset ι) t₀,
        (∀ p q, p ≤ q → ∫ t in p..q, w t₀ t * ∑ j ∈ F, ⟪b j, d t⟫ ^ 2 ≤
          8 * (2 * ε ^ 2 * Z + 2 * Y)) ∧
          exp (-(μ / 2)) * ∑ j ∈ F, |lam j| * (⟪b j, d t₀⟫ / lam j) ^ 2 ≤
            16 * (2 * ε ^ 2 * Z + 2 * Y) := by
    intro Z hZ F t₀
    have h := sum_energy_le (F := F) (lam := lam) (c := fun j t => ⟪b j, d t⟫ / lam j)
      (g := g) (q := fun _ _ => 0) (ε := 0) (C := ‖d‖ / μ) (D := 2 * ε ^ 2 * Z + 2 * Y) (t₀ := t₀)
      hσ (fun j _ => by linarith [hlam j]) (fun j _ t => hdd j t) (fun j _ => hgc j)
      (fun j _ => continuous_const)
      (fun j _ t => by
        rw [abs_div]
        exact div_le_div₀ (norm_nonneg d) ((abs_inner_le j _).trans (d.norm_coe_le_norm t))
          hμ (hlam j))
      (by norm_num) (fun t => by simp) fun p q hpq => ?_
    · refine ⟨fun p q hpq => le_trans (le_of_eq ?_) (h.1 p q hpq), h.2⟩
      exact intervalIntegral.integral_congr fun t _ => by
        simp only [mul_div_cancel₀ _ (hk0 _), w]
    · have hw := continuous_energyWeight (μ / 2) t₀
      refine (intervalIntegral.integral_mono_on hpq
        ((hw.mul (continuous_finsetSum _ fun j _ => (hgc j).pow 2)).intervalIntegrable _ _)
        ((show Continuous fun t => 2 * ε ^ 2 * (w t₀ t * ‖d t‖ ^ 2) +
            2 * δ ^ 2 * ‖v‖ ^ 2 * energyWeight (μ / 2) t₀ t from
          (continuous_const.mul (hwd t₀)).add (continuous_const.mul hw)).intervalIntegrable _ _)
        fun t _ => (mul_le_mul_of_nonneg_left (hgs t F)
          (energyWeight_pos _ _ t).le).trans_eq
            (show _ = 2 * ε ^ 2 * (w t₀ t * ‖d t‖ ^ 2) +
              2 * δ ^ 2 * ‖v‖ ^ 2 * energyWeight (μ / 2) t₀ t by ring)).trans ?_
      rw [intervalIntegral.integral_add
        ((show Continuous fun t => 2 * ε ^ 2 * (w t₀ t * ‖d t‖ ^ 2) from
          continuous_const.mul (hwd t₀)).intervalIntegrable _ _)
        ((show Continuous fun t => 2 * δ ^ 2 * ‖v‖ ^ 2 * energyWeight (μ / 2) t₀ t from
          continuous_const.mul hw).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      refine (add_le_add (mul_le_mul_of_nonneg_left (hZ t₀ p q hpq) (by positivity))
        (mul_le_mul_of_nonneg_left (integral_energyWeight_le hσ hpq) (by positivity))).trans_eq ?_
      rw [hY]
      ring
  have key : ∀ n : ℕ, ∀ t₀ p q, p ≤ q →
      ∫ t in p..q, w t₀ t * ‖d t‖ ^ 2 ≤ 32 * Y + 2 / (μ / 2) * ‖d‖ ^ 2 / 2 ^ n := by
    intro n
    induction n with
    | zero =>
      intro t₀ p q hpq
      rw [pow_zero, div_one]
      refine (integral_weight_mul_le hσ (sq_nonneg _) (d.continuous.norm.pow 2)
        (fun t => pow_le_pow_left₀ (norm_nonneg _) (d.norm_coe_le_norm t) 2) hpq).trans ?_
      exact le_add_of_nonneg_left (by positivity)
    | succ n ih =>
      intro t₀ p q hpq
      refine le_of_tendsto'
        (f := fun m => ∫ t in p..q, w t₀ t * ∑ j ∈ Fn m, ⟪b j, d t⟫ ^ 2) (x := atTop) ?_
        fun m => ((hstep _ ih (Fn m) t₀).1 p q hpq).trans ?_
      · refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
          (F := fun m t => w t₀ t * ∑ j ∈ Fn m, ⟪b j, d t⟫ ^ 2)
          (fun t => w t₀ t * ‖d t‖ ^ 2)
          (Eventually.of_forall fun m => (((continuous_energyWeight _ _).mul
            (continuous_finsetSum _ fun j _ =>
              (continuous_const.inner d.continuous).pow 2))).aestronglyMeasurable)
          (Eventually.of_forall fun m => ae_of_all _ fun t _ => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (energyWeight_pos _ _ _).le
              (Finset.sum_nonneg fun j _ => sq_nonneg _))]
            exact mul_le_mul_of_nonneg_left (sum_inner_sq_le _ _) (energyWeight_pos _ _ _).le)
          ((hwd t₀).intervalIntegrable _ _)
          (ae_of_all _ fun t _ => Tendsto.const_mul _ ?_)
        rw [← real_inner_self_eq_norm_sq]
        refine Tendsto.congr (fun m => ?_) ((b.hasSum_inner_mul_inner (d t) (d t)).comp hFn)
        exact Finset.sum_congr rfl fun j _ => by simp [real_inner_comm (d t) (b j), sq]
      · rw [pow_succ (2 : ℝ) n, div_mul_eq_div_div]
        have hY0 : 0 ≤ Y := by rw [hY]; positivity
        have hR : 0 ≤ 2 / (μ / 2) * ‖d‖ ^ 2 / 2 ^ n := by positivity
        nlinarith
  have hfinal : ∀ t₀ p q, p ≤ q → ∫ t in p..q, w t₀ t * ‖d t‖ ^ 2 ≤ 32 * Y :=
    fun t₀ p q hpq => ge_of_tendsto'
      (by simpa using ((tendsto_const_nhds (x := 2 / (μ / 2) * ‖d‖ ^ 2)).div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_add (32 * Y))
      fun n => key n t₀ p q hpq
  have h := (hstep _ hfinal {k} t₀).2
  rw [Finset.sum_singleton] at h
  have h' := mul_le_mul_of_nonneg_left h (exp_pos (μ / 2)).le
  rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul] at h'
  rw [show v' t₀ - v t₀ = d t₀ from rfl]
  have hle : exp (μ / 2) * (16 * (2 * ε ^ 2 * (32 * Y) + 2 * Y)) ≤
      exp (μ / 2) * (192 / μ) * δ ^ 2 * ‖v‖ ^ 2 := by
    have hY0 : 0 ≤ Y := by rw [hY]; positivity
    have h1 : 16 * (2 * ε ^ 2 * (32 * Y) + 2 * Y) ≤ 48 * Y := by nlinarith
    refine (mul_le_mul_of_nonneg_left h1 (exp_pos _).le).trans_eq ?_
    rw [hY]
    ring
  calc ⟪b k, d t₀⟫ ^ 2 = |lam k| * (|lam k| * (⟪b k, d t₀⟫ / lam k) ^ 2) := by
        rw [← mul_assoc, abs_mul_abs_self, div_pow]
        field_simp [hk0 k]
    _ ≤ _ := mul_le_mul_of_nonneg_left (h'.trans hle) (abs_nonneg _)

end IsVaryingSolution

include hμ hlam hfin in
/-- **Continuity in the term.**  Small terms which are close give solutions which are close,
uniformly in the right hand side. -/
theorem exists_pos_norm_sub_le [CompleteSpace H] {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ (Q Q' : ℝ → ι → H) (ε : ℝ), 64 * ε ^ 2 ≤ 1 → IsSmallTerm b lam Q ε →
      IsSmallTerm b lam Q' ε → IsSmallTerm b lam (fun t k => Q' t k - Q t k) δ →
      ∀ f v v' : ℝ →ᵇ H, IsVaryingSolution b lam Q f v → IsVaryingSolution b lam Q' f v' →
        ‖v' - v‖ ≤ η * ‖f‖ := by
  set K := exp (μ / 2) * (64 / μ) with hK
  set C := √(exp (μ / 2) * 64 / μ ^ 2)
  obtain ⟨F, hF⟩ := hfin (16 * K / η ^ 2)
  set R := ∑ k ∈ F, √(|lam k| * (exp (μ / 2) * (192 / μ))) * C
  refine ⟨η / (2 * (R + 1)), by positivity, fun Q Q' ε hε hQ hQ' hD f v v' hv hv' => ?_⟩
  have hε' : 16 * ε ^ 2 ≤ 1 := by linarith [sq_nonneg ε]
  have hN : (0 : ℝ) < 16 * K / η ^ 2 := by rw [hK]; positivity
  have hhigh : ∀ {u : ℝ →ᵇ H} {P : ℝ → ι → H}, IsVaryingSolution b lam P f u →
      IsSmallTerm b lam P ε → ∀ t, ‖u t - cut b F (u t)‖ ≤ η / 4 * ‖f‖ := fun hu hP t => by
    refine (norm_sub_cut_le_of_energy hN F hF fun G => hu.energy_le hμ hlam hfin hP hε' t G).trans ?_
    rw [sqrt_le_left (by positivity), div_le_iff₀ hN, hK]
    exact le_of_eq (by field_simp; ring)
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun t => ?_
  have hlow : ‖cut b F (v' t - v t)‖ ≤ η / 2 * ‖f‖ := by
    rw [cut_apply]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans
      (b := ∑ k ∈ F, √(|lam k| * (exp (μ / 2) * (192 / μ))) * C * (η / (2 * (R + 1)) * ‖f‖)) ?_)
    · rw [norm_smul, b.orthonormal.1 k, mul_one, Real.norm_eq_abs]
      refine (abs_le_sqrt (hv.sq_sub_le hμ hlam hfin hv' hQ' hε hD k t)).trans ?_
      rw [show |lam k| * (exp (μ / 2) * (192 / μ) * (η / (2 * (R + 1))) ^ 2 * ‖v‖ ^ 2) =
        |lam k| * (exp (μ / 2) * (192 / μ)) * (η / (2 * (R + 1)) * ‖v‖) ^ 2 by ring,
        sqrt_mul (by positivity), sqrt_sq (by positivity)]
      rw [mul_assoc _ C, mul_left_comm C]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hv.norm_le hμ hlam hfin hQ hε') (by positivity)) (sqrt_nonneg _)
    · rw [← Finset.sum_mul, show ∑ k ∈ F, √(|lam k| * (exp (μ / 2) * (192 / μ))) * C = R from rfl,
        ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg f)
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
  rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply]
  have e : v' t - v t = (v' t - cut b F (v' t)) - (v t - cut b F (v t)) +
      cut b F (v' t - v t) := by
    rw [map_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add (hhigh hv' hQ' t) (hhigh hv hQ t))) hlow).trans_eq ?_)
  ring

end FarTopology.InstantonClosed.Cylinder
