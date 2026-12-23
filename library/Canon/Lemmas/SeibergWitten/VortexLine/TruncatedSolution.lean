/-
Truncated formal solutions of the Seiberg-Witten equations near a vortex along a closed orbit.
-/
import Canon.Lemmas.SeibergWitten.LargeField.TruncatedSeries
import Canon.Lemmas.SeibergWitten.VortexLine.FormalSolution
import Canon.Lemmas.SeibergWitten.VortexLine.Framed
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Truncated formal solutions along a line

The terms up to the order `n` of the formal solution near a vortex along a closed orbit solve the
equations up to terms of size `ρ⁻¹ ^ n`.

## Main result

* `SeibergWitten.VortexLine.IsFormalSolution.exists_norm_line_sum_le`: the bound.
-/

open Complex Finset SeibergWitten.LargeField SeibergWitten.PlaneVortex StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.VortexLine

variable {κ l ρ : ℝ} {m : ℕ} {q α : ℂ → ℂ} {ν : ℝ → ℝ} {μ : ℝ → ℂ}
  {x y : ℕ → ℝ → ℂ → EuclideanSpace ℂ (Fin 2)}

/-- Linear operators on truncated series of smooth fields. -/
private theorem map_sum_smul {P : (ℝ → ℂ → EuclideanSpace ℂ (Fin 2)) → EuclideanSpace ℂ (Fin 2)}
    (hP : ∀ x y : ℝ → ℂ → EuclideanSpace ℂ (Fin 2), ContDiff ℝ ∞ (fun p : ℝ × ℂ => x p.1 p.2) →
      ContDiff ℝ ∞ (fun p : ℝ × ℂ => y p.1 p.2) → ∀ r : ℝ,
        P (fun t z => x t z + r • y t z) = P x + r • P y)
    (hx : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℂ => x k p.1 p.2) (τ : ℝ) (n : ℕ) :
    P (fun t z => ∑ k ∈ range n, τ ^ k • x k t z) = ∑ k ∈ range n, τ ^ k • P (x k) := by
  induction n with
  | zero =>
    have h := hP 0 0 contDiff_const contDiff_const 1
    simp only [Pi.zero_apply, smul_zero, add_zero, one_smul] at h
    simp only [range_zero, sum_empty]
    exact left_eq_add.1 h
  | succ n ih =>
    simp only [sum_range_succ]
    rw [hP _ _ (ContDiff.sum fun k _ => (hx k).const_smul _) (hx n), ih]

/-- The derivative along the line is real linear. -/
private theorem deriv_add_transport {x y : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)}
    (hx : ContDiff ℝ ∞ fun p : ℝ × ℂ => x p.1 p.2) (hy : ContDiff ℝ ∞ fun p : ℝ × ℂ => y p.1 p.2)
    (r : ℝ) (t : ℝ) (z : ℂ) (ν : ℝ) (μ : ℂ) :
    deriv (fun s => x s z + r • y s z) t + transport q ν μ (fun z => x t z + r • y t z) z =
      deriv (fun s => x s z) t + transport q ν μ (x t) z +
        r • (deriv (fun s => y s z) t + transport q ν μ (y t) z) ∧
    deriv (fun s => x s z + r • y s z) t + cotransport q ν μ (fun z => x t z + r • y t z) z =
      deriv (fun s => x s z) t + cotransport q ν μ (x t) z +
        r • (deriv (fun s => y s z) t + cotransport q ν μ (y t) z) := by
  have h1 {x : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} (hx : ContDiff ℝ ∞ fun p : ℝ × ℂ => x p.1 p.2) :
      DifferentiableAt ℝ (fun s => x s z) t ∧ ∀ i, DifferentiableAt ℝ (fun w => x t w i) z :=
    ⟨(hx.comp (contDiff_prodMk_left z)).differentiable (by simp) t, fun i =>
      (contDiff_apply (hx.comp (contDiff_prodMk_right t)) i).differentiable (by simp) z⟩
  obtain ⟨hx1, hx2⟩ := h1 hx
  obtain ⟨hy1, hy2⟩ := h1 hy
  have h2 : deriv (fun s => x s z + r • y s z) t =
      deriv (fun s => x s z) t + r • deriv (fun s => y s z) t :=
    (hx1.hasDerivAt.add (hy1.hasDerivAt.const_smul r)).deriv
  have h3 (v : ℂ) : fderiv ℝ (fun w => x t w 0 + r * y t w 0) z v =
      fderiv ℝ (fun w => x t w 0) z v + r * fderiv ℝ (fun w => y t w 0) z v := by
    rw [fderiv_fun_add (hx2 0) ((hy2 0).const_mul _), fderiv_const_mul (hy2 0)]
    rfl
  have h4 := dbar_add_smul (q := q) (hx2 1) (hy2 1) r
  rw [h2]
  constructor
  · ext i
    fin_cases i
    · simp [transport, h3]
      ring
    · simp [transport, along, h4]
      ring
  · ext i
    fin_cases i
    · simp [cotransport, h3]
      exact add_add_add_comm _ _ _ _
    · simp [cotransport, along, h4]
      ring

/-- The bilinear terms of the first equations. -/
private def firstMap (κ : ℝ) : EuclideanSpace ℂ (Fin 2) →ₗ[ℝ] EuclideanSpace ℂ (Fin 2) →ₗ[ℝ]
    EuclideanSpace ℂ (Fin 2) :=
  .mk₂ ℝ (bracketFirst κ)
    (fun x x' y => by ext i; fin_cases i <;> simp [bracketFirst] <;> ring)
    (fun c x y => by ext i; fin_cases i <;> simp [bracketFirst] <;> ring)
    (fun x y y' => by ext i; fin_cases i <;> simp [bracketFirst] <;> ring)
    fun c x y => by ext i; fin_cases i <;> simp [bracketFirst] <;> ring

/-- The bilinear terms of the vortex equations. -/
private def secondMap (κ : ℝ) : EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2) →ₗ[ℝ]
    EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2) →ₗ[ℝ] EuclideanSpace ℂ (Fin 2) :=
  .mk₂ ℝ (fun v w => bracketSecond κ v.1 v.2 w.1 w.2)
    (fun x x' y => by ext i; fin_cases i <;> simp [bracketSecond] <;> ring)
    (fun c x y => by ext i; fin_cases i <;> simp [bracketSecond] <;> ring)
    (fun x y y' => by ext i; fin_cases i <;> simp [bracketSecond] <;> ring)
    fun c x y => by ext i; fin_cases i <;> simp [bracketSecond] <;> ring

/-- The equations of the orders up to `n` add up. -/
private theorem sum_add_smul_sum {V : Type*} [AddCommGroup V] [Module ℝ V] {a b : ℕ → V}
    (hb : b 0 = 0) (h : ∀ k, a k + b (k + 1) = 0) (hρ : ρ ≠ 0) (n : ℕ) :
    ∑ k ∈ range (n + 1), ρ⁻¹ ^ k • a k + ρ • ∑ k ∈ range (n + 1), ρ⁻¹ ^ k • b k =
      -(ρ⁻¹ ^ n • b (n + 1)) := by
  have h1 (k : ℕ) : ρ • ρ⁻¹ ^ (k + 1) • b (k + 1) = ρ⁻¹ ^ k • b (k + 1) := by
    rw [smul_smul, pow_succ', mul_inv_cancel_left₀ hρ]
  have h2 (k : ℕ) : a k = -b (k + 1) := eq_neg_of_add_eq_zero_left (h k)
  rw [sum_range_succ' (fun k => ρ⁻¹ ^ k • b k), hb, smul_zero, add_zero, smul_sum]
  simp only [h1, h2, smul_neg, sum_neg_distrib, sum_range_succ _ n]
  abel

private theorem norm_add_le_of_remainder {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {b R : V} {M N N' : ℝ} {n : ℕ} (hρ : 0 < ρ) (hb : ‖b‖ ≤ M) (hR : ‖R‖ ≤ ρ⁻¹ ^ (n + 1) * N)
    (hN : N ≤ N') : ‖-(ρ⁻¹ ^ n • b) + ρ • R‖ ≤ (M + N') * ρ⁻¹ ^ n := by
  have h1 : 0 ≤ ρ⁻¹ ^ n := by positivity
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg h1, Real.norm_of_nonneg hρ.le, add_mul,
    mul_comm M]
  refine add_le_add (mul_le_mul_of_nonneg_left hb h1)
    ((mul_le_mul_of_nonneg_left hR hρ.le).trans ?_)
  rw [pow_succ', ← mul_assoc, mul_inv_cancel_left₀ hρ.ne', mul_comm]
  exact mul_le_mul_of_nonneg_right hN h1

/-- Decaying functions are bounded. -/
private theorem HasDecay.exists_norm_le {u : ℝ × ℂ → EuclideanSpace ℂ (Fin 2)} (h : HasDecay u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ‖u p‖ ≤ C := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨C, h0, hC⟩ := h.exists_nonneg 0
  refine ⟨C, h0, fun p => ?_⟩
  have h1 := hC p
  rw [norm_iteratedFDeriv_zero] at h1
  refine h1.trans (mul_le_of_le_one_right h0 (Real.exp_le_one_iff.2 ?_))
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hc.le) (norm_nonneg _)

private theorem exists_norm_le_mul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (B : E →ₗ[ℝ] E →ₗ[ℝ] F) :
    ∃ C, 0 ≤ C ∧ ∀ x y, ‖B x y‖ ≤ C * (‖x‖ * ‖y‖) :=
  ⟨_, norm_nonneg B.toContinuousBilinearMap, fun x y =>
    (B.toContinuousBilinearMap.le_opNorm₂ x y).trans_eq (mul_assoc _ _ _)⟩

/-- The linearised equations keep decaying fields. -/
private theorem hasDecay_linearised {x : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)}
    (hq : HasSlowGrowth fun p : ℝ × ℂ => q p.2) (hα : HasSlowGrowth fun p : ℝ × ℂ => α p.2)
    (hx : IsDecaying x) : HasDecay (fun p => linearised κ q α (x p.1) p.2) ∧
      HasDecay fun p => adjointLinearised κ q α (x p.1) p.2 := by
  have hc := (HasExpBound.const (I * √(2 * κ) : ℂ)).hasSlowGrowth
  have h0 := hx.apply 0
  have h1 := hx.apply 1
  exact ⟨isDecaying_iff.1 (((h0.wirtinger.const_mul 2).add (.mul (hc.mul hα.conj) h1)).isDecaying
      ((h1.dbar hq).sub (.mul (hc.mul hα) h0))),
    isDecaying_iff.1 (((h0.wirtingerBar.const_mul 2).neg.add (.mul (hc.mul hα.conj) h1)).isDecaying
      ((h1.del hq).neg.sub (.mul (hc.mul hα) h0)))⟩

/-- **Truncated formal solutions** solve the equations up to terms of size `ρ⁻¹ ^ n`. -/
theorem IsFormalSolution.exists_norm_line_sum_le (h : IsFormalSolution κ q α l ν μ x y)
    (hq : IsFramed κ m q α) (n : ℕ) : ∃ C : ℝ, ∀ ρ, 1 ≤ ρ → ∀ t z,
      ‖lineFirst κ q α ρ ν μ (fun t z => ∑ k ∈ range (n + 1), ρ⁻¹ ^ k • x k t z)
        (fun t z => ∑ k ∈ range (n + 1), ρ⁻¹ ^ k • y k t z) t z‖ ≤ C * ρ⁻¹ ^ n ∧
      ‖lineSecond κ q α ρ ν μ (fun t z => ∑ k ∈ range (n + 1), ρ⁻¹ ^ k • x k t z)
        (fun t z => ∑ k ∈ range (n + 1), ρ⁻¹ ^ k • y k t z) t z‖ ≤ C * ρ⁻¹ ^ n := by
  have hq1 := hq.hasExpBound.1.hasSlowGrowth
  have hα1 := hq.hasExpBound.2.hasSlowGrowth
  choose K hK0 hK using fun k => (isDecaying_iff.1 (h.isDecaying k).1).exists_norm_le
  choose K' hK0' hK' using fun k => (isDecaying_iff.1 (h.isDecaying k).2).exists_norm_le
  let b (k : ℕ) (t : ℝ) (z : ℂ) := adjointLinearised κ q α (y k t) z +
    ∑ p ∈ antidiagonal k, firstMap κ (x p.1 t z) (y p.2 t z)
  let b' (k : ℕ) (t : ℝ) (z : ℂ) := linearised κ q α (x k t) z +
    ∑ p ∈ antidiagonal k, secondMap κ (x p.1 t z, y p.1 t z) (x p.2 t z, y p.2 t z)
  obtain ⟨M, hM0, hM⟩ := HasDecay.exists_norm_le (u := fun p => b (n + 1) p.1 p.2)
    ((hasDecay_linearised hq1 hα1 (h.isDecaying _).2).2.add (.sum _ fun p _ =>
      hasDecay_bracketFirst (h.isDecaying _).1 (h.isDecaying _).2))
  obtain ⟨M', hM0', hM'⟩ := HasDecay.exists_norm_le (u := fun p => b' (n + 1) p.1 p.2)
    ((hasDecay_linearised hq1 hα1 (h.isDecaying _).1).1.add (.sum _ fun p _ =>
      hasDecay_bracketSecond (h.isDecaying _).1 (h.isDecaying _).2 (h.isDecaying _).1
        (h.isDecaying _).2))
  obtain ⟨N, hN0, hN⟩ := exists_norm_le_mul (firstMap κ)
  obtain ⟨N', hN0', hN'⟩ := exists_norm_le_mul (secondMap κ)
  refine ⟨max (M + N * ((∑ k ∈ range (n + 1), K k) * ∑ k ∈ range (n + 1), K' k))
    (M' + N' * ((∑ k ∈ range (n + 1), max (K k) (K' k)) *
      ∑ k ∈ range (n + 1), max (K k) (K' k))), fun ρ hρ t z => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hτ0 : 0 ≤ ρ⁻¹ := inv_nonneg.2 hρ0.le
  have hτ1 : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hρ
  have hxs (k : ℕ) := (h.isDecaying k).1.1
  have hys (k : ℕ) := (h.isDecaying k).2.1
  have hb0 : b 0 t z = 0 ∧ b' 0 t z = 0 := by
    have h0 : !₂[(0 : ℂ), 0] = 0 := by
      ext i
      fin_cases i <;> rfl
    have h1 : secondMap κ (0, 0) = 0 := map_zero _
    simp [b, b', h.first_zero, h.second_zero, linearised, adjointLinearised, dbar, del, wirtinger,
      wirtingerBar, h0, h1]
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hτ0 n))
    let a (k : ℕ) := I • (deriv (fun s => x k s z) t + transport q (ν t) (μ t) (x k t) z +
      if k = 0 then flow (ν t) (μ t) z • translationMode κ q α z else 0)
    have h1 := sum_add_smul_sum (a := a) (b := fun k => b k t z) hb0.1 (fun k => h.first_eq k t z)
      hρ0.ne' n
    have h2 := norm_bilin_sub_sum_antidiagonal_le (firstMap κ) hN0 hN (fun k => x k t z)
      (fun k => y k t z) n hτ0 hτ1
    have h3 := map_sum_smul (P := fun x => deriv (fun s => x s z) t +
      transport q (ν t) (μ t) (x t) z) (fun x y hx hy r => (deriv_add_transport hx hy r t z _ _).1)
        hxs ρ⁻¹ (n + 1)
    have h4 := map_sum_smul (P := fun y => adjointLinearised κ q α (y t) z) (fun x y hx hy r =>
      adjointLinearised_add_smul (hx.comp (contDiff_prodMk_right t))
        (hy.comp (contDiff_prodMk_right t)) r z) hys ρ⁻¹ (n + 1)
    have h5 : ∑ k ∈ range (n + 1), ρ⁻¹ ^ k • a k = I • (∑ k ∈ range (n + 1), ρ⁻¹ ^ k •
        (deriv (fun s => x k s z) t + transport q (ν t) (μ t) (x k t) z) +
          flow (ν t) (μ t) z • translationMode κ q α z) := by
      simp only [a, smul_add, sum_add_distrib, smul_sum, smul_comm _ I, smul_ite, smul_zero,
        sum_ite_eq', mem_range, Nat.succ_pos, if_true, pow_zero, one_smul]
    have h6 : lineFirst κ q α ρ ν μ (fun t z => ∑ k ∈ range (n + 1), ρ⁻¹ ^ k • x k t z)
        (fun t z => ∑ k ∈ range (n + 1), ρ⁻¹ ^ k • y k t z) t z =
          -(ρ⁻¹ ^ n • b (n + 1) t z) + ρ • (firstMap κ (∑ k ∈ range (n + 1), ρ⁻¹ ^ k • x k t z)
            (∑ k ∈ range (n + 1), ρ⁻¹ ^ k • y k t z) - ∑ m ∈ range (n + 1), ρ⁻¹ ^ m •
              ∑ p ∈ antidiagonal m, firstMap κ (x p.1 t z) (y p.2 t z)) := by
      rw [lineFirst, h3, h4, ← h1, h5, Complex.coe_smul]
      simp only [b, show ∀ x y, bracketFirst κ x y = firstMap κ x y from fun _ _ => rfl, smul_add,
        sum_add_distrib, smul_sub]
      abel
    rw [h6]
    exact norm_add_le_of_remainder hρ0 (hM (t, z)) h2 (mul_le_mul_of_nonneg_left (mul_le_mul
      (sum_le_sum fun k _ => hK k (t, z)) (sum_le_sum fun k _ => hK' k (t, z))
        (sum_nonneg fun k _ => norm_nonneg _) (sum_nonneg fun k _ => hK0 k)) hN0)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hτ0 n))
    let a (k : ℕ) := -(I • (deriv (fun s => y k s z) t + cotransport q (ν t) (μ t) (y k t) z))
    have h1 := sum_add_smul_sum (a := a) (b := fun k => b' k t z) hb0.2
      (fun k => (neg_add_eq_sub _ _).trans (h.second_eq k t z)) hρ0.ne' n
    have h2 := norm_bilin_sub_sum_antidiagonal_le (secondMap κ) hN0' hN'
      (fun k => (x k t z, y k t z)) (fun k => (x k t z, y k t z)) n hτ0 hτ1
    have h3 := map_sum_smul (P := fun y => deriv (fun s => y s z) t +
      cotransport q (ν t) (μ t) (y t) z) (fun x y hx hy r =>
        (deriv_add_transport hx hy r t z _ _).2) hys ρ⁻¹ (n + 1)
    have h4 := map_sum_smul (P := fun x => linearised κ q α (x t) z) (fun x y hx hy r =>
      linearised_add_smul (hx.comp (contDiff_prodMk_right t))
        (hy.comp (contDiff_prodMk_right t)) r z) hxs ρ⁻¹ (n + 1)
    have h5 : (∑ k ∈ range (n + 1), ρ⁻¹ ^ k • (x k t z, y k t z)) =
        (∑ k ∈ range (n + 1), ρ⁻¹ ^ k • x k t z, ∑ k ∈ range (n + 1), ρ⁻¹ ^ k • y k t z) := by
      simp only [Prod.smul_mk, ← prod_mk_sum]
    have h6 : lineSecond κ q α ρ ν μ (fun t z => ∑ k ∈ range (n + 1), ρ⁻¹ ^ k • x k t z)
        (fun t z => ∑ k ∈ range (n + 1), ρ⁻¹ ^ k • y k t z) t z =
          -(ρ⁻¹ ^ n • b' (n + 1) t z) + ρ • (secondMap κ (∑ k ∈ range (n + 1), ρ⁻¹ ^ k •
            (x k t z, y k t z)) (∑ k ∈ range (n + 1), ρ⁻¹ ^ k • (x k t z, y k t z)) -
              ∑ m ∈ range (n + 1), ρ⁻¹ ^ m • ∑ p ∈ antidiagonal m,
                secondMap κ (x p.1 t z, y p.1 t z) (x p.2 t z, y p.2 t z)) := by
      rw [lineSecond, h3, h4, ← h1, h5, Complex.coe_smul]
      simp only [a, b', show ∀ x y x' y', bracketSecond κ x y x' y' = secondMap κ (x, y) (x', y')
        from fun _ _ _ _ => rfl, smul_add, sum_add_distrib, smul_sub, smul_neg, sum_neg_distrib,
        smul_comm _ I, ← smul_sum]
      abel
    rw [h6]
    exact norm_add_le_of_remainder hρ0 (hM' (t, z)) h2 (mul_le_mul_of_nonneg_left (mul_le_mul
      (sum_le_sum fun k _ => max_le_max (hK k (t, z)) (hK' k (t, z)))
        (sum_le_sum fun k _ => max_le_max (hK k (t, z)) (hK' k (t, z)))
          (sum_nonneg fun k _ => norm_nonneg _)
            (sum_nonneg fun k _ => le_max_of_le_left (hK0 k))) hN0')

end SeibergWitten.VortexLine
