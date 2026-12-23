/-
The invariants of the unknot and of the Hopf link at infinite rank in closed form.
-/
import Canon.Lemmas.SymmetricFunction.PowerSumDual
import Canon.Lemmas.SymmetricFunction.Transpose
import Canon.Lemmas.TopologicalVertex.ConifoldGluing

/-!
# The closed formulas for the unknot and the Hopf link

With `[m] = q^(m/2) - q^(-m/2)` the evaluation of a Schur function at `q^ρ` is a product over the
pairs of rows and over the cells of the diagram.  Its evaluation at `q^(μ+ρ)` is the determinant of
Jacobi and Trudi in the elementary functions, whose generating series is
`∏ (1 + q^(μ_j - j) t) / (1 + q^(-j) t) · (1 + ∑ t^n / ∏ (q^i - 1))`, up to a power of `q^(1/2)`.

## Main definitions

* `TopologicalVertex.elementarySeries μ`: the series.

## Main results

* `TopologicalVertex.unknotW_eq_prod`: the invariant of the unknot as a product.
* `TopologicalVertex.hopfLinkW_eq_jtDet`: the invariant of the Hopf link as a determinant.
-/

noncomputable section

open Finset SymmetricFunction Homfly.TorusKnot JacobiTrudi

namespace TopologicalVertex

/-- The element `q^(1/2)` of `ℚ(q^(1/2))` as a unit. -/
def sqrtQ : (RatFunc ℚ)ˣ :=
  Units.mk0 RatFunc.X RatFunc.X_ne_zero

/-- The powers of `q^(1/2)`. -/
theorem coe_sqrtQ_zpow (m : ℤ) : ((sqrtQ ^ m : (RatFunc ℚ)ˣ) : RatFunc ℚ) = RatFunc.X ^ m :=
  Units.val_zpow_eq_zpow_val _ _

/-- The element `q^(1/2)` has infinite order. -/
theorem sqrtQ_zpow_ne_one (m : ℤ) (hm : m ≠ 0) : sqrtQ ^ m ≠ 1 := fun h => hm <| by
  have h1 : (RatFunc.X : RatFunc ℚ) ^ m = 1 := by
    rw [← coe_sqrtQ_zpow, h, Units.val_one]
  rcases Int.natAbs_eq m with e | e <;>
  · rw [e] at h1
    have h2 : (RatFunc.X : RatFunc ℚ) ^ m.natAbs = 1 := by
      simpa only [zpow_neg, zpow_natCast, inv_eq_one] using h1
    rw [← RatFunc.algebraMap_X, ← map_pow, map_eq_one_iff _ (RatFunc.algebraMap_injective ℚ)]
      at h2
    have := congrArg Polynomial.natDegree h2
    simp at this
    omega

/-- The power sums at `q^ρ` are the inverse brackets. -/
theorem shiftedPowerSum_bot (k : ℕ) : shiftedPowerSum ⊥ k = (bracket sqrtQ k)⁻¹ := by
  have h0 : (⊥ : YoungDiagram).colLen 0 = 0 := by
    by_contra hne
    exact YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_colLen.2 (Nat.pos_of_ne_zero hne))
  rw [shiftedPowerSum, h0, Finset.sum_range_zero, add_zero, bracket, coe_sqrtQ_zpow,
    coe_sqrtQ_zpow, zpow_neg, zpow_natCast]
  have := pow_ne_zero k (RatFunc.X_ne_zero (K := ℚ))
  rw [two_mul, pow_add]
  field_simp

/-- The number `κ` is twice the sum of the contents. -/
theorem kappa_eq_two_mul_sum (μ : YoungDiagram) :
    μ.kappa = 2 * ∑ c ∈ μ.cells, ((c.2 : ℤ) - c.1) := by
  rw [μ.sum_cells_eq_sum_rows le_rfl fun c => (c.2 : ℤ) - c.1, YoungDiagram.kappa, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  generalize μ.rowLen i = m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, mul_add, ← ih]
    push_cast
    ring

/-- **The invariant of the unknot as a product** over the pairs of rows and over the cells. -/
theorem unknotW_eq_prod (μ : YoungDiagram) :
    unknotW μ = RatFunc.X ^ (μ.kappa / 2) *
      (∏ i ∈ range (μ.colLen 0), ∏ j ∈ Ico (i + 1) (μ.colLen 0),
        bracket sqrtQ ((μ.rowLen i : ℤ) - μ.rowLen j + j - i) / bracket sqrtQ ((j : ℤ) - i)) *
      ∏ i ∈ range (μ.colLen 0), ∏ v ∈ range (μ.rowLen i),
        (bracket sqrtQ ((v : ℤ) - i + μ.colLen 0))⁻¹ := by
  have hne : ∀ {m : ℤ}, m ≠ 0 → bracket sqrtQ m ≠ 0 := fun hm =>
    bracket_ne_zero sqrtQ_zpow_ne_one hm
  have hhook : (∏ c ∈ μ.cells, bracket sqrtQ (μ.hookLength c)) ≠ 0 :=
    prod_ne_zero_iff.2 fun c hc => hne <| by
      have h1 := YoungDiagram.mem_iff_lt_rowLen.1 hc
      have h2 := YoungDiagram.mem_iff_lt_colLen.1 hc
      rw [YoungDiagram.hookLength]
      omega
  have hcell : (∏ c ∈ μ.cells, bracket sqrtQ ((μ.colLen 0 : ℤ) + ((c.2 : ℤ) - c.1))) ≠ 0 :=
    prod_ne_zero_iff.2 fun c hc => hne <| by
      have := (μ.mem_cells_iff_lt_rowLen le_rfl c).1 hc
      simp only [mem_range] at this
      omega
  have hpair : (∏ i ∈ range (μ.colLen 0), ∏ j ∈ Ico (i + 1) (μ.colLen 0),
      bracket sqrtQ ((j : ℤ) - i)) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 fun j hj => hne <| by
      rw [mem_Ico] at hj
      omega
  have hcontent : (∏ c ∈ μ.cells, ((sqrtQ ^ ((c.2 : ℤ) - c.1) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) =
      RatFunc.X ^ (μ.kappa / 2) := by
    have h := map_prod (zpowersHom (RatFunc ℚ)ˣ sqrtQ)
      (fun c : ℕ × ℕ => Multiplicative.ofAdd ((c.2 : ℤ) - c.1)) μ.cells
    rw [← ofAdd_sum, zpowersHom_apply, toAdd_ofAdd] at h
    rw [kappa_eq_two_mul_sum, Int.mul_ediv_cancel_left _ two_ne_zero, ← coe_sqrtQ_zpow,
      ← Units.coe_prod, h]
    rfl
  have hrows : (∏ i ∈ range (μ.colLen 0), ∏ v ∈ range (μ.rowLen i),
      (bracket sqrtQ ((v : ℤ) - i + μ.colLen 0))⁻¹) =
        (∏ c ∈ μ.cells, bracket sqrtQ ((μ.colLen 0 : ℤ) + ((c.2 : ℤ) - c.1)))⁻¹ := by
    rw [← prod_inv_distrib, μ.prod_cells_eq_prod_rows le_rfl]
    exact prod_congr rfl fun i _ => prod_congr rfl fun v _ => by rw [add_comm]
  have h := prod_pairs_mul_hookLength (u := sqrtQ) μ le_rfl
  rw [unknotW, shiftedEval, funext shiftedPowerSum_bot,
    specializePowerSum_schur_inv_bracket sqrtQ_zpow_ne_one, prod_div_distrib, hcontent, hrows,
    div_eq_iff hhook]
  simp only [prod_div_distrib]
  field_simp
  linear_combination (-(RatFunc.X : RatFunc ℚ) ^ (μ.kappa / 2)) * h

section Series

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The elementary functions of one variable are those of `1 + a t`. -/
theorem completeSeries_neg_one_pow_mul_pow (a : K) :
    completeSeries (fun k => (-1) ^ (k + 1) * a ^ k) = 1 + PowerSeries.C a * PowerSeries.X := by
  rw [← sub_neg_eq_add, ← neg_mul, ← map_neg, ← completeSeries_neg_pow]
  refine congrArg completeSeries (funext fun k => ?_)
  rw [neg_pow a]
  ring

/-- One variable put in for another divides the series by that of the other. -/
theorem completeSeries_neg_one_pow_mul_sub (a b : K) :
    completeSeries (fun k => (-1) ^ (k + 1) * (a ^ k - b ^ k)) =
      (1 + PowerSeries.C a * PowerSeries.X) * (1 + PowerSeries.C b * PowerSeries.X)⁻¹ := by
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp), ← completeSeries_neg_one_pow_mul_pow,
    ← completeSeries_neg_one_pow_mul_pow, ← completeSeries_add]
  refine congrArg completeSeries (funext fun k => ?_)
  rw [Pi.add_apply]
  ring

/-- The elementary functions of the sequence `q⁻¹, q⁻², …`. -/
theorem completeSeries_geometric {q : K} (hq : ∀ n : ℕ, q ^ (n + 1) ≠ 1) :
    completeSeries (fun k => (-1) ^ (k + 1) * (q ^ k - 1)⁻¹) =
      PowerSeries.mk fun n => ∏ i ∈ range n, (q ^ (i + 1) - 1)⁻¹ := by
  set p : ℕ → K := fun k => (-1) ^ (k + 1) * (q ^ k - 1)⁻¹ with hp
  have h : ∀ n, q ^ n * completeOfPowerSum p n =
      PowerSeries.coeff n ((1 + PowerSeries.C 1 * PowerSeries.X) * completeSeries p) := fun n => by
    rw [← completeOfPowerSum_scale, ← completeSeries_neg_one_pow_mul_pow, ← completeSeries_add,
      coeff_completeSeries]
    refine completeOfPowerSum_congr (fun k hk => ?_) n
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have := sub_ne_zero.2 (hq k)
    simp only [hp, Pi.add_apply, one_pow, mul_one]
    field_simp
    ring
  ext n
  rw [PowerSeries.coeff_mk]
  induction n with
  | zero => simp
  | succ n ih =>
    have e := h (n + 1)
    rw [map_one, one_mul, add_mul, one_mul, map_add, mul_comm PowerSeries.X,
      PowerSeries.coeff_succ_mul_X, ih, ← coeff_completeSeries] at e
    rw [prod_range_succ, eq_mul_inv_iff_mul_eq₀ (sub_ne_zero.2 (hq n))]
    linear_combination e

end Series

/-- The series `∏ (1 + q^(μ_j - j) t) / (1 + q^(-j) t) · (1 + ∑ t^n / ((q - 1) ⋯ (q^n - 1)))` of the
elementary functions at the sequence `q^(μ_j - j)`, the product over the rows `j ≥ 1` of `μ`. -/
def elementarySeries (μ : YoungDiagram) : PowerSeries (RatFunc ℚ) :=
  (∏ j ∈ range (μ.colLen 0),
    (1 + PowerSeries.C (RatFunc.X ^ (2 * ((μ.rowLen j : ℤ) - (j + 1)))) * PowerSeries.X) *
      (1 + PowerSeries.C (RatFunc.X ^ (2 * -((j : ℤ) + 1))) * PowerSeries.X)⁻¹) *
    PowerSeries.mk fun n => ∏ i ∈ range n, ((RatFunc.X ^ 2) ^ (i + 1) - 1)⁻¹

/-- The coefficients are the elementary functions at the sequence `q^(μ_j - j)`. -/
theorem elementarySeries_eq (μ : YoungDiagram) :
    elementarySeries μ = completeSeries fun k =>
      (-1) ^ (k + 1) * (RatFunc.X⁻¹ ^ k * shiftedPowerSum μ k) := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hq : ∀ n : ℕ, ((RatFunc.X : RatFunc ℚ) ^ 2) ^ (n + 1) ≠ 1 := fun n h =>
    sqrtQ_zpow_ne_one (2 * (n + 1 : ℕ)) (by omega) <| Units.ext <| by
      rw [coe_sqrtQ_zpow, zpow_mul, zpow_natCast, zpow_ofNat, h, Units.val_one]
  have e : ∀ (k : ℕ) (m : ℤ), (RatFunc.X : RatFunc ℚ)⁻¹ ^ k * RatFunc.X ^ ((k : ℤ) * (m + 1)) =
      (RatFunc.X ^ m) ^ k := fun k m => by
    rw [inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hX, ← zpow_natCast, ← zpow_mul]
    congr 1
    ring
  simp only [elementarySeries, ← completeSeries_geometric hq, ← completeSeries_neg_one_pow_mul_sub,
    ← completeSeries_sum, ← completeSeries_add]
  refine congrArg completeSeries (funext fun k => ?_)
  rw [Pi.add_apply, shiftedPowerSum, mul_add, mul_add, add_comm, mul_sum, mul_sum]
  congr 1
  · rw [pow_mul, inv_pow, div_eq_mul_inv, inv_mul_cancel_left₀ (pow_ne_zero k hX)]
  · refine sum_congr rfl fun i _ => ?_
    rw [show (k : ℤ) * (2 * μ.rowLen i - 2 * i - 1) =
        k * (2 * ((μ.rowLen i : ℤ) - (i + 1)) + 1) by ring,
      show (k : ℤ) * (-2 * i - 1) = k * (2 * -((i : ℤ) + 1) + 1) by ring,
      mul_sub (RatFunc.X⁻¹ ^ k), e, e]

/-- **The invariant of the Hopf link as a determinant** of Jacobi and Trudi. -/
theorem hopfLinkW_eq_jtDet (μ ν : YoungDiagram) :
    hopfLinkW μ ν = RatFunc.X ^ ν.card * unknotW μ *
      jtDet (fun n => PowerSeries.coeff n (elementarySeries μ))
        fun i : Fin (ν.rowLen 0) => ν.colLen i := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have h1 : shiftedEval μ (schur ℚ ν) = RatFunc.X ^ ν.card *
      specializePowerSum (fun k => RatFunc.X⁻¹ ^ k * shiftedPowerSum μ k) (schur ℚ ν) := by
    rw [← specializePowerSum_schur_scale, shiftedEval]
    refine congrArg (fun p => specializePowerSum p (schur ℚ ν)) (funext fun k => ?_)
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hX, one_pow, one_mul]
  have h2 := specializePowerSum_skewSchur_transpose
    (fun k => (-1 : RatFunc ℚ) ^ (k + 1) * (RatFunc.X⁻¹ ^ k * shiftedPowerSum μ k)) ν ⊥
  rw [transpose_empty, skewSchur_bot, skewSchur_bot] at h2
  have h3 : specializePowerSum (fun k => RatFunc.X⁻¹ ^ k * shiftedPowerSum μ k) (schur ℚ ν) =
      jtDet (fun n => PowerSeries.coeff n (elementarySeries μ))
        fun i : Fin (ν.rowLen 0) => ν.transpose.rowLen i := by
    rw [← map_schur (specializePowerSum fun k => (-1 : RatFunc ℚ) ^ (k + 1) *
        (RatFunc.X⁻¹ ^ k * shiftedPowerSum μ k)).toRingHom (by
          rw [elementarySeries_eq, PowerSeries.coeff_zero_eq_constantCoeff_apply,
            constantCoeff_completeSeries])
      (fun m => by
        rw [elementarySeries_eq, coeff_completeSeries]
        exact MvPolynomial.aeval_X _ m) ν.transpose (ν.colLen_transpose 0).le]
    refine Eq.trans ?_ h2.symm
    refine congrArg (fun p => specializePowerSum p (schur ℚ ν)) (funext fun k => ?_)
    rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  simp only [YoungDiagram.rowLen_transpose] at h3
  rw [hopfLinkW, h1, h3, ← unknotW]
  ring

end TopologicalVertex
