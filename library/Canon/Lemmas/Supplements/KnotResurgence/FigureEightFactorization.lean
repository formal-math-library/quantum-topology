/-
Series through which the values of the state integral of the figure-eight knot factorise.
-/
import Canon.Lemmas.Supplements.KnotResurgence.FigureEightIntegral
import Canon.Lemmas.Supplements.KnotResurgence.FigureEightRecursion
import Canon.Lemmas.Supplements.KnotResurgence.FigureEightValue
import Canon.Lemmas.Supplements.KnotResurgence.Nome
import Canon.Lemmas.FurtherTheorems.StateIntegral.FundamentalMatrix

/-!
# Factorisations of the state integral of the figure-eight knot

The values of the state integral of the figure-eight knot are bilinear in the values of the q-series
`G⁰` and `G¹` at `q = exp (2 π i b²)` and at `q̃ = exp (-2 π i / b²)`.  There are other pairs of
q-series with this property.

## Main results

* `Supplements.FigureEight.factorizes_descendant`
-/

noncomputable section

open Complex

open scoped Real

namespace Supplements.FigureEight

open FurtherTheorems.StateIntegral (im_neg_inv_pos)

open FurtherTheorems.StateIntegral.FigureEight (seriesOne_recursion seriesZero_recursion)

open FigureEightDescendant (gOne gZero)

/-- The series `G⁰` and `G¹` solve the equation of Garoufalidis, Gu and Mariño. -/
theorem descendant_recursion (i : Fin 2) (k : ℤ) : descendant i (k + 1) -
    (2 - (HahnSeries.single 1 1 : LaurentSeries ℚ) ^ k) * descendant i k +
      descendant i (k - 1) = 0 := by
  refine extend_injective ?_
  simp only [← RatFunc.single_zpow, map_add, map_sub, map_mul, map_ofNat, map_zero, extend_single]
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simpa only [extend_descendant_zero] using seriesZero_recursion k
  · simpa only [extend_descendant_one] using seriesOne_recursion k

/-- The Casoratian of `G⁰` and `G¹`. -/
theorem descendant_casoratian (k : ℤ) : descendant 0 k * descendant 1 (k + 1) -
    descendant 0 (k + 1) * descendant 1 k = 2 := by
  refine extend_injective ?_
  have := FurtherTheorems.StateIntegral.FigureEight.det_fundamentalMatrix k
  rw [FurtherTheorems.StateIntegral.FigureEight.fundamentalMatrix, Matrix.det_fin_two_of] at this
  simp only [map_sub, map_mul, map_ofNat, extend_descendant_zero, extend_descendant_one]
  linear_combination this

/-- The solutions of the equation of Garoufalidis, Gu and Mariño. -/
def solutions {K : Type*} [Field K] (q : K) : Submodule K (ℤ → K) where
  carrier := {y | ∀ k, y (k + 1) - (2 - q ^ k) * y k + y (k - 1) = 0}
  add_mem' {y z} hy hz k := by
    simp only [Pi.add_apply]
    linear_combination hy k + hz k
  zero_mem' k := by simp
  smul_mem' a y hy k := by
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination a * hy k

/-- **Two solutions are a basis** if their values at two consecutive integers are independent. -/
theorem linearIndependent_and_span_eq {K : Type*} [Field K] {q : K} {y : Fin 2 → ℤ → K}
    (hy : ∀ i, y i ∈ solutions q) (h : y 0 0 * y 1 1 - y 0 1 * y 1 0 ≠ 0) :
    LinearIndependent K y ∧ Submodule.span K (Set.range y) = solutions q := by
  refine ⟨Fintype.linearIndependent_iff.2 fun g hg => ?_, le_antisymm (Submodule.span_le.2 ?_)
    fun z hz => (Submodule.mem_span_range_iff_exists_fun _).2 ?_⟩
  · rw [Fin.sum_univ_two] at hg
    have e (k : ℤ) : g 0 * y 0 k + g 1 * y 1 k = 0 := congrFun hg k
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> refine (mul_eq_zero.1 ?_).resolve_right h
    · linear_combination y 1 1 * e 0 - y 1 0 * e 1
    · linear_combination y 0 0 * e 1 - y 0 1 * e 0
  · rintro _ ⟨i, rfl⟩
    exact hy i
  · set c := y 0 0 * y 1 1 - y 0 1 * y 1 0 with hc
    refine ⟨![(z 0 * y 1 1 - z 1 * y 1 0) / c, (z 1 * y 0 0 - z 0 * y 0 1) / c],
      funext (eq_of_recursion (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hy i)) hz
        ?_ ?_)⟩
    all_goals
      simp [Fin.sum_univ_two]
      field_simp
      rw [hc]
      ring

/-- **The series `G⁰` and `G¹` are a basis** of the solutions at `q`. -/
theorem basis_descendant : LinearIndependent (LaurentSeries ℚ) descendant ∧
    Submodule.span (LaurentSeries ℚ) (Set.range descendant) =
      solutions (HahnSeries.single 1 1 : LaurentSeries ℚ) := by
  refine linearIndependent_and_span_eq descendant_recursion ?_
  have := descendant_casoratian 0
  rw [zero_add] at this
  rw [this, ← map_ofNat (algebraMap ℚ (LaurentSeries ℚ)), map_ne_zero]
  exact two_ne_zero

/-- At the negative parameters they are a basis of the solutions at `q⁻¹`. -/
theorem basis_descendant_neg :
    LinearIndependent (LaurentSeries ℚ) (fun i k => descendant i (-k)) ∧
      Submodule.span (LaurentSeries ℚ) (Set.range fun i k => descendant i (-k)) =
        solutions (HahnSeries.single 1 1 : LaurentSeries ℚ)⁻¹ := by
  refine linearIndependent_and_span_eq (fun i k => ?_) fun h => ?_
  · have := descendant_recursion i (-k)
    simp only [inv_zpow', neg_add, neg_sub', sub_neg_eq_add, ← sub_eq_add_neg] at this ⊢
    linear_combination this
  · have := descendant_casoratian (-1)
    rw [neg_add_cancel] at this
    rw [neg_zero] at h
    refine two_ne_zero (α := ℚ) ((map_eq_zero (algebraMap ℚ (LaurentSeries ℚ))).1 ?_)
    rw [map_ofNat]
    linear_combination -h - this

/-- The values of `G⁰` and `G¹`. -/
def value (i : Fin 2) (q : ℂ) (k : ℤ) : ℂ := ![gZero q k, gOne q k] i

/-- The values of the series with rational coefficients. -/
theorem hasLaurentValue_descendant (i : Fin 2) (k : ℤ) :
    HasLaurentValue (extend (descendant i k)) (value i · k) := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [extend_descendant_zero]
    exact hasLaurentValue_seriesZero k
  · rw [extend_descendant_one]
    exact hasLaurentValue_seriesOne k

/-- The value of a Laurent series times a fractional power of `q = exp z`. -/
theorem hasSum_mul_exp {x : LaurentSeries ℚ} {f : ℂ → ℂ} (hx : HasLaurentValue (extend x) f) {z : ℂ}
    (hz : z.re < 0) (r : ℂ) :
    HasSum (fun n : ℤ => (x.coeff n : ℂ) * exp (z * (n + r))) (exp (z * r) * f (exp z)) := by
  refine ((hx (exp z) (exp_ne_zero z) (by rwa [norm_exp, Real.exp_lt_one_iff])).mul_left
    (exp (z * r))).congr_fun fun n => ?_
  rw [coeff_extend, mul_left_comm, ← exp_int_mul, ← exp_add]
  ring_nf

/-- The values of the state integral of the figure-eight knot are the sums of the
`aᵢⱼ b^(nᵢ + n'ⱼ) q^xᵢ Vᵢ(k; q) q̃^(-yⱼ) V'ⱼ(-k'; q̃)`. -/
def Factorizes {r : ℕ} (V V' : Fin r → ℤ → LaurentSeries ℚ) (a : Matrix (Fin r) (Fin r) ℂ)
    (n n' : Fin r → ℤ) (x y : Fin r → ℚ) : Prop :=
  ∀ b : ℂ, 0 < b.re → 0 < (b ^ 2).im → ∀ k k' : ℤ, ∃ w w' : Fin r → ℂ,
    (∀ i, HasSum (fun m : ℤ => (V i k).coeff m * exp (2 * π * I * b ^ 2 * (m + x i))) (w i)) ∧
    (∀ j, HasSum (fun m : ℤ => (V' j (-k')).coeff m * exp (-(2 * π * I) / b ^ 2 * (m - y j)))
      (w' j)) ∧
    pairValue b k k' = ∑ i, ∑ j, a i j * b ^ (n i + n' j) * w i * w' j

/-- The arguments of the exponential functions. -/
theorem re_neg {b : ℂ} (hb : 0 < (b ^ 2).im) :
    (2 * π * I * b ^ 2).re < 0 ∧ (-(2 * π * I) / b ^ 2).re < 0 := by
  have h {z : ℂ} (hz : 0 < z.im) : (2 * π * I * z).re < 0 := by
    have := mul_pos (mul_pos two_pos Real.pi_pos) hz
    simpa using this
  refine ⟨h hb, ?_⟩
  have := h (im_neg_inv_pos hb)
  rwa [mul_neg, ← div_eq_mul_inv, ← neg_div] at this

/-- **The state integral factorises through `G⁰` and `G¹`.** -/
theorem factorizes_descendant : Factorizes descendant (fun i k => descendant i (-k))
    !![0, exp (-(π * I / 4)) / 2; -(exp (-(π * I / 4)) / 2), 0] ![-1, 1] 0 (fun _ => -1 / 8)
      fun _ => -1 / 8 := by
  intro b _ hb k k'
  refine ⟨fun i => _, fun j => exp (-(2 * π * I) / b ^ 2 * -((-1 / 8 : ℚ) : ℂ)) *
    value j (exp (-(2 * π * I) / b ^ 2)) k',
    fun i => hasSum_mul_exp (hasLaurentValue_descendant i k) (re_neg hb).1 _, fun j => ?_, ?_⟩
  · simpa only [neg_neg, sub_eq_add_neg] using
      hasSum_mul_exp (hasLaurentValue_descendant j k') (re_neg hb).2 _
  · have hp : exp (-(π * I * (b ^ 2 + (b ^ 2)⁻¹ + 1) / 4)) = exp (-(π * I / 4)) *
        exp (2 * π * I * b ^ 2 * (-1 / 8)) * exp (-(-(2 * π * I) / b ^ 2 * (-1 / 8))) := by
      rw [← exp_add, ← exp_add]
      ring_nf
    rw [pairValue, hp]
    simp [Fin.sum_univ_two, value]
    ring

/-- Constant multiples of the first series. -/
theorem Factorizes.C_smul {r : ℕ} {V V' : Fin r → ℤ → LaurentSeries ℚ}
    {a : Matrix (Fin r) (Fin r) ℂ} {n n' : Fin r → ℤ} {x y : Fin r → ℚ}
    (h : Factorizes V V' a n n' x y)
    {s : Fin r → ℚ} (hs : ∀ i, s i ≠ 0) :
    Factorizes (fun i => (HahnSeries.C (s i) : LaurentSeries ℚ) • V i) V'
      (.of fun i j => (s i : ℂ)⁻¹ * a i j) n n' x y := by
  intro b hb hb' k k'
  obtain ⟨w, w', h₁, h₂, h₃⟩ := h b hb hb' k k'
  refine ⟨fun i => s i * w i, w', fun i => ((h₁ i).mul_left (s i : ℂ)).congr_fun fun m => ?_, h₂,
    ?_⟩
  · simp only [Pi.smul_apply]
    rw [smul_eq_mul, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, Rat.cast_mul,
      mul_assoc]
  · rw [h₃]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have : (s i : ℂ) ≠ 0 := Rat.cast_ne_zero.2 (hs i)
    rw [Matrix.of_apply]
    field_simp

end Supplements.FigureEight

end
