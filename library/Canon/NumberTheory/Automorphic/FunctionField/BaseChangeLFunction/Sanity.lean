import Canon.Lemmas.ComplementaryLemmas.Automorphic.OnePointLFunction
import Canon.NumberTheory.Automorphic.FunctionField.BaseChangeLFunction
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.PowerSeries.WellKnown

open PowerSeries

noncomputable section

namespace BaseChangeLFunctionSanity

open Filter Topology

/-- `[t¹] φ⁻¹ = -[t¹] φ` when `φ(0) = 1`. -/
lemma coeff_one_inv_of_constantCoeff (φ : PowerSeries ℂ) (h : constantCoeff φ = 1) :
    coeff 1 φ⁻¹ = -coeff 1 φ := by
  have e := congrArg (coeff 1) (PowerSeries.mul_inv_cancel φ (by simp [h]))
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ, coeff_one] at e
  simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_inv, h, inv_one, one_mul, mul_one, zero_add, one_ne_zero, if_false] at e
  linear_combination e

/-- The Euler product over a single point of degree `d`, coefficientwise. -/
lemma coeff_eulerProduct_unit (d N : ℕ) (P : Polynomial ℂ) :
    coeff N (eulerProduct (fun _ : Unit => d) fun _ => P) =
      if d ≤ N then coeff N ((Polynomial.expand ℂ d P : PowerSeries ℂ))⁻¹
      else if N = 0 then 1 else 0 := by
  rw [eulerProduct, coeff_mk]
  by_cases h : d ≤ N
  · rw [if_pos h, show {x : Unit | d ≤ N} = Set.univ by ext; simp [h], finprod_mem_univ,
      finprod_unique]
  · rw [if_neg h, show {x : Unit | d ≤ N} = ∅ by ext; simp [h], finprod_mem_empty, coeff_one]

/-- `[t¹] ∏_{c ∈ s} (1 - c t) = -∑ s`, with constant term `1`. -/
lemma coeff_prod_one_sub (s : Multiset ℂ) :
    ((s.map fun c => 1 - Polynomial.C c * Polynomial.X).prod).coeff 0 = 1 ∧
      ((s.map fun c => 1 - Polynomial.C c * Polynomial.X).prod).coeff 1 = -s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    refine ⟨by simp [Polynomial.mul_coeff_zero, ih.1], ?_⟩
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
    simp [ih.1, ih.2, Polynomial.coeff_one]

/-- `∑_{(α, β) ∈ s × t} α β = (∑ s)(∑ t)`. -/
lemma sum_map_mul_product (s t : Multiset ℂ) :
    ((s ×ˢ t).map fun p => p.1 * p.2).sum = s.sum * t.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp [ih, add_mul]
    rw [Multiset.sum_map_mul_left, Multiset.map_id']

/-- At one closed point of degree one, `[t¹] L(Γ¹, Γ², t) = (∑ Γ¹)(∑ Γ²)`. -/
lemma coeff_one_satakeLFunction_unit (s t : Multiset ℂ) :
    coeff 1 (satakeLFunction (fun _ : Unit => 1) (fun _ => s) (fun _ => t)) = s.sum * t.sum := by
  simp only [satakeLFunction]
  rw [coeff_eulerProduct_unit, if_pos le_rfl, Polynomial.expand_one]
  have hm : ((s ×ˢ t).map fun p => (1 : Polynomial ℂ) - Polynomial.C (p.1 * p.2) *
      Polynomial.X) = ((s ×ˢ t).map fun p => p.1 * p.2).map
        fun c => 1 - Polynomial.C c * Polynomial.X := by
    simp [Multiset.map_map]
  rw [hm, coeff_one_inv_of_constantCoeff _ (by
    rw [Polynomial.constantCoeff_coe, (coeff_prod_one_sub _).1]),
    Polynomial.coeff_coe, (coeff_prod_one_sub _).2, sum_map_mul_product, neg_neg]

/-- `(1 - t)⁻⁴ = ∑ₙ C(n + 3, 3) tⁿ`. -/
lemma inv_one_sub_X_pow_four :
    (((1 - Polynomial.X) ^ 4 : Polynomial ℂ) : PowerSeries ℂ)⁻¹ =
      mk fun n => ((n + 3).choose 3 : ℂ) := by
  have hc : (((1 - Polynomial.X) ^ 4 : Polynomial ℂ) : PowerSeries ℂ) = (1 - X) ^ 4 := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_pow, map_sub, map_one,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  have h := mk_one_pow_eq_mk_choose_add ℂ 3
  rw [show (3 + 1 : ℕ) = 4 from rfl] at h
  have h' : (mk fun n => ((n + 3).choose 3 : ℂ)) = (mk 1 : PowerSeries ℂ) ^ 4 := by
    rw [h]; ext n; simp [add_comm]
  rw [hc, PowerSeries.inv_eq_iff_mul_eq_one (by simp), h', ← mul_pow,
    mk_one_mul_one_sub_eq_one, one_pow]

/-- Characterisation: at one closed point of degree one, the `t`-coefficient of
`L(π_{F'}, t)` is `(α + α⁻¹)(1 + η)`, the sum of the traces of `π_x` and `π_x ⊗ η_x`. -/
theorem coeff_one_baseChangeLFunction_unit (a : ℂˣ) (e : ℤˣ) :
    coeff 1 (PowerSeries.baseChangeLFunction (fun _ : Unit => 1) (fun _ => a) (fun _ => e)) =
      ((a : ℂ) + ((a⁻¹ : ℂˣ) : ℂ)) * (1 + ((e : ℤ) : ℂ)) := by
  rw [PowerSeries.baseChangeLFunction, coeff_one_satakeLFunction_unit]
  simp [Multiset.insert_eq_cons]

/-- At a split point of degree one (`η_x = 1`) with `α_x = 2`, the `t`-coefficient is
`2 (2 + 1/2) = 5`. A definition that drops `α⁻¹` (the `PGL₂` condition) gives `8`. -/
theorem baseChangeLFunction_split_coeff_one :
    coeff 1 (PowerSeries.baseChangeLFunction (fun _ : Unit => 1)
      (fun _ => Units.mk0 (2 : ℂ) two_ne_zero) (fun _ => 1)) = 5 := by
  rw [coeff_one_baseChangeLFunction_unit]; norm_num

/-- Non-instance: at an inert point (`η_x = -1`) the `t`-coefficient vanishes, so
`L(π_{F'}, t)` is not `L(π, t)²`, whose coefficient is `2 (2 + 1/2) = 5`. -/
theorem baseChangeLFunction_inert_coeff_one :
    coeff 1 (PowerSeries.baseChangeLFunction (fun _ : Unit => 1)
      (fun _ => Units.mk0 (2 : ℂ) two_ne_zero) (fun _ => -1)) = 0 := by
  rw [coeff_one_baseChangeLFunction_unit]; norm_num

/-- Characterisation: for one split point of degree one with `α = 1`, the four Euler factors all
equal `(1 - t)⁻¹`, so `L(π_{F'}, t) = (1 - t)⁻⁴ = ∑ₙ C(n + 3, 3) tⁿ`. -/
theorem baseChangeLFunction_trivial_unit :
    PowerSeries.baseChangeLFunction (fun _ : Unit => 1) (fun _ => 1) (fun _ => 1) =
      mk fun n => ((n + 3).choose 3 : ℂ) := by
  have hP : ((({((1 : ℂˣ) : ℂ), (((1 : ℂˣ)⁻¹ : ℂˣ) : ℂ)} : Multiset ℂ) ×ˢ
      ({1, (((1 : ℤˣ) : ℤ) : ℂ)} : Multiset ℂ)).map fun p =>
        (1 : Polynomial ℂ) - Polynomial.C (p.1 * p.2) * Polynomial.X).prod =
      (1 - Polynomial.X) ^ 4 := by
    simp [Multiset.insert_eq_cons, Multiset.cons_product, Multiset.product_singleton]
    all_goals ring
  ext n
  rw [PowerSeries.baseChangeLFunction, satakeLFunction, coeff_eulerProduct_unit,
    Polynomial.expand_one, hP, inv_one_sub_X_pow_four]
  rcases n with _ | n <;> simp [coeff_mk]

/-- For `q = 2` and one split point of degree one with `α = 1`,
`L(π_{F'}, 1) = (1 - 2^{-1})^{-4} = 16`. Evaluating at `q^{s}` instead of `q^{-s}` gives a
divergent series and the junk value `0`. -/
theorem baseChangeLFunction_trivial_unit_at_one :
    FunctionField.baseChangeLFunction 2 (fun _ : Unit => 1) (fun _ => 1) (fun _ => 1) 1 = 16 := by
  have hr : ((2 : ℕ) : ℂ) ^ (-(1 : ℂ)) = 2⁻¹ := by rw [Complex.cpow_neg_one]; norm_num
  have hn : ‖(2⁻¹ : ℂ)‖ < 1 := by norm_num
  rw [FunctionField.baseChangeLFunction, baseChangeLFunction_trivial_unit, hr]
  simp only [coeff_mk]
  rw [(hasSum_choose_mul_geometric_of_norm_lt_one 3 hn).tsum_eq]
  norm_num

/-- With no closed points the Euler product is empty: `L(π_{F'}, t) = 1`. -/
theorem baseChangeLFunction_empty (deg : Empty → ℕ) (α : Empty → ℂˣ) (η : Empty → ℤˣ) :
    PowerSeries.baseChangeLFunction deg α η = 1 := by
  ext N
  rw [PowerSeries.baseChangeLFunction, satakeLFunction, eulerProduct, coeff_mk,
    show {x : Empty | deg x ≤ N} = ∅ from Set.eq_empty_of_isEmpty _, finprod_mem_empty]

/-- Degenerate: with no closed points, `L(π_{F'}, s) = 1` for every `q` and `s` (not the junk
value `0` of a divergent series). -/
theorem baseChangeLFunction_empty_apply (q : ℕ) (deg : Empty → ℕ) (α : Empty → ℂˣ)
    (η : Empty → ℤˣ) (s : ℂ) : FunctionField.baseChangeLFunction q deg α η s = 1 := by
  rw [FunctionField.baseChangeLFunction, baseChangeLFunction_empty,
    tsum_eq_single 0 (fun n hn => by simp [coeff_one, hn])]
  simp

/-- At one closed point of degree one, the `t`-coefficient of `L(π, Ad, t)` is `α² + 1 + α⁻²`, the
trace of the adjoint representation at `diag(α, α⁻¹)`. -/
theorem coeff_one_adjointLFunction_unit (a : ℂˣ) :
    coeff 1 (ComplementaryLemmas.adjointLFunction (fun _ : Unit => 1) fun _ => a) =
      (a : ℂ) ^ 2 + 1 + ((a⁻¹ : ℂˣ) : ℂ) ^ 2 := by
  rw [ComplementaryLemmas.adjointLFunction, coeff_one_satakeLFunction_unit]
  simp [Multiset.insert_eq_cons, add_assoc]

/-- For one point of degree one with `α = 1`, `L(π, Ad, t) = (1 - t)⁻³ = ∑ₙ C(n + 2, 2) tⁿ`. -/
theorem adjointLFunction_trivial_unit :
    ComplementaryLemmas.adjointLFunction (fun _ : Unit => 1) (fun _ => 1) =
      mk fun n => ((n + 2).choose 2 : ℂ) := by
  have h := ComplementaryLemmas.satakeLFunction_point (k := 3) (l := 1) (m := 2) rfl
  simp only [add_comm 2] at h
  rw [← h, ComplementaryLemmas.adjointLFunction]
  simp [Multiset.insert_eq_cons, Multiset.replicate_succ]

/-- For `q = 2` and one point of degree one with `α = 1`,
`L(π, Ad, 1) = (1 - 2⁻¹)⁻³ = 8`. -/
theorem adjointLValue_trivial_unit :
    ComplementaryLemmas.adjointLValue 2 (fun _ : Unit => 1) (fun _ => 1) = 8 := by
  refine Filter.Tendsto.limUnder_eq ?_
  have hev : ∀ᶠ s : ℝ in 𝓝[>] 1, (1 / (1 - ((2 : ℕ) : ℂ) ^ (-(s : ℂ))) ^ (2 + 1)) =
      ∑' n : ℕ, coeff n (ComplementaryLemmas.adjointLFunction (fun _ : Unit => 1) fun _ => 1) *
        (((2 : ℕ) : ℂ) ^ (-(s : ℂ))) ^ n := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    have hn : ‖((2 : ℕ) : ℂ) ^ (-(s : ℂ))‖ < 1 := by
      rw [Complex.norm_natCast_cpow_of_pos two_pos]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by simpa using by linarith)
    rw [adjointLFunction_trivial_unit]
    simp only [coeff_mk]
    exact (hasSum_choose_mul_geometric_of_norm_lt_one 2 hn).tsum_eq.symm
  have hc : Tendsto (fun s : ℝ => ((2 : ℕ) : ℂ) ^ (-(s : ℂ))) (𝓝 1) (𝓝 2⁻¹) :=
    (Complex.continuous_ofReal.neg.const_cpow (.inl (by norm_num))).tendsto' 1 _ (by
      rw [Pi.neg_apply, Complex.ofReal_one, Complex.cpow_neg_one]
      norm_num)
  have hlim := tendsto_const_nhds (x := (1 : ℂ)) |>.div
    ((tendsto_const_nhds (x := (1 : ℂ)) |>.sub hc).pow (2 + 1)) (by norm_num)
  rw [show (1 / (1 - 2⁻¹) ^ (2 + 1) : ℂ) = 8 by norm_num] at hlim
  exact (tendsto_nhdsWithin_of_tendsto_nhds hlim).congr' hev

/-- With no closed points, `L(π, Ad, 1) = 1`. -/
theorem adjointLValue_empty (q : ℕ) (deg : Empty → ℕ) (α : Empty → ℂˣ) :
    ComplementaryLemmas.adjointLValue q deg α = 1 := by
  have h : ComplementaryLemmas.adjointLFunction deg α = 1 := by
    ext N
    rw [ComplementaryLemmas.adjointLFunction, satakeLFunction, eulerProduct, coeff_mk,
      show {x : Empty | deg x ≤ N} = ∅ from Set.eq_empty_of_isEmpty _, finprod_mem_empty]
  refine Filter.Tendsto.limUnder_eq (tendsto_const_nhds.congr fun s => ?_)
  rw [h, tsum_eq_single 0 (fun n hn => by simp [coeff_one, hn])]
  simp

/-- For `q = 2`, genus `g = 2` and one split point of degree one with `α = 1`,
`𝓛(π_{F'}, 1) = 2^{4(2-1)(1-1/2)} · 16 / 8 = 8`. The factor `ε^{-1}` in place of `ε^{-1/2}` gives
`32`, `ε^{1/2}` gives `1/2`, and without the adjoint L-value `8` it is `64`. -/
theorem normalizedBaseChangeLFunction_trivial_unit_at_one :
    FunctionField.normalizedBaseChangeLFunction 2 2 (fun _ : Unit => 1) (fun _ => 1)
      (fun _ => 1) 1 = 8 := by
  rw [FunctionField.normalizedBaseChangeLFunction, baseChangeLFunction_trivial_unit_at_one,
    adjointLValue_trivial_unit]
  have he : (4 * (((2 : ℕ) : ℂ) - 1) * (1 - 1 / 2) : ℂ) = ((2 : ℕ) : ℂ) := by norm_num
  rw [he, Complex.cpow_natCast]
  norm_num

/-- Degenerate: with no closed points the central value is `𝓛(π_{F'}, 1/2) = 1` for every `q`
and `g`, since the normalising factor is `1` at the centre. -/
theorem normalizedBaseChangeLFunction_empty_center (q g : ℕ) (deg : Empty → ℕ)
    (α : Empty → ℂˣ) (η : Empty → ℤˣ) :
    FunctionField.normalizedBaseChangeLFunction q g deg α η (1 / 2) = 1 := by
  rw [FunctionField.normalizedBaseChangeLFunction, baseChangeLFunction_empty_apply,
    adjointLValue_empty]
  simp

/-- Degenerate: `r = 0` is the central value, `𝓛^{(0)}(π_{F'}, 1/2) = 1` with no closed points. -/
theorem baseChangeLFunctionCentralDeriv_empty_zero (q g : ℕ) (deg : Empty → ℕ)
    (α : Empty → ℂˣ) (η : Empty → ℤˣ) :
    FunctionField.baseChangeLFunctionCentralDeriv q g deg α η 0 = 1 := by
  rw [FunctionField.baseChangeLFunctionCentralDeriv, iteratedDeriv_zero,
    normalizedBaseChangeLFunction_empty_center]

/-- With no closed points, `q = 3` and `g = 2`, `𝓛(s) = 3^{4(s-1/2)}`, so
`𝓛'(π_{F'}, 1/2) = 4 log 3`. The derivative at `s = 1` would be `36 log 3`, and `ε^{-1}` in
place of `ε^{-1/2}` would give `8 log 3`. -/
theorem baseChangeLFunctionCentralDeriv_empty_one (deg : Empty → ℕ) (α : Empty → ℂˣ)
    (η : Empty → ℤˣ) :
    FunctionField.baseChangeLFunctionCentralDeriv 3 2 deg α η 1 = 4 * Complex.log 3 := by
  have hf : FunctionField.normalizedBaseChangeLFunction 3 2 deg α η =
      fun s => ((3 : ℕ) : ℂ) ^ (4 * (((2 : ℕ) : ℂ) - 1) * (s - 1 / 2)) := by
    funext s
    rw [FunctionField.normalizedBaseChangeLFunction, baseChangeLFunction_empty_apply, mul_one,
      adjointLValue_empty, div_one]
  have hd : HasDerivAt (fun s : ℂ => ((3 : ℕ) : ℂ) ^ (4 * (((2 : ℕ) : ℂ) - 1) * (s - 1 / 2)))
      (((3 : ℕ) : ℂ) ^ (4 * (((2 : ℕ) : ℂ) - 1) * (1 / 2 - 1 / 2)) * Complex.log ((3 : ℕ) : ℂ) *
        (4 * (((2 : ℕ) : ℂ) - 1) * 1)) (1 / 2) :=
    (((hasDerivAt_id' (1 / 2 : ℂ)).sub_const (1 / 2)).const_mul
      (4 * (((2 : ℕ) : ℂ) - 1))).const_cpow (Or.inl (by norm_num))
  rw [FunctionField.baseChangeLFunctionCentralDeriv, iteratedDeriv_one, hf, hd.deriv]
  norm_num
  all_goals ring

/-- If `L(π_{F'}, s)` satisfies the functional equation with `ε(π_{F'}, s) = q^{-8(g-1)(s-1/2)}`,
then `𝓛(π_{F'}, s)` is invariant under `s ↦ 1 - s`. -/
theorem normalizedBaseChangeLFunction_one_sub {ι : Type*} {q g : ℕ} (hq : q ≠ 0) {deg : ι → ℕ}
    {α : ι → ℂˣ} {η : ι → ℤˣ} {s : ℂ}
    (h : FunctionField.baseChangeLFunction q deg α η s =
      (q : ℂ) ^ (-8 * ((g : ℂ) - 1) * (s - 1 / 2)) *
        FunctionField.baseChangeLFunction q deg α η (1 - s)) :
    FunctionField.normalizedBaseChangeLFunction q g deg α η (1 - s) =
      FunctionField.normalizedBaseChangeLFunction q g deg α η s := by
  have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq
  rw [FunctionField.normalizedBaseChangeLFunction, FunctionField.normalizedBaseChangeLFunction, h,
    ← mul_assoc, ← Complex.cpow_add _ _ hq']
  congr 3
  ring

end BaseChangeLFunctionSanity
