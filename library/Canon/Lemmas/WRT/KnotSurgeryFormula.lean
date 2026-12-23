/-
The surgery formula for a knot with positive framing, in terms of the coloured brackets of the
surgery formula on a framed link diagram.
-/
import Canon.WRT.KnotSurgeryFormula
import Canon.Lemmas.WRT.KnotSurgeryTools

/-!
# The surgery formula for a knot and the coloured brackets

The sums `∑_n [n] Q_n(K)` of the surgery formula for a framed knot are coloured brackets of a
diagram of the knot: the colour `n` of the formula is the Chebyshev polynomial `e_(n-1)`, the
quantum integer `[n]` is `(-1)^(n-1) ⟨e_(n-1)⟩` and the number `Q_n` is `(-1)^(n-1)` times the
bracket of the framed knot coloured by `e_(n-1)`, all at `A = -exp(πi/(2r))`.

## Main results

* `WRT.surgeryQuantumInteger_succ`: `[n + 1] = (-1)^n ⟨e_n⟩`.
* `WRT.knotColoredJonesValue_succ`: `Q_(n+1)` as a power of the twist factor `μ_n` times the
  coloured Jones expression of colour `n + 1`.
* `WRT.sum_map_succ_eq_colouredSum`: the sum over the colours `n + 1`, `n ∈ t`, is the coloured
  bracket `WRT.colouredSum` with the colours `e_n`, `n ∈ t`.
* `WRT.knotSurgeryFormula_map_succ`, `WRT.su2SurgeryFormula_eq_div`,
  `WRT.so3SurgeryFormula_eq_div`: the quotient of the surgery formula as a quotient of coloured
  brackets.
* `WRT.su2SurgeryFormula_eq_diagramValue`: on a diagram of a knot with positive framing the
  `SU(2)` formula is the number `WRT.IsKirbyMelvinValue.diagramValue` of Kirby and Melvin.
-/

open Polynomial Finset Complex
open scoped Real

namespace WRT

/-- The quantum integer `[n + 1]` at `q = exp(2πi/r)`, `r ≥ 2`, is `(-1)^n` times the value
`⟨e_n⟩` of the Chebyshev polynomial `e_n` at the loop value `-A² - A⁻²`, `A = -exp(πi/(2r))`. -/
theorem surgeryQuantumInteger_succ {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    surgeryQuantumInteger r (n + 1) = (-1) ^ n *
      (Chebyshev.S ℂ n).eval (-((wittenRoot r ^ 2 : ℂˣ) : ℂ) - ((wittenRoot r ^ 2)⁻¹ : ℂˣ)) :=
  exp_pow_sub_div_eq_eval_S hr n

/-- The number `Q_(n+1)` of a diagram with one component and the framing `f` is the power of the
twist factor `μ_n` at `A = -exp(πi/(2r))` with the framing as exponent, times the coloured Jones
expression of colour `n + 1`. -/
theorem knotColoredJonesValue_succ (r : ℕ) (D : Diagram.PD) (o : D.Orientation)
    [Unique D.Component] (f : D.Component → ℤ) (n : ℕ) :
    knotColoredJonesValue r D o f (n + 1)
      = ((twistFactor (wittenRoot r) n ^ f default : ℂˣ) : ℂ)
        * LinkPoly.coloredJonesAt (wittenRoot r) D o (n + 1) := by
  unfold knotColoredJonesValue
  rw [LinkPoly.eval₂_coloredJones, Units.val_zpow_eq_zpow_val, coe_twistFactor_wittenRoot,
    Fintype.prod_unique]
  congr 1
  have e : f default * (((n + 1 : ℕ) : ℤ) ^ 2 - 1) = ((n * (n + 2) : ℕ) : ℤ) * f default := by
    push_cast
    ring
  rw [e, zpow_mul, zpow_natCast]

/-- The number `Q_1` is `1` on every framed diagram: the colour `1` is the trivial
representation. -/
theorem knotColoredJonesValue_one (r : ℕ) (D : Diagram.PD) (o : D.Orientation)
    (f : D.Component → ℤ) : knotColoredJonesValue r D o f 1 = 1 := by
  unfold knotColoredJonesValue
  have h : LinkPoly.coloredJonesAt (wittenRoot r) D o (0 + 1) = 1 := by
    rw [coloredJonesAt_succ]
    have h1 : LinkPoly.multiBracketAt (wittenRoot r) D (fun _ => Chebyshev.S ℂ ((0 : ℕ) : ℤ)) = 1 := by
      simp only [Nat.cast_zero, Chebyshev.S_zero]
      exact LinkPoly.sum_piFinset_prod_coeff_mul_bracketAt_cable_one _ D
    rw [h1]
    simp [twistFactor]
  rw [LinkPoly.eval₂_coloredJones, zero_add] at *
  rw [h]
  simp

/-- The sum of the surgery formula over the colours `n + 1`, `n ∈ t`, on a diagram with one
component and the framing `f`, is the bracket of the framed diagram coloured by
`∑_{n ∈ t} ⟨e_n⟩ e_n` at `A = -exp(πi/(2r))`. -/
theorem sum_map_succ_eq_colouredSum {r : ℕ} (hr : 2 ≤ r) (t : Finset ℕ) (D : Diagram.PD)
    (o : D.Orientation) (hc : Fintype.card D.Component = 1) (f : D.Component → ℤ) :
    ∑ n ∈ t.map ⟨Nat.succ, Nat.succ_injective⟩,
        surgeryQuantumInteger r n * knotColoredJonesValue r D o f n
      = colouredSum (wittenRoot r) t D o f := by
  obtain ⟨u⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 hc
  rw [colouredSum_eq_sum_coloredJonesAt, Finset.sum_map]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one, surgeryQuantumInteger_succ hr,
    knotColoredJonesValue_succ]
  ring

/-- The quotient of the surgery formula with the colours `n + 1`, `n ∈ t`, on a diagram with one
component and the framing `f`: the bracket of the framed diagram coloured by
`∑_{n ∈ t} ⟨e_n⟩ e_n` divided by the bracket of the unknot with framing `1` coloured in the same
way, at `A = -exp(πi/(2r))`. -/
theorem knotSurgeryFormula_map_succ {r : ℕ} (hr : 2 ≤ r) (t : Finset ℕ) (D : Diagram.PD)
    (o : D.Orientation) (hc : Fintype.card D.Component = 1) (f : D.Component → ℤ) :
    knotSurgeryFormula r (t.map ⟨Nat.succ, Nat.succ_injective⟩) D o f
      = colouredSum (wittenRoot r) t D o f / colouredStabilizer (wittenRoot r) t 1 := by
  unfold knotSurgeryFormula
  rw [sum_map_succ_eq_colouredSum hr t D o hc,
    sum_map_succ_eq_colouredSum hr t LinkPoly.roundCircle LinkPoly.roundCircleOrientation
      (card_component_of_numCrossings_eq_zero LinkPoly.roundCircle rfl),
    colouredSum_roundCircle, inv_mul_eq_div]

/-- The surgery formula for the quantum `SU(2)` invariant as a quotient of coloured brackets: on
a diagram with one component it is the bracket of the framed diagram coloured by the Kirby colour
`ω_r` divided by the bracket of the unknot with framing `1` coloured by `ω_r`. -/
theorem su2SurgeryFormula_eq_div {r : ℕ} (hr : 2 ≤ r) (D : Diagram.PD) (o : D.Orientation)
    (hc : Fintype.card D.Component = 1) (f : D.Component → ℤ) :
    su2SurgeryFormula r D o f
      = colouredSum (wittenRoot r) (range (r - 1)) D o f
        / colouredStabilizer (wittenRoot r) (range (r - 1)) 1 := by
  unfold su2SurgeryFormula
  rw [Ioo_zero_eq_map_succ, knotSurgeryFormula_map_succ hr _ D o hc]

/-- The surgery formula for the quantum `SO(3)` invariant as a quotient of coloured brackets: on
a diagram with one component it is the bracket of the framed diagram coloured by the even part
`∑_{n even} ⟨e_n⟩ e_n` of the Kirby colour `ω_r` divided by the bracket of the unknot with
framing `1` coloured in the same way. -/
theorem so3SurgeryFormula_eq_div {r : ℕ} (hr : 2 ≤ r) (D : Diagram.PD) (o : D.Orientation)
    (hc : Fintype.card D.Component = 1) (f : D.Component → ℤ) :
    so3SurgeryFormula r D o f
      = colouredSum (wittenRoot r) ((range (r - 1)).filter Even) D o f
        / colouredStabilizer (wittenRoot r) ((range (r - 1)).filter Even) 1 := by
  unfold so3SurgeryFormula
  rw [filter_odd_Ioo_zero_eq_map_succ, knotSurgeryFormula_map_succ hr _ D o hc]

/-- The surgery formula for the quantum `SU(2)` invariant on a diagram of a knot with a positive
framing is the number that the surgery formula of Kirby and Melvin gives on the framed
diagram. -/
theorem su2SurgeryFormula_eq_diagramValue {r : ℕ} (hr : 2 ≤ r) (D : Diagram.PD)
    (o : D.Orientation) (hc : Fintype.card D.Component = 1) {f : D.Component → ℤ}
    (hf : ∀ c, 0 < f c) :
    su2SurgeryFormula r D o f = IsKirbyMelvinValue.diagramValue r D o f := by
  rw [su2SurgeryFormula_eq_div hr D o hc]
  unfold IsKirbyMelvinValue.diagramValue
  rw [rank_framedLinkingMatrix_knot D o _ hc (fun c => (hf c).ne'), hc, Nat.sub_self, pow_zero,
    one_mul, diagramInvariant_knot_of_pos _ r D o _ hc hf (by omega)]

/-! ### The round circle -/

/-- The surgery formula for `SU(2)` on the round circle with the framing `p`: the quotient of the
values of the Kirby colour on the unknots with framing `p` and `1`. -/
theorem su2SurgeryFormula_roundCircle {r : ℕ} (hr : 2 ≤ r) (o : LinkPoly.roundCircle.Orientation)
    (p : ℤ) :
    su2SurgeryFormula r LinkPoly.roundCircle o (fun _ => p)
      = colouredStabilizer (wittenRoot r) (range (r - 1)) p
        / colouredStabilizer (wittenRoot r) (range (r - 1)) 1 := by
  rw [su2SurgeryFormula_eq_div hr _ o (card_component_of_numCrossings_eq_zero _ rfl),
    colouredSum_roundCircle]

/-- The surgery formula for `SO(3)` on the round circle with the framing `p`: the quotient of the
values of the even part of the Kirby colour on the unknots with framing `p` and `1`. -/
theorem so3SurgeryFormula_roundCircle {r : ℕ} (hr : 2 ≤ r) (o : LinkPoly.roundCircle.Orientation)
    (p : ℤ) :
    so3SurgeryFormula r LinkPoly.roundCircle o (fun _ => p)
      = colouredStabilizer (wittenRoot r) ((range (r - 1)).filter Even) p
        / colouredStabilizer (wittenRoot r) ((range (r - 1)).filter Even) 1 := by
  rw [so3SurgeryFormula_eq_div hr _ o (card_component_of_numCrossings_eq_zero _ rfl),
    colouredSum_roundCircle]

/-- The surgery formula for `SU(2)` gives `1` on the unknot with framing `1`, for `r ≥ 2`. -/
theorem su2SurgeryFormula_roundCircle_one {r : ℕ} (hr : 2 ≤ r)
    (o : LinkPoly.roundCircle.Orientation) :
    su2SurgeryFormula r LinkPoly.roundCircle o (fun _ => 1) = 1 := by
  rw [su2SurgeryFormula_roundCircle hr]
  exact div_self (colouredStabilizer_one_ne_zero _ hr (isPrimitiveRoot_neg_exp (by omega)))

/-- At `r = 3` the surgery formula for `SU(2)` gives `(1 + iᵖ) / (1 + i)` on the unknot with
framing `p`. -/
theorem su2SurgeryFormula_three_roundCircle (o : LinkPoly.roundCircle.Orientation) (p : ℤ) :
    su2SurgeryFormula 3 LinkPoly.roundCircle o (fun _ => p) = (1 + I ^ p) / (1 + I) := by
  have hA : IsPrimitiveRoot ((wittenRoot 3 : ℂˣ) : ℂ) 12 :=
    isPrimitiveRoot_neg_exp (r := 3) (by norm_num)
  have h3 : ((wittenRoot 3 : ℂˣ) : ℂ) ^ 3 = -I := neg_exp_pi_div_six_pow_three
  rw [su2SurgeryFormula_roundCircle (by norm_num), colouredStabilizer_three _ hA,
    colouredStabilizer_three _ hA, h3, neg_neg, zpow_one]

/-- At `r = 3` the surgery formula for `SO(3)` gives `1` on every framed diagram with one
component: the only colour is `n = 1`. -/
theorem so3SurgeryFormula_three (D : Diagram.PD) (o : D.Orientation)
    (hc : Fintype.card D.Component = 1) (f : D.Component → ℤ) : so3SurgeryFormula 3 D o f = 1 := by
  have h : (range (3 - 1)).filter Even = range 1 := by decide
  rw [so3SurgeryFormula_eq_div (by norm_num) D o hc, h, colouredSum_range_one,
    ← colouredSum_roundCircle _ _ LinkPoly.roundCircleOrientation, colouredSum_range_one,
    div_one]

/-! ### The reflection of the colours at an odd level -/

/-- The quantum integers `[r - 1 - i]` and `[i + 1]` at `q = exp(2πi/r)` are equal. -/
theorem surgeryQuantumInteger_reflect {r i : ℕ} (hi : i < r - 1) :
    surgeryQuantumInteger r (r - 2 - i + 1) = surgeryQuantumInteger r (i + 1) := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hxy : cexp (π * I / r) * cexp (-(π * I / r)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hxr : cexp (π * I / r) ^ r = -1 := by
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hr0, Complex.exp_pi_mul_I]
  have hyr : cexp (-(π * I / r)) ^ r = -1 := by
    rw [← Complex.exp_nat_mul, mul_neg, mul_div_cancel₀ _ hr0, Complex.exp_neg,
      Complex.exp_pi_mul_I]
    norm_num
  have e : r - 2 - i + 1 = r - (i + 1) := by omega
  have hx : cexp (π * I / r) ^ (r - (i + 1)) * cexp (π * I / r) ^ (i + 1)
      = cexp (π * I / r) ^ r := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hy : cexp (-(π * I / r)) ^ (r - (i + 1)) * cexp (-(π * I / r)) ^ (i + 1)
      = cexp (-(π * I / r)) ^ r := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have h1 : cexp (π * I / r) ^ (i + 1) * cexp (-(π * I / r)) ^ (i + 1) = 1 := by
    rw [← mul_pow, hxy, one_pow]
  have hx' : cexp (π * I / r) ^ (r - (i + 1)) = -cexp (-(π * I / r)) ^ (i + 1) := by
    linear_combination cexp (-(π * I / r)) ^ (i + 1) * hx
      + cexp (-(π * I / r)) ^ (i + 1) * hxr - cexp (π * I / r) ^ (r - (i + 1)) * h1
  have hy' : cexp (-(π * I / r)) ^ (r - (i + 1)) = -cexp (π * I / r) ^ (i + 1) := by
    linear_combination cexp (π * I / r) ^ (i + 1) * hy
      + cexp (π * I / r) ^ (i + 1) * hyr - cexp (-(π * I / r)) ^ (r - (i + 1)) * h1
  unfold surgeryQuantumInteger
  rw [e, hx', hy']
  ring

/-- At `A = -exp(πi/(2r))` with `r ≥ 3` odd, the value of the Kirby colour `ω_r` on the unknot
with framing `ε` is `1 + (-iʳ)^ε` times the value of its even part. -/
theorem colouredStabilizer_wittenRoot_eq_mul_even {r : ℕ} (hr : Odd r) (h3 : 3 ≤ r) (ε : ℤ) :
    colouredStabilizer (wittenRoot r) (range (r - 1)) ε
      = (1 + (-I ^ r) ^ ε)
        * colouredStabilizer (wittenRoot r) ((range (r - 1)).filter Even) ε := by
  rw [colouredStabilizer_eq_sum, colouredStabilizer_eq_sum, sum_range_eq_sum_even_add_reflect hr,
    mul_sum]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨hi1, hi2⟩ := mem_filter.1 hi
  rw [mem_range] at hi1
  have hS : ∀ n : ℕ, (Chebyshev.S ℂ n).eval
      (-((wittenRoot r ^ 2 : ℂˣ) : ℂ) - ((wittenRoot r ^ 2)⁻¹ : ℂˣ)) ^ 2
        = surgeryQuantumInteger r (n + 1) ^ 2 := by
    intro n
    rw [surgeryQuantumInteger_succ (by omega), mul_pow, ← pow_mul, mul_comm n 2, pow_mul,
      neg_one_sq, one_pow, one_mul]
  rw [hS, hS, surgeryQuantumInteger_reflect hi1, Units.val_zpow_eq_zpow_val,
    Units.val_zpow_eq_zpow_val, coe_twistFactor_wittenRoot_reflect hi1 hi2, mul_zpow]
  ring

/-- At `A = -exp(πi/(2r))` with `r ≥ 3` odd, the value of the even part of the Kirby colour on
the unknot with framing `1` is not zero. -/
theorem colouredStabilizer_wittenRoot_even_one_ne_zero {r : ℕ} (hr : Odd r) (h3 : 3 ≤ r) :
    colouredStabilizer (wittenRoot r) ((range (r - 1)).filter Even) 1 ≠ 0 := by
  intro h0
  have h := colouredStabilizer_wittenRoot_eq_mul_even hr h3 1
  rw [h0, mul_zero] at h
  exact colouredStabilizer_one_ne_zero _ (by omega) (isPrimitiveRoot_neg_exp (by omega)) h

/-- The surgery formula for `SO(3)` gives `1` on the unknot with framing `1`, for `r ≥ 3`
odd. -/
theorem so3SurgeryFormula_roundCircle_one {r : ℕ} (hr : Odd r) (h3 : 3 ≤ r)
    (o : LinkPoly.roundCircle.Orientation) :
    so3SurgeryFormula r LinkPoly.roundCircle o (fun _ => 1) = 1 := by
  rw [so3SurgeryFormula_roundCircle (by omega)]
  exact div_self (colouredStabilizer_wittenRoot_even_one_ne_zero hr h3)

/-- On the unknot with framing `p`, at an odd level `r ≥ 3`, the surgery formula for `SU(2)` is
`(1 + (-iʳ)ᵖ) / (1 - iʳ)` times the surgery formula for `SO(3)`. -/
theorem su2SurgeryFormula_roundCircle_eq_mul_so3 {r : ℕ} (hr : Odd r) (h3 : 3 ≤ r)
    (o : LinkPoly.roundCircle.Orientation) (p : ℤ) :
    su2SurgeryFormula r LinkPoly.roundCircle o (fun _ => p)
      = (1 + (-I ^ r) ^ p) / (1 + -I ^ r)
        * so3SurgeryFormula r LinkPoly.roundCircle o (fun _ => p) := by
  have h0 := colouredStabilizer_wittenRoot_even_one_ne_zero hr h3
  have h1 := one_add_neg_I_pow_ne_zero hr
  rw [su2SurgeryFormula_roundCircle (by omega), so3SurgeryFormula_roundCircle (by omega),
    colouredStabilizer_wittenRoot_eq_mul_even hr h3, colouredStabilizer_wittenRoot_eq_mul_even hr h3,
    zpow_one]
  field_simp


end WRT
