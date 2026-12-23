/-
The highest l-weight of a simple module: monodromy of a quotient of shifted polynomials.
-/
import Canon.Lemmas.QuantumGroup.GTL.CartanRelations
import Canon.Lemmas.QuantumGroup.GTL.Kernel
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The monodromy of `D (u + h) / D u`

For a monic polynomial `D` with roots `a` the monodromy of `D (u + h) / D u` at `z = exp (2πiu)` is
the product of the `(q² z - α) / (q (z - α))`, `q = exp (πih)`, `α = exp (2πia)`. So its expansions
at `z = ∞` and `z = 0` satisfy the equations of a highest l-weight for `∏ (1 - α q⁻¹ X)`.

## Main results

* `QuantumGroup.GTL.tendsto_window_ratio`
* `QuantumGroup.GTL.highestWeight_equations`
-/

noncomputable section

open Filter Topology Finset Polynomial
open scoped Real

namespace QuantumGroup.GTL

/-- The windows of a translate are translated windows. -/
theorem window_translate (ξ : ℂ → ℂ) (c : ℂ) (N : ℕ) (u : ℂ) :
    window (fun t => ξ (t + c)) N u = window ξ N (u + c) :=
  prod_congr rfl fun k _ => by rw [add_right_comm]

/-- The windows of a quotient of shifted linear factors tend to the product over the factors. -/
theorem tendsto_window_linearFactors (h : ℂ) (S : Multiset ℂ) {u : ℂ} (hu : u ∈ perSet S.toFinset) :
    Tendsto (fun N => window (fun t => (S.map fun a => (t + h - a) / (t - a)).prod) N u) atTop
      (𝓝 (S.map fun a => (cycExp (h / 2) ^ 2 * cycExp u - cycExp a) /
        (cycExp (h / 2) * (cycExp u - cycExp a))).prod) := by
  induction S using Multiset.induction with
  | empty => simp [window]
  | cons a S ih =>
    have hS : u ∈ perSet S.toFinset := fun p hp n => hu p (by simp_all) n
    have hu' : u + (h / 2 - a) ∈ perSet {h / 2} := fun p hp n he => by
      obtain rfl := mem_singleton.1 hp
      exact hu a (by simp) n (by linear_combination he)
    have e : ∀ t : ℂ, (t + h - a) / (t - a) = mobius (h / 2) (t + (h / 2 - a)) := fun t => by
      rw [mobius]
      congr 1 <;> ring
    have hm := (isRegular_mobius (h / 2)).tendsto_monodromy hu'
    rw [monodromy_mobius _ hu'] at hm
    have hval : (cycExp (h / 2) * cycExp (u + (h / 2 - a)) - 1) /
        (cycExp (u + (h / 2 - a)) - cycExp (h / 2)) =
          (cycExp (h / 2) ^ 2 * cycExp u - cycExp a) /
            (cycExp (h / 2) * (cycExp u - cycExp a)) := by
      have ha := cycExp_ne_zero a
      have hz : cycExp u - cycExp a ≠ 0 := fun hz => by
        have : cycExp (u - a) = 1 := by
          rw [sub_eq_add_neg, cycExp_add, cycExp_neg, sub_eq_zero.1 hz, mul_inv_cancel₀ ha]
        obtain ⟨n, hn⟩ := cycExp_eq_one_iff.1 this
        exact hu a (by simp) n (by linear_combination hn)
      have hq := cycExp_ne_zero (h / 2)
      rw [cycExp_add, sub_eq_add_neg (h / 2), cycExp_add, cycExp_neg]
      field_simp
    rw [hval] at hm
    simp only [Multiset.map_cons, Multiset.prod_cons]
    refine (hm.mul (ih hS)).congr fun N => ?_
    rw [← window_translate]
    simp only [window, e, prod_mul_distrib]

variable {D : ℂ[X]} {h : ℂ} {ξ : ℂ → ℂ}

/-- The windows of `D (u + h) / D u` tend to the product over the roots. -/
theorem tendsto_window_ratio (hD : D.Monic)
    (hξ : ∀ t, D.eval t ≠ 0 → ξ t = D.eval (t + h) / D.eval t) {u : ℂ}
    (hu : u ∈ perSet D.roots.toFinset) :
    Tendsto (fun N => window ξ N u) atTop
      (𝓝 (D.roots.map fun a => (cycExp (h / 2) ^ 2 * cycExp u - cycExp a) /
        (cycExp (h / 2) * (cycExp u - cycExp a))).prod) := by
  refine (tendsto_window_linearFactors h D.roots hu).congr fun N => prod_congr rfl fun k _ => ?_
  have hev : ∀ x : ℂ, D.eval x = (D.roots.map fun a => x - a).prod := fun x => by
    conv_lhs => rw [(IsAlgClosed.splits D).eq_prod_roots_of_monic hD]
    simp [eval_multiset_prod, Multiset.map_map]
  have hne : D.eval (u + ((k : ℂ) - N)) ≠ 0 := fun h0 =>
    hu _ (Multiset.mem_toFinset.2 ((mem_roots hD.ne_zero).2 h0)) ((N : ℤ) - k) (by
      push_cast
      ring)
  rw [hξ _ hne, hev, hev]
  exact Multiset.prod_map_div

/-- A series times a polynomial, as a series. -/
theorem hasSum_mul_polynomial {c : ℕ → ℂ} {w s : ℂ} (hs : HasSum (fun n => w ^ n * c n) s)
    (A : ℂ[X]) : HasSum (fun n => w ^ n * PowerSeries.coeff n
      (PowerSeries.mk c * (A : PowerSeries ℂ))) (s * A.eval w) := by
  induction A using Polynomial.induction_on with
  | C a =>
    rw [eval_C]
    refine (hs.mul_right a).congr_fun fun n => ?_
    rw [coe_C, PowerSeries.coeff_mul_C, PowerSeries.coeff_mk]
    ring
  | add p r hp hr =>
    rw [eval_add, mul_add]
    refine (hp.add hr).congr_fun fun n => ?_
    rw [Polynomial.coe_add, mul_add, map_add, mul_add]
  | monomial m a hm =>
    rw [pow_succ, ← mul_assoc, eval_mul, eval_X, ← mul_assoc, ← hasSum_nat_add_iff' 1,
      Polynomial.coe_mul, Polynomial.coe_X, ← mul_assoc]
    simp only [sum_range_one, PowerSeries.coeff_zero_mul_X, mul_zero, sub_zero]
    refine (hm.mul_right w).congr_fun fun n => ?_
    rw [PowerSeries.coeff_succ_mul_X, pow_succ]
    ring

/-- An identity of a series with polynomials near the origin is one of power series. -/
theorem mk_mul_eq_of_hasSum {c : ℕ → ℂ} {A B : ℂ[X]} (h : ∀ᶠ w in 𝓝[≠] (0 : ℂ),
    ∃ s, HasSum (fun n => w ^ n * c n) s ∧ s * A.eval w = B.eval w) :
    PowerSeries.mk c * (A : PowerSeries ℂ) = (B : PowerSeries ℂ) := by
  refine PowerSeries.ext fun n => sub_eq_zero.1 (coeff_eq_zero_of_hasSum
    (c := fun n => PowerSeries.coeff n (PowerSeries.mk c * (A : PowerSeries ℂ)) -
      PowerSeries.coeff n (B : PowerSeries ℂ)) ?_ n)
  filter_upwards [h] with w ⟨s, hs, he⟩
  have h1 : HasSum (fun n => w ^ n * if n = 0 then (1 : ℂ) else 0) 1 :=
    (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun n => by by_cases hn : n = 0 <;> simp [hn]
  have hB := hasSum_mul_polynomial h1 B
  rw [show PowerSeries.mk (fun n => if n = 0 then (1 : ℂ) else 0) = 1 from
    PowerSeries.ext fun n => by simp [PowerSeries.coeff_one], one_mul] at hB
  have := (hasSum_mul_polynomial hs A).sub hB
  rw [he] at this
  simpa [mul_sub] using this

/-- The reverse of a product of factors `1 - c X` with `c` not zero. -/
theorem reverse_prod_linear (S : Multiset ℂ) {c : ℂ → ℂ} (hc : ∀ a, c a ≠ 0) :
    (S.map fun a => 1 - C (c a) * X).prod.reverse = (S.map fun a => X - C (c a)).prod := by
  induction S using Multiset.induction with
  | empty => simp [reverse]
  | cons a S ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain, ih]
    congr 1
    have hdeg : (1 - C (c a) * X).natDegree = 1 := by
      rw [show 1 - C (c a) * X = C (-c a) * X + C 1 by rw [map_neg, map_one]; ring,
        natDegree_linear (neg_ne_zero.2 (hc a))]
    rw [reverse, hdeg, reflect_sub, reflect_one, pow_one,
      show C (c a) * X = C (c a) * X ^ 1 by rw [pow_one], reflect_C_mul_X_pow, revAt_le le_rfl,
      Nat.sub_self, pow_zero, mul_one]

/-- The polynomial of the roots at a multiple of the variable. -/
theorem drinfeld_comp (S : Multiset ℂ) (q r : ℂ) :
    ((S.map fun a => 1 - C (cycExp a / q) * X).prod).comp (C r * X) =
      (S.map fun a => 1 - C (cycExp a / q * r) * X).prod := by
  rw [multiset_prod_comp, Multiset.map_map]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun a _ => ?_)
  simp only [Function.comp_apply, sub_comp, one_comp, mul_comp, C_comp, X_comp, map_mul]
  ring

/-- The degree of the polynomial of the roots. -/
theorem natDegree_drinfeld (S : Multiset ℂ) {q : ℂ} (hq : q ≠ 0) :
    (S.map fun a => 1 - C (cycExp a / q) * X).prod.natDegree = S.card := by
  induction S using Multiset.induction with
  | empty => simp
  | cons a S ih =>
    have hne : ∀ b, (1 - C (cycExp b / q) * X : ℂ[X]) ≠ 0 := fun b hb => by
      simpa using congrArg (Polynomial.eval 0) hb
    rw [Multiset.map_cons, Multiset.prod_cons, natDegree_mul (hne a)
      (Multiset.prod_ne_zero (by simpa using fun b _ => hne b)), ih, Multiset.card_cons,
      show 1 - C (cycExp a / q) * X = C (-(cycExp a / q)) * X + C 1 by rw [map_neg, map_one]; ring,
      natDegree_linear (neg_ne_zero.2 (div_ne_zero (cycExp_ne_zero a) hq)), add_comm]

/-- **The equations of the highest l-weight.** Series that expand the monodromy of
`D (u + h) / D u` far down and far up satisfy the equations of the polynomial
`∏ (1 - α q⁻¹ X)`. -/
theorem highestWeight_equations {q : ℂ} (hq : q = cycExp (h / 2)) {R : ℝ} (Ψ Ψ' : ℕ → ℂ)
    (S : Multiset ℂ)
    (hdown : ∀ u : ℂ, u.im < -R → HasSum (fun n => (cycExp u)⁻¹ ^ n * Ψ n)
      (S.map fun a => (q ^ 2 * cycExp u - cycExp a) / (q * (cycExp u - cycExp a))).prod)
    (hup : ∀ u : ℂ, R < u.im → HasSum (fun n => cycExp u ^ n * Ψ' n)
      (S.map fun a => (q ^ 2 * cycExp u - cycExp a) / (q * (cycExp u - cycExp a))).prod) :
    let P : ℂ[X] := (S.map fun a => 1 - C (cycExp a / q) * X).prod
    P.coeff 0 = 1 ∧
      PowerSeries.mk Ψ * ((P.comp (C q * X) : ℂ[X]) : PowerSeries ℂ) =
        ((C (q ^ P.natDegree) * P.comp (C q⁻¹ * X) : ℂ[X]) : PowerSeries ℂ) ∧
      PowerSeries.mk Ψ' * (((P.comp (C q * X)).reverse : ℂ[X]) : PowerSeries ℂ) =
        ((C (q ^ P.natDegree) * (P.comp (C q⁻¹ * X)).reverse : ℂ[X]) : PowerSeries ℂ) := by
  intro P
  have hq0 : q ≠ 0 := hq ▸ cycExp_ne_zero _
  set T := max R (∑ a ∈ S.toFinset, |a.im|)
  have hsep : ∀ u : ℂ, T < |u.im| → ∀ a ∈ S, cycExp u - cycExp a ≠ 0 := fun u hu a ha h0 => by
    have : cycExp (u - a) = 1 := by
      rw [sub_eq_add_neg, cycExp_add, cycExp_neg, sub_eq_zero.1 h0,
        mul_inv_cancel₀ (cycExp_ne_zero a)]
    obtain ⟨n, hn⟩ := cycExp_eq_one_iff.1 this
    have him : u.im = a.im := by
      have := congrArg Complex.im hn
      simpa [sub_eq_zero] using this
    have := single_le_sum (f := fun b : ℂ => |b.im|) (fun b _ => abs_nonneg _)
      (Multiset.mem_toFinset.2 ha)
    rw [him] at hu
    linarith [le_max_right R (∑ b ∈ S.toFinset, |b.im|)]
  have hcoeff : P.coeff 0 = 1 := by
    simp [P, coeff_zero_multiset_prod, Multiset.map_map]
  have hdeg : P.natDegree = Multiset.card S := natDegree_drinfeld S hq0
  refine ⟨hcoeff, mk_mul_eq_of_hasSum ?_, mk_mul_eq_of_hasSum ?_⟩
  · filter_upwards [eventually_exists_cycExp_eq T] with w ⟨v, hv, hvT⟩
    have hu : T < |(-v).im| := by
      rw [Complex.neg_im, abs_neg]
      exact hvT.trans_le (le_abs_self _)
    have hs := hdown (-v) (by
      rw [Complex.neg_im]; linarith [le_max_left R (∑ b ∈ S.toFinset, |b.im|)])
    rw [cycExp_neg, inv_inv, hv] at hs
    refine ⟨_, hs, ?_⟩
    rw [hdeg, drinfeld_comp, eval_mul, eval_C, drinfeld_comp, eval_multiset_prod,
      eval_multiset_prod, Multiset.map_map, Multiset.map_map, ← Multiset.prod_map_mul,
      show q ^ S.card = (S.map fun _ => q).prod by simp, ← Multiset.prod_map_mul]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun a ha => ?_)
    have hz := hsep (-v) hu a ha
    have hw : w ≠ 0 := hv ▸ cycExp_ne_zero v
    rw [cycExp_neg, hv] at hz
    simp only [Function.comp_apply, eval_sub, eval_one, eval_mul, eval_C, eval_X]
    field_simp at hz ⊢
    exact mul_div_cancel_left₀ _ (div_ne_zero_iff.1 hz).1
  · filter_upwards [eventually_exists_cycExp_eq T] with w ⟨v, hv, hvT⟩
    have hs := hup v ((le_max_left _ _).trans_lt hvT)
    rw [hv] at hs
    refine ⟨_, hs, ?_⟩
    have hc : ∀ r : ℂ, r ≠ 0 → ∀ a, cycExp a / q * r ≠ 0 := fun r hr a =>
      mul_ne_zero (div_ne_zero (cycExp_ne_zero a) hq0) hr
    rw [hdeg, drinfeld_comp, eval_mul, eval_C, drinfeld_comp, reverse_prod_linear _ (hc q hq0),
      reverse_prod_linear _ (hc q⁻¹ (inv_ne_zero hq0)), eval_multiset_prod,
      eval_multiset_prod, Multiset.map_map, Multiset.map_map, ← Multiset.prod_map_mul,
      show q ^ S.card = (S.map fun _ => q).prod by simp, ← Multiset.prod_map_mul]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun a ha => ?_)
    have hz := hsep v (hvT.trans_le (le_abs_self _)) a ha
    rw [hv] at hz
    simp only [Function.comp_apply, eval_sub, eval_C, eval_X]
    field_simp

end QuantumGroup.GTL
