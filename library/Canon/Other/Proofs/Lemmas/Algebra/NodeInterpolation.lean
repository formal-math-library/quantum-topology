import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination

/-!
# Interpolation without denominators

Congruences `Y = y i` modulo `X - x i`, each up to a factor `e i`, at finitely many distinct nodes
give one congruence modulo the product: a fixed multiple of `Y` is congruent to a fixed polynomial
in `X` of degree below the number of nodes.

## Main results

* `Canon.exists_prod_dvd_sub_eval`
* `Canon.mul_dvd_mul_of_dvd_of_bezout`
-/

namespace Canon

open Polynomial Finset

/-- Two divisors of `Y` with `u a + w b = d` have a product dividing `d Y`. -/
theorem mul_dvd_mul_of_dvd_of_bezout {R : Type*} [CommRing R] {a b u w d Y : R} (ha : a ∣ Y)
    (hb : b ∣ Y) (h : u * a + w * b = d) : a * b ∣ d * Y := by
  obtain ⟨p, hp⟩ := ha
  obtain ⟨q, hq⟩ := hb
  exact ⟨u * q + w * p, by linear_combination -Y * h + (u * a) * hq + (w * b) * hp⟩

/-- The multiplier and the polynomial depend on the nodes, values and factors alone. -/
theorem exists_prod_dvd_sub_eval {R ι : Type*} [CommRing R] [IsDomain R] (s : Finset ι)
    (x y e : ι → R) (hx : Set.InjOn x s) (he : ∀ i ∈ s, e i ≠ 0) :
    ∃ E : R, E ≠ 0 ∧ ∃ H : R[X], H.degree < s.card ∧ ∀ X Y : R,
      (∀ i ∈ s, X - x i ∣ e i * (Y - y i)) → ∏ i ∈ s, (X - x i) ∣ E * Y - H.eval X := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, 0, by simp, fun _ _ _ => by simp⟩
  | insert a s ha ih =>
    obtain ⟨E, hE, H, hH, h⟩ :=
      ih (hx.mono (coe_subset.2 (subset_insert a s))) fun i hi => he i (mem_insert_of_mem hi)
    set P : R[X] := ∏ i ∈ s, (Polynomial.X - Polynomial.C (x i))
    have hPe : ∀ z, P.eval z = ∏ i ∈ s, (z - x i) := fun z => by simp [P, eval_prod]
    have hπ : P.eval (x a) ≠ 0 := by
      rw [hPe]
      refine prod_ne_zero_iff.2 fun i hi => sub_ne_zero.2 fun h' => ha ?_
      rwa [hx (mem_insert_self a s) (mem_insert_of_mem hi) h']
    set c := E * y a - H.eval (x a)
    refine ⟨e a * P.eval (x a) * E, mul_ne_zero (mul_ne_zero (he a (mem_insert_self a s)) hπ) hE,
      Polynomial.C (e a * P.eval (x a)) * H + Polynomial.C (e a * c) * P, ?_, fun X Y hXY => ?_⟩
    · have hC : ∀ (r : R) (q : R[X]), (Polynomial.C r * q).degree ≤ q.degree := fun r q => by
        rw [← Polynomial.smul_eq_C_mul]
        exact degree_smul_le r q
      refine (degree_add_le _ _).trans_lt (max_lt_iff.2 ⟨?_, ?_⟩) <;> rw [card_insert_of_notMem ha]
      · refine ((hC _ _).trans_lt hH).trans ?_
        exact_mod_cast s.card.lt_succ_self
      · refine (hC _ _).trans_lt ?_
        rw [show P.degree = (s.card : WithBot ℕ) by simp [P, degree_prod]]
        exact_mod_cast s.card.lt_succ_self
    obtain ⟨r, hr⟩ := h X Y fun i hi => hXY i (mem_insert_of_mem hi)
    rw [← hPe] at hr
    have hdvd : X - x a ∣ e a * (P.eval (x a) * r - c) := by
      obtain ⟨u, hu⟩ := hXY a (mem_insert_self a s)
      obtain ⟨w, hw⟩ := sub_dvd_eval_sub X (x a) P
      obtain ⟨z, hz⟩ := sub_dvd_eval_sub X (x a) H
      exact ⟨E * u - e a * z - e a * r * w, by
        linear_combination E * hu - e a * hz - e a * r * hw - e a * hr⟩
    rw [prod_insert ha, ← hPe]
    simp only [eval_add, eval_mul, eval_C]
    obtain ⟨t, ht⟩ := hdvd
    exact ⟨t, by linear_combination (e a * P.eval (x a)) * hr + P.eval X * ht⟩

end Canon
