/-
The coefficients of the limits of a stable sequence by a recursion on the order.
-/
import Canon.Lemmas.StandardForms.JonesTail.IntPrimrec
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Coefficients of the limits from a threshold

Let `co n e` be the coefficient of `q ^ e` in the term `n` of a stable sequence, and let
`thr j e` be a place from which the coefficient of `q ^ e` in the error before the `j`-th limit is
that of the limit.  Then the coefficient of the `j`-th limit at `e` is a coefficient of one term
less coefficients of the limits of lower order at higher exponents.  Unfolding this `j + 1` times
leaves a signed sum of coefficients of terms, which is primitive recursive in the data.

## Main definitions and results

* `StandardForms.JonesTail.limitCoeff`, `StandardForms.JonesTail.limitCoeff_eq`.
* `StandardForms.JonesTail.limitTerms`, `StandardForms.JonesTail.mem_limitTerms`: the list of the
  terms of a limit below an exponent.
* `StandardForms.JonesTail.primrec_limitCoeff`, `StandardForms.JonesTail.primrec_limitTerms`.
-/

open Primrec

namespace StandardForms.JonesTail

/-- The value of a signed demand `(s, j, e)`: the coefficient that the term at its place gives. -/
def demandValue (thr : ℕ → ℤ → ℕ) (co : ℕ → ℤ → ℤ) (p : ℤ × ℕ × ℤ) : ℤ :=
  p.1 * co (thr p.2.1 p.2.2) (p.2.2 + p.2.1 * ((thr p.2.1 p.2.2 : ℤ) + 1))

/-- The demands of lower order that a signed demand `(s, j, e)` makes. -/
def demandNext (thr : ℕ → ℤ → ℕ) (p : ℤ × ℕ × ℤ) : List (ℤ × ℕ × ℤ) :=
  (List.range p.2.1).map fun i : ℕ =>
    (-p.1, i, p.2.2 + ((p.2.1 - i : ℕ) : ℤ) * ((thr p.2.1 p.2.2 : ℤ) + 1))

/-- The coefficient at `e` of the limit of order `k`, by `k + 1` rounds of demands. -/
def limitCoeff (thr : ℕ → ℤ → ℕ) (co : ℕ → ℤ → ℤ) (k : ℕ) (e : ℤ) : ℤ :=
  ((List.range (k + 1)).map fun r =>
    (((fun l => l.flatMap (demandNext thr))^[r] [(1, k, e)]).map (demandValue thr co)).sum).sum

/-- The exponents from `-B` up to below `d` at which the limit of order `k` has a coefficient,
with the coefficients. -/
def limitTerms (thr : ℕ → ℤ → ℕ) (co : ℕ → ℤ → ℤ) (B k : ℕ) (d : ℤ) : List (ℤ × ℤ) :=
  ((List.range (d + B).toNat).map fun t : ℕ =>
    ((t : ℤ) - B, limitCoeff thr co k ((t : ℤ) - B))).filter fun p => p.2 ≠ 0

variable {thr : ℕ → ℤ → ℕ} {co : ℕ → ℤ → ℤ} {Φ : ℕ → ℤ → ℤ}

/-- The demands are met by the limits: `R` rounds on demands of orders below `R`. -/
theorem sum_demands_eq (hΦ : ∀ j e, Φ j e = co (thr j e) (e + j * ((thr j e : ℤ) + 1)) -
      ∑ i ∈ Finset.range j, Φ i (e + ((j - i : ℕ) : ℤ) * ((thr j e : ℤ) + 1)))
    (R : ℕ) (items : List (ℤ × ℕ × ℤ)) (h : ∀ p ∈ items, p.2.1 < R) :
    ((List.range R).map fun r =>
      (((fun l => l.flatMap (demandNext thr))^[r] items).map (demandValue thr co)).sum).sum =
      (items.map fun p => p.1 * Φ p.2.1 p.2.2).sum := by
  induction R generalizing items with
  | zero =>
    have : items = [] := List.eq_nil_iff_forall_not_mem.2 fun p hp => absurd (h p hp) (by omega)
    simp [this]
  | succ R ih =>
    have hnext : ∀ p ∈ items.flatMap (demandNext thr), p.2.1 < R := fun p hp => by
      obtain ⟨q, hq, hp⟩ := List.mem_flatMap.1 hp
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
      have := h q hq
      have := List.mem_range.1 hi
      simp only
      omega
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    simp only [Function.comp_def, Function.iterate_succ_apply]
    rw [ih _ hnext]
    clear ih h hnext
    induction items with
    | nil => simp
    | cons p items ih =>
      obtain ⟨s, j, e⟩ := p
      have hp : demandValue thr co (s, j, e) +
          ((demandNext thr (s, j, e)).map fun q => q.1 * Φ q.2.1 q.2.2).sum = s * Φ j e := by
        rw [hΦ j e, mul_sub, Finset.mul_sum, demandNext, List.map_map, ← List.sum_toFinset _
          List.nodup_range, List.toFinset_range, demandValue, sub_eq_add_neg,
          ← Finset.sum_neg_distrib]
        simp
      simp only [Function.iterate_zero_apply, List.map_cons, List.sum_cons, List.flatMap_cons,
        List.map_append, List.sum_append] at ih ⊢
      rw [← hp, ← ih]
      ring

/-- **The recursion gives the coefficients of the limits.** -/
theorem limitCoeff_eq (hΦ : ∀ j e, Φ j e = co (thr j e) (e + j * ((thr j e : ℤ) + 1)) -
      ∑ i ∈ Finset.range j, Φ i (e + ((j - i : ℕ) : ℤ) * ((thr j e : ℤ) + 1)))
    (k : ℕ) (e : ℤ) : limitCoeff thr co k e = Φ k e := by
  rw [limitCoeff, sum_demands_eq hΦ (k + 1) _ (by simp)]
  simp

/-- The list of the terms of a limit that has no exponent below `-B`. -/
theorem mem_limitTerms (hΦ : ∀ j e, Φ j e = co (thr j e) (e + j * ((thr j e : ℤ) + 1)) -
      ∑ i ∈ Finset.range j, Φ i (e + ((j - i : ℕ) : ℤ) * ((thr j e : ℤ) + 1)))
    {B k : ℕ} (hB : ∀ e < -(B : ℤ), Φ k e = 0) (d e x : ℤ) :
    (e, x) ∈ limitTerms thr co B k d ↔ e < d ∧ x ≠ 0 ∧ Φ k e = x := by
  simp only [limitTerms, limitCoeff_eq hΦ, List.mem_filter, List.mem_map, List.mem_range,
    Prod.mk.injEq, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨t, ht, rfl, rfl⟩, hx⟩
    exact ⟨by omega, hx, rfl⟩
  · rintro ⟨he, hx, rfl⟩
    have hlow : -(B : ℤ) ≤ e := le_of_not_gt fun h => hx (hB e h)
    have h1 : (((e + B).toNat : ℕ) : ℤ) - B = e := by omega
    exact ⟨⟨(e + B).toNat, by omega, h1, by rw [h1]⟩, hx⟩

variable {α : Type*} [Primcodable α] {thr' : α → ℕ → ℤ → ℕ} {co' : α → ℕ → ℤ → ℤ}

/-- The recursion is primitive recursive in the data. -/
theorem primrec_limitCoeff (ht : Primrec fun q : α × ℕ × ℤ => thr' q.1 q.2.1 q.2.2)
    (hc : Primrec fun q : α × ℕ × ℤ => co' q.1 q.2.1 q.2.2) :
    Primrec fun q : α × ℕ × ℤ => limitCoeff (thr' q.1) (co' q.1) q.2.1 q.2.2 := by
  have th : Primrec fun x : α × ℤ × ℕ × ℤ => thr' x.1 x.2.2.1 x.2.2.2 :=
    ht.comp (fst.pair (snd.comp snd))
  have th1 : Primrec fun x : α × ℤ × ℕ × ℤ => ((thr' x.1 x.2.2.1 x.2.2.2 : ℕ) : ℤ) + 1 :=
    int_add.comp (primrec_int_natCast.comp th) (const 1)
  have hval : Primrec fun x : α × ℤ × ℕ × ℤ => demandValue (thr' x.1) (co' x.1) x.2 :=
    primrec_int_mul.comp (fst.comp snd) (hc.comp (fst.pair (th.pair (int_add.comp
      (snd.comp (snd.comp snd))
      (primrec_int_mul.comp (primrec_int_natCast.comp (fst.comp (snd.comp snd))) th1)))))
  have hnext : Primrec fun x : α × ℤ × ℕ × ℤ => demandNext (thr' x.1) x.2 :=
    list_map (list_range.comp (fst.comp (snd.comp snd)))
      (((int_neg.comp (fst.comp (snd.comp fst))).pair (snd.pair (int_add.comp
        (snd.comp (snd.comp (snd.comp fst)))
        (primrec_int_mul.comp
          (primrec_int_natCast.comp (nat_sub.comp (fst.comp (snd.comp (snd.comp fst))) snd))
          (th1.comp fst))))).to₂)
  have hround : Primrec fun y : (α × ℕ × ℤ) × ℕ =>
      (((fun l => l.flatMap (demandNext (thr' y.1.1)))^[y.2] [((1 : ℤ), y.1.2.1, y.1.2.2)]).map
        (demandValue (thr' y.1.1) (co' y.1.1))).sum :=
    primrec_int_list_sum.comp (list_map
      (nat_iterate snd
        (list_cons.comp ((const (1 : ℤ)).pair (snd.comp fst)) (const []))
        ((list_flatMap snd
          (hnext.comp ((fst.comp (fst.comp (fst.comp fst))).pair snd)).to₂).to₂))
      (hval.comp ((fst.comp (fst.comp fst)).pair snd)).to₂)
  exact primrec_int_list_sum.comp
    (list_map (list_range.comp (succ.comp (fst.comp snd))) hround.to₂)

/-- The list of the terms of a limit is primitive recursive in the data. -/
theorem primrec_limitTerms (ht : Primrec fun q : α × ℕ × ℤ => thr' q.1 q.2.1 q.2.2)
    (hc : Primrec fun q : α × ℕ × ℤ => co' q.1 q.2.1 q.2.2) {B : α → ℕ → ℕ} (hB : Primrec₂ B) :
    Primrec fun q : α × ℕ × ℤ =>
      limitTerms (thr' q.1) (co' q.1) (B q.1 q.2.1) q.2.1 q.2.2 := by
  have hb : Primrec fun q : α × ℕ × ℤ => ((B q.1 q.2.1 : ℕ) : ℤ) :=
    primrec_int_natCast.comp (hB.comp fst (fst.comp snd))
  have hexp : Primrec fun y : (α × ℕ × ℤ) × ℕ => (y.2 : ℤ) - ((B y.1.1 y.1.2.1 : ℕ) : ℤ) :=
    int_sub.comp (primrec_int_natCast.comp snd) (hb.comp fst)
  have hne : PrimrecPred fun p : ℤ × ℤ => p.2 ≠ 0 := (Primrec.eq.comp snd (const (0 : ℤ))).not
  exact (listFilter hne).comp (list_map
    (list_range.comp (int_toNat.comp (int_add.comp (snd.comp snd) hb)))
    (hexp.pair ((primrec_limitCoeff ht hc).comp
      ((fst.comp fst).pair ((fst.comp (snd.comp fst)).pair hexp)))).to₂)

end StandardForms.JonesTail
