/-
Setting the vertex variable to one in products and substitutions.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Order
import Mathlib.Data.Int.Interval

/-!
# The value at one of products

For series with bounded vertex numbers the value at one of a product is the product of the values,
and that of a sum the sum, so setting the vertex variable to one commutes with substitutions and
with the graded product of functionals.

## Main definitions

* `QuantisationTheory.BVBFV.Union.SumsTo`: the value at one of a single series.

## Main results

* `QuantisationTheory.BVBFV.Union.SumsTo.mul`: the product.
* `QuantisationTheory.BVBFV.Union.isValueAtOne_comap`: substitutions.
* `QuantisationTheory.BVBFV.Union.isValueAtOne_mul`: **graded products.**

This file contains lemmas and auxiliary definitions only.
-/

open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.Union

/-- The series `x` has the value `y` at one. -/
def SumsTo (x : StateRing) (y : LaurentSeries ℂ) : Prop :=
  ∀ e : ℤ, {K : ℕ | (PowerSeries.coeff K x).coeff e ≠ 0}.Finite ∧
    y.coeff e = ∑ᶠ K : ℕ, (PowerSeries.coeff K x).coeff e

/-- Sums add up. -/
theorem SumsTo.add {x x' : StateRing} {y y' : LaurentSeries ℂ} (h : SumsTo x y)
    (h' : SumsTo x' y') : SumsTo (x + x') (y + y') := fun e => by
  have hadd : ∀ K, (PowerSeries.coeff K (x + x')).coeff e =
      (PowerSeries.coeff K x).coeff e + (PowerSeries.coeff K x').coeff e := fun K => by
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  refine ⟨((h e).1.union (h' e).1).subset fun K hK => ?_, ?_⟩
  · by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
    exact hK (by rw [hadd, hn.1, hn.2, add_zero])
  · simp only [hadd]
    rw [finsum_add_distrib (h e).1 (h' e).1, HahnSeries.coeff_add, (h e).2, (h' e).2]

/-- Zero has the value zero. -/
theorem sumsTo_zero : SumsTo 0 0 := fun e => ⟨by simp, by simp⟩

/-- An integer is its own value. -/
theorem sumsTo_intCast (c : ℤ) : SumsTo (c : StateRing) (c : LaurentSeries ℂ) := by
  have h1 : SumsTo (1 : StateRing) 1 := fun e => by
    have hne : ∀ K, K ≠ 0 → (PowerSeries.coeff K (1 : StateRing)).coeff e = 0 := fun K hK => by
      rw [PowerSeries.coeff_one, if_neg hK]
      rfl
    refine ⟨(Set.finite_singleton 0).subset fun K hK => by_contra fun h => hK (hne K h), ?_⟩
    rw [finsum_eq_single _ 0 hne, PowerSeries.coeff_one, if_pos rfl, HahnSeries.coeff_one]
    exact (Finsupp.single_apply.trans (by simp [eq_comm])).symm
  have hneg : ∀ {x : StateRing} {y : LaurentSeries ℂ}, SumsTo x y → SumsTo (-x) (-y) :=
    fun {x y} h e => by
    refine ⟨by simpa using (h e).1, ?_⟩
    simp only [map_neg, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, HahnSeries.coeff_neg,
      finsum_neg_distrib, (h e).2]
  induction c with
  | zero => simpa using sumsTo_zero
  | succ k ih => simpa using ih.add h1
  | pred k ih => simpa [sub_eq_add_neg] using ih.add (hneg h1)

/-- The value at one of a sum of a list. -/
theorem SumsTo.listSum {α : Type*} {L : List α} {f : α → StateRing} {g : α → LaurentSeries ℂ}
    (h : ∀ a ∈ L, SumsTo (f a) (g a)) : SumsTo (L.map f).sum (L.map g).sum := by
  induction L with
  | nil => exact sumsTo_zero
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a List.mem_cons_self).add (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- Below the bound there is no term. -/
theorem coeff_eq_zero_of_hasOrderBound {x : StateRing} {C : ℤ} (hx : HasOrderBound C x) {K : ℕ}
    {a : ℤ} (h : 2 * a + C < K) : (PowerSeries.coeff K x).coeff a = 0 :=
  by_contra fun hne => absurd (hx K a hne) (not_le.2 h)

/-- **The value at one of a product** of series with bounded vertex numbers. -/
theorem SumsTo.mul {x x' : StateRing} {y y' : LaurentSeries ℂ} {C C' : ℤ}
    (hx : HasOrderBound C x) (hx' : HasOrderBound C' x') (h : SumsTo x y) (h' : SumsTo x' y') :
    SumsTo (x * x') (y * y') := fun e => by
  have hxy := hx.mul hx'
  refine ⟨(Set.finite_Iic (2 * e + (C + C')).toNat).subset fun K hK => ?_, ?_⟩
  · have := hxy K e hK
    exact Set.mem_Iic.2 (by omega)
  set I := Finset.Icc (-|C| - 1) (e + |C'| + 1)
  set M := (2 * (|e| + |C| + |C'|) + |C| + |C'| + 4).toNat
  have habs := abs_nonneg C
  have habs' := abs_nonneg C'
  have hC := le_abs_self C
  have hC' := le_abs_self C'
  have he := le_abs_self e
  have he0 := abs_nonneg e
  have hy0 : ∀ a : ℤ, 2 * a + C < 0 → y.coeff a = 0 := fun a ha => by
    rw [(h a).2]
    exact finsum_eq_zero_of_forall_eq_zero fun K =>
      coeff_eq_zero_of_hasOrderBound hx (by omega)
  have hy0' : ∀ a : ℤ, 2 * a + C' < 0 → y'.coeff a = 0 := fun a ha => by
    rw [(h' a).2]
    exact finsum_eq_zero_of_forall_eq_zero fun K =>
      coeff_eq_zero_of_hasOrderBound hx' (by omega)
  have hy : ∀ a ∈ I, y.coeff a =
      ∑ p ∈ Finset.range (M + 1), (PowerSeries.coeff p x).coeff a := fun a ha => by
    rw [(h a).2, finsum_eq_sum_of_support_subset _ fun p hp => ?_]
    have := hx p a hp
    simp only [I, Finset.mem_Icc] at ha
    exact Finset.mem_coe.2 (Finset.mem_range.2 (by omega))
  have hy' : ∀ a ∈ I, y'.coeff (e - a) =
      ∑ q ∈ Finset.range (M + 1), (PowerSeries.coeff q x').coeff (e - a) := fun a ha => by
    rw [(h' (e - a)).2, finsum_eq_sum_of_support_subset _ fun p hp => ?_]
    have := hx' p (e - a) hp
    simp only [I, Finset.mem_Icc] at ha
    exact Finset.mem_coe.2 (Finset.mem_range.2 (by omega))
  have hS : (y * y').coeff e = ∑ a ∈ I, y.coeff a * y'.coeff (e - a) := by
    rw [HahnSeries.coeff_mul]
    refine Eq.trans ?_ (Finset.sum_subset (s₁ := I.filter fun a =>
      y.coeff a * y'.coeff (e - a) ≠ 0) (Finset.filter_subset _ _) fun a ha hn => ?_)
    · refine Finset.sum_bij_ne_zero (fun ij _ _ => ij.1) (fun ij hij hne => ?_)
        (fun ij hij _ ij' hij' _ hh => ?_) (fun a ha hne => ⟨(a, e - a), ?_, hne, rfl⟩)
        fun ij hij _ => ?_
      · simp only [Finset.mem_antidiagonal] at hij
        obtain ⟨-, -, hsum⟩ := hij
        have h1 : ¬2 * ij.1 + C < 0 := fun hlt => hne (by rw [hy0 _ hlt, zero_mul])
        have h2 : ¬2 * ij.2 + C' < 0 := fun hlt => hne (by rw [hy0' _ hlt, mul_zero])
        refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 (by omega), ?_⟩
        rwa [show e - ij.1 = ij.2 by omega]
      · simp only [Finset.mem_antidiagonal] at hij hij'
        exact Prod.ext hh (by omega)
      · simp only [Finset.mem_antidiagonal]
        exact ⟨left_ne_zero_of_mul hne, right_ne_zero_of_mul hne, by omega⟩
      · simp only [Finset.mem_antidiagonal] at hij
        rw [show e - ij.1 = ij.2 by omega]
    · by_contra hne
      exact hn (Finset.mem_filter.2 ⟨ha, hne⟩)
  have hT : ∀ p q : ℕ, ((PowerSeries.coeff p x) * (PowerSeries.coeff q x')).coeff e =
      ∑ a ∈ I, (PowerSeries.coeff p x).coeff a * (PowerSeries.coeff q x').coeff (e - a) :=
    fun p q => by
    rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
    simp only [neg_add_eq_sub]
    refine Finset.sum_bij_ne_zero (fun a _ _ => a) (fun a ha hne => ?_) (fun _ _ _ _ _ _ h => h)
      (fun a _ hne => ⟨a, Finsupp.mem_support_iff.2 (left_ne_zero_of_mul hne), hne, rfl⟩)
      fun _ _ _ => rfl
    have h1 := hx p a (left_ne_zero_of_mul hne)
    have h2 := hx' q (e - a) (right_ne_zero_of_mul hne)
    exact Finset.mem_Icc.2 (by omega)
  have hzero : ∀ p q : ℕ, 2 * e + (C + C') < p + q →
      ((PowerSeries.coeff p x) * (PowerSeries.coeff q x')).coeff e = 0 := fun p q hpq => by
    rw [hT]
    refine Finset.sum_eq_zero fun a _ => by_contra fun hne => ?_
    have h1 := hx p a (left_ne_zero_of_mul hne)
    have h2 := hx' q (e - a) (right_ne_zero_of_mul hne)
    omega
  calc (y * y').coeff e
      = ∑ a ∈ I, (∑ p ∈ Finset.range (M + 1), (PowerSeries.coeff p x).coeff a) *
          ∑ q ∈ Finset.range (M + 1), (PowerSeries.coeff q x').coeff (e - a) := by
        rw [hS]
        exact Finset.sum_congr rfl fun a ha => by rw [hy a ha, hy' a ha]
    _ = ∑ pq ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
          ((PowerSeries.coeff pq.1 x) * (PowerSeries.coeff pq.2 x')).coeff e := by
        simp only [hT, Finset.sum_mul_sum, ← Finset.sum_product']
        exact Finset.sum_equiv (Equiv.prodComm _ _) (fun _ => by simp [and_comm]) fun _ _ => rfl
    _ = ∑ K ∈ Finset.range (M + 1), (PowerSeries.coeff K (x * x')).coeff e := by
        rw [← Finset.sum_filter_of_ne (p := fun pq : ℕ × ℕ => pq.1 + pq.2 ≤ M) fun pq _ hne => ?_]
        · rw [← Finset.sum_fiberwise_of_maps_to (g := fun pq : ℕ × ℕ => pq.1 + pq.2)
            (t := Finset.range (M + 1)) fun pq hpq => Finset.mem_range.2
              (Nat.lt_succ_of_le (Finset.mem_filter.1 hpq).2)]
          refine Finset.sum_congr rfl fun K hK => ?_
          have hK' := Finset.mem_range.1 hK
          rw [PowerSeries.coeff_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
          refine Finset.sum_congr (Finset.ext fun pq => ?_) fun _ _ => rfl
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
            Finset.HasAntidiagonal.mem_antidiagonal]
          omega
        · by_contra hle
          exact hne (hzero _ _ (by omega))
    _ = ∑ᶠ K : ℕ, (PowerSeries.coeff K (x * x')).coeff e := by
        refine (finsum_eq_sum_of_support_subset _ fun K hK => ?_).symm
        have := hxy K e hK
        exact Finset.mem_coe.2 (Finset.mem_range.2 (by omega))

/-- The value at one of a graded product. -/
theorem isValueAtOne_mul {G : GradedSpace.{0}} {w : G.Point → ℕ} {c c' : ℤ}
    {F F' : List G.Point → StateRing} {f f' : List G.Point → LaurentSeries ℂ}
    (hb : HasWeightBound w c F) (hb' : HasWeightBound w c' F') (h : IsValueAtOne F f)
    (h' : IsValueAtOne F' f') : IsValueAtOne (BVBFV.mul F F') (BVBFV.mul f f') := fun l => by
  suffices key : SumsTo (BVBFV.mul F F' l) (BVBFV.mul f f' l) from key
  induction l generalizing F F' f f' c c' with
  | nil =>
    rw [mul_nil, mul_nil]
    exact SumsTo.mul (hb []) (hb' []) (h []) (h' [])
  | cons x l ih =>
    rw [mul_cons, mul_cons]
    have hins : ∀ {d : ℤ} {H : List G.Point → StateRing}, HasWeightBound w d H →
        HasWeightBound w (d + w x) (insertion x H) := fun hH m => (hH (x :: m)).mono (by
      simp only [List.map_cons, List.sum_cons]
      omega)
    refine SumsTo.add (ih (hins hb) hb' (fun m => h (x :: m)) h')
      (ih (c := c) (fun m => ?_) (hins hb') (fun m => ?_) fun m => h' (x :: m))
    · simpa [twist] using (hasOrderBound_koszulSign _ _).mul (hb m)
    · exact SumsTo.mul (hasOrderBound_koszulSign _ _) (hb m) (sumsTo_intCast _) (h m)

/-- The value at one commutes with substitutions. -/
theorem isValueAtOne_comap {G G' : GradedSpace.{0}} (L : GradedMap G' G 0)
    {F : List G.Point → StateRing} {f : List G.Point → LaurentSeries ℂ} (h : IsValueAtOne F f) :
    IsValueAtOne (comap L F) (comap L f) := fun l => by
  suffices key : SumsTo (comap L F l) (comap L f l) from key
  exact SumsTo.listSum fun m _ => h m

end QuantisationTheory.BVBFV.Union
