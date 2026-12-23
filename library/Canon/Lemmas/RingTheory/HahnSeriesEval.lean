/-
The value of a power series at a Hahn series, in terms of lists of exponents.
-/
import Mathlib.RingTheory.HahnSeries.HEval

/-!
# Power series evaluated at a Hahn series

The coefficients of the powers of a Hahn series `x`, and those of the value `f(x)` of a power series
`f` at a series `x` of positive order, are sums over the lists of exponents of `x`.

## Main definitions

* `HahnSeries.exponentLists`: the lists of `n` exponents of a series with a given sum.

## Main results

* `HahnSeries.exponentLists_spec`: the coefficients of the powers.
* `HahnSeries.coeff_heval_eq_finsum`: the coefficients of `f(x)`.
-/

noncomputable section

namespace HahnSeries

section Pow

variable {Γ R : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ] [Semiring R]

/-- The lists of `n` exponents of `x` with sum `g`. -/
def exponentLists (x : HahnSeries Γ R) (n : ℕ) (g : Γ) : Set (List Γ) :=
  {l | l.length = n ∧ (∀ a ∈ l, a ∈ x.support) ∧ l.sum = g}

/-- The lists of `n + 1` exponents are the exponents with a list of `n` others. -/
theorem exponentLists_succ (x : HahnSeries Γ R) (n : ℕ)
    (h : {g | (x.exponentLists n g).Nonempty}.IsPWO) (g : Γ) :
    x.exponentLists (n + 1) g =
      ⋃ ij ∈ (Finset.antidiagonal x.isPWO_support h g : Set (Γ × Γ)),
        List.cons ij.1 '' x.exponentLists n ij.2 := by
  ext l
  simp only [Set.mem_iUnion, Set.mem_image, Prod.exists, exists_prop, SetLike.mem_coe,
    Finset.mem_antidiagonal]
  constructor
  · rintro ⟨hl, hx, rfl⟩
    obtain _ | ⟨a, l⟩ := l
    · simp at hl
    · have hm : l ∈ x.exponentLists n l.sum :=
        ⟨by simpa using hl, fun b hb => hx b (by simp [hb]), rfl⟩
      exact ⟨a, l.sum, ⟨hx a (by simp), ⟨l, hm⟩, by simp⟩, l, hm, rfl⟩
  · rintro ⟨a, b, ⟨ha, -, rfl⟩, l, ⟨hl, hx, rfl⟩, rfl⟩
    exact ⟨by simp [hl], by simpa using ⟨ha, hx⟩, by simp⟩

omit [IsOrderedCancelAddMonoid Γ] in
/-- The empty list has the sum `0`. -/
theorem exponentLists_zero [DecidableEq Γ] (x : HahnSeries Γ R) (g : Γ) :
    x.exponentLists 0 g = if g = 0 then {[]} else ∅ := by
  ext l
  simp only [exponentLists, List.length_eq_zero_iff, Set.mem_ofPred_eq]
  split_ifs with hg
  · subst hg
    exact ⟨fun h => h.1, fun h => by simp [Set.mem_singleton_iff.1 h]⟩
  · refine iff_of_false ?_ (Set.notMem_empty l)
    rintro ⟨rfl, -, h⟩
    exact hg (by simpa using h.symm)

/-- There are finitely many lists of `n` exponents with a given sum, and the coefficient of `x ^ n`
is the sum of the products of the coefficients of `x` over them. -/
theorem exponentLists_spec (x : HahnSeries Γ R) (n : ℕ) :
    {g | (x.exponentLists n g).Nonempty}.IsPWO ∧ ∀ g, (x.exponentLists n g).Finite ∧
      (x ^ n).coeff g = ∑ᶠ l ∈ x.exponentLists n g, (l.map x.coeff).prod := by
  classical
  induction n with
  | zero =>
    refine ⟨(Set.isPWO_singleton (0 : Γ)).mono fun g hg => ?_, fun g => ?_⟩
    · by_contra hg'
      rw [Set.mem_ofPred_eq, exponentLists_zero, if_neg (by simpa using hg')] at hg
      exact Set.not_nonempty_empty hg
    · rw [exponentLists_zero]
      split_ifs with hg
      · simp [hg]
      · simp [hg]
  | succ n ih =>
    obtain ⟨hT, ih⟩ := ih
    have hs := x.exponentLists_succ n hT
    have hfin (ij : Γ × Γ) : (List.cons ij.1 '' x.exponentLists n ij.2).Finite :=
      (ih ij.2).1.image _
    refine ⟨(x.isPWO_support.add hT).mono ?_, fun g => ⟨?_, ?_⟩⟩
    · rintro g ⟨l, hl⟩
      rw [hs] at hl
      simp only [Set.mem_iUnion, SetLike.mem_coe, Finset.mem_antidiagonal] at hl
      obtain ⟨ij, ⟨h1, h2, rfl⟩, -⟩ := hl
      exact Set.add_mem_add h1 h2
    · rw [hs]
      exact Set.Finite.biUnion (Finset.finite_toSet _) fun ij _ => hfin ij
    · rw [hs, pow_succ', coeff_mul_right' hT, finsum_mem_biUnion _ (Finset.finite_toSet _)
        fun ij _ => hfin ij, finsum_mem_coe_finset]
      · refine Finset.sum_congr rfl fun ij _ => ?_
        rw [finsum_mem_image fun a _ b _ h => (List.cons_injective h), (ih ij.2).2]
        simp only [List.map_cons, List.prod_cons]
        exact mul_finsum_mem' _ _ (ih ij.2).1
      · rintro ⟨a, b⟩ - ⟨a', b'⟩ - hne
        refine Set.disjoint_left.2 ?_
        rintro _ ⟨l, hl, rfl⟩ ⟨l', hl', h⟩
        simp only [List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact hne (Prod.ext rfl (hl.2.2.symm.trans hl'.2.2))
      · intro g hg
        by_contra h
        rw [mem_support, (ih g).2, Set.not_nonempty_iff_eq_empty.1 h] at hg
        simp at hg

end Pow

section Eval

variable {Γ R : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ] [CommRing R]

/-- A positive Hahn series has finitely many lists of exponents with a given sum. -/
theorem finite_iUnion_exponentLists {x : HahnSeries Γ R} (hx : 0 < x.orderTop) (g : Γ) :
    (⋃ n, x.exponentLists n g).Finite := by
  classical
  -- a series with the same exponents and with positive coefficients
  let y : HahnSeries Γ ℤ :=
    { coeff := fun a => if a ∈ x.support then 1 else 0
      isPWO_support' := x.isPWO_support.mono fun a ha => by
        by_contra h
        exact ha (if_neg h) }
  have hy : y.support = x.support := by
    ext a
    simp [y]
  have hcoeff {j : Γ} (hj : j ≤ 0) : y.coeff j = 0 :=
    if_neg fun h => h (coeff_eq_zero_of_lt_orderTop (lt_of_le_of_lt (WithTop.coe_le_coe.2 hj) hx))
  have hy0 : 0 < y.orderTop := lt_of_le_of_ne
    (le_orderTop_iff_forall.2 fun j hj => hcoeff (WithTop.coe_lt_coe.1 hj).le)
    (orderTop_ne_of_coeff_eq_zero (hcoeff le_rfl)).symm
  have hfin : {n | (y ^ n).coeff g ≠ 0}.Finite := by
    refine ((SummableFamily.powers y).finite_co_support g).subset fun n hn => ?_
    rwa [Function.mem_support, SummableFamily.powers_of_orderTop_pos hy0]
  refine (hfin.biUnion (t := fun n => x.exponentLists n g) fun n _ =>
    ((x.exponentLists_spec n).2 g).1).subset ?_
  refine Set.iUnion_subset fun n l hl => Set.mem_biUnion (x := n) ?_ hl
  have hlists : y.exponentLists n g = x.exponentLists n g := by rw [exponentLists, hy]; rfl
  have hl' : l ∈ y.exponentLists n g := hlists ▸ hl
  have hf := ((y.exponentLists_spec n).2 g).1
  rw [Set.mem_ofPred_eq, ((y.exponentLists_spec n).2 g).2, finsum_mem_eq_finite_toFinset_sum _ hf]
  refine (Finset.sum_pos (fun m hm => ?_) ⟨l, hf.mem_toFinset.2 hl'⟩).ne'
  refine List.prod_pos fun a ha => ?_
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  have : b ∈ x.support := hy ▸ (hf.mem_toFinset.1 hm).2.1 b hb
  simp only [y, if_pos this, Int.one_pos]

/-- **The coefficients of `f(x)`**, for a power series `f` and a Hahn series `x` of positive
order. -/
theorem coeff_heval_eq_finsum {x : HahnSeries Γ R} (hx : 0 < x.orderTop) (f : PowerSeries R)
    (g : Γ) : (PowerSeries.heval x f).coeff g =
      ∑ᶠ l ∈ {l : List Γ | (∀ a ∈ l, a ∈ x.support) ∧ l.sum = g},
        PowerSeries.coeff l.length f * (l.map x.coeff).prod := by
  have hS : {l : List Γ | (∀ a ∈ l, a ∈ x.support) ∧ l.sum = g} = ⋃ n, x.exponentLists n g := by
    ext l
    simp [exponentLists]
  have hfin := finite_iUnion_exponentLists hx g
  have hn : {n | (x.exponentLists n g).Nonempty}.Finite := by
    refine (hfin.image List.length).subset ?_
    rintro n ⟨l, hl⟩
    exact ⟨l, Set.mem_iUnion.2 ⟨n, hl⟩, hl.1⟩
  have hU : ⋃ n, x.exponentLists n g =
      ⋃ n ∈ {n | (x.exponentLists n g).Nonempty}, x.exponentLists n g := by
    ext l
    simp only [Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨n, h⟩ => ⟨n, ⟨l, h⟩, h⟩, fun ⟨n, _, h⟩ => ⟨n, h⟩⟩
  rw [hS, hU, finsum_mem_biUnion _ hn fun n _ => ((x.exponentLists_spec n).2 g).1,
    PowerSeries.coeff_heval, finsum_mem_def]
  · refine finsum_congr fun n => ?_
    have h := (x.exponentLists_spec n).2 g
    rw [SummableFamily.coeff_apply, SummableFamily.powerSeriesFamily_of_orderTop_pos hx, coeff_smul,
      h.2, smul_eq_mul, mul_finsum_mem' _ _ h.1]
    by_cases hne : (x.exponentLists n g).Nonempty
    · rw [Set.indicator_of_mem (show n ∈ {n | (x.exponentLists n g).Nonempty} from hne)]
      exact finsum_mem_congr rfl fun l hl => by rw [hl.1]
    · rw [Set.indicator_of_notMem (show n ∉ {n | (x.exponentLists n g).Nonempty} from hne),
        Set.not_nonempty_iff_eq_empty.1 hne, finsum_mem_empty]
  · rintro n - m - hne
    exact Set.disjoint_left.2 fun l hl hl' => hne (hl.1.symm.trans hl'.1)

end Eval
end HahnSeries
