/-
Jumps of step functions on oriented curves.
-/
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Jumps of step functions on oriented curves

A topological space is an oriented curve for two families of filters `L` and `R` when it has
charts from open subsets of the line which carry the punctured left and right neighbourhoods
to `L` and `R`.  A step function has at every point a value just before it and a value just
after it.  For a step function with compact support the differences of the two values add up
to zero.

## Main definitions and results

* `Topology.HasJump L R f z j`: at `z` the value of `f` jumps by `j`.
* `Topology.finsum_jump_real_eq_zero`: the jumps of a step function on the line with compact
  support add up to zero.
-/

open Filter Set
open scoped Topology

namespace Topology

variable {Z : Type*} {M : Type*} [AddCommGroup M]

/-- The function `f` is eventually constant on either side of `z`, and the value after `z` is
the value before it plus `j`. -/
def HasJump (L R : Z → Filter Z) (f : Z → M) (z : Z) (j : M) : Prop :=
  ∃ l r : M, (∀ᶠ y in L z, f y = l) ∧ (∀ᶠ y in R z, f y = r) ∧ j = r - l

theorem HasJump.unique {L R : Z → Filter Z} {f : Z → M} {z : Z} {j j' : M} [(L z).NeBot]
    [(R z).NeBot] (h : HasJump L R f z j) (h' : HasJump L R f z j') : j = j' := by
  obtain ⟨l, r, hl, hr, rfl⟩ := h
  obtain ⟨l', r', hl', hr', rfl⟩ := h'
  obtain ⟨y, hy, hy'⟩ := (hl.and hl').exists
  obtain ⟨w, hw, hw'⟩ := (hr.and hr').exists
  rw [← hy, ← hy', ← hw, ← hw']

theorem HasJump.congr {L R : Z → Filter Z} {f g : Z → M} {z : Z} {j : M}
    (h : HasJump L R f z j) (hl : ∀ᶠ y in L z, g y = f y) (hr : ∀ᶠ y in R z, g y = f y) :
    HasJump L R g z j := by
  obtain ⟨l, r, hfl, hfr, rfl⟩ := h
  exact ⟨l, r, (hl.and hfl).mono fun y hy => hy.1.trans hy.2,
    (hr.and hfr).mono fun y hy => hy.1.trans hy.2, rfl⟩

theorem hasJump_zero_of_eventually_const {L R : Z → Filter Z} {f : Z → M} {z : Z} {c : M}
    (hl : ∀ᶠ y in L z, f y = c) (hr : ∀ᶠ y in R z, f y = c) : HasJump L R f z 0 :=
  ⟨c, c, hl, hr, (sub_self c).symm⟩

theorem HasJump.fun_sum {L R : Z → Filter Z} {ι : Type*} (s : Finset ι) {f : ι → Z → M} {z : Z}
    {j : ι → M} (h : ∀ i ∈ s, HasJump L R (f i) z (j i)) :
    HasJump L R (fun y => ∑ i ∈ s, f i y) z (∑ i ∈ s, j i) := by
  choose! l r hl hr hj using h
  refine ⟨∑ i ∈ s, l i, ∑ i ∈ s, r i, ?_, ?_, ?_⟩
  · filter_upwards [(s.eventually_all).2 hl] with y hy using Finset.sum_congr rfl hy
  · filter_upwards [(s.eventually_all).2 hr] with y hy using Finset.sum_congr rfl hy
  · rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl hj

/-- Where the line carries a step function, the jumps away from a point vanish near it. -/
theorem eventually_jump_eq_zero {f : ℝ → M} {j : ℝ → M}
    (hf : ∀ x, HasJump (fun x => 𝓝[<] x) (fun x => 𝓝[>] x) f x (j x)) (x : ℝ) :
    ∀ᶠ y in 𝓝[≠] x, j y = 0 := by
  obtain ⟨l, r, hl, hr, -⟩ := hf x
  have key : ∀ (c : M) (a b : ℝ), (∀ y ∈ Ioo a b, f y = c) → ∀ y ∈ Ioo a b, j y = 0 := by
    intro c a b h y hy
    refine (hf y).unique (hasJump_zero_of_eventually_const (c := c) ?_ ?_)
    · filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hy)] with w hw using h w hw
    · filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hy)] with w hw using h w hw
  obtain ⟨a, ha, hal⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hl
  obtain ⟨b, hb, hbr⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hr
  rw [← nhdsLT_sup_nhdsGT, eventually_sup]
  exact ⟨mem_of_superset (Ioo_mem_nhdsLT ha) fun y hy => key l a x (fun w hw => hal hw) y hy,
    mem_of_superset (Ioo_mem_nhdsGT hb) fun y hy => key r x b (fun w hw => hbr hw) y hy⟩

/-- **Jumps on the line.**  The jumps of a step function which vanishes outside a bounded
interval are finitely many and add up to zero. -/
theorem finsum_jump_real_eq_zero {f : ℝ → M} {a b : ℝ}
    (hsupp : ∀ x ∉ Icc a b, f x = 0) {j : ℝ → M}
    (hf : ∀ x, HasJump (fun x => 𝓝[<] x) (fun x => 𝓝[>] x) f x (j x)) :
    (Function.support j).Finite ∧ ∑ᶠ x, j x = 0 := by
  have hout : ∀ x ∉ Icc a b, j x = 0 := fun x hx => by
    have h := isClosed_Icc.isOpen_compl.mem_nhds hx
    exact (hf x).unique (hasJump_zero_of_eventually_const (c := 0)
      (Filter.mem_of_superset (nhdsWithin_le_nhds h) fun y hy => hsupp y hy)
      (Filter.mem_of_superset (nhdsWithin_le_nhds h) fun y hy => hsupp y hy))
  have hfin : (Function.support j).Finite := by
    have hsub : Function.support j ⊆ Icc a b := fun x hx => by_contra fun h => hx (hout x h)
    have hU : ∀ x : ℝ, {y | y = x ∨ j y = 0} ∈ 𝓝 x := fun x => by
      have h := eventually_nhdsWithin_iff.1 (eventually_jump_eq_zero hf x)
      filter_upwards [h] with y hy
      exact or_iff_not_imp_left.2 hy
    obtain ⟨t, -, hcov⟩ := isCompact_Icc.elim_nhds_subcover (fun x => {y | y = x ∨ j y = 0})
      fun x (_ : x ∈ Icc a b) => hU x
    refine t.finite_toSet.subset fun y hy => ?_
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hcov (hsub hy))
    rcases hyx with rfl | h
    · exact hx
    · exact absurd h hy
  refine ⟨hfin, ?_⟩
  rw [finsum_eq_sum _ hfin]
  choose l r hl hr hj using hf
  set g : ℝ → M := fun x => l x - ∑ d ∈ hfin.toFinset with d < x, j d with hg
  have hg' : IsLocallyConstant g := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    obtain ⟨p, hp, hpl⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (hl x)
    obtain ⟨q, hq, hqr⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hr x)
    have hsep : ∀ᶠ y in 𝓝 x, ∀ d ∈ hfin.toFinset, d ≠ x → (d < y ↔ d < x) :=
      (hfin.toFinset.eventually_all).2 fun d _ => by
        rcases lt_trichotomy d x with h | h | h
        · filter_upwards [Ioi_mem_nhds h] with y hy _ using iff_of_true hy h
        · exact Eventually.of_forall fun y hne => absurd h hne
        · filter_upwards [Iio_mem_nhds h] with y hy _ using
            iff_of_false (not_lt.2 hy.le) (not_lt.2 h.le)
    filter_upwards [hsep, Ioo_mem_nhds hp hq] with y hy hyI
    rcases lt_trichotomy y x with hlt | rfl | hgt
    · have hly : l y = l x := by
        obtain ⟨w, hw, hwI⟩ := ((hl y).and (Ioo_mem_nhdsLT hyI.1)).exists
        rw [← hw]
        exact hpl ⟨hwI.1, hwI.2.trans hlt⟩
      have hS : (hfin.toFinset.filter (· < y)) = hfin.toFinset.filter (· < x) :=
        Finset.filter_congr fun d hd => by
          by_cases h : d = x
          · exact iff_of_false (h ▸ not_lt.2 hlt.le) (h ▸ lt_irrefl x)
          · exact hy d hd h
      simp only [hg, hly, hS]
    · rfl
    · have hly : l y = r x := by
        obtain ⟨w, hw, hwI⟩ := ((hl y).and (Ioo_mem_nhdsLT hgt)).exists
        rw [← hw]
        exact hqr ⟨hwI.1, hwI.2.trans hyI.2⟩
      have hsum : ∑ d ∈ hfin.toFinset with d < y, j d =
          (∑ d ∈ hfin.toFinset with d < x, j d) + j x := by
        simp only [Finset.sum_filter]
        rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
        by_cases hx : x ∈ hfin.toFinset
        · rw [Finset.sum_eq_single_of_mem x hx fun d hd hne => by
            simp only [hy d hd hne, sub_self]]
          simp [hgt]
        · rw [Finset.sum_eq_zero fun d hd => by
            simp only [hy d hd (fun h => hx (h ▸ hd)), sub_self]]
          exact (by simpa using hx : j x = 0).symm
      simp only [hg, hly, hsum, hj x]
      abel
  have hzero : ∀ x, x < a ∨ b < x → l x = 0 := fun x hx => by
    have h : (Icc a b)ᶜ ∈ 𝓝 x := isClosed_Icc.isOpen_compl.mem_nhds fun h =>
      hx.elim (not_lt.2 h.1) (not_lt.2 h.2)
    obtain ⟨w, hw, hwI⟩ := ((hl x).and (mem_nhdsWithin_of_mem_nhds h)).exists
    rw [← hw, hsupp w hwI]
  have hmem : ∀ d ∈ hfin.toFinset, d ∈ Icc a b := fun d hd =>
    by_contra fun h => ((Set.Finite.mem_toFinset _).1 hd) (hout d h)
  have hconst := hg'.apply_eq_of_preconnectedSpace (a - 1) (b + 1)
  simp only [hg] at hconst
  rw [hzero _ (Or.inl (by linarith)), hzero _ (Or.inr (by linarith)),
    Finset.filter_false_of_mem (fun d hd => not_lt.2 (by have := (hmem d hd).1; linarith)),
    Finset.filter_true_of_mem (fun d hd => by have := (hmem d hd).2; linarith)] at hconst
  simpa using hconst.symm

end Topology
