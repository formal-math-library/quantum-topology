/-
No zigzag loops in the complex of a fingered diagram.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Relation
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# No zigzag loops among the generators of a fingered diagram

The closed pieces of a separated diagram form a forest, each with a finger pushed into it from
the edge to its parent.  A generator `a` of one half is paired with `e a` by the bigon at the end
of the finger of its pivot piece.  A loop of counted classes `a → e a'` and bigons gives a
periodic class of index zero whose domain is non-negative off the finger of the pivot.  Such a
domain is a combination of the pieces with coefficients that decrease from the pivot; the choice
of the pivot makes such a combination of index zero vanish, and then the counted classes lie in
the finger, so they are the bigons.

The statements here are combinatorial: a class is given by its domain and its index.

## Main results

* `Sutured.eq_zero_of_decreasing_of_sum_mul_eq_zero`: the hypothesis from the pivot.
* `Sutured.eq_zero_of_nonneg_off_strip`
* `Sutured.not_transGen_of_fingers`
-/

namespace Sutured

variable {κ : Type*} [Fintype κ] {parent : κ → Option κ}

/-- A non-negative weight on a forest that decreases away from `C₀` has negative pairing with
`c`, unless it is zero, when every subtree at `C₀` has negative `c`. -/
theorem eq_zero_of_decreasing_of_sum_mul_eq_zero
    (hwf : WellFounded fun p C => parent C = some p) (c m : κ → ℤ) (C₀ : κ) (hm : 0 ≤ m)
    (hdec : ∀ C, C ≠ C₀ → m C ≤ (parent C).elim 0 m)
    (hneg : ∀ T : Finset κ, C₀ ∈ T →
      (∀ C ∈ T, C ≠ C₀ → ∃ p ∈ T, parent C = some p) → ∑ C ∈ T, c C < 0)
    (hsum : ∑ C, m C * c C = 0) : m = 0 := by
  classical
  have hle : ∀ C, m C ≤ m C₀ := fun C => by
    induction C using hwf.induction with
    | h C ih =>
      obtain rfl | h := eq_or_ne C C₀
      · exact le_rfl
      · refine (hdec C h).trans ?_
        cases hp : parent C with
        | none => exact hm C₀
        | some p => exact ih p hp
  have hlayer : ∀ C, ∑ t ∈ Finset.Icc 1 (m C₀), (if t ≤ m C then c C else 0) = m C * c C := by
    intro C
    have h : (Finset.Icc 1 (m C₀)).filter (· ≤ m C) = Finset.Icc 1 (m C) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have := hle C
      omega
    rw [← Finset.sum_filter, h, Finset.sum_const, Int.card_Icc, nsmul_eq_mul,
      Int.toNat_of_nonneg (by linarith [show 0 ≤ m C from hm C])]
    ring
  by_contra hne
  have hpos : 1 ≤ m C₀ := by
    by_contra h
    exact hne (funext fun C =>
      le_antisymm ((hle C).trans (show m C₀ ≤ 0 by omega)) (hm C))
  rw [← Finset.sum_congr rfl fun C _ => hlayer C, Finset.sum_comm] at hsum
  refine (Finset.sum_neg (fun t ht => ?_) ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hpos⟩⟩).ne hsum
  obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.1 ht
  rw [← Finset.sum_filter]
  refine hneg _ (by simp [ht2]) fun C hC hC₀ => ?_
  have hCt : t ≤ m C := (Finset.mem_filter.1 hC).2
  have := hdec C hC₀
  cases hp : parent C with
  | none => simp only [hp, Option.elim_none] at this; omega
  | some p =>
    simp only [hp, Option.elim_some] at this
    exact ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ p, by omega⟩, rfl⟩

variable {G A S : Type*} {ι e : A → G} {cls : G → G → (S → ℤ) → ℤ → Prop} {B : A → S → ℤ}
  {strip : κ → Set S} {pivot : A → κ} {step : A → A → Prop}

omit [Fintype κ] in
/-- A zigzag of counted classes and bigons is a class of index zero between elements with one
pivot, whose domain is non-negative off the finger of that pivot. -/
theorem exists_class_of_transGen
    (htrans : ∀ {x y z D E μ ν}, cls x y D μ → cls y z E ν → cls x z (D + E) (μ + ν))
    (hsymm : ∀ {x y D μ}, cls x y D μ → cls y x (-D) (-μ))
    (hB : ∀ a, cls (ι a) (e a) (B a) 1) (hBstrip : ∀ a p, p ∉ strip (pivot a) → B a p = 0)
    (hpivot : ∀ {a a' D μ}, cls (ι a) (ι a') D μ → pivot a' = pivot a)
    (hstep : ∀ {a a'}, step a a' → ∃ D, cls (ι a) (e a') D 1 ∧ 0 ≤ D)
    {a a' : A} (h : Relation.TransGen step a a') :
    ∃ D, cls (ι a) (ι a') D 0 ∧ pivot a' = pivot a ∧ ∀ p ∉ strip (pivot a), 0 ≤ D p := by
  have one : ∀ {a a'}, step a a' → ∃ D, cls (ι a) (ι a') D 0 ∧ pivot a' = pivot a ∧
      ∀ p ∉ strip (pivot a), 0 ≤ D p := by
    intro a a' h
    obtain ⟨D, hD, hD0⟩ := hstep h
    have hc := htrans hD (hsymm (hB a'))
    have hp := hpivot hc
    refine ⟨D + -B a', by simpa using hc, hp, fun p hpS => ?_⟩
    rw [Pi.add_apply, Pi.neg_apply, hBstrip a' p (hp ▸ hpS), neg_zero, add_zero]
    exact hD0 p
  induction h with
  | single h => exact one h
  | tail _ h ih =>
    obtain ⟨D, hD, hp, hD0⟩ := ih
    obtain ⟨E, hE, hq, hE0⟩ := one h
    exact ⟨D + E, by simpa using htrans hD hE, hq.trans hp,
      fun p hpS => add_nonneg (hD0 p hpS) (hE0 p (hp ▸ hpS))⟩

/-- A class of index zero from a source to itself whose domain is non-negative off the finger of
the pivot has domain zero. -/
theorem eq_zero_of_nonneg_off_strip
    (dom : κ → S → ℤ) (c : A → κ → ℤ)
    (spots : Set S) (sample tip : κ → S) (hspots : ∀ p ∈ spots, ∀ C, p ∉ strip C)
    (hsample : ∀ C C', sample C ∉ strip C') (htip : ∀ C C', C ≠ C' → tip C ∉ strip C')
    (hdomSample : ∀ (m : κ → ℤ) C, ∑ C', m C' * dom C' (sample C) = m C)
    (hdomTip : ∀ (m : κ → ℤ) C, ∑ C', m C' * dom C' (tip C) = (parent C).elim 0 m - m C)
    (hspan : ∀ {a D μ}, cls (ι a) (ι a) D μ → (∀ p ∈ spots, 0 ≤ D p) →
      ∃ m : κ → ℤ, (∀ p, D p = ∑ C, m C * dom C p) ∧ μ = ∑ C, m C * c a C)
    (hzero : ∀ a (m : κ → ℤ), 0 ≤ m → (∀ C, C ≠ pivot a → m C ≤ (parent C).elim 0 m) →
      ∑ C, m C * c a C = 0 → m = 0)
    {a : A} {D : S → ℤ} (hD : cls (ι a) (ι a) D 0)
    (hoff : ∀ p ∉ strip (pivot a), 0 ≤ D p) : D = 0 := by
  obtain ⟨m, hm, hμ⟩ := hspan hD fun p hp => hoff p (hspots p hp _)
  have hm0 : m = 0 := hzero a m
    (fun C => by simpa [hm, hdomSample] using hoff _ (hsample C (pivot a)))
    (fun C hC => by simpa [hm, hdomTip] using hoff _ (htip C (pivot a) hC)) hμ.symm
  exact funext fun p => by simp [hm p, hm0]

omit [Fintype κ] in
/-- In a fingered diagram the counted classes from the sources to the targets of other sources
admit no loop. -/
theorem not_transGen_of_fingers
    (htrans : ∀ {x y z D E μ ν}, cls x y D μ → cls y z E ν → cls x z (D + E) (μ + ν))
    (hsymm : ∀ {x y D μ}, cls x y D μ → cls y x (-D) (-μ))
    (hB : ∀ a, cls (ι a) (e a) (B a) 1) (hBstrip : ∀ a p, p ∉ strip (pivot a) → B a p = 0)
    (hpivot : ∀ {a a' D μ}, cls (ι a) (ι a') D μ → pivot a' = pivot a)
    (hstep : ∀ {a a'}, step a a' → a ≠ a' ∧ ∃ D, cls (ι a) (e a') D 1 ∧ 0 ≤ D)
    (hvanish : ∀ {a D}, cls (ι a) (ι a) D 0 → (∀ p ∉ strip (pivot a), 0 ≤ D p) → D = 0)
    (hrigid : ∀ {a a' D}, cls (ι a) (e a') D 1 → pivot a' = pivot a →
      (∀ p ∉ strip (pivot a), D p = 0) → a = a')
    (a : A) : ¬ Relation.TransGen step a a := by
  intro h
  obtain ⟨b, hab, hba⟩ := (Relation.TransGen.head'_iff).1 h
  obtain ⟨hne, D₁, hD₁, hD₁0⟩ := hstep hab
  have hc₁ := htrans hD₁ (hsymm (hB b))
  have hb : pivot b = pivot a := hpivot hc₁
  obtain ⟨D₂, hD₂, hD₂0⟩ : ∃ D₂, cls (ι a) (ι a) ((D₁ + -B b) + D₂) 0 ∧
      ∀ p ∉ strip (pivot a), 0 ≤ D₂ p := by
    rcases Relation.reflTransGen_iff_eq_or_transGen.1 hba with rfl | hba
    · exact ⟨0, by simpa using hc₁, fun _ _ => le_rfl⟩
    · obtain ⟨D₂, hD₂, -, hD₂0⟩ := exists_class_of_transGen htrans hsymm hB hBstrip hpivot
        (fun h => (hstep h).2) hba
      exact ⟨D₂, by simpa using htrans hc₁ hD₂, hb ▸ hD₂0⟩
  have hoff : ∀ p ∉ strip (pivot a), 0 ≤ ((D₁ + -B b) + D₂) p := fun p hp => by
    rw [Pi.add_apply, Pi.add_apply, Pi.neg_apply, hBstrip b p (hb.symm ▸ hp), neg_zero,
      add_zero]
    exact add_nonneg (hD₁0 p) (hD₂0 p hp)
  refine hne (hrigid hD₁ hb fun p hp => ?_)
  have h0 := congrFun (hvanish hD₂ hoff) p
  simp only [Pi.zero_apply, Pi.add_apply, Pi.neg_apply, hBstrip b p (hb.symm ▸ hp), neg_zero,
    add_zero] at h0
  linarith [hD₁0 p, hD₂0 p hp, show (0 : S → ℤ) p = 0 from rfl]

end Sutured
