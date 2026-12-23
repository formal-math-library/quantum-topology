/-
The products over the cycles of a permutation of the values of a sequence at their lengths.
-/
import Canon.Lemmas.InvariantTheory.PermTrace
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Group

/-!
# Cycle weights

For a sequence `p` in a commutative monoid the cycle weight of a permutation is the product, over
its cycles, fixed points included, of `p r`, `r` the length of the cycle: the power sum of the
cycle type when `p r` is the `r`-th power sum.

* `Equiv.Perm.cycleWeight`: the cycle weight.
* `Equiv.Perm.cycleWeight_conj`, `Equiv.Perm.cycleWeight_sumCongr`: it is invariant under
  conjugation and multiplicative for disjoint unions.
* `Equiv.Perm.cycleWeight_eq_of_cyclic_blocks`: when a permutation moves `k + 1` blocks cyclically
  and acts by `g` on one of the steps, its cycles are those of `g` with `k + 1` times the length.
-/

namespace Equiv.Perm

open Function InvariantTheory
open scoped Fin.NatCast

universe u u' w

variable {A : Type w} [CommMonoid A] {α : Type u} [Fintype α] {β : Type u'} [Fintype β]

/-- The product over the cycles of `σ`, fixed points included, of the value of `p` at the length
of the cycle. -/
noncomputable def cycleWeight (p : ℕ → A) (σ : Equiv.Perm α) : A :=
  permTrace (fun x : Multiplicative ℕ => p x.toAdd) (fun a b => by rw [mul_comm]) σ
    fun _ => Multiplicative.ofAdd 1

/-- The cycle weight does not change when the points are renamed. -/
theorem cycleWeight_permCongr (p : ℕ → A) (e : α ≃ β) (σ : Equiv.Perm α) :
    cycleWeight p (e.permCongr σ) = cycleWeight p σ :=
  permTrace_relabel _ _ e σ _

/-- Conjugate permutations have the same cycle weight. -/
theorem cycleWeight_conj (p : ℕ → A) (π σ : Equiv.Perm α) :
    cycleWeight p (π * σ * π⁻¹) = cycleWeight p σ := by
  rw [← cycleWeight_permCongr p π σ]
  rfl

/-- The cycle weight of `σ * τ` is that of `τ * σ`. -/
theorem cycleWeight_mul_comm (p : ℕ → A) (σ τ : Equiv.Perm α) :
    cycleWeight p (σ * τ) = cycleWeight p (τ * σ) := by
  rw [← cycleWeight_conj p σ (τ * σ)]
  congr 1
  group

/-- The cycle weight of a permutation of no points is `1`. -/
theorem cycleWeight_of_isEmpty [IsEmpty α] (p : ℕ → A) (σ : Equiv.Perm α) : cycleWeight p σ = 1 :=
  permTrace_of_isEmpty _ _ _ _

/-- The cycle weight of a disjoint union is the product of the cycle weights. -/
theorem cycleWeight_sumCongr (p : ℕ → A) (σ : Equiv.Perm α) (τ : Equiv.Perm β) :
    cycleWeight p (Equiv.Perm.sumCongr σ τ) = cycleWeight p σ * cycleWeight p τ :=
  permTrace_sumCongr _ _ σ τ _

/-- The product along an orbit of labels that are all `1` counts the steps. -/
theorem orbitProd_ofAdd_one {γ : Type*} (σ : Equiv.Perm γ) (j : ℕ) (c : γ) :
    InvariantTheory.orbitProd σ (fun _ => Multiplicative.ofAdd (1 : ℕ)) j c =
      Multiplicative.ofAdd j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [orbitProd_succ, ih, ← ofAdd_add]

/-- **Blocks moved cyclically.**  Let `σ` send the place `(j, x)` of `k + 1` blocks to the place
`(j + 1, g x)` for `j = 0` and to `(j + 1, x)` otherwise, in a numbering `e` of the places.  Then
the cycle weight of `σ` is the cycle weight of `g` for the sequence `r ↦ p ((k + 1) r)`. -/
theorem cycleWeight_eq_of_cyclic_blocks (p : ℕ → A) {k : ℕ} (σ : Equiv.Perm α) (g : Equiv.Perm β)
    (e : Fin (k + 1) × β ≃ α)
    (h : ∀ j x, σ (e (j, x)) = e (j + 1, if j = 0 then g x else x)) :
    cycleWeight p σ = cycleWeight (fun r => p ((k + 1) * r)) g := by
  have hstep : ∀ (y : β) (i : ℕ), i ≤ k → ∀ x, g x = y →
      σ^[i + 1] (e (0, x)) = e (((i + 1 : ℕ) : Fin (k + 1)), y) := by
    intro y i hi x hx
    induction i with
    | zero => rw [iterate_one, h, if_pos rfl, hx]; simp
    | succ i ih =>
      rw [iterate_succ_apply', ih (by omega), h, if_neg, ← Nat.cast_succ]
      intro h0
      rw [Fin.natCast_eq_zero] at h0
      exact absurd (Nat.le_of_dvd (Nat.succ_pos i) h0) (by omega)
  have hround : ∀ (q : ℕ) x, σ^[(k + 1) * q] (e (0, x)) = e (0, g^[q] x) := by
    intro q x
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, Nat.add_comm, iterate_add_apply, ih, hstep _ k le_rfl _ rfl,
        Fin.natCast_self, ← iterate_succ_apply' g q x]
  have hiter : ∀ (N : ℕ) x, σ^[N] (e (0, x)) =
      e ((N : Fin (k + 1)), g^[(N + k) / (k + 1)] x) := by
    intro N x
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < k + 1 ∧ N = (k + 1) * q + r :=
      ⟨N / (k + 1), N % (k + 1), Nat.mod_lt _ (Nat.succ_pos k), (Nat.div_add_mod N (k + 1)).symm⟩
    rw [Nat.add_assoc ((k + 1) * q) r k, Nat.mul_add_div (Nat.succ_pos k),
      Nat.add_comm ((k + 1) * q) r]
    rcases r with _ | i
    · rw [Nat.zero_add, Nat.zero_add, Nat.div_eq_of_lt (Nat.lt_succ_self k)]
      simp only [Nat.add_zero, hround]
      congr 2
      exact (Fin.natCast_eq_zero.2 (dvd_mul_right _ _)).symm
    · have hdiv : (i + 1 + k) / (k + 1) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [hdiv, iterate_add_apply, hround, hstep _ i (by omega) _ rfl,
        ← iterate_succ_apply' g q x]
      congr 2
      simp [Nat.cast_add]
  have hper : ∀ (N : ℕ) x, σ^[N] (e (0, x)) = e (0, x) ↔ (k + 1) * minimalPeriod g x ∣ N := by
    intro N x
    constructor
    · intro hN
      rw [hiter, e.apply_eq_iff_eq, Prod.mk.injEq, Fin.natCast_eq_zero] at hN
      obtain ⟨q, rfl⟩ := hN.1
      have h2 := hN.2
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.succ_pos k),
        Nat.div_eq_of_lt (Nat.lt_succ_self k), Nat.zero_add] at h2
      exact Nat.mul_dvd_mul_left _ (isPeriodicPt_iff_minimalPeriod_dvd.1 h2)
    · rintro ⟨q, rfl⟩
      rw [mul_assoc, hround]
      congr 2
      exact isPeriodicPt_iff_minimalPeriod_dvd.2 (dvd_mul_right _ q)
  have hmp : ∀ x, minimalPeriod σ (e (0, x)) = (k + 1) * minimalPeriod g x := fun x =>
    Nat.dvd_antisymm (isPeriodicPt_iff_minimalPeriod_dvd.1 ((hper _ x).2 dvd_rfl))
      ((hper _ x).1 iterate_minimalPeriod)
  have hsame : ∀ x y, σ.SameCycle (e (0, x)) (e (0, y)) ↔ g.SameCycle x y := by
    intro x y
    rw [sameCycle_iff_exists_iterate, sameCycle_iff_exists_iterate]
    constructor
    · rintro ⟨N, hN⟩
      rw [hiter, e.apply_eq_iff_eq, Prod.mk.injEq] at hN
      exact ⟨_, hN.2⟩
    · rintro ⟨q, rfl⟩
      exact ⟨(k + 1) * q, hround q x⟩
  let F : Cycles g → Cycles σ :=
    Quotient.map (fun x => e (0, x)) fun x y hxy => (hsame x y).2 hxy
  have hF : Bijective F := by
    constructor
    · intro q r hqr
      induction q using Quotient.inductionOn with
      | h x => induction r using Quotient.inductionOn with
        | h y => exact Quotient.sound ((hsame x y).1 (Quotient.exact hqr))
    · intro q
      induction q using Quotient.inductionOn with
      | h a =>
        obtain ⟨⟨j, y⟩, rfl⟩ := e.surjective a
        by_cases hj : j = 0
        · subst hj
          exact ⟨⟦y⟧, rfl⟩
        refine ⟨⟦g.symm y⟧, Quotient.sound ((sameCycle_iff_exists_iterate σ _ _).2
          ⟨j.val - 1 + 1, ?_⟩)⟩
        rw [hstep y (j.val - 1) (by have := j.isLt; omega) _ (g.apply_symm_apply y),
          Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (Fin.val_ne_zero_iff.2 hj)),
          Fin.cast_val_eq_self]
  unfold cycleWeight permTrace
  refine (Fintype.prod_bijective F hF _ _ fun q => ?_).symm
  induction q using Quotient.inductionOn with
  | h x =>
    change cycleTrace _ g _ x = cycleTrace _ σ _ (e (0, x))
    simp only [cycleTrace, orbitProd_ofAdd_one, toAdd_ofAdd, hmp]

end Equiv.Perm
