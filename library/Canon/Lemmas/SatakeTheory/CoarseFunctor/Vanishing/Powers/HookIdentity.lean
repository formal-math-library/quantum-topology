import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Option

/-!
# Symmetric and alternating sums of an action of permutations

Let the permutations of a set `K` act on an object, with endomorphism ring `R`.  A finite subset `A`
of `K` gives the sums `∑ ρ σ` and `∑ sign σ • ρ σ` over the permutations of `A`.  They are multiples
of the projections to the invariants and to the alternating part.  Adding a point to `A` multiplies
them by `1 ± ∑ ρ (swap i j)`.  So alternating powers and symmetric powers of one object form a
Koszul complex.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.symSum`, `SatakeTheory.CoarseFunctor.altSum`.
* `SatakeTheory.CoarseFunctor.altSum_mul_symSum_eq_zero`.
-/

open Equiv Finset

namespace SatakeTheory.CoarseFunctor

variable {K R : Type*} [DecidableEq K] [Ring R] (ρ : Perm K →* R) (A B : Finset K)

/-- The sum of the actions of the permutations of a finite subset. -/
def symSum : R :=
  ∑ σ : Perm A, ρ (Perm.ofSubtype σ)

/-- The alternating sum of the actions of the permutations of a finite subset. -/
def altSum : R :=
  ∑ σ : Perm A, (Perm.sign σ : ℤ) • ρ (Perm.ofSubtype σ)

variable {A B}

/-- A permutation of a set with one more point moves this point to its place and permutes the
rest. -/
theorem ofSubtype_insert {j : K} (hj : j ∉ A) (o : Option A) (σ : Perm A) :
    Perm.ofSubtype ((subtypeInsertEquivOption hj).symm.permCongr
      (Perm.decomposeOption.symm (o, σ))) =
      swap (o.elim j Subtype.val) j * Perm.ofSubtype σ := by
  have h (y : Option A) : ((subtypeInsertEquivOption hj).symm (swap none o y)).1 =
      swap (o.elim j Subtype.val) j (y.elim j Subtype.val) := by
    have hA {y : K} (hy : y ∈ A) : y ≠ j := fun e => hj (e ▸ hy)
    rcases o with _ | ⟨o, ho⟩ <;> rcases y with _ | ⟨y, hy⟩
    · simp [subtypeInsertEquivOption]
    · simp [subtypeInsertEquivOption]
    · simp [subtypeInsertEquivOption]
    · rw [swap_apply_def]
      by_cases hyo : y = o
      · simp [subtypeInsertEquivOption, hyo]
      · simp [subtypeInsertEquivOption, hyo, swap_apply_of_ne_of_ne hyo (hA hy)]
  ext x
  by_cases hx : x ∈ insert j A
  · rw [Perm.ofSubtype_apply_of_mem _ hx, Perm.mul_apply]
    refine (h _).trans (congrArg _ ?_)
    obtain rfl | hx := mem_insert.1 hx
    · rw [Perm.ofSubtype_apply_of_not_mem _ hj]
      simp [subtypeInsertEquivOption]
    · rw [Perm.ofSubtype_apply_of_mem _ hx]
      have : x ≠ j := fun e => hj (e ▸ hx)
      simp [subtypeInsertEquivOption, this]
  · rw [mem_insert, not_or] at hx
    rw [Perm.ofSubtype_apply_of_not_mem _ (by simp [hx]), Perm.mul_apply,
      Perm.ofSubtype_apply_of_not_mem _ hx.2, swap_apply_of_ne_of_ne _ hx.1]
    rcases o with _ | o
    · exact hx.1
    · exact fun e => hx.2 (e ▸ o.2)

/-- The sum over the permutations of a set with one more point, for both characters. -/
theorem sum_perm_insert {j : K} (hj : j ∉ A) (c : ℤˣ →* ℤ) :
    ∑ σ : Perm ↥(insert j A), c (Perm.sign σ) • ρ (Perm.ofSubtype σ) =
      (1 + c (-1) • ∑ i ∈ A, ρ (swap i j)) *
        ∑ σ : Perm A, c (Perm.sign σ) • ρ (Perm.ofSubtype σ) := by
  rw [← ((Perm.decomposeOption (α := A)).symm.trans
    (subtypeInsertEquivOption hj).symm.permCongr).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_option, add_mul, one_mul]
  congr 1
  · refine sum_congr rfl fun σ _ => ?_
    rw [trans_apply, ofSubtype_insert, Perm.sign_permCongr]
    simp [← Perm.one_def]
  · rw [smul_mul_assoc, sum_mul, ← sum_coe_sort A, Finset.smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, Finset.smul_sum]
    refine sum_congr rfl fun σ _ => ?_
    have hi : i.1 ≠ j := fun e => hj (e ▸ i.2)
    rw [trans_apply, ofSubtype_insert, Perm.sign_permCongr, map_mul, mul_smul_comm, smul_smul,
      ← map_mul c]
    simp

theorem symSum_insert {j : K} (hj : j ∉ A) :
    symSum ρ (insert j A) = (1 + ∑ i ∈ A, ρ (swap i j)) * symSum ρ A := by
  simpa [symSum] using sum_perm_insert ρ hj 1

theorem altSum_insert {j : K} (hj : j ∉ A) :
    altSum ρ (insert j A) = (1 - ∑ i ∈ A, ρ (swap i j)) * altSum ρ A := by
  simpa [altSum, sub_eq_add_neg] using sum_perm_insert ρ hj (Units.coeHom ℤ)

theorem commute_altSum_symSum (h : Disjoint A B) : Commute (altSum ρ A) (symSum ρ B) := by
  refine Commute.sum_left _ _ _ fun σ _ => (Commute.sum_right _ _ _ fun τ _ => ?_).smul_left _
  refine (Perm.Disjoint.commute fun x => ?_).map ρ
  by_cases hx : x ∈ A
  · exact .inr (Perm.ofSubtype_apply_of_not_mem _ (disjoint_left.1 h hx))
  · exact .inl (Perm.ofSubtype_apply_of_not_mem _ hx)

/-- The identity of Koszul's complex. -/
theorem sum_altSum_symSum (h : Disjoint A B) :
    (∑ j ∈ B, altSum ρ (insert j A)) * symSum ρ B + (∑ i ∈ A, symSum ρ (insert i B)) * altSum ρ A =
      (A.card + B.card) • (altSum ρ A * symSum ρ B) := by
  rw [sum_congr rfl fun j hj => altSum_insert ρ (disjoint_right.1 h hj),
    sum_congr rfl fun i hi => symSum_insert ρ (disjoint_left.1 h hi), ← sum_mul, ← sum_mul,
    mul_assoc, mul_assoc, ← (commute_altSum_symSum ρ h).eq, ← add_mul, sum_sub_distrib,
    sum_add_distrib, sum_comm, sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [swap_comm]]
  simp [add_comm, nsmul_eq_mul]

/-- **Koszul's complex.** If the alternating sums over `A` and a point of `B` and the symmetric sums
over `B` and a point of `A` vanish, then so does the product of the sums over `A` and `B`. -/
theorem altSum_mul_symSum_eq_zero [Algebra ℚ R] (h : Disjoint A B) (hAB : 0 < A.card + B.card)
    (hA : ∀ j ∈ B, altSum ρ (insert j A) = 0) (hB : ∀ i ∈ A, symSum ρ (insert i B) = 0) :
    altSum ρ A * symSum ρ B = 0 := by
  have : IsAddTorsionFree R := .of_module_rat R
  refine nsmul_right_injective hAB.ne' ((sum_altSum_symSum ρ h).symm.trans ?_)
  simp [sum_eq_zero hA, sum_eq_zero hB]

end SatakeTheory.CoarseFunctor
