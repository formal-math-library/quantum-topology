/-
Divisors with values in a lattice, modulo functions.
-/
import Canon.Lemmas.StatementNotions.EtaleCohomology.CurveClassGroup.Basic

/-!
# Divisors with values in a lattice

Let `X` be a free abelian group of finite rank.  A divisor with values in its dual is that of a
rational section of a torus bundle, and its sum is the type of the bundle.  If the type lies in a
subgroup `Q` of finite index, then some rational section has a divisor with all its values in `Q`.

## Main results

* `CurveField.exists_eq_add_principal`.
-/

open AlgebraicSet
open Multiplicative (ofAdd)

namespace CurveField

variable {k K : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K]
  [IsCurveField k K]

/-- **A divisor whose sum lies in a subgroup of finite index has its values there, up to
functions.** -/
theorem exists_eq_add_principal {X : Type*} [AddCommGroup X] {Q : AddSubgroup (X →+ ℤ)}
    (hQ : Q.FiniteIndex) {D : Place k K →₀ X →+ ℤ} (hD : D.sum (fun _ l => l) ∈ Q) :
    ∃ (p : Multiplicative X →* K) (D' : Place k K →₀ X →+ ℤ),
      (∀ x, D' x ∈ Q) ∧ ∀ x χ, D x χ = D' x χ + ord x (p (ofAdd χ)) := by
  classical
  obtain ⟨t, ht⟩ := exists_transcendental (k := k) (K := K)
  obtain ⟨O, -⟩ := exists_notMem_ring (K := K) ht
  choose f hf e he using fun x => StatementNotions.CurveField.Divisible.exists_ord_eq
    (Nat.cast_ne_zero.2 hQ.index_ne_zero) x O
  refine ⟨{ toFun := fun χ => ∏ x ∈ D.support, f x ^ D x χ.toAdd, map_one' := ?_, map_mul' := ?_ },
    D - ∑ x ∈ D.support, (principal (f x)).mapRange (· • D x) (zero_smul _ _), fun y => ?_,
    fun y χ => ?_⟩
  · simp
  · intro χ ψ
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun x _ => by rw [toAdd_mul, map_add, zpow_add₀ (hf x)]
  · have h : ∑ x ∈ D.support, Finsupp.single x (1 : ℤ) y • D x = D y := by
      rw [Finset.sum_eq_single y (fun x _ hx => by rw [Finsupp.single_eq_of_ne' hx, zero_smul])
        fun hy => by rw [Finsupp.notMem_support_iff.1 hy, smul_zero], Finsupp.single_eq_same,
        one_smul]
    rw [Finsupp.sub_apply, Finsupp.finsetSum_apply]
    simp only [Finsupp.mapRange_apply, principal_apply, he, add_smul, sub_smul, mul_smul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, h]
    rw [← sub_sub, sub_sub_cancel, natCast_zsmul]
    exact sub_mem (zsmul_mem hD _) (Q.nsmul_index_mem _)
  · have h (s : Finset (Place k K)) :
        ord y (∏ x ∈ s, f x ^ D x χ) = ∑ x ∈ s, ord y (f x) * D x χ := by
      induction s using Finset.induction_on with
      | empty => rw [Finset.prod_empty, ord_one, Finset.sum_empty]
      | insert x s hx ih =>
        rw [Finset.prod_insert hx, Finset.sum_insert hx, ord_mul y (zpow_ne_zero _ (hf x))
          (Finset.prod_ne_zero_iff.2 fun x _ => zpow_ne_zero _ (hf x)), ih, ord_zpow, mul_comm]
    refine (sub_add_cancel (D y χ) _).symm.trans (congrArg₂ (· + ·) ?_ (h _).symm)
    simp

end CurveField
