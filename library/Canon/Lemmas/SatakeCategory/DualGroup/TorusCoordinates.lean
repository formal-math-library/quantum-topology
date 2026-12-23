/-
Coordinate rings spanned by group-like elements, with connected spectrum.
-/
import Canon.Lemmas.AffineGroupScheme.Connected
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Coalgebra.GroupLike
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.HopfAlgebra.GroupLike

/-!
# Connected diagonalisable groups are tori

A Hopf algebra of finite type spanned by group-like elements is the group algebra of these
elements. In characteristic zero a character of finite order gives an idempotent, so if the
spectrum is connected the characters have no torsion and the algebra is a domain.

## Main results

* `SatakeCategory.isDomain_of_span_groupLike`: the algebra is a domain.
-/

noncomputable section

open Coalgebra

universe u v

namespace SatakeCategory

variable {k : Type u} [Field k] {A : Type v} [CommRing A] [HopfAlgebra k A]

/-- In characteristic zero a connected group has no non-trivial character of finite order. -/
theorem isMulTorsionFree_groupLike [CharZero k] [ConnectedSpace (PrimeSpectrum A)] :
    IsMulTorsionFree (GroupLike k A) := by
  classical
  refine isMulTorsionFree_iff_not_isOfFinOrder.2 fun γ hγ hfin => hγ ?_
  set d := orderOf γ with hd
  have hdpos : 0 < d := hfin.orderOf_pos
  set s : A := ∑ i ∈ Finset.range d, (γ ^ i : GroupLike k A).val with hs
  have hmul : γ.val * s = s := by
    rw [hs, Finset.mul_sum]
    simp only [← GroupLike.val_mul, ← pow_succ']
    have h := Finset.sum_range_succ' (fun i => (γ ^ i : GroupLike k A).val) d
    rw [Finset.sum_range_succ, pow_orderOf_eq_one, pow_zero] at h
    exact (add_right_cancel h).symm
  have hpow : ∀ i, (γ ^ i : GroupLike k A).val * s = s := fun i => by
    induction i with
    | zero => rw [pow_zero, GroupLike.val_one, one_mul]
    | succ i ih => rw [pow_succ, GroupLike.val_mul, mul_assoc, hmul, ih]
  have hss : s * s = (d : k) • s := by
    conv_lhs => rw [hs, Finset.sum_mul]
    simp only [← hs, hpow, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
  have hd0 : (d : k) ≠ 0 := Nat.cast_ne_zero.2 hdpos.ne'
  have hidem : IsIdempotentElem ((d : k)⁻¹ • s) := by
    rw [IsIdempotentElem, smul_mul_smul_comm, hss, smul_smul, mul_assoc, inv_mul_cancel₀ hd0,
      mul_one]
  have hε : counit (R := k) s = (d : k) := by
    rw [hs, map_sum]
    simp only [(γ ^ _ : GroupLike k A).2.counit_eq_one, Finset.sum_const, Finset.card_range,
      nsmul_one]
  have hone : (d : k)⁻¹ • s = 1 := by
    rcases ((AlgebraicGeometry.AffineGroupScheme.ConnectedExample.connectedSpace_primeSpectrum_iff
      A).1 inferInstance).2 _ hidem with h | h
    · have := congrArg (counit (R := k)) h
      rw [map_smul, hε, smul_eq_mul, inv_mul_cancel₀ hd0, map_zero] at this
      exact absurd this one_ne_zero
    · exact h
  have hone' : s = (d : k) • (1 : A) := by rw [← hone, smul_smul, mul_inv_cancel₀ hd0, one_smul]
  by_contra hne
  have hinj : Set.InjOn (fun i => γ ^ i) (Finset.range d : Set ℕ) := fun i hi j hj h =>
    pow_injOn_Iio_orderOf (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h
  have hlc : Finsupp.linearCombination k (GroupLike.val (R := k) (A := A))
      ((∑ i ∈ Finset.range d, Finsupp.single (γ ^ i) 1) - Finsupp.single 1 (d : k)) = 0 := by
    simp [map_sub, map_sum]
    rw [sub_eq_zero, ← hone', hs]
    simp
  have h0 := DFunLike.congr_fun
    (linearIndependent_iff.1 linearIndep_groupLikeVal _ hlc) γ
  have hd1 : 1 < d := by
    rcases Nat.lt_or_ge 1 d with h | h
    · exact h
    · exact absurd (orderOf_eq_one_iff.1 (le_antisymm h hdpos)) hne
  rw [Finsupp.sub_apply, Finsupp.finsetSum_apply, Finset.sum_eq_single 1,
    Finsupp.single_apply, if_pos (pow_one γ), Finsupp.single_apply, if_neg (Ne.symm hne),
    Finsupp.zero_apply, sub_zero] at h0
  · exact one_ne_zero h0
  · intro i hi hi1
    rw [Finsupp.single_apply, if_neg]
    intro h
    exact hi1 (hinj hi (Finset.mem_coe.2 (Finset.mem_range.2 hd1)) (h.trans (pow_one γ).symm))
  · exact fun h => absurd (Finset.mem_range.2 hd1) h

/-- A connected diagonalisable affine algebraic group in characteristic zero has a domain as its
coordinate ring. -/
theorem isDomain_of_span_groupLike [CharZero k] [Algebra.FiniteType k A]
    [ConnectedSpace (PrimeSpectrum A)]
    (hspan : Submodule.span k {g : A | IsGroupLikeElem k g} = ⊤) : IsDomain A := by
  classical
  let Γ := GroupLike k A
  let L : MonoidAlgebra k Γ →ₐ[k] A := MonoidAlgebra.lift k A Γ (GroupLike.valMonoidHom k A)
  have hLsingle : ∀ (γ : Γ) (c : k), L (MonoidAlgebra.single γ c) = c • γ.val := fun γ c => by
    simp only [L, MonoidAlgebra.lift_single]
    rfl
  have hLeq : ∀ x, L x = Finsupp.linearCombination k (GroupLike.val (R := k) (A := A))
      (MonoidAlgebra.coeff x) := fun x => by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb]
    | single γ c => simp [hLsingle]
  have hLinj : Function.Injective L := fun x y h => by
    rw [hLeq, hLeq] at h
    exact MonoidAlgebra.coeff_injective (linearIndep_groupLikeVal h)
  have hLsurj : Function.Surjective L := by
    rw [← AlgHom.range_eq_top, eq_top_iff]
    intro a _
    have ha : a ∈ Submodule.span k {g : A | IsGroupLikeElem k g} := hspan ▸ Submodule.mem_top
    exact (Submodule.span_le (p := Subalgebra.toSubmodule L.range)).2
      (fun g hg => ⟨MonoidAlgebra.single ⟨g, hg⟩ 1, by simp [hLsingle]⟩) ha
  let e : MonoidAlgebra k Γ ≃ₐ[k] A := AlgEquiv.ofBijective L ⟨hLinj, hLsurj⟩
  have : Algebra.FiniteType k (MonoidAlgebra k Γ) :=
    Algebra.FiniteType.equiv ‹Algebra.FiniteType k A› e.symm
  have : Monoid.FG Γ := MonoidAlgebra.finiteType_iff_fg.1 this
  have : IsMulTorsionFree Γ := isMulTorsionFree_groupLike
  exact e.symm.toMulEquiv.isDomain

end SatakeCategory
