/-
Rings of polynomials in one and in two variables that have the same products.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Algebra.Polynomial.Cardinal
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet

/-!
# Rings with the same products

A factorial monoid without units but one is determined by the number of its irreducible elements.  So
over the field with two elements the polynomials in one and in two variables form isomorphic monoids,
though the rings are not isomorphic: a bijection that respects products and scalars need not be
additive.

## Main results

* `UniqueFactorizationMonoid.nonempty_mulEquiv_of_equiv_irreducible`: the isomorphism.
* `Polynomial.nonempty_mulEquiv_and_isEmpty_ringEquiv`: the two rings of polynomials.
-/

open Polynomial

namespace UniqueFactorizationMonoid

/-- Two factorial monoids without units but one whose irreducible elements correspond are isomorphic. -/
theorem nonempty_mulEquiv_of_equiv_irreducible {α β : Type*} [CommMonoidWithZero α]
    [UniqueFactorizationMonoid α] [Nontrivial α] [Subsingleton αˣ] [CommMonoidWithZero β]
    [UniqueFactorizationMonoid β] [Nontrivial β] [Subsingleton βˣ]
    (e : {p : α // Irreducible p} ≃ {p : β // Irreducible p}) : Nonempty (α ≃* β) := by
  let A : Associates α ≃* α := associatesEquivOfUniqueUnits
  let B : Associates β ≃* β := associatesEquivOfUniqueUnits
  let e' : {a : Associates α // Irreducible a} ≃ {b : Associates β // Irreducible b} :=
    ((A.toEquiv.subtypeEquiv fun a => (MulEquiv.irreducible_iff A).symm).trans e).trans
      (B.toEquiv.subtypeEquiv fun b => (MulEquiv.irreducible_iff B).symm).symm
  have h1 (s : Associates.FactorSet α) :
      WithTop.map (Multiset.map e'.symm) (WithTop.map (Multiset.map e') s) = s := by
    induction s using WithTop.recTopCoe <;> simp [Multiset.map_map]
  have h2 (s : Associates.FactorSet β) :
      WithTop.map (Multiset.map e') (WithTop.map (Multiset.map e'.symm) s) = s := by
    induction s using WithTop.recTopCoe <;> simp [Multiset.map_map]
  let f : Associates α ≃* Associates β :=
    { toFun := fun a => Associates.FactorSet.prod (WithTop.map (Multiset.map e') a.factors)
      invFun := fun b => Associates.FactorSet.prod (WithTop.map (Multiset.map e'.symm) b.factors)
      left_inv := fun a => by simp only [Associates.prod_factors, h1, Associates.factors_prod]
      right_inv := fun b => by simp only [Associates.prod_factors, h2, Associates.factors_prod]
      map_mul' := fun a a' => by
        rw [Associates.factors_mul, ← Associates.prod_add]
        exact congrArg _ (WithTop.map_add (Multiset.mapAddMonoidHom e') _ _) }
  exact ⟨A.symm.trans (f.trans B)⟩

end UniqueFactorizationMonoid

namespace Polynomial

/-- A factorial ring of polynomials has infinitely many irreducible elements. -/
theorem infinite_irreducible (R : Type*) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] :
    Infinite {p : R[X] // Irreducible p} := by
  refine Set.infinite_coe_iff (s := {p : R[X] | Irreducible p}).2 fun hf => ?_
  obtain ⟨P, hP, hd⟩ : ∃ P : R[X], P ≠ 0 ∧ ∀ p, Irreducible p → p ∣ P :=
    ⟨∏ p ∈ hf.toFinset, p, Finset.prod_ne_zero_iff.2 fun p hp => (hf.mem_toFinset.1 hp).ne_zero,
      fun p hp => Finset.dvd_prod_of_mem _ (hf.mem_toFinset.2 hp)⟩
  have h1 : (X * P + C 1).natDegree ≠ 0 := by
    rw [natDegree_add_C, natDegree_X_mul hP]
    exact Nat.succ_ne_zero _
  obtain ⟨p, hp, h⟩ := WfDvdMonoid.exists_irreducible_factor
    (fun h => h1 (natDegree_eq_zero_of_isUnit h)) fun h => h1 (by rw [h, natDegree_zero])
  rw [dvd_add_right ((hd p hp).mul_left X), C_1] at h
  exact hp.not_isUnit (isUnit_of_dvd_one h)

/-- **Rings with the same products.**  Over the field with two elements the polynomials in one and
in two variables form isomorphic monoids and rings that are not isomorphic. -/
theorem nonempty_mulEquiv_and_isEmpty_ringEquiv :
    Nonempty ((ZMod 2)[X] ≃* (ZMod 2)[X][X]) ∧ IsEmpty ((ZMod 2)[X] ≃+* (ZMod 2)[X][X]) := by
  have hu (R : Type) [CommRing R] [IsDomain R] [Subsingleton Rˣ] : Subsingleton R[X]ˣ :=
    ⟨fun u v => Units.ext <| by
      obtain ⟨r, hr, hu⟩ := isUnit_iff.1 u.isUnit
      obtain ⟨s, hs, hv⟩ := isUnit_iff.1 v.isUnit
      rw [← hu, ← hv, show r = s from congrArg Units.val (Subsingleton.elim hr.unit hs.unit)]⟩
  have hc (R : Type) [CommRing R] [Nontrivial R] [Countable R] : Countable R[X] := by
    rw [← Cardinal.mk_le_aleph0_iff]
    exact cardinalMk_le_max.trans (max_le Cardinal.mk_le_aleph0 le_rfl)
  have : Subsingleton (ZMod 2)ˣ := ⟨by decide⟩
  have := hu (ZMod 2)
  have := hu (ZMod 2)[X]
  have := hc (ZMod 2)
  have := hc (ZMod 2)[X]
  have := infinite_irreducible (ZMod 2)
  have := infinite_irreducible (ZMod 2)[X]
  refine ⟨?_, ⟨fun e => ?_⟩⟩
  · obtain ⟨e⟩ := nonempty_equiv_of_countable (α := {p : (ZMod 2)[X] // Irreducible p})
      (β := {p : (ZMod 2)[X][X] // Irreducible p})
    exact UniqueFactorizationMonoid.nonempty_mulEquiv_of_equiv_irreducible e
  · have := IsPrincipalIdealRing.of_surjective e e.surjective
    have h := PrincipalIdealRing.isMaximal_of_irreducible (prime_X (R := (ZMod 2)[X])).irreducible
    rw [← sub_zero X, ← C_0] at h
    exact not_isField (ZMod 2) ((quotientSpanXSubCAlgEquiv (0 : (ZMod 2)[X])).symm.toMulEquiv.isField
      ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).1 h))

end Polynomial
