/-
Automorphisms of abelian groups modulo signs are residually finite.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Interface.SignedGroups
import Canon.Lemmas.FurtherProofs.FloerNaturality.ResidualFiniteness.FiniteComplexes
import Mathlib.Data.FunLike.Fintype
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Automorphisms of abelian groups modulo signs

The automorphisms of a finitely generated abelian group with finitely many signs, modulo signs, are
a residually finite group: they act on the quotients by multiples of the group.

## Main results

* `RefinedNotions.SignedNaturality.SignedGroup.residuallyFinite_aut`.
-/

open CategoryTheory

universe u

namespace RefinedNotions.SignedNaturality.SignedGroup

/-- An element of a finitely generated abelian group that is not zero is no multiple of some
positive number. -/
theorem exists_forall_nsmul_ne {M : Type u} [AddCommGroup M] [Module.Finite ℤ M] {y : M}
    (hy : y ≠ 0) : ∃ n : ℕ, n ≠ 0 ∧ ∀ x : M, n • x ≠ y := by
  obtain ⟨m, hm, hym⟩ := Ideal.exists_le_maximal (Ideal.torsionOf ℤ M y)
    (mt (Ideal.torsionOf_eq_top_iff ℤ y).1 hy)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, y ∉ (m ^ k • ⊤ : Submodule ℤ M) := by
    by_contra! h
    obtain ⟨r, hr⟩ := (m.mem_iInf_smul_pow_eq_bot_iff y).1 (Submodule.mem_iInf _ |>.2 h)
    refine hm.ne_top ((Ideal.eq_top_iff_one m).2 ?_)
    have h1 : 1 - (r : ℤ) ∈ m := hym (by
      rw [Ideal.mem_torsionOf_iff, sub_smul, one_smul, hr, sub_self])
    simpa using m.add_mem h1 r.2
  obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (pow_ne_zero k (Ring.ne_bot_of_isMaximal_of_not_isField hm Int.not_isField))
  refine ⟨n.natAbs, Int.natAbs_ne_zero.2 hn0, fun x hx => hk ?_⟩
  rw [← hx, ← natCast_zsmul]
  exact Submodule.smul_mem_smul (Int.natCast_natAbs n ▸ by
    rcases abs_choice n with h | h <;> rw [h]
    exacts [hn, neg_mem hn]) trivial

variable (A : SignedGroup.{u})

section Reduction

variable (n : ℕ)

/-- The multiples of `n`. -/
abbrev multiples (M : Type u) [AddCommGroup M] : AddSubgroup M :=
  (nsmulAddMonoidHom n : M →+ M).range

/-- An endomorphism modulo the multiples of `n`. -/
def reduce : AddMonoid.End A.carrier →* AddMonoid.End (A.carrier ⧸ multiples n A.carrier) where
  toFun f := QuotientAddGroup.map _ _ (f : A.carrier →+ A.carrier) (by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, (map_nsmul f n x).symm⟩)
  map_one' := AddMonoidHom.ext fun x => by
    induction x using QuotientAddGroup.induction_on
    rfl
  map_mul' f g := AddMonoidHom.ext fun x => by
    induction x using QuotientAddGroup.induction_on
    rfl

/-- The quotient by the multiples of `n`, with the signs of the group. -/
def modulo : SignedGroup.{u} where
  carrier := A.carrier ⧸ multiples n A.carrier
  signs := A.signs.map (A.reduce n)
  apply_apply := by
    rintro _ ⟨δ, hδ, rfl⟩ x
    induction x using QuotientAddGroup.induction_on with | H x => ?_
    exact congrArg QuotientAddGroup.mk (A.apply_apply δ hδ x)

/-- Endomorphisms modulo signs act on the quotient. -/
def reduceEnd : End A →* End (A.modulo n) where
  toFun := Quotient.map (fun f => ⟨A.reduce n f.1, by
      rintro _ ⟨ε, hε, rfl⟩
      obtain ⟨δ, hδ, h⟩ := f.2 ε hε
      refine ⟨_, ⟨δ, hδ, rfl⟩, fun x => ?_⟩
      induction x using QuotientAddGroup.induction_on with | H x => ?_
      exact congrArg QuotientAddGroup.mk (h x)⟩) fun f g ⟨δ, hδ, h⟩ =>
    ⟨_, ⟨δ, hδ, rfl⟩, fun x => by
      induction x using QuotientAddGroup.induction_on with | H x => ?_
      exact congrArg QuotientAddGroup.mk (h x)⟩
  map_one' := congrArg (Quotient.mk _) (Subtype.ext (map_one (A.reduce n)))
  map_mul' := by
    rintro ⟨f⟩ ⟨g⟩
    exact congrArg (Quotient.mk _) (Subtype.ext ((A.reduce n).map_mul f.1 g.1))

end Reduction

/-- **Automorphisms modulo signs** of a finitely generated abelian group with finitely many signs
are a residually finite group. -/
theorem residuallyFinite_aut [Module.Finite ℤ A.carrier] [Finite A.signs] :
    Group.ResiduallyFinite (Aut A) := by
  refine FurtherProofs.FloerNaturality.residuallyFinite_aut.{_, _, u} fun φ hφ => ?_
  obtain ⟨f, hf, rfl⟩ := exists_homMk φ
  have h : ∀ δ : A.signs, ∃ n : ℕ, n ≠ 0 ∧ ∃ x, ∀ y, n • y ≠ f x - δ.1 x := fun δ => by
    obtain ⟨x, hx⟩ : ∃ x, f x - δ.1 x ≠ 0 := by
      by_contra! h
      exact hφ (homMk_eq_iff.2 ⟨δ.1, δ.2, fun x =>
        (A.apply_apply δ.1 δ.2 x).symm.trans (sub_eq_zero.1 (h _)).symm⟩)
    obtain ⟨n, hn, h⟩ := exists_forall_nsmul_ne hx
    exact ⟨n, hn, x, h⟩
  choose n hn x hx using h
  have := Fintype.ofFinite A.signs
  let N := ∏ δ, n δ
  have hN : N ≠ 0 := Finset.prod_ne_zero_iff.2 fun δ _ => hn δ
  have : AddGroup.FG A.carrier := Module.Finite.iff_addGroup_fg.1 inferInstance
  have : Finite (A.carrier ⧸ multiples N A.carrier) :=
    AddCommGroup.finite_of_fg_isAddTorsion _ fun x => by
      induction x using QuotientAddGroup.induction_on with | H x => ?_
      exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, hN.bot_lt,
        (QuotientAddGroup.eq_zero_iff (N := multiples N A.carrier) _).2 ⟨x, rfl⟩⟩
  have : Finite (A.modulo N).carrier := this
  have : Finite ((A.modulo N).carrier →+ (A.modulo N).carrier) := DFunLike.finite _
  refine ⟨End (A.modulo N), inferInstance, inferInstanceAs (Finite (Quotient _)), A.reduceEnd N,
    fun e => ?_⟩
  obtain ⟨_, ⟨δ, hδ, rfl⟩, h⟩ := homMk_eq_iff.1 e
  have h' : (QuotientAddGroup.mk (f (x ⟨δ, hδ⟩) - δ (x ⟨δ, hδ⟩)) :
      A.carrier ⧸ multiples N A.carrier) = 0 :=
    sub_eq_zero.2 ((congrArg (fun z => QuotientAddGroup.mk (f z)) (A.apply_apply δ hδ _)).symm.trans
      (h (QuotientAddGroup.mk (δ (x ⟨δ, hδ⟩)))).symm)
  obtain ⟨y, hy⟩ := (QuotientAddGroup.eq_zero_iff _).1 h'
  obtain ⟨k, hk⟩ : n ⟨δ, hδ⟩ ∣ N := Finset.dvd_prod_of_mem n (Finset.mem_univ _)
  exact hx ⟨δ, hδ⟩ (k • y) (by rw [← mul_nsmul', ← hk]; exact hy)

end RefinedNotions.SignedNaturality.SignedGroup
