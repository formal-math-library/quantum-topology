/-
Dual Weyl modules as the subquotients of good filtrations.
-/
import Canon.Lemmas.QuantumGroup.RestrictedDualWeylRankOne
import Canon.Lemmas.Tilting.SequenceFiltration

/-!
# The dual Weyl modules in good filtrations

Let `U` be the restricted quantum group at a unit `ζ` of a commutative ring `B` and `∇(x)` its
dual Weyl module of highest weight `x`.

* `QuantumGroup.RestrictedUq.nontrivial_dualWeylModule_zero`: over a ring that is not zero the
  module `∇(0)` is not zero.
* `QuantumGroup.RestrictedUq.finite_dualWeylModule_of_unique`,
  `QuantumGroup.RestrictedUq.nontrivial_dualWeylModule_of_unique`: in rank one over a field of
  characteristic zero the dual Weyl modules of dominant weights are finite-dimensional and not
  zero.
-/

namespace QuantumGroup

namespace RestrictedUq

open DualWeylModule

/-- Over a commutative ring that is not zero the dual Weyl module of highest weight `0` is not
zero: it contains the counit, whose value at `1` is `1`. -/
theorem nontrivial_dualWeylModule_zero {I : Type*} (C : CartanDatum I) (B : Type*) [CommRing B]
    [Nontrivial B] (ζ : Bˣ) : Nontrivial (DualWeylModule C B ζ 0) := by
  refine ⟨⟨⟨CoinducedModule.counit C B ζ, CoinducedModule.counit_mem_dualWeylModule C B ζ⟩, 0,
    fun h => ?_⟩⟩
  have h1 : CoinducedModule.counit C B ζ = 0 := congrArg Subtype.val h
  have h2 := CoinducedModule.eval_counit C B ζ
  rw [h1, map_zero] at h2
  exact zero_ne_one h2

variable {I : Type*} [Unique I] (C : CartanDatum I) (k : Type*) [Field k] [Algebra ℚ k] (ζ : kˣ)

/-- In rank one over a field of characteristic zero the dual Weyl module of a dominant weight is
finite-dimensional. -/
theorem finite_dualWeylModule_of_unique {x : I → ℤ} (hx : C.IsDominant x) :
    Module.Finite k (DualWeylModule C k ζ x) := by
  refine Module.finite_of_finrank_pos ?_
  rw [finrank_dualWeylModule_of_unique (x default).toNat
    (Int.toNat_of_nonneg (hx default)).symm]
  exact Nat.succ_pos _

/-- In rank one over a field of characteristic zero the dual Weyl module of a dominant weight is
not zero. -/
theorem nontrivial_dualWeylModule_of_unique {x : I → ℤ} (hx : C.IsDominant x) :
    Nontrivial (DualWeylModule C k ζ x) := by
  refine Module.nontrivial_of_finrank_pos (R := k) ?_
  rw [finrank_dualWeylModule_of_unique (x default).toNat
    (Int.toNat_of_nonneg (hx default)).symm]
  exact Nat.succ_pos _

end RestrictedUq

end QuantumGroup
