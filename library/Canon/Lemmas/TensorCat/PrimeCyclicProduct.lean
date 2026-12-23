/-
The product of the cyclic groups of prime order is not a semisimple abelian group.
-/
import Canon.Lemmas.TensorCat.ModuleValues
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.PrimeFin
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# An infinite product of simple modules that is not semisimple

Over the integers the cyclic groups of prime order are simple modules, and their direct sum
over all primes is a semisimple module. Their product over all primes is not: it is not a
torsion group.

* `TensorCat.isSimpleModule_int_zmod`: the cyclic group of prime order is a simple module over
  the integers.
* `TensorCat.not_isSemisimpleModule_pi_zmod`: the product of the cyclic groups of prime order,
  over all primes, is not a semisimple module over the integers.
-/

namespace TensorCat

/-- The cyclic group of prime order is a simple module over the integers: its submodules are
its subgroups. -/
theorem isSimpleModule_int_zmod (p : ℕ) [Fact p.Prime] : IsSimpleModule ℤ (ZMod p) := by
  have h : IsSimpleOrder (AddSubgroup (ZMod p)) := inferInstance
  rw [isSimpleModule_iff]
  exact (AddSubgroup.toIntSubmodule (M := ZMod p)).symm.isSimpleOrder

/-- The product of the cyclic groups of prime order, over all primes, is not a semisimple
module over the integers: its element `(1, 1, …)` has infinite order, so it spans a copy of the
integers, and a submodule of a semisimple module is semisimple. -/
theorem not_isSemisimpleModule_pi_zmod :
    ¬ IsSemisimpleModule ℤ (∀ p : Nat.Primes, ZMod p) := by
  intro h
  let f : ℤ →ₗ[ℤ] (∀ p : Nat.Primes, ZMod p) := LinearMap.toSpanSingleton ℤ _ fun _ => 1
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro n hn
    by_contra hn0
    obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (n.natAbs + 1)
    have h1 : n • (1 : ZMod p) = 0 := congrFun hn ⟨p, hpp⟩
    have h2 : ((n : ℤ) : ZMod p) = 0 := by simpa using h1
    have h3 : (p : ℤ) ∣ n := (ZMod.intCast_zmod_eq_zero_iff_dvd n p).1 h2
    have h4 : p ≤ n.natAbs := Nat.le_of_dvd (Int.natAbs_pos.2 hn0) (Int.natCast_dvd.1 h3)
    omega
  exact not_isSemisimpleModule_int (IsSemisimpleModule.congr (LinearEquiv.ofInjective f hf))

end TensorCat
