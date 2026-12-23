/-
The orders of the parameters of the simple roots at a root of unity of odd order.
-/
import Canon.QuantumGroup.CartanDatum
import Canon.Lemmas.RootSystem.SemisimpleCoprime
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The parameters of the simple roots at a root of unity

Let `C` be the Cartan datum of a semisimple Lie algebra and `q` a primitive root of unity of odd
order `l > 1`, prime to `3` when there is a factor of type `G₂`.

* `QuantumGroup.CartanDatum.IsSemisimple.isPrimitiveRoot_units_pow_d`: every `q ^ d_i` is a
  primitive root of order `l`.
* `QuantumGroup.CartanDatum.IsSemisimple.units_pow_eq_one`: `q ^ l = 1`.
* `QuantumGroup.CartanDatum.IsSemisimple.serreExp_le`: the exponents of the Serre relations are
  at most `l`.
-/

namespace QuantumGroup.CartanDatum.IsSemisimple

variable {I : Type*} [Fintype I] {C : CartanDatum I} (hC : C.IsSemisimple) {l : ℕ} (hl : Odd l)
  (hG : C.HasFactorG2 → ¬ 3 ∣ l) {k : Type*} [CommRing k] {q : kˣ}

omit [Fintype I] in
/-- A unit whose value is a primitive root of order `l` has `q ^ l = 1`. -/
theorem units_pow_eq_one (hq : IsPrimitiveRoot (q : k) l) : q ^ l = 1 :=
  (IsPrimitiveRoot.coe_units_iff.1 hq).pow_eq_one

include hC hl hG

/-- Every `q ^ d_i` is a primitive root of order `l`. -/
theorem isPrimitiveRoot_units_pow_d (hq : IsPrimitiveRoot (q : k) l) (i : I) :
    IsPrimitiveRoot (q ^ C.d i) l :=
  (IsPrimitiveRoot.coe_units_iff.1 hq).pow_of_coprime _ (hC.coprime_d hl hG i).symm

/-- The exponents `1 - a_ij` of the Serre relations are at most `l`. -/
theorem serreExp_le (hl1 : 1 < l) {i j : I} (hij : i ≠ j) : C.serreExp i j ≤ l := by
  have h4 := hC.1.cartan_mul_cartan_lt_four hij
  have h1 := C.cartan_nonpos i j hij
  have h2 := C.cartan_nonpos j i hij.symm
  have hlb : -3 ≤ C.cartan i j := by
    rcases eq_or_lt_of_le h2 with h | h
    · have := (C.cartan_eq_zero_iff j i).1 h
      omega
    · nlinarith
  obtain ⟨m, hm⟩ := hl
  rw [CartanDatum.serreExp]
  by_cases h : C.cartan i j = -3
  · have : l ≠ 3 := fun h3 =>
      hG (hC.1.hasFactorG2_of_cartan_eq_neg_three h) (h3 ▸ dvd_rfl)
    omega
  · omega

end QuantumGroup.CartanDatum.IsSemisimple
