/-
The h-adic quantized enveloping algebra as an algebra over the constants.
-/
import Canon.QuantumGroup.Uh

/-!
# `U_h(𝔤)` over the ring of constants

The quantized enveloping algebra over `k⟦X⟧` is an algebra over `k` through the constant power
series, and the two scalar actions form a tower.
-/

open PowerSeries

namespace QuantumGroup

namespace UhB

variable {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)

/-- The algebra `U_h(𝔤)` as an algebra over the ring `k` of constants, through the constant
power series. -/
noncomputable instance instAlgebraBase : Algebra k (UhB k C t) :=
  Algebra.compHom (UhB k C t) (PowerSeries.C : k →+* k⟦X⟧)

instance instIsScalarTowerBase : IsScalarTower k k⟦X⟧ (UhB k C t) :=
  ⟨fun a r u => by
    change (a • r) • u = (PowerSeries.C a : k⟦X⟧) • r • u
    rw [smul_eq_C_mul, mul_smul]⟩

end UhB

end QuantumGroup
