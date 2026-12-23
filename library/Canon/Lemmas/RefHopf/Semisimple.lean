/-
Semisimple Hopf algebras over an algebraically closed field of characteristic zero: the dual
algebra and the exponent.
-/
import Canon.Lemmas.RefHopf.FiniteDimensional
import Canon.Lemmas.Hopf.DualIntegral
import Canon.Lemmas.Hopf.ExponentCube
import Canon.Lemmas.Hopf.ExponentPrimes
import Canon.Lemmas.Hopf.SweedlerPowerTrace
import Canon.RingTheory.HopfAlgebra.SweedlerPower

/-!
# Consequences of semisimplicity in characteristic zero

No finite dimension is assumed: it follows from semisimplicity.

* `Hopf.isSemisimpleRing_dual_of_isSemisimpleRing`: the convolution algebra `H*` is semisimple.
* `Hopf.exponent_pos_of_isSemisimpleRing`: the exponent is finite.
* `Hopf.prime_dvd_finrank_iff_dvd_exponent_of_isSemisimpleRing`: the dimension and the exponent
  have the same prime divisors.
-/

open Coalgebra HopfAlgebra WithConv

namespace Hopf

variable {k H : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Ring H] [HopfAlgebra k H]
  [IsSemisimpleRing H]

/-- The dual algebra of a semisimple Hopf algebra in characteristic zero is semisimple. -/
theorem isSemisimpleRing_dual_of_isSemisimpleRing : IsSemisimpleRing (Dual k H) := by
  have := finiteDimensional_of_isSemisimpleRing k H
  obtain ⟨φ, hφ, -, h1⟩ := exists_integralOn_of_isSemisimpleRing k H
  exact isSemisimpleRing_of_integral (k := k) (Λ := (toConv φ : Dual k H))
    ((Dual.isLeftIntegral_toConv_iff φ).2 hφ) h1

/-- The exponent is the order of the identity under convolution. -/
theorem exponent_eq_orderOf {R A : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A] :
    exponent R A = orderOf (toConv (LinearMap.id : A →ₗ[R] A)) := by
  simp only [exponent, sweedlerPower]
  exact sInf_convPow_id_eq_orderOf

variable (k H)

/-- The identity has finite order under convolution. -/
theorem isOfFinOrder_convId_of_isSemisimpleRing :
    IsOfFinOrder (toConv (LinearMap.id : H →ₗ[k] H)) := by
  have := finiteDimensional_of_isSemisimpleRing k H
  obtain ⟨e, he, hpow, -⟩ :=
    exists_convPow_id_eq_one_and_forall_prime_dvd k H (isInvolutory_of_isSemisimpleRing k H)
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨e, he, hpow⟩

/-- The exponent of a semisimple Hopf algebra in characteristic zero is finite. -/
theorem exponent_pos_of_isSemisimpleRing : 0 < exponent k H := by
  rw [exponent_eq_orderOf]
  exact (isOfFinOrder_convId_of_isSemisimpleRing k H).orderOf_pos

/-- The dimension and the exponent of a semisimple Hopf algebra in characteristic zero have the
same prime divisors. -/
theorem prime_dvd_finrank_iff_dvd_exponent_of_isSemisimpleRing {p : ℕ} (hp : p.Prime) :
    p ∣ Module.finrank k H ↔ p ∣ exponent k H := by
  have := finiteDimensional_of_isSemisimpleRing k H
  have hS := isInvolutory_of_isSemisimpleRing k H
  obtain ⟨e, -, hpow, hsupp⟩ := exists_convPow_id_eq_one_and_forall_prime_dvd k H hS
  rw [exponent_eq_orderOf]
  exact ⟨prime_dvd_of_convPow_id_eq_one hS
      (isOfFinOrder_convId_of_isSemisimpleRing k H).orderOf_pos (pow_orderOf_eq_one _) hp,
    fun h => hsupp p hp (h.trans (orderOf_dvd_of_pow_eq_one hpow))⟩

/-- The exponent of a semisimple Hopf algebra in characteristic zero divides the cube of the
dimension. -/
theorem exponent_dvd_finrank_cube_of_semisimple :
    exponent k H ∣ Module.finrank k H ^ 3 := by
  have := finiteDimensional_of_isSemisimpleRing k H
  exact exponent_dvd_finrank_cube_of_isSemisimpleRing.2

end Hopf
