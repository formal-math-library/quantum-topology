/-
The Hopf algebra instance of the quantum group: its structure maps.
-/
import Canon.QuantumGroup.Hopf

/-!
# The Hopf algebra `U_q(𝔤)`: unfolding the instance

The coproduct, the counit and the antipode of the instance `HopfAlgebra k (Uq k q R)` are the
maps `Uq.comul`, `Uq.counit` and `Uq.antipode` (`Uq.comul_apply`, `Uq.counit_apply`,
`Uq.antipode_apply`), whose values on the generators are recorded in
`Canon.Lemmas.QuantumGroup.Hopf`.
-/

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]
variable {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I} {R : LatticeDatum C Λ}

/-- The coproduct of the Hopf algebra `U_q(𝔤)` is `Uq.comul`. -/
theorem comul_apply (a : Uq k q R) : Coalgebra.comul (R := k) a = comul k q R a :=
  rfl

/-- The counit of the Hopf algebra `U_q(𝔤)` is `Uq.counit`. -/
theorem counit_apply (a : Uq k q R) : Coalgebra.counit (R := k) a = counit k q R a :=
  rfl

/-- The antipode of the Hopf algebra `U_q(𝔤)` is `Uq.antipode`, read in `U_q(𝔤)`. -/
theorem antipode_apply (a : Uq k q R) :
    HopfAlgebra.antipode k a = (antipode k q R a).unop :=
  rfl

end Uq

end QuantumGroup
