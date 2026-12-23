/-
The torus on the objects of `Rep_q(G)`.
-/
import Canon.QuantumGroup.LusztigRepBraiding
import Canon.Lemmas.QuantumGroup.FrobeniusInvariants

/-!
# The torus on the objects of `Rep_q(G)`

A character of the weight lattice multiplies the vectors of degree `x` of an object by its value at
`x`.  The morphisms commute with these operators.

* `StatementNotions.TwistedTrace.torusScale`: the operator.
* `StatementNotions.TwistedTrace.comp_torusScale`: morphisms commute with it.
-/

open CategoryTheory QuantumGroup

noncomputable section

namespace StatementNotions.TwistedTrace

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- The operator of a character of the weights on an object: it multiplies degree `x` by `c x`. -/
def torusScale (c : Multiplicative Λ →* ℂˣ) (V : FreeLusztigRep G ℂ q) : Module.End ℂ V.obj.V :=
  V.obj.degreeScale fun x => (c (.ofAdd x) : ℂ)

theorem torusScale_of_mem (c : Multiplicative Λ →* ℂˣ) (V : FreeLusztigRep G ℂ q) {x : Λ}
    {v : V.obj.V} (hv : v ∈ V.obj.weight x) : torusScale c V v = (c (.ofAdd x) : ℂ) • v :=
  V.obj.degreeScale_of_mem _ hv

/-- The operators of the torus are multiplicative. -/
theorem torusScale_mul (c c' : Multiplicative Λ →* ℂˣ) (V : FreeLusztigRep G ℂ q) :
    torusScale (c * c') V = torusScale c V * torusScale c' V :=
  V.obj.linearMap_ext fun x v hv => by
    rw [Module.End.mul_apply, torusScale_of_mem c' V hv, map_smul, torusScale_of_mem c V hv,
      torusScale_of_mem _ V hv, smul_smul, mul_comm (c' _ : ℂ), MonoidHom.mul_apply, Units.val_mul]

@[simp]
theorem torusScale_one (V : FreeLusztigRep G ℂ q) :
    torusScale (1 : Multiplicative Λ →* ℂˣ) V = 1 :=
  V.obj.linearMap_ext fun x v hv => by
    rw [torusScale_of_mem 1 V hv, MonoidHom.one_apply, Units.val_one, one_smul,
      Module.End.one_apply]

/-- Morphisms commute with the torus. -/
theorem comp_torusScale (c : Multiplicative Λ →* ℂˣ) {V W : FreeLusztigRep G ℂ q} (f : V ⟶ W) :
    f.hom.1 ∘ₗ torusScale c V = torusScale c W ∘ₗ f.hom.1 :=
  V.obj.linearMap_ext fun x v hv => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, torusScale_of_mem c V hv, map_smul,
      torusScale_of_mem c W (f.hom.2.2 x v hv)]

end StatementNotions.TwistedTrace

end
