import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Central maps from a bialgebra to a monoid algebra

A bialgebra map `π` from `H` to the algebra of a monoid is central (also called cocentral) when
`(π ⊗ id) Δ` and the flip of `(id ⊗ π) Δ` agree. Such a map grades the comodules of `H`.
-/

noncomputable section

open TensorProduct

namespace Canon.FDComodule

universe v u

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H]
  {G : Type*} [Monoid G] (π : H →ₐc[k] MonoidAlgebra k G)

/-- The condition that `π` is central, also called cocentral: `(π ⊗ id) Δ` is the flip of
`(id ⊗ π) Δ`, that is `π(h₁) ⊗ h₂ = π(h₂) ⊗ h₁`.

-/
def IsCentralHom : Prop :=
  (Algebra.TensorProduct.map π.toAlgHom (AlgHom.id k H)).comp (Bialgebra.comulAlgHom k H) =
    ((Algebra.TensorProduct.comm k _ _).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k H) π.toAlgHom)).comp (Bialgebra.comulAlgHom k H)

end Canon.FDComodule

end
