import Canon.Lemmas.FurtherNotions.MathlibLinks.CartanRootSystem
import Canon.Lemmas.RootSystem.Walls.Defs
import Canon.LinearAlgebra.RootSystem.AffineWeylGroup

/-!
# Reflections in walls and affine reflections

The linkage relation of a Cartan datum uses the reflection of the weight lattice in the hyperplane
`⟨v, β^∨⟩ = n` of a root `β`. For a datum of finite type it is the affine reflection `s_{β,n}` of
its root pairing over the integers.
-/

namespace SharedLemmasB

open QuantumGroup QuantumGroup.CartanDatum FurtherNotions FurtherNotions.QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- For a datum of finite type the reflection in the hyperplane `⟨v, β^∨⟩ = n` is the affine
reflection `s_{β,n}` of the root pairing. -/
theorem affineReflection_rootPairing_apply (hC : C.IsFiniteType) (β : C.roots) (n : ℤ)
    (v : I → ℤ) :
    (IsFiniteType.rootPairing ℤ hC).affineReflection β n v = C.wallReflection β n v := by
  have hβ : (IsFiniteType.rootPairing ℤ hC).root β = C.toWeight β :=
    funext (IsFiniteType.rootPairing_root_apply hC β)
  rw [RootPairing.affineReflection_apply, IsFiniteType.rootPairing_reflection_apply, hβ,
    wallReflection]
  module

end SharedLemmasB
