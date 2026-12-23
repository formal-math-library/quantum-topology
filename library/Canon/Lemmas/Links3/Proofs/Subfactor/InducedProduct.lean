import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeBimodules.Induced
import Canon.Published3.Subfactor.InducedFrobenius

/-!
# The multiplication of `A ⊗_N A`

The multiplication `FarTopology.Subfactor.inducedBimod.mul` of the bimodule `A ⊗_N A`, for a map `E`
of bimodules from `A` to its subalgebra `N`, is the multiplication of the Frobenius object
`Published3.inducedFrobenius` if `E` belongs to a Frobenius system.

## Main result

* `Published3.Links.InducedProduct.mul_eq`
-/

open CategoryTheory FarTopology.Subfactor Published2

namespace Published3.Links.InducedProduct

universe u

variable {A : Type u} [Ring A] [Algebra ℂ A] {N : Subalgebra ℂ A}

/-- **The multiplication** of `A ⊗_N A` in the proofs is that of the Frobenius object. -/
theorem mul_eq (F : FrobeniusSystem N.val) :
    inducedBimod.mul (N := N) (E := N.val.toLinearMap ∘ₗ F.E)
        (fun a ha x => congrArg Subtype.val (F.map_coe_mul ⟨a, ha⟩ x))
        (fun a ha x => congrArg Subtype.val (F.map_mul_coe x ⟨a, ha⟩)) =
      (inducedFrobenius F).mul :=
  inducedBimodule.hom_ext₂ fun x y x' y' =>
    (inducedBimod.mul_tmul _ _ x y x' y').trans (inducedMul_tmul F x y x' y').symm

end Published3.Links.InducedProduct
