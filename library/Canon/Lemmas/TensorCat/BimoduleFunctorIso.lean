/-
Isomorphisms of bimodule functors as isomorphisms of functors.
-/
import Canon.TensorCat.TC.Bicategory

/-!
# The functors underlying isomorphic bimodule functors

* `TensorCat.FinBimodCat.toFunctorIso`: isomorphic bimodule functors have isomorphic underlying
  functors.
-/

namespace TensorCat

open CategoryTheory

universe w v u

variable {k : Type w} [Field k]

/-- The isomorphism of functors underlying an isomorphism of bimodule functors. -/
def FinBimodCat.toFunctorIso {A B : FinTensorCat.{w, v, u} k} {X Y : FinBimodCat k A B}
    {F G : X ⟶ Y} (e : F ≅ G) : F.toFunctor ≅ G.toFunctor :=
  ⟨e.hom.1, e.inv.1, congrArg Subtype.val e.hom_inv_id, congrArg Subtype.val e.inv_hom_id⟩

end TensorCat
