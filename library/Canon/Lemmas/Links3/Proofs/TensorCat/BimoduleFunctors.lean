import Canon.Bridge.Proofs.TensorCat.TC.Cells

/-!
# Identities and composites of bimodule functors

Between finite bimodule categories over finite tensor categories, the bimodule functors
`Canon.BimoduleFunctor` of the proofs are the 1-morphisms of the official bicategory of finite
bimodule categories.  They have the same identities and composites.

## Main definition

* `Published3.Links.BimoduleFunctors.functorEquiv`: the bijection between the bimodule functors.

## Main results

* `Published3.Links.BimoduleFunctors.functorEquiv_id`: it carries identities to identities.
* `Published3.Links.BimoduleFunctors.functorEquiv_comp`: it carries composites to composites.
-/

universe w v u

open CategoryTheory TensorCat

namespace Published3.Links.BimoduleFunctors

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} {M N P : FinBimodCat k C D}

/-- The 1-morphisms of the bicategory of finite bimodule categories are the bimodule functors of the
proofs, with the same functors and lineators. -/
noncomputable def functorEquiv : (M ⟶ N) ≃
    Canon.BimoduleFunctor k C.toOther.carrier D.toOther.carrier M.toOther.carrier
      N.toOther.carrier where
  toFun := FinBimodCat.toOtherFunctor
  invFun := FinBimodCat.ofOtherFunctor
  left_inv _ := rfl
  right_inv _ := rfl

variable (M) in
/-- **The identity bimodule functor** is the identity in the bicategory of finite bimodule
categories. -/
theorem functorEquiv_id : functorEquiv (𝟙 M) =
    Canon.BimoduleFunctor.id k C.toOther.carrier D.toOther.carrier M.toOther.carrier :=
  rfl

/-- **Composites of bimodule functors** are the composites in the bicategory of finite bimodule
categories. -/
theorem functorEquiv_comp (F : M ⟶ N) (G : N ⟶ P) :
    functorEquiv (F ≫ G) = (functorEquiv F).comp (functorEquiv G) :=
  rfl

end Published3.Links.BimoduleFunctors
