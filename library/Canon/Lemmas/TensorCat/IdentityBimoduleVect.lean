import Canon.Lemmas.TensorCat.Dual.VectRelativeDeligne
import Canon.Lemmas.TensorCat.RelativeDeligneUnit

/-!
# Deligne products over vector spaces

A balanced functor over vector spaces whose functor of two variables is a Deligne tensor
product is a relative Deligne tensor product, and the tensor product of vector spaces is a
Deligne tensor product.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w

variable {k : Type w} [Field k]

/-- A balanced functor over vector spaces whose functor of two variables is a Deligne tensor
product is a relative Deligne tensor product, when vector spaces act on the first category by
a functor that is right exact and linear in each variable. -/
theorem IsDeligneTensorProduct.isRelativeDeligneProduct_vect {M : Type (w + 1)} [Category.{w} M]
    [Preadditive M] [Linear k M] [MonoidalRightAction (FGModuleCat.{w} k) M] {N : Type (w + 1)}
    [Category.{w} N] [Preadditive N] [Linear k N] [MonoidalLeftAction (FGModuleCat.{w} k) N]
    {P : Type (w + 1)} [Category.{w} P] [Preadditive P] [Linear k P]
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M))
    {B : BalancedFunctor k (FGModuleCat.{w} k) M N P}
    (h : IsDeligneTensorProduct k B.functor) : IsRelativeDeligneProduct k B := by
  refine ⟨h.abelian, fun L _ _ _ => ?_⟩
  have := h.isEquivalence L
  let Φ := postcompBilinear k L B.functor h.isRightExactBilinear
  refine { faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨?_⟩ }
  · intro G G' θ θ' e
    exact Φ.map_injective (ObjectProperty.hom_ext _ (congrArg (fun t => t.natTrans) e))
  · intro G G' β
    obtain ⟨θ, hθ⟩ := Φ.map_surjective
      (show Φ.obj G ⟶ Φ.obj G' from ObjectProperty.homMk β.natTrans)
    exact ⟨θ, BalancedFunctor.Hom.ext (congrArg (fun t => t.hom) hθ)⟩
  · intro F
    let Y : (rightExactBilinear k M N L).FullSubcategory := ⟨F.functor, F.isRightExactBilinear⟩
    exact ⟨Φ.objPreimage Y, ⟨BalancedFunctor.isoMk
      ((rightExactBilinear k M N L).ι.mapIso (Φ.objObjPreimageIso Y)) fun m c n =>
        FiniteModules.balancing_comm_of_natTrans hM _ F _ m c n⟩⟩

end TensorCat
