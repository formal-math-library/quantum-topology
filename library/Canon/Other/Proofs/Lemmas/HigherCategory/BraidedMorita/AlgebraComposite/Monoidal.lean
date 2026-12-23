import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.OfIso
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.AlgebraComposite.Respects

/-!
# The tensor category structure on a balanced product of two central algebras

A balanced Deligne–Kelly product of two composable central algebras is a tensor category for which
the functor of pure tensors is monoidal, cocontinuous and linear in each variable.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.6.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open scoped CategoryTheory.Prod

namespace Canon

universe w v u

variable {k : Type w} [CommRing k] {A B E : BraidedTensorCat.{w, v, u} k}

namespace AlgebraComposite

attribute [local instance] rightAction leftAction tensorLeftLinearC tensorRightLinearC
  tensorLeftLinearD tensorRightLinearD

variable {C : CentralAlgebra A B} {D : CentralAlgebra B E}
  {P : PresentableLinearCategory.{w, v, u} k}
  {U : BalancedFunctor k B.carrier C.carrier D.carrier P.carrier}
  (hU : U.IsBalancedDeligneKellyProduct)

local instance : IsLocallyPresentable.{v} P.carrier := P.isLocallyPresentable

/-- The balanced product as a tensor category. -/
@[implicit_reducible]
noncomputable def tensorCat : TensorCat.{w, v, u} k :=
  letI := (tensorExtension hU).monoidalCategory (isTensorBase hU) (respects hU)
  { toPresentableLinearCategory := P
    monoidalPreadditive :=
      (tensorExtension hU).monoidalPreadditive (isTensorBase hU) (respects hU)
        fun _ hG ↦ hG.additive
    monoidalLinear :=
      (tensorExtension hU).monoidalLinear (isTensorBase hU) (respects hU)
        (fun _ hG ↦ hG.additive) fun _ hG ↦ hG.linear
    preservesColimits_tensorLeft := fun X ↦
      haveI := ((tensorExtension hU).adm X).preservesColimits
      preservesColimits_of_natIso
        (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
          (Category.comp_id _).trans (Category.id_comp _).symm :
          (tensorExtension hU).T.obj X ≅ tensorLeft X)
    preservesColimits_tensorRight := fun X ↦
      haveI := ((tensorExtension hU).adm_flip X).preservesColimits
      preservesColimits_of_natIso
        (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
          (Category.comp_id _).trans (Category.id_comp _).symm :
          (tensorExtension hU).T.flip.obj X ≅ tensorRight X) }

/-- The functor of pure tensors, into the balanced product as a tensor category. -/
noncomputable abbrev proj : C.carrier × D.carrier ⥤ (tensorCat hU).carrier :=
  pureTensor U

/-- The functor of pure tensors is monoidal. -/
noncomputable instance : (proj hU).Monoidal :=
  (tensorExtension hU).monoidalFunctor (isTensorBase hU) (respects hU)

/-- The functor of pure tensors is cocontinuous and linear in each variable. -/
theorem isCocontinuousBilinear_proj :
    IsCocontinuousBilinear k (Functor.curry.obj (proj hU)) :=
  hU.isCocontinuousBilinear.of_iso (Functor.currying.unitIso.app U.toFunctor)

end AlgebraComposite

end Canon
