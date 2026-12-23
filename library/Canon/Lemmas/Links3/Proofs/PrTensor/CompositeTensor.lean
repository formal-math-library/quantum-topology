import Canon.BraidedDualizability.CentralAdjunction.Proofs.CompositeBack
import Canon.BraidedDualizability.CentralAdjunction.Proofs.CompositionTransport
import Canon.BraidedDualizability.CentralAdjunction.Proofs.Pairing
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.AlgebraComposite.Existence
import Mathlib.CategoryTheory.Monoidal.Multifunctor

/-!
# The tensor product of a composite of central algebras

An official composite `PrTensor.CentralAlg.Composite C D T` of central algebras is a balanced
functor `C × D → T` that is monoidal for the componentwise tensor product. In the proofs the
componentwise tensor product is extended to the balanced Deligne–Kelly product of `C` and `D`. The
product with this tensor product underlies a composite, and every composite is monoidally
equivalent to it.

## Main results

* `Published3.Links.exists_composite_tensorCat`: the product underlies a composite.
* `Published3.Links.exists_monoidal_equivalence_tensorCat`: every composite is equivalent to it.
* `Published3.Links.exists_tensorBifunctor_iso`: the equivalence carries the extended tensor
  product to the tensor product of the composite.
-/

universe u

noncomputable section

open CategoryTheory MonoidalCategory Canon Canon.Bridge.PrTensorCells BraidedDualizability
open scoped MonoidalLeftAction MonoidalRightAction

namespace Published3.Links

attribute [local instance] AlgebraComposite.rightAction AlgebraComposite.leftAction

variable {k : Type u} [Field k] {A B E : Canon.BraidedTensorCat.{u, u, u + 1} k}
  {C : Canon.CentralAlgebra A B} {D : Canon.CentralAlgebra B E}
  {P : PresentableLinearCategory.{u, u, u + 1} k}
  {U : Canon.BalancedFunctor k B.carrier C.carrier D.carrier P.carrier}
  (hU : U.IsBalancedDeligneKellyProduct)

/-- The balanced product of two central algebras, with the tensor product extended from pure
tensors, underlies a composite of them. -/
theorem exists_composite_tensorCat :
    ∃ T : PrTensor.CentralAlg (brBack A) (brBack E),
      T.toTensCat = tensBack (AlgebraComposite.tensorCat hU) ∧
      Nonempty (PrTensor.CentralAlg.Composite (algBack (A := brBack A) (B := brBack B) C)
        (algBack (A := brBack B) (B := brBack E) D) T) := by
  have hb := AlgebraComposite.isCocontinuousBilinear_proj hU
  have := AlgebraComposite.middle_isMonoidal hU
  obtain ⟨T, hT, ⟨γ⟩⟩ := CentralAlgebraComposition.exists_of_data
    (T := AlgebraComposite.tensorCat hU) (AlgebraComposite.proj hU) hb
    (AlgebraComposite.middle hU) (AlgebraComposite.middle_crossing hU)
    (isBalancedDeligneKellyProduct_congr rfl rfl U _ (Functor.curry_obj_uncurry_obj _).symm
      (heq_of_eq (funext fun c => funext fun b => funext fun d =>
        Iso.ext (AlgebraComposite.middleBalance_middle hU c b d).symm)) hU)
  exact ⟨algBack T, congrArg tensBack hT, ⟨compositeBack
    (CentralStructureIso.compositionTarget (algBackIso (A := brBack A) (B := brBack E) T).symm
      (CentralStructureIso.compositionFst (algBackIso (A := brBack A) (B := brBack B) C).symm
        (CentralStructureIso.compositionSnd
          (algBackIso (A := brBack B) (B := brBack E) D).symm γ)))⟩⟩

variable {T : PrTensor.CentralAlg (brBack A) (brBack E)}
  (c : PrTensor.CentralAlg.Composite (algBack (A := brBack A) (B := brBack B) C)
    (algBack (A := brBack B) (B := brBack E) D) T)

include c in
/-- Every composite is equivalent, as a tensor category, to the balanced product with the tensor
product extended from pure tensors. -/
theorem exists_monoidal_equivalence_tensorCat :
    ∃ F : (AlgebraComposite.tensorCat hU).carrier ⥤ T.carrier,
      F.IsEquivalence ∧ PrTensor.IsCocontinuousLinear k F ∧ Nonempty F.Monoidal := by
  obtain ⟨⟨T₀, _, _, _⟩, rfl, ⟨c₀⟩⟩ := exists_composite_tensorCat hU
  obtain ⟨F, hF, he, hc, -⟩ := c₀.exists_monoidal_equivalence c
  exact ⟨F, he, hc, ⟨hF⟩⟩

include c in
/-- Up to an equivalence, the tensor product of a composite is the bifunctor that extends the
componentwise tensor product of pure tensors. -/
theorem exists_tensorBifunctor_iso :
    ∃ F : P.carrier ⥤ T.carrier, F.IsEquivalence ∧ PrTensor.IsCocontinuousLinear k F ∧
      Nonempty (AlgebraComposite.tensorBifunctor hU ⋙ (Functor.whiskeringRight _ _ _).obj F ≅
        F ⋙ curriedTensor T.carrier ⋙ (Functor.whiskeringLeft _ _ _).obj F) := by
  obtain ⟨F, he, hc, ⟨hF⟩⟩ := exists_monoidal_equivalence_tensorCat hU c
  exact ⟨F, he, hc, ⟨(MonoidalCategory.Functor.curriedTensorPreIsoPost F).symm⟩⟩

end Published3.Links
