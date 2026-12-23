/-
The first zigzag of the duality between a finite tensor category and its monoidal opposite.
-/
import Canon.Lemmas.TensorCat.Dual.BalancedLineators
import Canon.Lemmas.TensorCat.Dual.ZigzagChainLineator
import Canon.Lemmas.TensorCat.Dual.ZigzagComposite
import Canon.Lemmas.TensorCat.Dual.ZigzagSource
import Canon.Lemmas.TensorCat.Dual.ZigzagTarget
import Canon.TensorCat.TC.Composite

/-!
# The zigzag composite is the identity bimodule category

Let `C` be a finite tensor category, `W` the triple product `C ⊠ (Cᵐᵒᵖ ⊠ C)`, presented also
as `(C ⊠ Cᵐᵒᵖ) ⊠ C`, `I` a product `id_C ⊠ coev` and `J` a product `ev ⊠ id_C`, bimodule
categories from `C` to `W` and from `W` to `C`.

* `TensorCat.FinTensorCat.nonempty_composite_zigzag`: the identity bimodule category of `C`
  is the composite of `I` and `J`.

The balanced functor is the one of `TensorCat.FinTensorCat.exists_zigzagBalancedFunctor`,
given on the generators by the chain functor `((x, y), (u, v)) ↦ (x ⊗ u) ⊗ (y ⊗ v)`; its
lineators for the outer actions of `C` extend the associativity isomorphisms
`TensorCat.chainLeftLineator` and `TensorCat.chainRightLineator`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalOpposite

open scoped MonoidalLeftAction MonoidalRightAction

universe w

namespace FinTensorCat

variable {k : Type w} [Field k] {C E E' W : FinTensorCat.{w, w, w + 1} k}
  {P : Product C C.mop E} {P' : Product C.mop C E'} {T : Product C E' W}
  {T' : Product E C W} {U : Product C (vect k) C} {U' : Product (vect k) C C}
  {I : FinBimodCat k C W} {J : FinBimodCat k W C}

attribute [local instance] zigzagRightAction zigzagLeftAction zigzagOuterLeftAction
  zigzagOuterRightAction zigzagRightBimodule zigzagLeftBimodule

/-- The first zigzag of the duality between a finite tensor category `C` and its monoidal
opposite: the composite of a product `id_C ⊠ coev` and a product `ev ⊠ id_C` over the triple
product `C ⊠ (Cᵐᵒᵖ ⊠ C) = (C ⊠ Cᵐᵒᵖ) ⊠ C` is the identity bimodule category of `C`. -/
theorem nonempty_composite_zigzag (hT : Product.IsAssociative P P' T T')
    (hU : U.IsRightUnit) (hU' : U'.IsLeftUnit)
    (eI : FinBimodCat.ExternalProduct (FinBimodCat.regular C) P'.coevaluation U T I)
    (eJ : FinBimodCat.ExternalProduct P.evaluation (FinBimodCat.regular C) T' U' J) :
    Nonempty (FinBimodCat.Composite I J (FinBimodCat.regular C)) := by
  obtain ⟨lo, r, hlo⟩ := exists_linearOver_zigzagSource hU eI
  obtain ⟨l, ro, hro⟩ := exists_linearOver_zigzagTarget hT hU' eJ
  obtain ⟨B, hB, ⟨e⟩⟩ := exists_zigzagBalancedFunctor eI eJ r l
  have hAL : ∀ a : C.carrier, IsRightExactLinear k
      ((MonoidalLeftAction.curriedAction C.carrier C.carrier).obj a) := C.tensor_bilinear.1
  have hCL : ∀ c : C.carrier, IsRightExactLinear k
      ((MonoidalRightAction.curriedAction C.carrier C.carrier).obj c) := C.tensor_bilinear.2
  obtain ⟨s⟩ := BalancedFunctor.nonempty_lineators
    (IsLocallyFinite.abelian (k := k) (C := C.carrier)) I.rightAction_bilinear
    I.leftAction_bilinear.1 hAL J.rightAction_bilinear.1 hCL
    (Product.isRexDense_zigzagGenerators P' T) (isRexDense_zigzagSource eI)
    (isRexDense_zigzagTarget eJ) hlo hro B
    (BalancedData.LeftLineator.ofIso e (chainLeftLineator C.carrier))
    (BalancedData.RightLineator.ofIso e (chainRightLineator C.carrier))
    (BalancedData.LeftLineator.IsCompatible.ofIso e (chainLeftLineator_isCompatible C.carrier))
  exact ⟨{  functor := B
            isRelativeDeligneProduct := hB
            leftLinear := s.leftLinear
            rightLinear := s.rightLinear
            isBimoduleBalanced := s.isBimoduleBalanced }⟩

end FinTensorCat

end TensorCat
