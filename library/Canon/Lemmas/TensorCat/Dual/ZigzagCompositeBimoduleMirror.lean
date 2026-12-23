/-
The second zigzag of the duality between a finite tensor category and its monoidal opposite.
-/
import Canon.Lemmas.TensorCat.Dual.BalancedLineators
import Canon.Lemmas.TensorCat.Dual.ZigzagChainLineatorMirror
import Canon.Lemmas.TensorCat.Dual.ZigzagCompositeMirror
import Canon.Lemmas.TensorCat.Dual.ZigzagSourceMirror
import Canon.Lemmas.TensorCat.Dual.ZigzagTargetMirror
import Canon.TensorCat.TC.Composite

/-!
# The second zigzag composite is the identity bimodule category

Let `C` be a finite tensor category, `W` the triple product `Cᵐᵒᵖ ⊠ (C ⊠ Cᵐᵒᵖ)`, presented
also as `(Cᵐᵒᵖ ⊠ C) ⊠ Cᵐᵒᵖ`, `I` a product `coev ⊠ id` and `J` a product `id ⊠ ev`, the
identity being that of the monoidal opposite of `C`: bimodule categories from `Cᵐᵒᵖ` to `W`
and from `W` to `Cᵐᵒᵖ`.

* `TensorCat.FinTensorCat.nonempty_composite_zigzagMirror`: the identity bimodule category
  of `Cᵐᵒᵖ` is the composite of `I` and `J`.

The balanced functor is the one of
`TensorCat.FinTensorCat.exists_zigzagMirrorBalancedFunctor`, given on the generators by the
chain functor `((y, z), (z', u)) ↦ (z' ⊗ y) ⊗ (u ⊗ z)`; its lineators for the outer actions of
`Cᵐᵒᵖ` extend the associativity isomorphisms `TensorCat.chainMirrorLeftLineator` and
`TensorCat.chainMirrorRightLineator`.

The first zigzag is `TensorCat.FinTensorCat.nonempty_composite_zigzag`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalOpposite

open scoped MonoidalLeftAction MonoidalRightAction

universe w

namespace FinTensorCat

variable {k : Type w} [Field k] {C E E' W : FinTensorCat.{w, w, w + 1} k}
  {P : Product C C.mop E} {P' : Product C.mop C E'} {T : Product C.mop E W}
  {T' : Product E' C.mop W} {U : Product C.mop (vect k) C.mop}
  {U' : Product (vect k) C.mop C.mop} {I : FinBimodCat k C.mop W} {J : FinBimodCat k W C.mop}

attribute [local instance] zigzagMirrorRightAction zigzagMirrorLeftAction
  zigzagMirrorOuterLeftAction zigzagMirrorOuterRightAction zigzagMirrorRightBimodule
  zigzagMirrorLeftBimodule

/-- The second zigzag of the duality between a finite tensor category `C` and its monoidal
opposite: the composite of a product `coev ⊠ id` and a product `id ⊠ ev` over the triple
product `Cᵐᵒᵖ ⊠ (C ⊠ Cᵐᵒᵖ) = (Cᵐᵒᵖ ⊠ C) ⊠ Cᵐᵒᵖ` is the identity bimodule category of
`Cᵐᵒᵖ`. -/
theorem nonempty_composite_zigzagMirror (hT : Product.IsAssociative P' P T T')
    (hU : U.IsRightUnit) (hU' : U'.IsLeftUnit)
    (eI : FinBimodCat.ExternalProduct P'.coevaluation (FinBimodCat.regular C.mop) U' T' I)
    (eJ : FinBimodCat.ExternalProduct (FinBimodCat.regular C.mop) P.evaluation T U J) :
    Nonempty (FinBimodCat.Composite I J (FinBimodCat.regular C.mop)) := by
  obtain ⟨lo, r, hlo⟩ := exists_linearOver_zigzagMirrorSource hT hU' eI
  obtain ⟨l, ro, hro⟩ := exists_linearOver_zigzagMirrorTarget hU eJ
  obtain ⟨B, hB, ⟨e⟩⟩ := exists_zigzagMirrorBalancedFunctor eI eJ r l
  have hAL : ∀ a : C.mop.carrier, IsRightExactLinear k
      ((MonoidalLeftAction.curriedAction C.mop.carrier C.mop.carrier).obj a) :=
    C.mop.tensor_bilinear.1
  have hCL : ∀ c : C.mop.carrier, IsRightExactLinear k
      ((MonoidalRightAction.curriedAction C.mop.carrier C.mop.carrier).obj c) :=
    C.mop.tensor_bilinear.2
  obtain ⟨s⟩ := BalancedFunctor.nonempty_lineators
    (IsLocallyFinite.abelian (k := k) (C := C.mop.carrier)) I.rightAction_bilinear
    I.leftAction_bilinear.1 hAL J.rightAction_bilinear.1 hCL
    (Product.isRexDense_zigzagMirrorGenerators P T) (isRexDense_zigzagMirrorSource eI)
    (isRexDense_zigzagMirrorTarget eJ) hlo hro B
    (BalancedData.LeftLineator.ofIso e (chainMirrorLeftLineator C.carrier))
    (BalancedData.RightLineator.ofIso e (chainMirrorRightLineator C.carrier))
    (BalancedData.LeftLineator.IsCompatible.ofIso e
      (chainMirrorLeftLineator_isCompatible C.carrier))
  exact ⟨{  functor := B
            isRelativeDeligneProduct := hB
            leftLinear := s.leftLinear
            rightLinear := s.rightLinear
            isBimoduleBalanced := s.isBimoduleBalanced }⟩

end FinTensorCat

end TensorCat
