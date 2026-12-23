/-
The generators of the triple product `C ⊠ (Cᵐᵒᵖ ⊠ C)` and the actions on pairs of objects of
`C` that the two bimodule categories of the zigzag carry.
-/
import Canon.Lemmas.TensorCat.Dual.DenseComp
import Canon.Lemmas.TensorCat.Dual.Evaluation
import Canon.Lemmas.TensorCat.Dual.ZigzagAction

/-!
# Generators for the zigzag of the duality between `C` and its monoidal opposite

Let `C` be a finite tensor category, `E'` a product `Cᵐᵒᵖ ⊠ C` and `W` a product `C ⊠ E'`.

* `TensorCat.FinTensorCat.Product.zigzagGenerators P' T`: the monoidal functor
  `(c₁, d, c₂) ↦ c₁ ⊠ (d ⊠ c₂)` from `C × (Cᵐᵒᵖ × C)` to `W`; it is dense for right exact
  functors (`TensorCat.FinTensorCat.Product.isRexDense_zigzagGenerators`).
* `TensorCat.FinTensorCat.zigzagRightAction`, `TensorCat.FinTensorCat.zigzagLeftAction`,
  `TensorCat.FinTensorCat.zigzagOuterLeftAction`, `TensorCat.FinTensorCat.zigzagOuterRightAction`,
  `TensorCat.FinTensorCat.zigzagRightBimodule`, `TensorCat.FinTensorCat.zigzagLeftBimodule`:
  the actions of `Canon.Lemmas.TensorCat.Dual.ZigzagAction` for the underlying monoidal
  category of `C`, with the monoidal opposite written as the finite tensor category `C.mop`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalOpposite

open scoped MonoidalLeftAction MonoidalRightAction

universe w

namespace FinTensorCat

variable {k : Type w} [Field k] {C E' W : FinTensorCat.{w, w, w + 1} k}

variable (C) in
/-- The right action of `C × (Cᵐᵒᵖ × C)` on `C × C` by
`(x, y) ⊙ᵣ (c₁, d, c₂) = (x ⊗ c₁, (d ⊗ y) ⊗ c₂)`. -/
@[reducible]
def zigzagRightAction :
    MonoidalRightAction (C.carrier × (C.mop.carrier × C.carrier)) (C.carrier × C.carrier) :=
  TensorCat.zigzagRightAction C.carrier

variable (C) in
/-- The left action of `C × (Cᵐᵒᵖ × C)` on `C × C` by
`(c₁, d, c₂) ⊙ₗ (u, v) = ((c₁ ⊗ u) ⊗ d, c₂ ⊗ v)`. -/
@[reducible]
def zigzagLeftAction :
    MonoidalLeftAction (C.carrier × (C.mop.carrier × C.carrier)) (C.carrier × C.carrier) :=
  TensorCat.zigzagLeftAction C.carrier

variable (C) in
/-- The left action of `C` on `C × C` by `c ⊙ₗ (x, y) = (c ⊗ x, y)`. -/
@[reducible]
def zigzagOuterLeftAction : MonoidalLeftAction C.carrier (C.carrier × C.carrier) :=
  TensorCat.zigzagOuterLeftAction C.carrier

variable (C) in
/-- The right action of `C` on `C × C` by `(u, v) ⊙ᵣ c = (u, v ⊗ c)`. -/
@[reducible]
def zigzagOuterRightAction : MonoidalRightAction C.carrier (C.carrier × C.carrier) :=
  TensorCat.zigzagOuterRightAction C.carrier

attribute [local instance] zigzagRightAction zigzagLeftAction zigzagOuterLeftAction
  zigzagOuterRightAction

variable (C) in
/-- The bimodule structure of `C × C` for the outer left action of `C` and the zigzag right
action. -/
@[reducible]
def zigzagRightBimodule :
    BimoduleCategory C.carrier (C.carrier × (C.mop.carrier × C.carrier))
      (C.carrier × C.carrier) :=
  TensorCat.zigzagRightBimodule C.carrier

variable (C) in
/-- The bimodule structure of `C × C` for the zigzag left action and the outer right action
of `C`. -/
@[reducible]
def zigzagLeftBimodule :
    BimoduleCategory (C.carrier × (C.mop.carrier × C.carrier)) C.carrier
      (C.carrier × C.carrier) :=
  TensorCat.zigzagLeftBimodule C.carrier

namespace Product

/-- The generators `c₁ ⊠ (d ⊠ c₂)` of a triple product `C ⊠ (Cᵐᵒᵖ ⊠ C)`, as a functor from
`C × (Cᵐᵒᵖ × C)`. -/
def zigzagGenerators (P' : Product C.mop C E') (T : Product C E' W) :
    C.carrier × (C.mop.carrier × C.carrier) ⥤ W.carrier :=
  (𝟭 C.carrier).prod P'.functor ⋙ T.functor

instance (P' : Product C.mop C E') (T : Product C E' W) : (P'.zigzagGenerators T).Monoidal :=
  inferInstanceAs ((𝟭 C.carrier).prod P'.functor ⋙ T.functor).Monoidal

/-- The generators `c₁ ⊠ (d ⊠ c₂)` of a triple product are dense for right exact
functors. -/
theorem isRexDense_zigzagGenerators (P' : Product C.mop C E') (T : Product C E' W) :
    IsRexDense k (P'.zigzagGenerators T) := by
  have h := T.isDeligneTensorProduct.isRexDense_right P'.isRexDense
  rwa [Functor.uncurry_obj_curry_obj] at h

end Product

variable {E : FinTensorCat.{w, w, w + 1} k} {P : Product C C.mop E} {P' : Product C.mop C E'}
  {T : Product C E' W} {T' : Product E C W} {U : Product C (vect k) C}
  {U' : Product (vect k) C C} {I : FinBimodCat k C W} {J : FinBimodCat k W C}

/-- The generators `x ⊠ y` of a product `id_C ⊠ coev` of the identity bimodule category of
`C` and the coevaluation, as a functor from `C × C`. -/
def zigzagSource
    (eI : FinBimodCat.ExternalProduct (FinBimodCat.regular C) P'.coevaluation U T I) :
    C.carrier × C.carrier ⥤ I.carrier :=
  Functor.uncurry.obj eI.functor

/-- The generators `u ⊠ v` of a product `ev ⊠ id_C` of the evaluation and the identity
bimodule category of `C`, as a functor from `C × C`. -/
def zigzagTarget
    (eJ : FinBimodCat.ExternalProduct P.evaluation (FinBimodCat.regular C) T' U' J) :
    C.carrier × C.carrier ⥤ J.carrier :=
  Functor.uncurry.obj eJ.functor

/-- The generators `x ⊠ y` of `id_C ⊠ coev` are dense for right exact functors. -/
theorem isRexDense_zigzagSource
    (eI : FinBimodCat.ExternalProduct (FinBimodCat.regular C) P'.coevaluation U T I) :
    IsRexDense k (zigzagSource eI) :=
  eI.isDeligneTensorProduct.isRexDense

/-- The generators `u ⊠ v` of `ev ⊠ id_C` are dense for right exact functors. -/
theorem isRexDense_zigzagTarget
    (eJ : FinBimodCat.ExternalProduct P.evaluation (FinBimodCat.regular C) T' U' J) :
    IsRexDense k (zigzagTarget eJ) :=
  eJ.isDeligneTensorProduct.isRexDense

end FinTensorCat

end TensorCat
