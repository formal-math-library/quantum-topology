/-
The generators of the triple product `Cᵐᵒᵖ ⊠ (C ⊠ Cᵐᵒᵖ)` and the actions on pairs of objects
that the two bimodule categories of the second zigzag carry.
-/
import Canon.Lemmas.TensorCat.Dual.DenseComp
import Canon.Lemmas.TensorCat.Dual.Evaluation
import Canon.Lemmas.TensorCat.Dual.ZigzagActionMirror

/-!
# Generators for the second zigzag of the duality between `C` and its monoidal opposite

Let `C` be a finite tensor category, `E` a product `C ⊠ Cᵐᵒᵖ` and `W` a product
`Cᵐᵒᵖ ⊠ E`.

* `TensorCat.FinTensorCat.Product.zigzagMirrorGenerators P T`: the monoidal functor
  `(d₁, c, d₂) ↦ d₁ ⊠ (c ⊠ d₂)` from `Cᵐᵒᵖ × (C × Cᵐᵒᵖ)` to `W`; it is dense for right exact
  functors (`TensorCat.FinTensorCat.Product.isRexDense_zigzagMirrorGenerators`).
* `TensorCat.FinTensorCat.zigzagMirrorRightAction`,
  `TensorCat.FinTensorCat.zigzagMirrorLeftAction`,
  `TensorCat.FinTensorCat.zigzagMirrorOuterLeftAction`,
  `TensorCat.FinTensorCat.zigzagMirrorOuterRightAction`,
  `TensorCat.FinTensorCat.zigzagMirrorRightBimodule`,
  `TensorCat.FinTensorCat.zigzagMirrorLeftBimodule`: the actions of
  `Canon.Lemmas.TensorCat.Dual.ZigzagActionMirror` for the underlying monoidal category of
  `C`, with the monoidal opposite written as the finite tensor category `C.mop`.
* `TensorCat.FinTensorCat.zigzagMirrorSource`, `TensorCat.FinTensorCat.zigzagMirrorTarget`:
  the generators of `coev ⊠ id` and of `id ⊠ ev`, the identity being that of `C.mop`.

The first zigzag is in `Canon.Lemmas.TensorCat.Dual.ZigzagGenerators`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalOpposite

open scoped MonoidalLeftAction MonoidalRightAction

universe w

namespace FinTensorCat

variable {k : Type w} [Field k] {C E W : FinTensorCat.{w, w, w + 1} k}

variable (C) in
/-- The right action of `Cᵐᵒᵖ × (C × Cᵐᵒᵖ)` on `C × Cᵐᵒᵖ` by
`(y, z) ⊙ᵣ (d₁, c, d₂) = ((d₁ ⊗ y) ⊗ c, z ⊗ d₂)`. -/
@[reducible]
def zigzagMirrorRightAction :
    MonoidalRightAction (C.mop.carrier × (C.carrier × C.mop.carrier))
      (C.carrier × C.mop.carrier) :=
  TensorCat.zigzagMirrorRightAction C.carrier

variable (C) in
/-- The left action of `Cᵐᵒᵖ × (C × Cᵐᵒᵖ)` on `Cᵐᵒᵖ × C` by
`(d₁, c, d₂) ⊙ₗ (z, u) = (d₁ ⊗ z, (c ⊗ u) ⊗ d₂)`. -/
@[reducible]
def zigzagMirrorLeftAction :
    MonoidalLeftAction (C.mop.carrier × (C.carrier × C.mop.carrier))
      (C.mop.carrier × C.carrier) :=
  TensorCat.zigzagMirrorLeftAction C.carrier

variable (C) in
/-- The left action of `Cᵐᵒᵖ` on `C × Cᵐᵒᵖ` by `d ⊙ₗ (y, z) = (y, d ⊗ z)`. -/
@[reducible]
def zigzagMirrorOuterLeftAction :
    MonoidalLeftAction C.mop.carrier (C.carrier × C.mop.carrier) :=
  TensorCat.zigzagMirrorOuterLeftAction C.carrier

variable (C) in
/-- The right action of `Cᵐᵒᵖ` on `Cᵐᵒᵖ × C` by `(z, u) ⊙ᵣ d = (z ⊗ d, u)`. -/
@[reducible]
def zigzagMirrorOuterRightAction :
    MonoidalRightAction C.mop.carrier (C.mop.carrier × C.carrier) :=
  TensorCat.zigzagMirrorOuterRightAction C.carrier

attribute [local instance] zigzagMirrorRightAction zigzagMirrorLeftAction
  zigzagMirrorOuterLeftAction zigzagMirrorOuterRightAction

variable (C) in
/-- The bimodule structure of `C × Cᵐᵒᵖ` for the outer left action of `Cᵐᵒᵖ` and the right
action of the second zigzag. -/
@[reducible]
def zigzagMirrorRightBimodule :
    BimoduleCategory C.mop.carrier (C.mop.carrier × (C.carrier × C.mop.carrier))
      (C.carrier × C.mop.carrier) :=
  TensorCat.zigzagMirrorRightBimodule C.carrier

variable (C) in
/-- The bimodule structure of `Cᵐᵒᵖ × C` for the left action of the second zigzag and the
outer right action of `Cᵐᵒᵖ`. -/
@[reducible]
def zigzagMirrorLeftBimodule :
    BimoduleCategory (C.mop.carrier × (C.carrier × C.mop.carrier)) C.mop.carrier
      (C.mop.carrier × C.carrier) :=
  TensorCat.zigzagMirrorLeftBimodule C.carrier

namespace Product

/-- The generators `d₁ ⊠ (c ⊠ d₂)` of a triple product `Cᵐᵒᵖ ⊠ (C ⊠ Cᵐᵒᵖ)`, as a functor from
`Cᵐᵒᵖ × (C × Cᵐᵒᵖ)`. -/
def zigzagMirrorGenerators (P : Product C C.mop E) (T : Product C.mop E W) :
    C.mop.carrier × (C.carrier × C.mop.carrier) ⥤ W.carrier :=
  (𝟭 C.mop.carrier).prod P.functor ⋙ T.functor

instance (P : Product C C.mop E) (T : Product C.mop E W) :
    (P.zigzagMirrorGenerators T).Monoidal :=
  inferInstanceAs ((𝟭 C.mop.carrier).prod P.functor ⋙ T.functor).Monoidal

/-- The generators `d₁ ⊠ (c ⊠ d₂)` of a triple product are dense for right exact
functors. -/
theorem isRexDense_zigzagMirrorGenerators (P : Product C C.mop E) (T : Product C.mop E W) :
    IsRexDense k (P.zigzagMirrorGenerators T) := by
  have h := T.isDeligneTensorProduct.isRexDense_right P.isRexDense
  rwa [Functor.uncurry_obj_curry_obj] at h

end Product

variable {E' : FinTensorCat.{w, w, w + 1} k} {P : Product C C.mop E}
  {P' : Product C.mop C E'} {T : Product C.mop E W} {T' : Product E' C.mop W}
  {U : Product C.mop (vect k) C.mop} {U' : Product (vect k) C.mop C.mop}
  {I : FinBimodCat k C.mop W} {J : FinBimodCat k W C.mop}

/-- The generators `y ⊠ z` of a product `coev ⊠ id` of the coevaluation and the identity
bimodule category of the monoidal opposite of `C`, as a functor from `C × Cᵐᵒᵖ`. -/
def zigzagMirrorSource
    (eI : FinBimodCat.ExternalProduct P'.coevaluation (FinBimodCat.regular C.mop) U' T' I) :
    C.carrier × C.mop.carrier ⥤ I.carrier :=
  Functor.uncurry.obj eI.functor

/-- The generators `z ⊠ u` of a product `id ⊠ ev` of the identity bimodule category of the
monoidal opposite of `C` and the evaluation, as a functor from `Cᵐᵒᵖ × C`. -/
def zigzagMirrorTarget
    (eJ : FinBimodCat.ExternalProduct (FinBimodCat.regular C.mop) P.evaluation T U J) :
    C.mop.carrier × C.carrier ⥤ J.carrier :=
  Functor.uncurry.obj eJ.functor

/-- The generators `y ⊠ z` of `coev ⊠ id` are dense for right exact functors. -/
theorem isRexDense_zigzagMirrorSource
    (eI : FinBimodCat.ExternalProduct P'.coevaluation (FinBimodCat.regular C.mop) U' T' I) :
    IsRexDense k (zigzagMirrorSource eI) :=
  eI.isDeligneTensorProduct.isRexDense

/-- The generators `z ⊠ u` of `id ⊠ ev` are dense for right exact functors. -/
theorem isRexDense_zigzagMirrorTarget
    (eJ : FinBimodCat.ExternalProduct (FinBimodCat.regular C.mop) P.evaluation T U J) :
    IsRexDense k (zigzagMirrorTarget eJ) :=
  eJ.isDeligneTensorProduct.isRexDense

end FinTensorCat

end TensorCat
