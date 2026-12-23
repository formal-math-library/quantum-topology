/-
The composite of the two bimodule categories of the zigzag, as a balanced functor with
values in `C`.
-/
import Canon.Lemmas.TensorCat.Dual.BalancedGeneratorsSection
import Canon.Lemmas.TensorCat.Dual.RexParameter
import Canon.Lemmas.TensorCat.Dual.ZigzagChain
import Canon.Lemmas.TensorCat.Dual.ZigzagGenerators

/-!
# The relative Deligne tensor product of the zigzag

Let `C` be a finite tensor category, `I` a product `id_C ⊠ coev` and `J` a product
`ev ⊠ id_C`, bimodule categories from `C` to the triple product `W = C ⊠ (Cᵐᵒᵖ ⊠ C)` and
from `W` to `C`, with their generators `x ⊠ y` and `u ⊠ v`.

* `TensorCat.FinTensorCat.exists_chainExtension`: the chain functor
  `((x, y), (u, v)) ↦ (x ⊗ u) ⊗ (y ⊗ v)` is the restriction to generators of a right exact
  bilinear functor `I × J → C`.
* `TensorCat.FinTensorCat.exists_zigzagBalancedFunctor`: when the generators of `I` and of
  `J` commute with the zigzag actions through the generators of `W`, there is a relative
  Deligne tensor product of `I` and `J` over `W` with values in `C` whose restriction to
  generators is the chain functor with its balancing, `TensorCat.chainData`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalOpposite

open scoped MonoidalLeftAction MonoidalRightAction

universe w

/-- A right exact bilinear functor, as a functor on the product category, is right exact
linear on the objects `(a, b)` with `b` fixed. -/
theorem isRightExactLinear_sectL_comp_uncurry {k : Type w} [Field k] {A B D : Type (w + 1)}
    [Category.{w} A] [Preadditive A] [Linear k A] [Category.{w} B] [Preadditive B]
    [Linear k B] [Category.{w} D] [Preadditive D] [Linear k D] {F : A ⥤ B ⥤ D}
    (hF : IsRightExactBilinear k F) (b : B) :
    IsRightExactLinear k (Prod.sectL A b ⋙ Functor.uncurry.obj F) :=
  IsRightExactLinear.of_iso (F := F.flip.obj b)
    (NatIso.ofComponents (fun c => Iso.refl _) (fun {c c'} g => by
      change (F.map g).app b ≫ 𝟙 _ = 𝟙 _ ≫ (F.map g).app b ≫ (F.obj c').map (𝟙 b)
      rw [Category.comp_id, Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]))
    (hF.2 b)

namespace FinTensorCat

variable {k : Type w} [Field k] {C E E' W : FinTensorCat.{w, w, w + 1} k}
  {P : Product C C.mop E} {P' : Product C.mop C E'} {T : Product C E' W}
  {T' : Product E C W} {U : Product C (vect k) C} {U' : Product (vect k) C C}
  {I : FinBimodCat k C W} {J : FinBimodCat k W C}

attribute [local instance] zigzagRightAction zigzagLeftAction
  _root_.TensorCat.zigzagRightAction _root_.TensorCat.zigzagLeftAction

/-- The chain functor at a fixed object of the first variable,
`(u, v) ↦ (x ⊗ u) ⊗ (y ⊗ v)`, is right exact linear in each of `u` and `v`. -/
theorem isRightExactBilinear_curry_chainFunctor_obj (x : C.carrier × C.carrier) :
    IsRightExactBilinear k (Functor.curry.obj ((chainFunctor C.carrier).obj x)) := by
  have hl : ∀ c : C.carrier, IsRightExactLinear k (tensorLeft c) := C.tensor_bilinear.1
  have hr : ∀ c : C.carrier, IsRightExactLinear k (tensorRight c) := C.tensor_bilinear.2
  refine ⟨fun u => ?_, fun v => ?_⟩
  · refine IsRightExactLinear.of_iso (F := tensorLeft x.2 ⋙ tensorLeft (x.1 ⊗ u))
      (NatIso.ofComponents (fun v => Iso.refl _) ?_) ((hl x.2).comp (hl (x.1 ⊗ u)))
    intro v v' g
    simp [chainFunctor_obj_map]
  · refine IsRightExactLinear.of_iso (F := tensorLeft x.1 ⋙ tensorRight (x.2 ⊗ v))
      (NatIso.ofComponents (fun u => Iso.refl _) ?_) ((hl x.1).comp (hr (x.2 ⊗ v)))
    intro u u' g
    simp [chainFunctor_obj_map]

/-- The chain functor at a fixed object of the second variable,
`(x, y) ↦ (x ⊗ u) ⊗ (y ⊗ v)`, is right exact linear in each of `x` and `y`. -/
theorem isRightExactBilinear_curry_chainFunctor_flip_obj (x : C.carrier × C.carrier) :
    IsRightExactBilinear k (Functor.curry.obj ((chainFunctor C.carrier).flip.obj x)) := by
  have hl : ∀ c : C.carrier, IsRightExactLinear k (tensorLeft c) := C.tensor_bilinear.1
  have hr : ∀ c : C.carrier, IsRightExactLinear k (tensorRight c) := C.tensor_bilinear.2
  refine ⟨fun u => ?_, fun v => ?_⟩
  · refine IsRightExactLinear.of_iso (F := tensorRight x.2 ⋙ tensorLeft (u ⊗ x.1))
      (NatIso.ofComponents (fun v => Iso.refl _) ?_) ((hr x.2).comp (hl (u ⊗ x.1)))
    intro v v' g
    simp [chainFunctor_map_app]
  · refine IsRightExactLinear.of_iso (F := tensorRight x.1 ⋙ tensorRight (v ⊗ x.2))
      (NatIso.ofComponents (fun u => Iso.refl _) ?_) ((hr x.1).comp (hr (v ⊗ x.2)))
    intro u u' g
    simp [chainFunctor_map_app]

/-- The chain functor `((x, y), (u, v)) ↦ (x ⊗ u) ⊗ (y ⊗ v)` is the restriction to the
generators `x ⊠ y` of `id_C ⊠ coev` and `u ⊠ v` of `ev ⊠ id_C` of a functor of two variables
that is right exact linear in each variable. -/
theorem exists_chainExtension
    (eI : FinBimodCat.ExternalProduct (FinBimodCat.regular C) P'.coevaluation U T I)
    (eJ : FinBimodCat.ExternalProduct P.evaluation (FinBimodCat.regular C) T' U' J) :
    ∃ F : I.carrier ⥤ J.carrier ⥤ C.carrier, IsRightExactBilinear k F ∧
      Nonempty (zigzagSource eI ⋙ F ⋙
        (Functor.whiskeringLeft (C.carrier × C.carrier) J.carrier C.carrier).obj
          (zigzagTarget eJ) ≅ chainFunctor C.carrier) :=
  IsDeligneTensorProduct.exists_bifunctor_iso eI.isDeligneTensorProduct
    eJ.isDeligneTensorProduct (IsLocallyFinite.abelian (k := k) (C := C.carrier))
    (chainFunctor C.carrier) isRightExactBilinear_curry_chainFunctor_obj
    isRightExactBilinear_curry_chainFunctor_flip_obj

/-- The relative Deligne tensor product of the two bimodule categories of the zigzag. Let
`I` be a product `id_C ⊠ coev` and `J` a product `ev ⊠ id_C` whose generators commute with
the zigzag actions of `C × (Cᵐᵒᵖ × C)` through the generators of the triple product `W`.
Then there is a relative Deligne tensor product of `I` and `J` over `W` with values in `C`
that is, on generators, the chain functor `((x, y), (u, v)) ↦ (x ⊗ u) ⊗ (y ⊗ v)` with its
balancing. -/
theorem exists_zigzagBalancedFunctor
    (eI : FinBimodCat.ExternalProduct (FinBimodCat.regular C) P'.coevaluation U T I)
    (eJ : FinBimodCat.ExternalProduct P.evaluation (FinBimodCat.regular C) T' U' J)
    (r : RightLinearOver (P'.zigzagGenerators T) (zigzagSource eI))
    (l : LeftLinearOver (P'.zigzagGenerators T) (zigzagTarget eJ)) :
    ∃ B : BalancedFunctor k W.carrier I.carrier J.carrier C.carrier,
      IsRelativeDeligneProduct k B ∧
        Nonempty ((B.restrictData r l).Iso (chainData C.carrier)) := by
  obtain ⟨F, hF, ⟨e₀⟩⟩ := exists_chainExtension eI eJ
  exact BalancedData.exists_isRelativeDeligneProduct W.rigid
    (IsLocallyFinite.abelian (k := k) (C := C.carrier)) I.rightAction_bilinear
    J.leftAction_bilinear (Product.isRexDense_zigzagGenerators P' T)
    (isRexDense_zigzagSource eI) (isRexDense_zigzagTarget eJ) r l (chainData C.carrier) F hF
    e₀ (𝟙_ C.carrier, 𝟙_ C.carrier) (Prod.sectL C.carrier (𝟙_ C.carrier))
    (isRightExactLinear_sectL_comp_uncurry eJ.isDeligneTensorProduct.isRightExactBilinear
      (𝟙_ C.carrier))
    (chainFunctorUnitIso C.carrier) (fun _ _ Γ => ⟨Γ.chainDataIso⟩)

end FinTensorCat

end TensorCat
