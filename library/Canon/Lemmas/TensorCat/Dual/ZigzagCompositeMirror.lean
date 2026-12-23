/-
The composite of the two bimodule categories of the second zigzag, as a balanced functor
with values in `Cᵐᵒᵖ`.
-/
import Canon.Lemmas.TensorCat.Dual.BalancedGeneratorsSection
import Canon.Lemmas.TensorCat.Dual.MonoidalOppositeCat
import Canon.Lemmas.TensorCat.Dual.RexParameter
import Canon.Lemmas.TensorCat.Dual.ZigzagChainMirrorIso
import Canon.Lemmas.TensorCat.Dual.ZigzagGeneratorsMirror

/-!
# The relative Deligne tensor product of the second zigzag

Let `C` be a finite tensor category, `I` a product `coev ⊠ id` and `J` a product `id ⊠ ev`,
the identity being that of the monoidal opposite of `C`: bimodule categories from `Cᵐᵒᵖ` to
the triple product `W = Cᵐᵒᵖ ⊠ (C ⊠ Cᵐᵒᵖ)` and from `W` to `Cᵐᵒᵖ`, with their generators
`y ⊠ z` and `z' ⊠ u`.

* `TensorCat.FinTensorCat.exists_chainMirrorExtension`: the chain functor
  `((y, z), (z', u)) ↦ (z' ⊗ y) ⊗ (u ⊗ z)` of the second zigzag is the restriction to
  generators of a right exact bilinear functor `I × J → Cᵐᵒᵖ`.
* `TensorCat.FinTensorCat.exists_zigzagMirrorBalancedFunctor`: when the generators of `I`
  and of `J` commute with the actions of the second zigzag through the generators of `W`,
  there is a relative Deligne tensor product of `I` and `J` over `W` with values in `Cᵐᵒᵖ`
  whose restriction to generators is the chain functor with its balancing,
  `TensorCat.chainMirrorData`.

The statements for the first zigzag are in `Canon.Lemmas.TensorCat.Dual.ZigzagComposite`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalOpposite

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

section Exact

variable {k : Type w} [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

attribute [local instance] mopPreadditiveStructure mopLinearStructure

/-- The chain functor of the second zigzag at a fixed object of the first variable,
`(z', u) ↦ (z' ⊗ y) ⊗ (u ⊗ z)`, is right exact linear in each of `z'` and `u` when the tensor
product of `C` is right exact linear in each variable. -/
theorem isRightExactBilinear_curry_chainMirrorFunctor_obj
    (h : IsRightExactBilinear k (curriedTensor C)) (x : C × Cᴹᵒᵖ) :
    IsRightExactBilinear k (Functor.curry.obj ((chainMirrorFunctor C).obj x)) := by
  have hm := isRightExactLinear_mopFunctor (k := k) C
  have hu := isRightExactLinear_unmopFunctor (k := k) C
  refine ⟨fun b => ?_, fun u => ?_⟩
  · refine IsRightExactLinear.of_iso
      (F := (curriedTensor C).flip.obj x.2.unmop ⋙ (curriedTensor C).obj (b.unmop ⊗ x.1) ⋙
        mopFunctor C)
      (NatIso.ofComponents (fun u => Iso.refl _) ?_) ((h.2 _).comp ((h.1 _).comp hm))
    intro u u' g
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    change ((b.unmop ⊗ x.1) ◁ (g ▷ x.2.unmop)).mop =
      ((𝟙 b.unmop ⊗ₘ 𝟙 x.1) ⊗ₘ (g ⊗ₘ 𝟙 x.2.unmop)).mop
    simp
  · refine IsRightExactLinear.of_iso
      (F := unmopFunctor C ⋙ (curriedTensor C).flip.obj x.1 ⋙
        (curriedTensor C).flip.obj (u ⊗ x.2.unmop) ⋙ mopFunctor C)
      (NatIso.ofComponents (fun b => Iso.refl _) ?_)
      (hu.comp ((h.2 _).comp ((h.2 _).comp hm)))
    intro b b' g
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    change ((g.unmop ▷ x.1) ▷ (u ⊗ x.2.unmop)).mop =
      ((g.unmop ⊗ₘ 𝟙 x.1) ⊗ₘ (𝟙 u ⊗ₘ 𝟙 x.2.unmop)).mop
    simp

/-- The chain functor of the second zigzag at a fixed object of the second variable,
`(y, z) ↦ (z' ⊗ y) ⊗ (u ⊗ z)`, is right exact linear in each of `y` and `z` when the tensor
product of `C` is right exact linear in each variable. -/
theorem isRightExactBilinear_curry_chainMirrorFunctor_flip_obj
    (h : IsRightExactBilinear k (curriedTensor C)) (x : Cᴹᵒᵖ × C) :
    IsRightExactBilinear k (Functor.curry.obj ((chainMirrorFunctor C).flip.obj x)) := by
  have hm := isRightExactLinear_mopFunctor (k := k) C
  have hu := isRightExactLinear_unmopFunctor (k := k) C
  refine ⟨fun y => ?_, fun z => ?_⟩
  · refine IsRightExactLinear.of_iso
      (F := unmopFunctor C ⋙ (curriedTensor C).obj x.2 ⋙
        (curriedTensor C).obj (x.1.unmop ⊗ y) ⋙ mopFunctor C)
      (NatIso.ofComponents (fun z => Iso.refl _) ?_)
      (hu.comp ((h.1 _).comp ((h.1 _).comp hm)))
    intro z z' g
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    change ((x.1.unmop ⊗ y) ◁ (x.2 ◁ g.unmop)).mop =
      ((𝟙 x.1.unmop ⊗ₘ 𝟙 y) ⊗ₘ (𝟙 x.2 ⊗ₘ g.unmop)).mop
    simp
  · refine IsRightExactLinear.of_iso
      (F := (curriedTensor C).obj x.1.unmop ⋙
        (curriedTensor C).flip.obj (x.2 ⊗ z.unmop) ⋙ mopFunctor C)
      (NatIso.ofComponents (fun y => Iso.refl _) ?_) ((h.1 _).comp ((h.2 _).comp hm))
    intro y y' g
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    change ((x.1.unmop ◁ g) ▷ (x.2 ⊗ z.unmop)).mop =
      ((𝟙 x.1.unmop ⊗ₘ g) ⊗ₘ (𝟙 x.2 ⊗ₘ 𝟙 z.unmop)).mop
    simp

/-- A functor on `Cᴹᵒᵖ × C` that is right exact linear in each variable is right exact
linear on the objects `(𝟙, d)`, as a functor of the object `d` of `Cᴹᵒᵖ`. -/
theorem isRightExactLinear_chainMirrorSection_comp_uncurry {D : Type u} [Category.{v} D]
    [Preadditive D] [Linear k D] {F : Cᴹᵒᵖ ⥤ C ⥤ D} (hF : IsRightExactBilinear k F) :
    IsRightExactLinear k (chainMirrorSection C ⋙ Functor.uncurry.obj F) :=
  IsRightExactLinear.of_iso (F := unmopFunctor C ⋙ F.obj (𝟙_ Cᴹᵒᵖ))
    (NatIso.ofComponents (fun d => Iso.refl _) (fun {d d'} g => by
      change (F.obj (𝟙_ Cᴹᵒᵖ)).map g.unmop ≫ 𝟙 _ =
        𝟙 _ ≫ (F.map (𝟙 (𝟙_ Cᴹᵒᵖ))).app d.unmop ≫ (F.obj (𝟙_ Cᴹᵒᵖ)).map g.unmop
      rw [Category.comp_id, Category.id_comp, CategoryTheory.Functor.map_id, NatTrans.id_app,
        Category.id_comp]))
    ((isRightExactLinear_unmopFunctor C).comp (hF.1 _))

end Exact

namespace FinTensorCat

variable {k : Type w} [Field k] {C E E' W : FinTensorCat.{w, w, w + 1} k}
  {P : Product C C.mop E} {P' : Product C.mop C E'} {T : Product C.mop E W}
  {T' : Product E' C.mop W} {U : Product C.mop (vect k) C.mop}
  {U' : Product (vect k) C.mop C.mop} {I : FinBimodCat k C.mop W} {J : FinBimodCat k W C.mop}

attribute [local instance] zigzagMirrorRightAction zigzagMirrorLeftAction
  _root_.TensorCat.zigzagMirrorRightAction _root_.TensorCat.zigzagMirrorLeftAction

/-- The chain functor `((y, z), (z', u)) ↦ (z' ⊗ y) ⊗ (u ⊗ z)` of the second zigzag is the
restriction to the generators `y ⊠ z` of `coev ⊠ id` and `z' ⊠ u` of `id ⊠ ev` of a functor
of two variables that is right exact linear in each variable. -/
theorem exists_chainMirrorExtension
    (eI : FinBimodCat.ExternalProduct P'.coevaluation (FinBimodCat.regular C.mop) U' T' I)
    (eJ : FinBimodCat.ExternalProduct (FinBimodCat.regular C.mop) P.evaluation T U J) :
    ∃ F : I.carrier ⥤ J.carrier ⥤ C.mop.carrier, IsRightExactBilinear k F ∧
      Nonempty (zigzagMirrorSource eI ⋙ F ⋙
        (Functor.whiskeringLeft (C.mop.carrier × C.carrier) J.carrier C.mop.carrier).obj
          (zigzagMirrorTarget eJ) ≅ chainMirrorFunctor C.carrier) :=
  IsDeligneTensorProduct.exists_bifunctor_iso eI.isDeligneTensorProduct
    eJ.isDeligneTensorProduct (IsLocallyFinite.abelian (k := k) (C := C.mop.carrier))
    (chainMirrorFunctor C.carrier)
    (isRightExactBilinear_curry_chainMirrorFunctor_obj C.carrier C.tensor_bilinear)
    (isRightExactBilinear_curry_chainMirrorFunctor_flip_obj C.carrier C.tensor_bilinear)

/-- The relative Deligne tensor product of the two bimodule categories of the second
zigzag. Let `I` be a product `coev ⊠ id` and `J` a product `id ⊠ ev` whose generators
commute with the actions of `Cᵐᵒᵖ × (C × Cᵐᵒᵖ)` of the second zigzag through the generators
of the triple product `W`. Then there is a relative Deligne tensor product of `I` and `J`
over `W` with values in `Cᵐᵒᵖ` that is, on generators, the chain functor
`((y, z), (z', u)) ↦ (z' ⊗ y) ⊗ (u ⊗ z)` with its balancing. -/
theorem exists_zigzagMirrorBalancedFunctor
    (eI : FinBimodCat.ExternalProduct P'.coevaluation (FinBimodCat.regular C.mop) U' T' I)
    (eJ : FinBimodCat.ExternalProduct (FinBimodCat.regular C.mop) P.evaluation T U J)
    (r : RightLinearOver (P.zigzagMirrorGenerators T) (zigzagMirrorSource eI))
    (l : LeftLinearOver (P.zigzagMirrorGenerators T) (zigzagMirrorTarget eJ)) :
    ∃ B : BalancedFunctor k W.carrier I.carrier J.carrier C.mop.carrier,
      IsRelativeDeligneProduct k B ∧
        Nonempty ((B.restrictData r l).Iso (chainMirrorData C.carrier)) := by
  obtain ⟨F, hF, ⟨e₀⟩⟩ := exists_chainMirrorExtension eI eJ
  exact BalancedData.exists_isRelativeDeligneProduct W.rigid
    (IsLocallyFinite.abelian (k := k) (C := C.mop.carrier)) I.rightAction_bilinear
    J.leftAction_bilinear (Product.isRexDense_zigzagMirrorGenerators P T)
    (isRexDense_zigzagMirrorSource eI) (isRexDense_zigzagMirrorTarget eJ) r l
    (chainMirrorData C.carrier) F hF e₀ (𝟙_ C.carrier, 𝟙_ C.mop.carrier)
    (chainMirrorSection C.carrier)
    (isRightExactLinear_chainMirrorSection_comp_uncurry C.carrier
      eJ.isDeligneTensorProduct.isRightExactBilinear)
    (chainMirrorFunctorUnitIso C.carrier) (fun _ _ Γ => Γ.nonempty_chainMirrorDataIso)

end FinTensorCat

end TensorCat
