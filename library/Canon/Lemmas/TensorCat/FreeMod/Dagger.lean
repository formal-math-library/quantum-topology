import Canon.Lemmas.TensorCat.FreeMod.Forget
import Canon.Lemmas.TensorCat.FreeMod.Monoidal
import Canon.Lemmas.TensorCat.Unitary

/-!
# The dagger of the free modules over a dagger Frobenius algebra

Let `C` be a unitary fusion category and `A` an algebra of `C` such that the multiplication
`μ` and its adjoint `μ†` satisfy the Frobenius law (`TensorCat.IsDaggerFrobenius A`).  Then the
adjoint in `C` of a morphism of free `A`-modules `V ⊗ A ⟶ W ⊗ A` is again a morphism of
`A`-modules, so the category `TensorCat.FreeMod A` of free modules has a dagger, for which the
underlying morphism of an adjoint is the adjoint of the underlying morphism.

The laws of a unitary fusion category hold for this dagger: `f† ≫ f = 0` only for `f = 0`, and,
when `C` is unitary braided and `A` is commutative, the dagger of a tensor product of morphisms
is the tensor product of the daggers.  The free module functor commutes with the daggers, so the
associator and the unitors are unitary.

## Main definitions

* `TensorCat.IsDaggerFrobenius A`: the Frobenius law for `μ` and `μ†`.
* `TensorCat.FreeMod.daggerCategory`: the dagger of the category of free modules.

## Main results

* `TensorCat.FreeMod.act_comp_dagger`: the adjoint of a morphism of modules between free
  modules is a morphism of modules.
* `TensorCat.FreeMod.undMap_dagger`: the underlying morphism of `f†` is the adjoint of that
  of `f`.
* `TensorCat.FreeMod.eq_zero_of_dagger_comp_self`, `TensorCat.FreeMod.dagger_inc`,
  `TensorCat.FreeMod.dagger_whiskerLeft`, `TensorCat.FreeMod.dagger_whiskerRight`,
  `TensorCat.FreeMod.dagger_tensorHom`, `TensorCat.FreeMod.dagger_associator`,
  `TensorCat.FreeMod.dagger_leftUnitor`, `TensorCat.FreeMod.dagger_rightUnitor`.
-/

open CategoryTheory MonoidalCategory MonObj

universe v u

namespace TensorCat

open DaggerCategory

namespace FreeMod

section Und

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [MonObj A]

/-- The morphism of underlying objects given by a morphism `a` of `C` between the generating
objects is `a ⊗ A`. -/
theorem undMap_inc {V W : FreeMod A} (a : V.obj ⟶ W.obj) :
    undMap (inc a : V ⟶ W) = a ▷ A := by
  rw [undMap, inc_hom, comp_whiskerRight, Category.assoc, unit_whiskerRight_act,
    Category.comp_id]

/-- The morphism of underlying objects given by a morphism of free modules whiskered on the
left is the whiskered morphism, up to associators. -/
theorem undMap_whiskerLeft [BraidedCategory C] (V : FreeMod A) {W W' : FreeMod A} (g : W ⟶ W') :
    undMap (V ◁ g) = (α_ V.obj W.obj A).hom ≫ V.obj ◁ undMap g ≫ (α_ V.obj W'.obj A).inv := by
  simp only [undMap, whiskerLeft_hom, act, tensorObj_obj]
  monoidal

/-- Moving the factor `A` to the right past an object `W`, as an isomorphism. -/
def slideIso [BraidedCategory C] (A V W : C) : (V ⊗ A) ⊗ W ≅ (V ⊗ W) ⊗ A :=
  α_ V A W ≪≫ whiskerLeftIso V (β_ W A).symm ≪≫ (α_ V W A).symm

/-- The morphism of the isomorphism `slideIso` is `slide`. -/
@[simp]
theorem slideIso_hom [BraidedCategory C] (A V W : C) : (slideIso A V W).hom = slide A V W := by
  simp [slideIso, slide]

/-- The morphism of underlying objects given by a morphism of free modules whiskered on the
right is the whiskered morphism, up to moving the factor `A`. -/
theorem undMap_whiskerRight [BraidedCategory C] {V V' : FreeMod A} (f : V ⟶ V')
    (W : FreeMod A) :
    undMap (f ▷ W) = (slideIso A V.obj W.obj).inv ≫ undMap f ▷ W.obj ≫ slide A V'.obj W.obj := by
  rw [Iso.eq_inv_comp, slideIso_hom]
  simp only [undMap, whiskerRight_hom, comp_whiskerRight, Category.assoc, tensorObj_obj]
  rw [act_whiskerRight_slide, whiskerRight_slide_assoc]

variable [Preadditive C] [MonoidalPreadditive C]

/-- The morphism of underlying objects is additive in the morphism of free modules. -/
theorem undMap_add {V W : FreeMod A} (f g : V ⟶ W) : undMap (f + g) = undMap f + undMap g := by
  simp only [undMap, add_hom, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp]

/-- The morphism of underlying objects of the zero morphism of free modules is zero. -/
@[simp]
theorem undMap_zero {V W : FreeMod A} : undMap (0 : V ⟶ W) = 0 := by
  simp only [undMap, zero_hom, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp]

/-- The morphism of underlying objects is linear in the morphism of free modules. -/
theorem undMap_smul {k : Type*} [Semiring k] [Linear k C] [MonoidalLinear k C]
    {V W : FreeMod A} (c : k) (f : V ⟶ W) : undMap (c • f) = c • undMap f := by
  simp only [undMap, smul_hom, MonoidalLinear.smul_whiskerRight, Linear.smul_comp]

end Und

end FreeMod

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C]

section Frobenius

variable [IsUnitaryFusion C]

/-- An algebra `A` of a unitary fusion category is a dagger Frobenius algebra when its
multiplication `μ` and the adjoint `μ† : A ⟶ A ⊗ A` satisfy the Frobenius law
`(μ† ⊗ A) ≫ (A ⊗ μ) = μ ≫ μ†`.  The mirror law `(A ⊗ μ†) ≫ (μ ⊗ A) = μ ≫ μ†` is its
adjoint. -/
class IsDaggerFrobenius (A : C) [MonObj A] : Prop where
  frobenius : dagger μ[A] ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] = μ[A] ≫ dagger μ[A]

/-- The counit law of the adjoint of the multiplication of an algebra: `μ† ≫ (A ⊗ η†)` is the
inverse of the unitor. -/
@[reassoc]
theorem dagger_mul_comp_whiskerLeft_dagger_one (A : C) [MonObj A] :
    dagger μ[A] ≫ A ◁ dagger η[A] = (ρ_ A).inv := by
  have h := congrArg (dagger (C := C)) (MonObj.mul_one (X := A))
  simpa only [dagger_comp, IsUnitaryFusion.dagger_whiskerLeft,
    IsUnitaryFusion.dagger_rightUnitor] using h

namespace FreeMod

variable {A : C} [MonObj A]

/-- The adjoint of the action of `A` on a free module is the coaction given by `μ†`. -/
theorem dagger_act (W : C) : dagger (act A W) = W ◁ dagger μ[A] ≫ (α_ W A A).inv := by
  rw [act, dagger_comp, IsUnitaryFusion.dagger_whiskerLeft, IsUnitaryFusion.dagger_associator]

variable [IsDaggerFrobenius A]

/-- The action of a dagger Frobenius algebra on a free module, from the coaction and the
pairing `μ ≫ η†`. -/
theorem act_eq_dagger_act (W : C) :
    act A W = dagger (act A W) ▷ A ≫ (α_ (W ⊗ A) A A).hom ≫
      (W ⊗ A) ◁ (μ[A] ≫ dagger η[A]) ≫ (ρ_ (W ⊗ A)).hom := by
  have h : dagger (act A W) ▷ A ≫ (α_ (W ⊗ A) A A).hom ≫
      (W ⊗ A) ◁ (μ[A] ≫ dagger η[A]) ≫ (ρ_ (W ⊗ A)).hom =
      (α_ W A A).hom ≫ W ◁ ((dagger μ[A] ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) ≫
        A ◁ dagger η[A] ≫ (ρ_ A).hom) := by
    rw [dagger_act]
    monoidal
  rw [h, IsDaggerFrobenius.frobenius, Category.assoc,
    dagger_mul_comp_whiskerLeft_dagger_one_assoc, Iso.inv_hom_id, Category.comp_id, act]

/-- The adjoint of a morphism of modules between free modules over a dagger Frobenius algebra
is a morphism of modules. -/
theorem act_comp_dagger {V W : C} (h : V ⊗ A ⟶ W ⊗ A)
    (hh : act A V ≫ h = h ▷ A ≫ act A W) :
    act A W ≫ dagger h = dagger h ▷ A ≫ act A V := by
  have hd : dagger h ≫ dagger (act A V) = dagger (act A W) ≫ dagger h ▷ A := by
    have := congrArg (dagger (C := C)) hh
    rwa [dagger_comp, dagger_comp, IsUnitaryFusion.dagger_whiskerRight] at this
  calc act A W ≫ dagger h
      = (dagger (act A W) ▷ A ≫ (α_ (W ⊗ A) A A).hom ≫
          (W ⊗ A) ◁ (μ[A] ≫ dagger η[A]) ≫ (ρ_ (W ⊗ A)).hom) ≫ dagger h := by
        rw [← act_eq_dagger_act W]
    _ = (dagger (act A W) ≫ dagger h ▷ A) ▷ A ≫ (α_ (V ⊗ A) A A).hom ≫
          (V ⊗ A) ◁ (μ[A] ≫ dagger η[A]) ≫ (ρ_ (V ⊗ A)).hom := by
        simp only [Category.assoc]
        rw [← rightUnitor_naturality, whisker_exchange_assoc,
          ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc]
    _ = dagger h ▷ A ≫ act A V := by
        rw [← hd, comp_whiskerRight, Category.assoc, ← act_eq_dagger_act V]

/-- The adjoint of a morphism of free modules over a dagger Frobenius algebra: the restriction
to the generating object of the adjoint of the morphism of underlying objects. -/
def daggerHom {V W : FreeMod A} (f : V ⟶ W) : W ⟶ V :=
  ⟨unit A W.obj ≫ dagger (undMap f)⟩

/-- The underlying morphism of the adjoint of a morphism of free modules is the adjoint of the
underlying morphism. -/
theorem undMap_daggerHom {V W : FreeMod A} (f : V ⟶ W) :
    undMap (daggerHom f) = dagger (undMap f) :=
  undMap_mk _ (act_comp_dagger _ (act_comp_undMap f))

/-! ### The dagger of the category of free modules -/

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- The dagger of the category of free modules over a dagger Frobenius algebra of a unitary
fusion category: the adjoint of a morphism of free modules is the morphism of free modules
whose underlying morphism is the adjoint, in `C`, of the underlying morphism. -/
instance daggerCategory : DaggerCategory (FreeMod A) where
  dagger {V W} :=
    { toFun := daggerHom
      map_add' := fun f g => undMap_injective <| by
        rw [undMap_add, undMap_daggerHom, undMap_daggerHom, undMap_daggerHom, undMap_add, map_add]
      map_smul' := fun c f => undMap_injective <| by
        rw [undMap_smul, undMap_daggerHom, undMap_daggerHom, undMap_smul, map_smulₛₗ] }
  dagger_comp f g := undMap_injective <| by
    change undMap (daggerHom (f ≫ g)) = undMap (daggerHom g ≫ daggerHom f)
    rw [undMap_comp, undMap_daggerHom, undMap_daggerHom, undMap_daggerHom, undMap_comp,
      dagger_comp]
  dagger_dagger f := undMap_injective <| by
    change undMap (daggerHom (daggerHom f)) = undMap f
    rw [undMap_daggerHom, undMap_daggerHom, dagger_dagger]

/-- The underlying morphism of the adjoint of a morphism of free modules is the adjoint of the
underlying morphism: the underlying object functor commutes with the daggers. -/
theorem undMap_dagger {V W : FreeMod A} (f : V ⟶ W) : undMap (dagger f) = dagger (undMap f) :=
  undMap_daggerHom f

/-- The dagger of the free modules is positive in the sense of unitary fusion categories:
`f† ≫ f = 0` only for `f = 0`. -/
theorem eq_zero_of_dagger_comp_self {V W : FreeMod A} (f : V ⟶ W) (h : dagger f ≫ f = 0) :
    f = 0 := by
  apply undMap_injective
  have h1 : dagger (undMap f) ≫ undMap f = 0 := by
    rw [← undMap_dagger, ← undMap_comp, h, undMap_zero]
  rw [undMap_zero]
  exact IsUnitaryFusion.eq_zero_of_dagger_comp_self _ h1

/-- The free module functor commutes with the daggers. -/
theorem dagger_inc {V W : FreeMod A} (a : V.obj ⟶ W.obj) :
    dagger (inc a : V ⟶ W) = (inc (dagger a) : W ⟶ V) := by
  apply undMap_injective
  rw [undMap_dagger, undMap_inc, undMap_inc, IsUnitaryFusion.dagger_whiskerRight]

/-- The isomorphism of free modules given by a unitary isomorphism of `C` is unitary. -/
theorem dagger_incIso_hom {V W : C} (e : V ≅ W) (he : dagger e.hom = e.inv) :
    dagger (incIso e : (of V : FreeMod A) ≅ of W).hom = (incIso e).inv := by
  rw [incIso_hom, incIso_inv, dagger_inc, he]

end FreeMod

end Frobenius

section Braided

variable [BraidedCategory C] [IsUnitaryBraidedFusion C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {A : C} [MonObj A] [IsDaggerFrobenius A]

namespace FreeMod

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [MonObj A] [IsDaggerFrobenius A] in
/-- Moving the factor `A` past an object is unitary. -/
theorem dagger_slide (V W : C) : dagger (slide A V W) = (slideIso A V W).inv := by
  simp only [slide, slideIso, dagger_comp, IsUnitaryFusion.dagger_whiskerLeft,
    IsUnitaryFusion.dagger_associator, IsUnitaryFusion.dagger_associator_inv,
    IsUnitaryBraidedFusion.dagger_braiding_inv, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
    Category.assoc]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [MonObj A] [IsDaggerFrobenius A] in
/-- The inverse of moving the factor `A` past an object is unitary. -/
theorem dagger_slideIso_inv (V W : C) : dagger (slideIso A V W).inv = slide A V W := by
  rw [← dagger_slide, dagger_dagger]

/-- The dagger of the free modules commutes with whiskering on the left. -/
theorem dagger_whiskerLeft (V : FreeMod A) {W W' : FreeMod A} (g : W ⟶ W') :
    dagger (V ◁ g) = V ◁ dagger g := by
  apply undMap_injective
  rw [undMap_dagger, undMap_whiskerLeft, undMap_whiskerLeft, undMap_dagger]
  dsimp only [tensorObj_obj]
  simp only [dagger_comp, IsUnitaryFusion.dagger_whiskerLeft, IsUnitaryFusion.dagger_associator,
    IsUnitaryFusion.dagger_associator_inv, Category.assoc]

/-- The dagger of the free modules commutes with whiskering on the right. -/
theorem dagger_whiskerRight {V V' : FreeMod A} (f : V ⟶ V') (W : FreeMod A) :
    dagger (f ▷ W) = dagger f ▷ W := by
  apply undMap_injective
  rw [undMap_dagger, undMap_whiskerRight, undMap_whiskerRight, undMap_dagger]
  dsimp only [tensorObj_obj]
  simp only [dagger_comp, IsUnitaryFusion.dagger_whiskerRight, dagger_slide, dagger_slideIso_inv,
    Category.assoc]

/-- The associator of the free modules is unitary. -/
theorem dagger_associator (V W U : FreeMod A) : dagger (α_ V W U).hom = (α_ V W U).inv :=
  dagger_incIso_hom _ (IsUnitaryFusion.dagger_associator _ _ _)

/-- The left unitor of the free modules is unitary. -/
theorem dagger_leftUnitor (V : FreeMod A) : dagger (λ_ V).hom = (λ_ V).inv :=
  dagger_incIso_hom _ (IsUnitaryFusion.dagger_leftUnitor _)

/-- The right unitor of the free modules is unitary. -/
theorem dagger_rightUnitor (V : FreeMod A) : dagger (ρ_ V).hom = (ρ_ V).inv :=
  dagger_incIso_hom _ (IsUnitaryFusion.dagger_rightUnitor _)

variable [IsCommMonObj A]

/-- The dagger of a tensor product of morphisms of free modules is the tensor product of
their daggers. -/
theorem dagger_tensorHom {V V' W W' : FreeMod A} (f : V ⟶ V') (g : W ⟶ W') :
    dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g := by
  rw [tensorHom_def, dagger_comp, dagger_whiskerLeft, dagger_whiskerRight, tensorHom_def,
    whisker_exchange]

end FreeMod

end Braided

end TensorCat
