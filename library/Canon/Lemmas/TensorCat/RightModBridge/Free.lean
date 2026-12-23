/-
The tensor product over a commutative algebra of two free right modules is free.
-/
import Canon.Lemmas.TensorCat.FreeMod.Monoidal
import Canon.TensorCat.RightModule.Monoidal

/-!
# Tensor products of free right modules

Let `A` be a commutative algebra of a braided monoidal category `C`.  In the category
`TensorCat.RightMod A`, where `A` acts from the left through the braiding `c_{A,M}`, the tensor
product over `A` of the free modules on `V` and `W` is the free module on `V ⊗ W`: the factor
`A` of `V ⊗ A` moves past `W` by `c_{A,W}` and is multiplied with the factor `A` of `W ⊗ A`.

* `TensorCat.RightMod.freeGen`: the morphism `V ⊗ W ⟶ (free V ⊗_A free W)` generating it.
* `TensorCat.RightMod.freeTensorIso`: the isomorphism `free V ⊗_A free W ≅ free (V ⊗ W)`.
* `TensorCat.RightMod.freeTensor_hom_ext`: maps out of it are determined on the generator.
-/

universe v u

open CategoryTheory MonoidalCategory BraidedCategory Limits MonObj

namespace TensorCat

namespace RightMod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {A : C} [MonObj A]


/-- The unit of `A` followed by a morphism to a module and the action is that morphism. -/
@[reassoc]
theorem unit_whiskerRight_act (M : RightMod A) {X : C} (g : X ⟶ M.X) :
    FreeMod.unit A X ≫ g ▷ A ≫ M.act = g := by
  rw [← FreeMod.unit_naturality_assoc]
  simp [FreeMod.unit, M.act_one]

/-- Acting after multiplying the two factors `A` of a free module is acting twice. -/
theorem act_whiskerRight_act (M : RightMod A) {X : C} (g : X ⟶ M.X) :
    FreeMod.act A X ≫ g ▷ A ≫ M.act = (g ▷ A ≫ M.act) ▷ A ≫ M.act := by
  rw [← FreeMod.act_naturality_assoc, comp_whiskerRight, Category.assoc]
  congr 1
  rw [FreeMod.act, Category.assoc, M.act_mul, Iso.hom_inv_id_assoc]

/-- The map of modules from a free module that extends a morphism of the generating object. -/
def freeDesc (M : RightMod A) {X : C} (g : X ⟶ M.X) : free A X ⟶ M :=
  ⟨g ▷ A ≫ M.act, act_whiskerRight_act M g⟩

/-- A morphism out of `X ⊗ A` that commutes with the actions extends its restriction to `X`. -/
theorem eq_unit_comp_act {M : RightMod A} {X : C} (φ : X ⊗ A ⟶ M.X)
    (h : FreeMod.act A X ≫ φ = φ ▷ A ≫ M.act) : φ = (FreeMod.unit A X ≫ φ) ▷ A ≫ M.act := by
  rw [comp_whiskerRight, Category.assoc, ← h, ← Category.assoc, FreeMod.unit_whiskerRight_act,
    Category.id_comp]

/-- A map of modules out of a free module is determined on the generating object. -/
theorem free_hom_ext {M : RightMod A} {X : C} {f g : free A X ⟶ M}
    (h : FreeMod.unit A X ≫ f.1 = FreeMod.unit A X ≫ g.1) : f = g :=
  hom_ext ((eq_unit_comp_act (M := M) (X := X) f.1 f.2).trans
    ((congrArg (fun t : X ⟶ M.X => t ▷ A ≫ M.act) h).trans
      (eq_unit_comp_act (M := M) (X := X) g.1 g.2).symm))

variable [BraidedCategory C]

/-- Moving the factor `A` to the right past an object `W` by the braiding `c_{A,W}`. -/
def rslide (A V W : C) : (V ⊗ A) ⊗ W ⟶ (V ⊗ W) ⊗ A :=
  (α_ V A W).hom ≫ V ◁ (β_ A W).hom ≫ (α_ V W A).inv

omit [MonObj A] in
/-- `rslide` is natural in both objects. -/
@[reassoc]
theorem rslide_naturality {V V' W W' : C} (a : V ⟶ V') (b : W ⟶ W') :
    ((a ▷ A) ⊗ₘ b) ≫ rslide A V' W' = rslide A V W ≫ (a ⊗ₘ b) ▷ A := by
  rw [rslide, rslide, ← tensorHom_id a A, associator_naturality_assoc, ← id_tensorHom V',
    ← id_tensorHom V, tensorHom_comp_tensorHom_assoc, Category.comp_id, braiding_naturality,
    ← tensorHom_id, Category.assoc, Category.assoc, ← associator_inv_naturality,
    tensorHom_comp_tensorHom_assoc, Category.id_comp]

/-- The unit of a free module moved past an object is the unit of the tensor product. -/
@[reassoc]
theorem unit_whiskerRight_rslide (V W : C) :
    FreeMod.unit A V ▷ W ≫ rslide A V W = FreeMod.unit A (V ⊗ W) := by
  have h : FreeMod.unit A V ▷ W ≫ rslide A V W = (ρ_ V).inv ▷ W ≫ (α_ V (𝟙_ C) W).hom ≫
      V ◁ (η[A] ▷ W ≫ (β_ A W).hom) ≫ (α_ V W A).inv := by
    simp only [FreeMod.unit, rslide]
    monoidal
  rw [h, braiding_naturality_left, braiding_tensorUnit_left]
  simp only [FreeMod.unit]
  monoidal

variable [IsCommMonObj A] [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- Moving the factor `A` past the second module and acting is acting on the first module. -/
@[reassoc]
theorem rslide_tensorπ_act (M N : RightMod A) :
    rslide A M.X N.X ≫ tensorπ M N ▷ A ≫ (M ⊗ N).act = M.act ▷ N.X ≫ tensorπ M N := by
  rw [tensorπ_act, tensorπ_condition, rslide]
  simp

/-- Moving the factor `A` past the second object, followed by the extension of a morphism to a
tensor product of modules: the first morphism extended, the second unchanged. -/
@[reassoc]
theorem rslide_extend (M N : RightMod A) {V W : C} (a : V ⟶ M.X) (b : W ⟶ N.X) :
    rslide A V W ≫ ((a ⊗ₘ b) ≫ tensorπ M N) ▷ A ≫ (M ⊗ N).act =
      ((a ▷ A ≫ M.act) ⊗ₘ b) ≫ tensorπ M N := by
  rw [comp_whiskerRight, Category.assoc, ← rslide_naturality_assoc, rslide_tensorπ_act,
    tensorHom_comp_whiskerRight_assoc]

variable (A) in
/-- The morphism `V ⊗ W ⟶ free V ⊗_A free W` given by the two units of `A`. -/
noncomputable def freeGen (V W : C) : V ⊗ W ⟶ (free A V ⊗ free A W).X :=
  (FreeMod.unit A V ⊗ₘ FreeMod.unit A W) ≫ tensorπ (free A V) (free A W)

variable (A) in
/-- The morphism `(V ⊗ A) ⊗ (W ⊗ A) ⟶ (V ⊗ W) ⊗ A` that moves the first factor `A` past `W`
and multiplies. -/
noncomputable def freeTensorMap (V W : C) : (V ⊗ A) ⊗ (W ⊗ A) ⟶ (V ⊗ W) ⊗ A :=
  (α_ (V ⊗ A) W A).inv ≫ rslide A V W ▷ A ≫ FreeMod.act A (V ⊗ W)

/-- The map `freeTensorMap` followed by the extension of a morphism to a tensor product of
modules is the tensor product of the two extensions. -/
theorem freeTensorMap_extend (M N : RightMod A) {V W : C} (a : V ⟶ M.X) (b : W ⟶ N.X) :
    freeTensorMap A V W ≫ ((a ⊗ₘ b) ≫ tensorπ M N) ▷ A ≫ (M ⊗ N).act =
      ((a ▷ A ≫ M.act) ⊗ₘ (b ▷ A ≫ N.act)) ≫ tensorπ M N := by
  rw [freeTensorMap, Category.assoc, Category.assoc, act_whiskerRight_act,
    ← comp_whiskerRight_assoc, rslide_extend, comp_whiskerRight, Category.assoc,
    tensorπ_act, ← tensorHom_id, associator_naturality_assoc, Iso.inv_hom_id_assoc,
    ← id_tensorHom M.X, tensorHom_comp_tensorHom_assoc, Category.comp_id, tensorHom_id]

/-- The map `freeTensorMap` followed by the extension of the generator is the projection. -/
theorem freeTensorMap_freeGen_act (V W : C) :
    freeTensorMap A V W ≫ freeGen A V W ▷ A ≫ (free A V ⊗ free A W).act =
      tensorπ (free A V) (free A W) := by
  refine (freeTensorMap_extend (free A V) (free A W) (FreeMod.unit A V) (FreeMod.unit A W)).trans ?_
  exact (congrArg₂ (fun (x : V ⊗ A ⟶ V ⊗ A) (y : W ⊗ A ⟶ W ⊗ A) =>
      (x ⊗ₘ y) ≫ tensorπ (free A V) (free A W))
    (FreeMod.unit_whiskerRight_act (A := A) V) (FreeMod.unit_whiskerRight_act (A := A) W)).trans
      ((congrArg (· ≫ _) (id_tensorHom_id _ _)).trans (Category.id_comp _))

omit [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The generator followed by `freeTensorMap` is the unit of the tensor product. -/
theorem unit_tensor_freeTensorMap (V W : C) :
    (FreeMod.unit A V ⊗ₘ FreeMod.unit A W) ≫ freeTensorMap A V W = FreeMod.unit A (V ⊗ W) := by
  have h : (FreeMod.unit A V ⊗ₘ FreeMod.unit A W) ≫ freeTensorMap A V W =
      FreeMod.unit A V ▷ W ≫ (V ⊗ A) ◁ FreeMod.unit A W ≫ (α_ (V ⊗ A) W A).inv ≫
        rslide A V W ▷ A ≫ FreeMod.act A (V ⊗ W) := by
    rw [freeTensorMap, MonoidalCategory.tensorHom_def, Category.assoc]
  rw [h, ← Category.assoc ((V ⊗ A) ◁ FreeMod.unit A W), FreeMod.whiskerLeft_unit,
    ← Category.assoc (FreeMod.unit A V ▷ W), FreeMod.unit_naturality, Category.assoc,
    ← comp_whiskerRight_assoc, unit_whiskerRight_rslide, FreeMod.unit_whiskerRight_act,
    Category.comp_id]

omit [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- `freeTensorMap` does not see on which factor `A` acts. -/
theorem freeTensorMap_condition (V W : C) :
    (free A V).act ▷ (W ⊗ A) ≫ freeTensorMap A V W =
      (α_ (V ⊗ A) A (W ⊗ A)).hom ≫
        (V ⊗ A) ◁ ((β_ A (W ⊗ A)).hom ≫ (free A W).act) ≫ freeTensorMap A V W := by
  have h1 : (free A V).act ▷ (W ⊗ A) ≫ freeTensorMap A V W =
      (α_ V A A).hom ▷ (W ⊗ A) ≫ (α_ V (A ⊗ A) (W ⊗ A)).hom ≫
        V ◁ (μ[A] ▷ (W ⊗ A) ≫ (α_ A W A).inv ≫ (β_ A W).hom ▷ A ≫ (α_ W A A).hom ≫
          W ◁ μ[A]) ≫ (α_ V W A).inv := by
    simp only [freeTensorMap, rslide, free, FreeMod.act]
    monoidal
  have h2 : (α_ (V ⊗ A) A (W ⊗ A)).hom ≫
        (V ⊗ A) ◁ ((β_ A (W ⊗ A)).hom ≫ (free A W).act) ≫ freeTensorMap A V W =
      (α_ V A A).hom ▷ (W ⊗ A) ≫ (α_ V (A ⊗ A) (W ⊗ A)).hom ≫
        V ◁ ((α_ A A (W ⊗ A)).hom ≫ A ◁ ((β_ A (W ⊗ A)).hom ≫ (α_ W A A).hom ≫ W ◁ μ[A]) ≫
          (α_ A W A).inv ≫ (β_ A W).hom ▷ A ≫ (α_ W A A).hom ≫ W ◁ μ[A]) ≫
          (α_ V W A).inv := by
    simp only [freeTensorMap, rslide, free, FreeMod.act]
    monoidal
  rw [h1, h2]
  have hl : (α_ A W A).inv ≫ (β_ A W).hom ▷ A ≫ (α_ W A A).hom ≫ W ◁ μ[A] =
      (β_ A (W ⊗ A)).hom ≫ (α_ W A A).hom ≫ W ◁ μ[A] := by
    rw [braiding_tensor_right_hom]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp,
      IsCommMonObj.mul_comm]
  rw [hl]
  exact congrArg (fun t => (α_ V A A).hom ▷ (W ⊗ A) ≫ (α_ V (A ⊗ A) (W ⊗ A)).hom ≫
    V ◁ t ≫ (α_ V W A).inv) (RightMod.lact_mul (free A W))

omit [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- `freeTensorMap` carries the action of `A` on the second factor to multiplication. -/
theorem freeTensorMap_act (V W : C) :
    (α_ (V ⊗ A) (W ⊗ A) A).hom ≫ (V ⊗ A) ◁ FreeMod.act A W ≫ freeTensorMap A V W =
      freeTensorMap A V W ▷ A ≫ FreeMod.act A (V ⊗ W) := by
  rw [freeTensorMap, ← Category.assoc ((V ⊗ A) ◁ FreeMod.act A W), FreeMod.whiskerLeft_act]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight]
  rw [← FreeMod.act_naturality_assoc, FreeMod.act_whiskerRight_act]

variable (A) in
/-- The morphism out of `free V ⊗_A free W` induced by `freeTensorMap`. -/
noncomputable def freeTensorHom (V W : C) : (free A V ⊗ free A W).X ⟶ (V ⊗ W) ⊗ A :=
  tensorDesc (M := free A V) (N := free A W) (freeTensorMap A V W) (freeTensorMap_condition V W)

/-- `freeTensorHom` restricts to `freeTensorMap`. -/
@[reassoc]
theorem tensorπ_freeTensorHom (V W : C) :
    tensorπ (free A V) (free A W) ≫ freeTensorHom A V W = freeTensorMap A V W :=
  tensorπ_desc _ _

/-- The map out of the tensor product of two free modules induced by `freeTensorMap` is a map
of modules. -/
theorem act_freeTensorHom (V W : C) :
    (free A V ⊗ free A W).act ≫ freeTensorHom A V W =
      freeTensorHom A V W ▷ A ≫ FreeMod.act A (V ⊗ W) := by
  have : Epi (tensorπ (free A V) (free A W) ▷ A) :=
    inferInstanceAs (Epi ((tensorRight A).map (coequalizer.π _ _)))
  rw [← cancel_epi (tensorπ (free A V) (free A W) ▷ A), tensorπ_act_assoc, tensorπ_freeTensorHom,
    ← comp_whiskerRight_assoc, tensorπ_freeTensorHom]
  exact freeTensorMap_act V W

/-- `freeTensorHom` followed by the extension of the generator is the identity. -/
theorem freeTensorHom_freeGen_act (V W : C) :
    freeTensorHom A V W ≫ freeGen A V W ▷ A ≫ (free A V ⊗ free A W).act =
      𝟙 (free A V ⊗ free A W).X := by
  rw [← cancel_epi (tensorπ (free A V) (free A W)), tensorπ_freeTensorHom_assoc, Category.comp_id]
  exact freeTensorMap_freeGen_act V W

/-- The extension of the generator followed by `freeTensorHom` is the identity. -/
theorem freeGen_act_freeTensorHom (V W : C) :
    (freeGen A V W ▷ A ≫ (free A V ⊗ free A W).act) ≫ freeTensorHom A V W =
      𝟙 ((V ⊗ W) ⊗ A) := by
  rw [Category.assoc, act_freeTensorHom, ← comp_whiskerRight_assoc]
  refine (congrArg (fun t : V ⊗ W ⟶ (V ⊗ W) ⊗ A => t ▷ A ≫ FreeMod.act A (V ⊗ W))
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (tensorπ_freeTensorHom V W)).trans
      (unit_tensor_freeTensorMap V W)))).trans ?_
  exact FreeMod.unit_whiskerRight_act (A := A) (V ⊗ W)

variable (A) in
/-- **The tensor product over a commutative algebra of two free right modules is free.** -/
noncomputable def freeTensorIso (V W : C) : free A V ⊗ free A W ≅ free A (V ⊗ W) :=
  isoMk
    { hom := freeTensorHom A V W
      inv := freeGen A V W ▷ A ≫ (free A V ⊗ free A W).act
      hom_inv_id := freeTensorHom_freeGen_act V W
      inv_hom_id := freeGen_act_freeTensorHom V W }
    (act_freeTensorHom V W)

/-- The generator is sent by `freeTensorIso` to the unit of the tensor product. -/
@[reassoc]
theorem freeGen_freeTensorIso (V W : C) :
    freeGen A V W ≫ (freeTensorIso A V W).hom.1 = FreeMod.unit A (V ⊗ W) := by
  refine ((Category.assoc _ _ _).trans ?_).trans (unit_tensor_freeTensorMap V W)
  exact congrArg (_ ≫ ·) (tensorπ_freeTensorHom V W)

/-- A map of modules out of a tensor product of free modules is determined on the generator. -/
theorem freeTensor_hom_ext {K : RightMod A} {V W : C} {f g : free A V ⊗ free A W ⟶ K}
    (h : freeGen A V W ≫ f.1 = freeGen A V W ≫ g.1) : f = g := by
  rw [← cancel_epi (freeTensorIso A V W).inv]
  refine free_hom_ext ?_
  have key : ∀ f : free A V ⊗ free A W ⟶ K,
      FreeMod.unit A (V ⊗ W) ≫ ((freeTensorIso A V W).inv ≫ f).1 = freeGen A V W ≫ f.1 :=
    fun f => (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ f.1) (unit_whiskerRight_act (free A V ⊗ free A W) (freeGen A V W)))
  exact (key f).trans (h.trans (key g).symm)

end RightMod

end TensorCat
