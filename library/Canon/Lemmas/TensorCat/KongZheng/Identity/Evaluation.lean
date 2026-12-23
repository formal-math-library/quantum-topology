/-
Evaluation of bimodule endofunctors of the regular bimodule category at the unit object.
-/
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.RegularEndEquiv

/-!
# Evaluation at the unit object

For a bimodule endofunctor `F` of the regular bimodule category of `C` the central object
`F (𝟙_ C)` depends functorially on `F`, and composition becomes the tensor product of the
centre.

* `TensorCat.RegularEnd.evalUnit`: the functor `F ↦ F (𝟙_ C)` to the centre; it is an
  equivalence, inverse to `ofCenter`.
* `TensorCat.RegularEnd.evalTensorIso`: the isomorphism `G (H 1) ≅ G 1 ⊗ H 1` in the centre.
-/

noncomputable section

namespace TensorCat.RegularEnd

open CategoryTheory CategoryTheory.Limits MonoidalCategory DrinfeldCenter
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An isomorphism of the centre from one of the underlying objects that commutes with the
half-braidings. -/
def isoOfComm {X Y : DrinfeldCenter C} (e : (forget C).obj X ≅ (forget C).obj Y)
    (h : ∀ U : C, e.hom ▷ U ≫ (halfBraiding Y U).hom = (halfBraiding X U).hom ≫ U ◁ e.hom) :
    X ≅ Y where
  hom := DrinfeldCenter.homMk e.hom h
  inv := DrinfeldCenter.homMk e.inv fun U => by
    rw [← cancel_epi (e.hom ▷ U), hom_inv_whiskerRight_assoc, reassoc_of% h]
    simp
  hom_inv_id := DrinfeldCenter.hom_ext e.hom_inv_id
  inv_hom_id := DrinfeldCenter.hom_ext e.inv_hom_id

/-- The underlying morphism of `isoOfComm`. -/
@[simp]
theorem forget_map_isoOfComm {X Y : DrinfeldCenter C} (e : (forget C).obj X ≅ (forget C).obj Y)
    (h : ∀ U : C, e.hom ▷ U ≫ (halfBraiding Y U).hom = (halfBraiding X U).hom ≫ U ◁ e.hom) :
    (forget C).map (isoOfComm e h).hom = e.hom :=
  rfl

variable [Preadditive C] [Linear k C]

variable {F G H : BimoduleFunctor k C C C C}

/-- A bimodule transformation commutes with the isomorphisms `F U ≅ F 1 ⊗ U`. -/
@[reassoc]
theorem app_comp_rightIso (η : F ⟶ G) (U : C) :
    η.1.app U ≫ (rightIso G U).hom = (rightIso F U).hom ≫ η.1.app (𝟙_ C) ▷ U := by
  have h : δᵣ F.toFunctor (𝟙_ C) U ≫ η.1.app (𝟙_ C) ▷ U =
      η.1.app (𝟙_ C ⊗ U) ≫ δᵣ G.toFunctor (𝟙_ C) U := η.2.2 (𝟙_ C) U
  rw [rightIso_hom, rightIso_hom, Category.assoc, h, NatTrans.naturality_assoc]

/-- A bimodule transformation commutes with the isomorphisms `F U ≅ U ⊗ F 1`. -/
@[reassoc]
theorem app_comp_leftIso (η : F ⟶ G) (U : C) :
    η.1.app U ≫ (leftIso G U).hom = (leftIso F U).hom ≫ U ◁ η.1.app (𝟙_ C) := by
  have h : δₗ F.toFunctor U (𝟙_ C) ≫ U ◁ η.1.app (𝟙_ C) =
      η.1.app (U ⊗ 𝟙_ C) ≫ δₗ G.toFunctor U (𝟙_ C) := η.2.1 U (𝟙_ C)
  rw [leftIso_hom, leftIso_hom, Category.assoc, h, NatTrans.naturality_assoc]

/-- The functor `F ↦ F (𝟙_ C)` to the centre. -/
def evalUnit : BimoduleFunctor k C C C C ⥤ DrinfeldCenter C where
  obj := toCenter
  map {F G} η := DrinfeldCenter.homMk (η.1.app (𝟙_ C)) fun U => by
    change η.1.app (𝟙_ C) ▷ U ≫ (rightIso G U).inv ≫ (leftIso G U).hom =
      ((rightIso F U).inv ≫ (leftIso F U).hom) ≫ U ◁ η.1.app (𝟙_ C)
    rw [Category.assoc, ← app_comp_leftIso, ← cancel_epi (rightIso F U).hom,
      ← app_comp_rightIso_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc]
  map_id F := DrinfeldCenter.hom_ext rfl
  map_comp η θ := DrinfeldCenter.hom_ext rfl

/-- The underlying morphism of the image of a transformation is its component at the unit. -/
@[simp]
theorem forget_map_evalUnit_map (η : F ⟶ G) :
    (forget C).map (evalUnit.map η) = η.1.app (𝟙_ C) :=
  rfl

variable (F)

/-- At the unit object `F U ≅ F 1 ⊗ U` is the inverse right unit constraint. -/
theorem rightIso_unit : (rightIso F (𝟙_ C)).hom = (ρ_ (F.toFunctor.obj (𝟙_ C))).inv := by
  have h : (ρ_ (F.toFunctor.obj (𝟙_ C))).inv =
      F.toFunctor.map (ρ_ (𝟙_ C)).inv ≫ δᵣ F.toFunctor (𝟙_ C) (𝟙_ C) :=
    δᵣ_unitality_inv (C := C) F.toFunctor (𝟙_ C)
  rw [rightIso_hom, h, unitors_inv_equal]

variable (G H)

/-- The isomorphisms `F U ≅ F 1 ⊗ U` of a composite. -/
theorem rightIso_comp (U : C) :
    (rightIso (H.comp G) U).hom ≫ (rightIso G (H.toFunctor.obj (𝟙_ C))).hom ▷ U =
      (rightIso G (H.toFunctor.obj U)).hom ≫
        G.toFunctor.obj (𝟙_ C) ◁ (rightIso H U).hom ≫ (α_ _ _ _).inv := by
  change (G.toFunctor.map (H.toFunctor.map (λ_ U).inv) ≫
      G.toFunctor.map (δᵣ H.toFunctor (𝟙_ C) U) ≫
        δᵣ G.toFunctor (H.toFunctor.obj (𝟙_ C)) U) ≫
      (rightIso G (H.toFunctor.obj (𝟙_ C))).hom ▷ U = _
  rw [← Functor.map_comp_assoc, ← rightIso_hom, Category.assoc, δᵣ_comp_rightIso]
  exact rightIso_naturality_assoc G (rightIso H U).hom _

/-- The isomorphisms `F U ≅ U ⊗ F 1` of a composite. -/
theorem leftIso_comp (U : C) :
    (leftIso (H.comp G) U).hom ≫ U ◁ (rightIso G (H.toFunctor.obj (𝟙_ C))).hom =
      G.toFunctor.map (leftIso H U).hom ≫
        δᵣ G.toFunctor U (H.toFunctor.obj (𝟙_ C)) ≫
          (leftIso G U).hom ▷ H.toFunctor.obj (𝟙_ C) ≫ (α_ _ _ _).hom := by
  rw [δᵣ_comp_leftIso]
  change (G.toFunctor.map (H.toFunctor.map (ρ_ U).inv) ≫
      G.toFunctor.map (δₗ H.toFunctor U (𝟙_ C)) ≫
        δₗ G.toFunctor U (H.toFunctor.obj (𝟙_ C))) ≫
      U ◁ (rightIso G (H.toFunctor.obj (𝟙_ C))).hom = _
  rw [← Functor.map_comp_assoc, ← leftIso_hom, Category.assoc]

/-- The central object of a composite is the tensor product of the central objects. -/
def evalTensorIso : toCenter G ⊗ toCenter H ≅ toCenter (H.comp G) :=
  ((isoOfComm (X := toCenter (H.comp G)) (Y := toCenter G ⊗ toCenter H)
    (rightIso G (H.toFunctor.obj (𝟙_ C))) fun U => by
      change (rightIso G (H.toFunctor.obj (𝟙_ C))).hom ▷ U ≫
          (halfBraiding (toCenter G ⊗ toCenter H) U).hom =
        ((rightIso (H.comp G) U).inv ≫ (leftIso (H.comp G) U).hom) ≫
          U ◁ (rightIso G (H.toFunctor.obj (𝟙_ C))).hom
      rw [Category.assoc, leftIso_comp, halfBraiding_tensorObj]
      change (rightIso G (H.toFunctor.obj (𝟙_ C))).hom ▷ U ≫ (α_ _ _ _).hom ≫
          G.toFunctor.obj (𝟙_ C) ◁ ((rightIso H U).inv ≫ (leftIso H U).hom) ≫ (α_ _ _ _).inv ≫
            ((rightIso G U).inv ≫ (leftIso G U).hom) ▷ H.toFunctor.obj (𝟙_ C) ≫ (α_ _ _ _).hom =
        (rightIso (H.comp G) U).inv ≫ _
      refine (cancel_epi (rightIso (H.comp G) U).hom).1 (Eq.trans ?_
        (Iso.hom_inv_id_assoc _ _).symm)
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (rightIso_comp G H U))).trans ?_
      refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).trans ?_
      rw [Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
        Category.assoc, whiskerLeft_hom_inv_assoc, Category.assoc]
      refine (rightIso_naturality_assoc G (leftIso H U).hom _).symm.trans
        (congrArg (G.toFunctor.map _ ≫ ·) ?_)
      rw [← Category.assoc (rightIso G (U ⊗ _)).hom, ← δᵣ_comp_rightIso, Category.assoc,
        hom_inv_whiskerRight_assoc]
)).symm

section Linear

variable [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]

/-- The central object of `z ⊗ -` is `z`. -/
def ofCenterEvalIso : ofCenter k ⋙ evalUnit ≅ 𝟭 (DrinfeldCenter C) :=
  NatIso.ofComponents
    (fun z => isoOfComm (ρ_ ((forget C).obj z)) fun U => by
      change (ρ_ ((forget C).obj z)).hom ▷ U ≫ (halfBraiding z U).hom =
        ((rightIso (centerMul k z) U).inv ≫ (leftIso (centerMul k z) U).hom) ≫
          U ◁ (ρ_ ((forget C).obj z)).hom
      rw [Category.assoc]
      refine (cancel_epi (rightIso (centerMul k z) U).hom).1
        (Eq.trans ?_ (Iso.hom_inv_id_assoc _ _).symm)
      rw [rightIso_hom, leftIso_hom]
      change ((forget C).obj z ◁ (λ_ U).inv ≫ (α_ _ _ _).inv) ≫ _ =
        ((forget C).obj z ◁ (ρ_ U).inv ≫ (swapIso z U (𝟙_ C)).hom) ≫ _
      simp only [swapIso_hom, Category.assoc]
      monoidal)
    (fun {z z'} f => DrinfeldCenter.hom_ext (by
      change (forget C).map f ▷ 𝟙_ C ≫ (ρ_ _).hom = (ρ_ _).hom ≫ (forget C).map f
      exact rightUnitor_naturality _))

/-- Evaluation at the unit object is an equivalence. -/
instance isEquivalence_evalUnit : (evalUnit (k := k) (C := C)).IsEquivalence :=
  haveI : (ofCenter (C := C) k ⋙ evalUnit).IsEquivalence :=
    Functor.isEquivalence_of_iso ofCenterEvalIso.symm
  Functor.isEquivalence_of_comp_left (ofCenter k) evalUnit

end Linear

end TensorCat.RegularEnd
