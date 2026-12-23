/-
The braiding of the equivariantization of a braided G-crossed category.
-/
import Canon.TensorCat.GCrossed
import Canon.TensorCat.Equivariantization.Monoidal
import Canon.Lemmas.TensorCat.Equivariantization
import Canon.Lemmas.TensorCat.Gauging.GradedExt

/-!
# The braiding of the equivariantization

Let `S` be a braided `G`-crossed structure on `C`, with crossed braiding `c`, and `(Y, v)` an
equivariant object.  For `W` of degree `g` the composite of `c_{W,Y}` and `v_g ▷ W` is an
isomorphism `W ⊗ Y ≅ Y ⊗ W`, and it extends by additivity to a natural isomorphism
`X ⊗ Y ≅ Y ⊗ X` for all `X`, compatible with tensor products and with the action.  On equivariant
`X` it is a morphism of equivariant objects and makes the equivariantization a braided category.

## Main definitions

* `TensorCat.BraidedGCrossed.flipIso S X Y`: the isomorphism `X ⊗ Y.obj ≅ Y.obj ⊗ X`.
* `TensorCat.BraidedGCrossed.equivariantBraidedCategory S`: the braided category of equivariant
  objects.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v u

namespace TensorCat

namespace BraidedGCrossed

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  (S : BraidedGCrossed k G C)

/-- The exchange of a homogeneous object with an equivariant one: the crossed braiding followed
by the structure isomorphism. -/
def degreeFlipIso (g : G) (W : C) (hW : S.grading.component g W) (Y : Equivariant S.action) :
    W ⊗ Y.obj ≅ Y.obj ⊗ W :=
  S.braiding g W hW Y.obj ≪≫ whiskerRightIso (Y.u g) W

/-- The exchange of a homogeneous object with an equivariant one, written out. -/
theorem degreeFlipIso_hom (g : G) (W : C) (hW : S.grading.component g W)
    (Y : Equivariant S.action) :
    (S.degreeFlipIso g W hW Y).hom = (S.braiding g W hW Y.obj).hom ≫ (Y.u g).hom ▷ W := rfl

/-- The exchange is natural in the homogeneous object. -/
@[reassoc]
theorem degreeFlipIso_naturality (g : G) {W W' : C} (hW : S.grading.component g W)
    (hW' : S.grading.component g W') (f : W ⟶ W') (Y : Equivariant S.action) :
    f ▷ Y.obj ≫ (S.degreeFlipIso g W' hW' Y).hom =
      (S.degreeFlipIso g W hW Y).hom ≫ Y.obj ◁ f := by
  rw [degreeFlipIso_hom, degreeFlipIso_hom, reassoc_of% S.braiding_naturality_left g hW hW' f,
    whisker_exchange, Category.assoc]

/-- The inverse of the exchange is natural in the homogeneous object. -/
theorem degreeFlipIso_inv_naturality (g : G) {W W' : C} (hW : S.grading.component g W)
    (hW' : S.grading.component g W') (f : W ⟶ W') (Y : Equivariant S.action) :
    Y.obj ◁ f ≫ (S.degreeFlipIso g W' hW' Y).inv =
      (S.degreeFlipIso g W hW Y).inv ≫ f ▷ Y.obj := by
  rw [Iso.comp_inv_eq, Category.assoc, S.degreeFlipIso_naturality g hW hW' f Y,
    Iso.inv_hom_id_assoc]

/-- The exchanges of the homogeneous objects extend uniquely to every object. -/
theorem existsUnique_flip (X : C) (Y : Equivariant S.action) :
    ∃! φ : X ⊗ Y.obj ⟶ Y.obj ⊗ X, ∀ (g : G) (W : C) (hW : S.grading.component g W)
      (j : W ⟶ X), j ▷ Y.obj ≫ φ = (S.degreeFlipIso g W hW Y).hom ≫ Y.obj ◁ j :=
  haveI := S.grading.monoidalPreadditive
  S.grading.existsUnique_extension (tensorRight Y.obj) (tensorLeft Y.obj)
    (fun g W hW => (S.degreeFlipIso g W hW Y).hom)
    (fun g _ _ hW hW' f => S.degreeFlipIso_naturality g hW hW' f Y) X

/-- The inverses of the exchanges of the homogeneous objects extend uniquely to every object. -/
theorem existsUnique_flipInv (X : C) (Y : Equivariant S.action) :
    ∃! φ : Y.obj ⊗ X ⟶ X ⊗ Y.obj, ∀ (g : G) (W : C) (hW : S.grading.component g W)
      (j : W ⟶ X), Y.obj ◁ j ≫ φ = (S.degreeFlipIso g W hW Y).inv ≫ j ▷ Y.obj :=
  haveI := S.grading.monoidalPreadditive
  S.grading.existsUnique_extension (tensorLeft Y.obj) (tensorRight Y.obj)
    (fun g W hW => (S.degreeFlipIso g W hW Y).inv)
    (fun g _ _ hW hW' f => S.degreeFlipIso_inv_naturality g hW hW' f Y) X

/-- The exchange `X ⊗ Y ⟶ Y ⊗ X` of any object with an equivariant one: the sum of those of the
homogeneous parts. -/
noncomputable def flipHom (X : C) (Y : Equivariant S.action) : X ⊗ Y.obj ⟶ Y.obj ⊗ X :=
  (S.existsUnique_flip X Y).choose

/-- The exchange of any object with an equivariant one on the homogeneous parts. -/
@[reassoc]
theorem whiskerRight_comp_flipHom {g : G} {W X : C} (hW : S.grading.component g W) (j : W ⟶ X)
    (Y : Equivariant S.action) :
    j ▷ Y.obj ≫ S.flipHom X Y = (S.degreeFlipIso g W hW Y).hom ≫ Y.obj ◁ j :=
  (S.existsUnique_flip X Y).choose_spec.1 g W hW j

/-- The inverse exchange of any object with an equivariant one. -/
noncomputable def flipInv (X : C) (Y : Equivariant S.action) : Y.obj ⊗ X ⟶ X ⊗ Y.obj :=
  (S.existsUnique_flipInv X Y).choose

/-- The inverse exchange on the homogeneous parts. -/
@[reassoc]
theorem whiskerLeft_comp_flipInv {g : G} {W X : C} (hW : S.grading.component g W) (j : W ⟶ X)
    (Y : Equivariant S.action) :
    Y.obj ◁ j ≫ S.flipInv X Y = (S.degreeFlipIso g W hW Y).inv ≫ j ▷ Y.obj :=
  (S.existsUnique_flipInv X Y).choose_spec.1 g W hW j

/-- The exchange of any object with an equivariant one, an isomorphism. -/
noncomputable def flipIso (X : C) (Y : Equivariant S.action) : X ⊗ Y.obj ≅ Y.obj ⊗ X where
  hom := S.flipHom X Y
  inv := S.flipInv X Y
  hom_inv_id := S.grading.whiskerRight_hom_ext fun g W hW j => by
    rw [S.whiskerRight_comp_flipHom_assoc hW j Y, S.whiskerLeft_comp_flipInv hW j Y,
      Iso.hom_inv_id_assoc, Category.comp_id]
  inv_hom_id := S.grading.whiskerLeft_hom_ext fun g W hW j => by
    rw [S.whiskerLeft_comp_flipInv_assoc hW j Y, S.whiskerRight_comp_flipHom hW j Y,
      Iso.inv_hom_id_assoc, Category.comp_id]

/-- On the homogeneous parts the exchange is the crossed braiding followed by the structure
isomorphism. -/
@[reassoc]
theorem whiskerRight_comp_flipIso {g : G} {W X : C} (hW : S.grading.component g W) (j : W ⟶ X)
    (Y : Equivariant S.action) :
    j ▷ Y.obj ≫ (S.flipIso X Y).hom =
      (S.braiding g W hW Y.obj).hom ≫ (Y.u g).hom ▷ W ≫ Y.obj ◁ j := by
  change j ▷ Y.obj ≫ S.flipHom X Y = _
  rw [S.whiskerRight_comp_flipHom hW j Y, degreeFlipIso_hom, Category.assoc]

/-- The exchange is natural in every object. -/
theorem flipIso_naturality_left {X X' : C} (f : X ⟶ X') (Y : Equivariant S.action) :
    f ▷ Y.obj ≫ (S.flipIso X' Y).hom = (S.flipIso X Y).hom ≫ Y.obj ◁ f := by
  refine S.grading.whiskerRight_hom_ext fun g W hW j => ?_
  rw [S.whiskerRight_comp_flipIso_assoc hW j Y, ← comp_whiskerRight_assoc,
    S.whiskerRight_comp_flipIso hW (j ≫ f) Y, MonoidalCategory.whiskerLeft_comp]

/-- The exchange is natural in the equivariant object. -/
theorem flipIso_naturality_right (X : C) {Y Y' : Equivariant S.action} (f : Y ⟶ Y') :
    X ◁ f.1 ≫ (S.flipIso X Y').hom = (S.flipIso X Y).hom ≫ f.1 ▷ X := by
  refine S.grading.whiskerRight_hom_ext fun g W hW j => ?_
  rw [← whisker_exchange_assoc, S.whiskerRight_comp_flipIso hW j Y',
    reassoc_of% S.braiding_naturality_right g W hW f.1, S.whiskerRight_comp_flipIso_assoc hW j Y,
    ← comp_whiskerRight_assoc, f.2 g, comp_whiskerRight_assoc, whisker_exchange]

/-- The exchange of an object with a tensor product of equivariant objects. -/
theorem flipIso_hexagon_forward (X : C) (Y Z : Equivariant S.action) :
    (α_ X Y.obj Z.obj).hom ≫ (S.flipIso X (Y ⊗ Z)).hom ≫ (α_ Y.obj Z.obj X).hom =
      (S.flipIso X Y).hom ▷ Z.obj ≫ (α_ Y.obj X Z.obj).hom ≫
        Y.obj ◁ (S.flipIso X Z).hom := by
  have := S.grading.monoidalPreadditive
  refine S.grading.map_hom_ext (tensorRight Y.obj ⋙ tensorRight Z.obj) fun g W hW j => ?_
  change j ▷ Y.obj ▷ Z.obj ≫ _ = j ▷ Y.obj ▷ Z.obj ≫ _
  rw [associator_naturality_left_assoc]
  have e := S.whiskerRight_comp_flipIso hW j (Y ⊗ Z)
  rw [Equivariant.tensorObj_u_hom, comp_whiskerRight, Category.assoc] at e
  simp only [Equivariant.tensorObj_obj] at e ⊢
  have a4 := congrArg (· ▷ Z.obj) (S.whiskerRight_comp_flipIso hW j Y)
  simp only [comp_whiskerRight] at a4
  rw [reassoc_of% e, reassoc_of% a4]
  have hf := S.hexagon_forward g W hW Y.obj Z.obj
  have a1 : ((Y.u g).hom ⊗ₘ (Z.u g).hom) ▷ W ≫ (Y.obj ⊗ Z.obj) ◁ j ≫
      (α_ Y.obj Z.obj X).hom =
      (α_ ((S.action.F g).obj Y.obj) ((S.action.F g).obj Z.obj) W).hom ≫
        (Y.u g).hom ▷ ((S.action.F g).obj Z.obj ⊗ W) ≫
          Y.obj ◁ ((Z.u g).hom ▷ W ≫ Z.obj ◁ j) := by
    simp [MonoidalCategory.tensorHom_def]
  rw [a1, reassoc_of% hf, whisker_exchange_assoc, ← associator_naturality_left_assoc]
  simp only [Category.assoc, whisker_assoc, Iso.inv_hom_id_assoc,
    ← MonoidalCategory.whiskerLeft_comp]
  rw [S.whiskerRight_comp_flipIso hW j Z]

/-- The exchange of a tensor product of objects with an equivariant object. -/
theorem flipIso_hexagon_reverse (X X' : C) (Z : Equivariant S.action) :
    (α_ X X' Z.obj).inv ≫ (S.flipIso (X ⊗ X') Z).hom ≫ (α_ Z.obj X X').inv =
      X ◁ (S.flipIso X' Z).hom ≫ (α_ X Z.obj X').inv ≫ (S.flipIso X Z).hom ▷ X' := by
  have := S.grading.monoidalPreadditive
  refine S.grading.whiskerRight_hom_ext fun g W hW j => ?_
  refine S.grading.map_hom_ext (tensorRight Z.obj ⋙ tensorLeft W) fun h W' hW' j' => ?_
  change W ◁ j' ▷ Z.obj ≫ _ = W ◁ j' ▷ Z.obj ≫ _
  have hg := S.grading.tensor_mem hW hW'
  have e := S.whiskerRight_comp_flipIso hg (j ⊗ₘ j') Z
  have a1 : W ◁ j' ▷ Z.obj ≫ j ▷ (X' ⊗ Z.obj) ≫ (α_ X X' Z.obj).inv =
      (α_ W W' Z.obj).inv ≫ (j ⊗ₘ j') ▷ Z.obj := by
    simp [MonoidalCategory.tensorHom_def']
  rw [reassoc_of% a1, reassoc_of% e]
  have hr := S.hexagon_reverse g h W W' hW hW' Z.obj
  have hu : (Z.u (g * h)).hom =
      (S.action.γ g h).inv.app Z.obj ≫ (S.action.F g).map (Z.u h).hom ≫ (Z.u g).hom := by
    rw [Z.comm g h, Iso.inv_hom_id_app_assoc]
  rw [hu]
  simp only [comp_whiskerRight, Category.assoc]
  have a2 : Z.obj ◁ (j ⊗ₘ j') ≫ (α_ Z.obj X X').inv =
      (α_ Z.obj W W').inv ≫ (Z.obj ◁ j) ▷ W' ≫ (Z.obj ⊗ X) ◁ j' := by
    simp [MonoidalCategory.tensorHom_def]
  rw [a2, associator_inv_naturality_left_assoc, associator_inv_naturality_left_assoc]
  dsimp only [Functor.comp_obj] at hr ⊢
  rw [reassoc_of% hr]
  have a3 : (S.braiding g W hW ((S.action.F h).obj Z.obj)).hom ▷ W' ≫
      ((S.action.F g).map (Z.u h).hom) ▷ W ▷ W' =
      (W ◁ (Z.u h).hom) ▷ W' ≫ (S.braiding g W hW Z.obj).hom ▷ W' := by
    rw [← comp_whiskerRight, ← comp_whiskerRight,
      S.braiding_naturality_right g W hW (Z.u h).hom]
  rw [reassoc_of% a3, ← whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    S.whiskerRight_comp_flipIso hW' j' Z]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have a4 : j ▷ Z.obj ▷ X' ≫ (S.flipIso X Z).hom ▷ X' =
      (S.braiding g W hW Z.obj).hom ▷ X' ≫ (Z.u g).hom ▷ W ▷ X' ≫ (Z.obj ◁ j) ▷ X' := by
    simp only [← comp_whiskerRight, S.whiskerRight_comp_flipIso hW j Z]
  rw [associator_inv_naturality_left_assoc, a4, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, whisker_exchange_assoc, ← associator_inv_naturality_middle_assoc,
    whisker_exchange]

/-- The exchange commutes with the action. -/
theorem flipIso_action (g : G) (X : C) (Y : Equivariant S.action) :
    μ (S.action.F g) X Y.obj ≫ (S.action.F g).map (S.flipIso X Y).hom ≫
        δ (S.action.F g) Y.obj X ≫ (Y.u g).hom ▷ (S.action.F g).obj X =
      (S.action.F g).obj X ◁ (Y.u g).hom ≫ (S.flipIso ((S.action.F g).obj X) Y).hom := by
  have : (S.action.F g).Additive := ⟨fun {_ _ f f'} => S.map_add g f f'⟩
  refine S.grading.map_whiskerRight_hom_ext (S.action.F g) fun h W hW j => ?_
  rw [μ_natural_left_assoc, ← Functor.map_comp_assoc, S.whiskerRight_comp_flipIso hW j Y,
    Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    ← δ_natural_right_assoc, ← δ_natural_left_assoc, whisker_exchange,
    ← comp_whiskerRight_assoc, Y.comm g h, comp_whiskerRight_assoc,
    reassoc_of% S.braiding_action g h W hW Y.obj, Functor.Monoidal.μ_δ_assoc,
    ← whisker_exchange_assoc,
    S.whiskerRight_comp_flipIso (S.map_component g h W hW) ((S.action.F g).map j) Y,
    reassoc_of% S.braiding_naturality_right (g * h * g⁻¹) _ (S.map_component g h W hW)
      (Y.u g).hom, ← comp_whiskerRight_assoc
        ((S.action.F (g * h * g⁻¹)).map (Y.u g).hom), Y.comm (g * h * g⁻¹) g]
  have hu : eqToHom (congrArg (fun m => (S.action.F m).obj Y.obj) (inv_mul_cancel_right (g * h) g))
      ≫ (Y.u (g * h)).hom = (Y.u (g * h * g⁻¹ * g)).hom := by
    generalize inv_mul_cancel_right (g * h) g = e
    generalize g * h * g⁻¹ * g = m at e ⊢
    subst e
    simp
  simp only [← comp_whiskerRight_assoc, Category.assoc, hu]

/-- The exchange of two equivariant objects is a morphism of equivariant objects. -/
theorem isHom_flipIso (X Y : Equivariant S.action) :
    Equivariant.IsHom (X ⊗ Y) (Y ⊗ X) (S.flipIso X.obj Y).hom := fun g => by
  rw [Equivariant.tensorObj_u_hom, Equivariant.tensorObj_u_hom]
  simp only [Equivariant.tensorObj_obj]
  rw [← cancel_epi (μ (S.action.F g) X.obj Y.obj), Category.assoc,
    Functor.Monoidal.μ_δ_assoc, MonoidalCategory.tensorHom_def,
    MonoidalCategory.tensorHom_def', reassoc_of% S.flipIso_action g X.obj Y,
    Category.assoc, S.flipIso_naturality_left (X.u g).hom Y]

/-- The braided category of equivariant objects of a braided `G`-crossed category. -/
@[instance_reducible]
noncomputable def equivariantBraidedCategory : BraidedCategory (Equivariant S.action) where
  braiding X Y := Equivariant.isoMk (X := X ⊗ Y) (Y := Y ⊗ X) (S.flipIso X.obj Y)
    (S.isHom_flipIso X Y)
  braiding_naturality_right X _ _ f := Equivariant.hom_ext (S.flipIso_naturality_right X.obj f)
  braiding_naturality_left f Z := Equivariant.hom_ext (S.flipIso_naturality_left f.1 Z)
  hexagon_forward X Y Z := Equivariant.hom_ext (S.flipIso_hexagon_forward X.obj Y Z)
  hexagon_reverse X Y Z := Equivariant.hom_ext (S.flipIso_hexagon_reverse X.obj Y.obj Z)

/-- The braiding of the equivariantization on the homogeneous parts. -/
theorem whiskerRight_comp_equivariantBraiding (X Y : Equivariant S.action) {g : G} {W : C}
    (hW : S.grading.component g W) (j : W ⟶ X.obj) :
    letI := S.equivariantBraidedCategory
    j ▷ Y.obj ≫ (β_ X Y).hom.1 =
      (S.braiding g W hW Y.obj).hom ≫ (Y.u g).hom ▷ W ≫ Y.obj ◁ j :=
  S.whiskerRight_comp_flipIso hW j Y

/-- The exchange of the unit object with an equivariant object is the unitors. -/
theorem flipIso_tensorUnit_hom (Y : Equivariant S.action) :
    (S.flipIso (𝟙_ C) Y).hom = (λ_ Y.obj).hom ≫ (ρ_ Y.obj).inv :=
  letI := S.equivariantBraidedCategory
  congrArg Subtype.val (braiding_tensorUnit_left Y)

/-- The exchange behind a morphism from the unit object. -/
@[reassoc]
theorem whiskerRight_comp_flipIso_unit {X : C} (j : 𝟙_ C ⟶ X) (Y : Equivariant S.action) :
    j ▷ Y.obj ≫ (S.flipIso X Y).hom = (λ_ Y.obj).hom ≫ (ρ_ Y.obj).inv ≫ Y.obj ◁ j := by
  rw [S.flipIso_naturality_left j Y, flipIso_tensorUnit_hom, Category.assoc]

end BraidedGCrossed

end TensorCat
