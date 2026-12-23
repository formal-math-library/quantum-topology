/-
Monoidal functors of two variables into a braided category, and the canonical functor from
the square of a braided category to its Drinfeld centre.
-/
import Canon.Lemmas.DeligneProduct.ProductFunctor
import Canon.Lemmas.PrTensor.Tensor
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Functors of two variables to a braided category and to the Drinfeld centre

Let `F : C ⥤ Z` and `G : D ⥤ Z` be monoidal functors into a braided monoidal category.

* `PrTensorLemmas.sectLCompProdCompTensorIso`, `PrTensorLemmas.sectRCompProdCompTensorIso`:
  the functor `(X, Y) ↦ F X ⊗ G Y` restricts to `F` on the pairs `(X, 𝟙)` and to `G` on the
  pairs `(𝟙, Y)`, and these isomorphisms are monoidal.
* `PrTensorLemmas.prodSectIso`: a monoidal functor `T` of two variables is the tensor
  product of its restrictions, `T (X, 𝟙) ⊗ T (𝟙, Y) ≅ T (X, Y)`.
* `PrTensorLemmas.braided_sectL`, `PrTensorLemmas.braided_sectR`,
  `PrTensorLemmas.centralize_sectL_sectR`: the restrictions of a functor that is braided for
  the direct product braiding are braided, and their images centralize each other.
* `PrTensorLemmas.regularFunctor C`: for a braided category `C`, the functor
  `(X, Y) ↦ (X, β_{X,-}) ⊗ (Y, β_{-,Y}⁻¹)` from `C × C` to the Drinfeld centre of `C`; it
  is monoidal, braided for the braiding of `C` on the first factor and the reversed braiding
  on the second, and cocontinuous bilinear when `C` is a tensor category in the presentable
  setting.
* `PrTensorLemmas.isCocontinuousBilinear_curriedAction_of_functor`: the right action of `A`
  on a tensor category through a cocontinuous linear monoidal functor is cocontinuous and
  linear in each variable.
* `PrTensorLemmas.centralize_of_isProdBraided_ofBraided_prod_ofBraided`: without the
  reversal on the second factor the functor is braided only if the braiding is symmetric.
* `PrTensorLemmas.constUnitMonoidalB`, `PrTensorLemmas.isProdBraided_const_unit`,
  `PrTensorLemmas.id_eq_zero_of_additive_const`: the constant functor at the unit object is
  monoidal and braided, and additive only if the unit object is zero.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃ v u

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

section ProdTensor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {Z : Type u₃} [Category.{v₃} Z] [MonoidalCategory Z] [BraidedCategory Z]
  (F : C ⥤ Z) (G : D ⥤ Z) [F.Monoidal] [G.Monoidal]

/-- For monoidal functors `F` and `G` into a braided category, the functor
`(X, Y) ↦ F X ⊗ G Y` restricts on the first factor to `F`: `F X ⊗ G 𝟙 ≅ F X ⊗ 𝟙 ≅ F X`. -/
noncomputable def sectLCompProdCompTensorIso :
    Prod.sectL C (𝟙_ D) ⋙ F.prod G ⋙ tensor Z ≅ F :=
  NatIso.ofComponents
    (fun X => whiskerLeftIso (F.obj X) (Functor.Monoidal.εIso G).symm ≪≫ ρ_ (F.obj X))
    (by
      intro X X' f
      change (F.map f ⊗ₘ G.map (𝟙 (𝟙_ D))) ≫ (F.obj X' ◁ η G) ≫ (ρ_ (F.obj X')).hom =
        ((F.obj X ◁ η G) ≫ (ρ_ (F.obj X)).hom) ≫ F.map f
      rw [G.map_id, tensorHom_id, ← whisker_exchange_assoc, rightUnitor_naturality,
        Category.assoc])

/-- For monoidal functors `F` and `G` into a braided category, the functor
`(X, Y) ↦ F X ⊗ G Y` restricts on the second factor to `G`: `F 𝟙 ⊗ G Y ≅ 𝟙 ⊗ G Y ≅ G Y`. -/
noncomputable def sectRCompProdCompTensorIso :
    Prod.sectR (𝟙_ C) D ⋙ F.prod G ⋙ tensor Z ≅ G :=
  NatIso.ofComponents
    (fun Y => whiskerRightIso (Functor.Monoidal.εIso F).symm (G.obj Y) ≪≫ λ_ (G.obj Y))
    (by
      intro Y Y' g
      change (F.map (𝟙 (𝟙_ C)) ⊗ₘ G.map g) ≫ (η F ▷ G.obj Y') ≫ (λ_ (G.obj Y')).hom =
        ((η F ▷ G.obj Y) ≫ (λ_ (G.obj Y)).hom) ≫ G.map g
      rw [F.map_id, id_tensorHom, whisker_exchange_assoc, leftUnitor_naturality,
        Category.assoc])

omit [BraidedCategory Z] in
/-- A monoidal functor carries the left unitor of the unit object, after its tensor
constraint and before its counit, to the left unitor of the unit object. -/
theorem μ_map_leftUnitor_η : μ G (𝟙_ D) (𝟙_ D) ≫ G.map (λ_ (𝟙_ D)).hom ≫ η G =
    (η G ⊗ₘ η G) ≫ (λ_ (𝟙_ Z)).hom := by
  have h := Functor.LaxMonoidal.left_unitality G (𝟙_ D)
  have h' : μ G (𝟙_ D) (𝟙_ D) ≫ G.map (λ_ (𝟙_ D)).hom =
      (η G ▷ G.obj (𝟙_ D)) ≫ (λ_ (G.obj (𝟙_ D))).hom := by
    rw [h, ← comp_whiskerRight_assoc, Functor.Monoidal.η_ε, id_whiskerRight,
      Category.id_comp]
  rw [← Category.assoc, h', Category.assoc, ← leftUnitor_naturality, tensorHom_def,
    Category.assoc]

/-- The isomorphism `sectLCompProdCompTensorIso F G` is monoidal, for a monoidal structure
on `X ↦ (X, 𝟙)` whose unit constraint is the identity and whose tensor constraint is the
left unitor of the unit object in the second component. -/
theorem isMonoidal_sectLCompProdCompTensorIso [(Prod.sectL C (𝟙_ D)).Monoidal]
    (hε : ε (Prod.sectL C (𝟙_ D)) = 𝟙 _)
    (hμ : ∀ X Y : C, μ (Prod.sectL C (𝟙_ D)) X Y = Prod.mkHom (𝟙 (X ⊗ Y)) (λ_ (𝟙_ D)).hom) :
    NatTrans.IsMonoidal (sectLCompProdCompTensorIso F G).hom where
  unit := by
    have e1 : ε (Prod.sectL C (𝟙_ D) ⋙ F.prod G ⋙ tensor Z) =
        (λ_ (𝟙_ Z)).inv ≫ (ε F ⊗ₘ ε G) := by
      rw [Functor.LaxMonoidal.comp_ε, hε, Functor.LaxMonoidal.comp_ε]
      erw [CategoryTheory.Functor.map_id, Category.comp_id]
      rfl
    rw [e1]
    change ((λ_ (𝟙_ Z)).inv ≫ (ε F ⊗ₘ ε G)) ≫
      (F.obj (𝟙_ C) ◁ η G) ≫ (ρ_ (F.obj (𝟙_ C))).hom = ε F
    rw [Category.assoc, tensorHom_def, Category.assoc, ← whiskerLeft_comp_assoc,
      Functor.Monoidal.ε_η, whiskerLeft_id, Category.id_comp, rightUnitor_naturality,
      ← unitors_equal, Iso.inv_hom_id_assoc]
  tensor X Y := by
    have e1 : μ (Prod.sectL C (𝟙_ D) ⋙ F.prod G ⋙ tensor Z) X Y =
        (tensorμ (F.obj X) (G.obj (𝟙_ D)) (F.obj Y) (G.obj (𝟙_ D)) ≫
          (μ F X Y ⊗ₘ μ G (𝟙_ D) (𝟙_ D))) ≫ (F.map (𝟙 (X ⊗ Y)) ⊗ₘ G.map (λ_ (𝟙_ D)).hom) := by
      rw [Functor.LaxMonoidal.comp_μ, hμ, Functor.LaxMonoidal.comp_μ]
      rfl
    rw [e1]
    change ((tensorμ (F.obj X) (G.obj (𝟙_ D)) (F.obj Y) (G.obj (𝟙_ D)) ≫
        (μ F X Y ⊗ₘ μ G (𝟙_ D) (𝟙_ D))) ≫ (F.map (𝟙 (X ⊗ Y)) ⊗ₘ G.map (λ_ (𝟙_ D)).hom)) ≫
        (F.obj (X ⊗ Y) ◁ η G) ≫ (ρ_ (F.obj (X ⊗ Y))).hom =
      (((F.obj X ◁ η G) ≫ (ρ_ (F.obj X)).hom) ⊗ₘ ((F.obj Y ◁ η G) ≫ (ρ_ (F.obj Y)).hom)) ≫
        μ F X Y
    rw [F.map_id, Category.assoc, Category.assoc, ← id_tensorHom (F.obj (X ⊗ Y)) (η G),
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id,
      Category.comp_id, Category.assoc, μ_map_leftUnitor_η]
    have h2 : (μ F X Y ⊗ₘ ((η G ⊗ₘ η G) ≫ (λ_ (𝟙_ Z)).hom)) =
        ((𝟙 (F.obj X) ⊗ₘ 𝟙 (F.obj Y)) ⊗ₘ (η G ⊗ₘ η G)) ≫
          ((F.obj X ⊗ F.obj Y) ◁ (λ_ (𝟙_ Z)).hom) ≫ (μ F X Y ▷ 𝟙_ Z) := by
      rw [id_tensorHom_id, ← tensorHom_def', tensorHom_comp_tensorHom, Category.id_comp]
    rw [h2, Category.assoc, ← tensorμ_natural_assoc, Category.assoc, rightUnitor_naturality,
      ← rightUnitor_monoidal_assoc, id_tensorHom, id_tensorHom, ← Category.assoc,
      tensorHom_comp_tensorHom]

/-- The isomorphism `sectRCompProdCompTensorIso F G` is monoidal, for a monoidal structure
on `Y ↦ (𝟙, Y)` whose unit constraint is the identity and whose tensor constraint is the
left unitor of the unit object in the first component. -/
theorem isMonoidal_sectRCompProdCompTensorIso [(Prod.sectR (𝟙_ C) D).Monoidal]
    (hε : ε (Prod.sectR (𝟙_ C) D) = 𝟙 _)
    (hμ : ∀ X Y : D, μ (Prod.sectR (𝟙_ C) D) X Y = Prod.mkHom (λ_ (𝟙_ C)).hom (𝟙 (X ⊗ Y))) :
    NatTrans.IsMonoidal (sectRCompProdCompTensorIso F G).hom where
  unit := by
    have e1 : ε (Prod.sectR (𝟙_ C) D ⋙ F.prod G ⋙ tensor Z) =
        (λ_ (𝟙_ Z)).inv ≫ (ε F ⊗ₘ ε G) := by
      rw [Functor.LaxMonoidal.comp_ε, hε, Functor.LaxMonoidal.comp_ε]
      erw [CategoryTheory.Functor.map_id, Category.comp_id]
      rfl
    rw [e1]
    change ((λ_ (𝟙_ Z)).inv ≫ (ε F ⊗ₘ ε G)) ≫
      (η F ▷ G.obj (𝟙_ D)) ≫ (λ_ (G.obj (𝟙_ D))).hom = ε G
    rw [Category.assoc, tensorHom_def', Category.assoc, ← comp_whiskerRight_assoc,
      Functor.Monoidal.ε_η, id_whiskerRight, Category.id_comp, leftUnitor_naturality,
      Iso.inv_hom_id_assoc]
  tensor X Y := by
    have e1 : μ (Prod.sectR (𝟙_ C) D ⋙ F.prod G ⋙ tensor Z) X Y =
        (tensorμ (F.obj (𝟙_ C)) (G.obj X) (F.obj (𝟙_ C)) (G.obj Y) ≫
          (μ F (𝟙_ C) (𝟙_ C) ⊗ₘ μ G X Y)) ≫ (F.map (λ_ (𝟙_ C)).hom ⊗ₘ G.map (𝟙 (X ⊗ Y))) := by
      rw [Functor.LaxMonoidal.comp_μ, hμ, Functor.LaxMonoidal.comp_μ]
      rfl
    rw [e1]
    change ((tensorμ (F.obj (𝟙_ C)) (G.obj X) (F.obj (𝟙_ C)) (G.obj Y) ≫
        (μ F (𝟙_ C) (𝟙_ C) ⊗ₘ μ G X Y)) ≫ (F.map (λ_ (𝟙_ C)).hom ⊗ₘ G.map (𝟙 (X ⊗ Y)))) ≫
        (η F ▷ G.obj (X ⊗ Y)) ≫ (λ_ (G.obj (X ⊗ Y))).hom =
      (((η F ▷ G.obj X) ≫ (λ_ (G.obj X)).hom) ⊗ₘ ((η F ▷ G.obj Y) ≫ (λ_ (G.obj Y)).hom)) ≫
        μ G X Y
    rw [G.map_id, Category.assoc, Category.assoc, ← tensorHom_id (η F) (G.obj (X ⊗ Y)),
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id,
      Category.comp_id, Category.assoc, μ_map_leftUnitor_η]
    have h2 : (((η F ⊗ₘ η F) ≫ (λ_ (𝟙_ Z)).hom) ⊗ₘ μ G X Y) =
        ((η F ⊗ₘ η F) ⊗ₘ (𝟙 (G.obj X) ⊗ₘ 𝟙 (G.obj Y))) ≫
          ((λ_ (𝟙_ Z)).hom ▷ (G.obj X ⊗ G.obj Y)) ≫ (𝟙_ Z ◁ μ G X Y) := by
      rw [id_tensorHom_id, ← tensorHom_def, tensorHom_comp_tensorHom, Category.id_comp]
    rw [h2, Category.assoc, ← tensorμ_natural_assoc, Category.assoc, leftUnitor_naturality,
      ← leftUnitor_monoidal_assoc, tensorHom_id, tensorHom_id, ← Category.assoc,
      tensorHom_comp_tensorHom]

end ProdTensor

section ProdSect

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]
  (T : C × D ⥤ E) [T.Monoidal]

/-- A monoidal functor `T` of two variables is the tensor product of its restrictions to
the two factors: `T (X, 𝟙) ⊗ T (𝟙, Y) ≅ T (X ⊗ 𝟙, 𝟙 ⊗ Y) ≅ T (X, Y)`, naturally in
`(X, Y)`. -/
noncomputable def prodSectIso :
    (Prod.sectL C (𝟙_ D) ⋙ T).prod (Prod.sectR (𝟙_ C) D ⋙ T) ⋙ tensor E ≅ T :=
  NatIso.ofComponents
    (fun p => Functor.Monoidal.μIso T (p.1, 𝟙_ D) (𝟙_ C, p.2) ≪≫
      T.mapIso (Iso.prod (ρ_ p.1) (λ_ p.2)))
    (by
      rintro ⟨X, Y⟩ ⟨X', Y'⟩ ⟨f, g⟩
      change (T.map (Prod.mkHom f (𝟙 (𝟙_ D))) ⊗ₘ T.map (Prod.mkHom (𝟙 (𝟙_ C)) g)) ≫
          μ T (X', 𝟙_ D) (𝟙_ C, Y') ≫ T.map (Prod.mkHom (ρ_ X').hom (λ_ Y').hom) =
        (μ T (X, 𝟙_ D) (𝟙_ C, Y) ≫ T.map (Prod.mkHom (ρ_ X).hom (λ_ Y).hom)) ≫
          T.map (Prod.mkHom f g)
      rw [Functor.LaxMonoidal.μ_natural_assoc, Category.assoc, ← T.map_comp, ← T.map_comp]
      congr 2
      refine Prod.ext ?_ ?_
      · change (f ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ X').hom = (ρ_ X).hom ≫ f
        rw [tensorHom_id, rightUnitor_naturality]
      · change (𝟙 (𝟙_ D) ⊗ₘ g) ≫ (λ_ Y').hom = (λ_ Y).hom ≫ g
        rw [id_tensorHom, leftUnitor_naturality])

end ProdSect

section ProdBraided

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E] [BraidedCategory E]
  {T : C × D ⥤ E} [T.Monoidal]

/-- The images of the two factors under a functor of two variables that is braided for the
direct product braiding centralize each other: the double braiding of `T (X, 𝟙)` and
`T (𝟙, Y)` is an identity. -/
theorem centralize_sectL_sectR (hT : TensorCat.IsProdBraided T) (X : C) (Y : D) :
    TensorCat.Centralize (T.obj (X, 𝟙_ D)) (T.obj (𝟙_ C, Y)) := by
  unfold TensorCat.Centralize
  have h1 := hT X (𝟙_ C) (𝟙_ D) Y
  have h2 := hT (𝟙_ C) X Y (𝟙_ D)
  have h3 : ((β_ (T.obj (X, 𝟙_ D)) (T.obj (𝟙_ C, Y))).hom ≫
      (β_ (T.obj (𝟙_ C, Y)) (T.obj (X, 𝟙_ D))).hom) ≫ μ T (X, 𝟙_ D) (𝟙_ C, Y) =
      𝟙 _ ≫ μ T (X, 𝟙_ D) (𝟙_ C, Y) := by
    rw [Category.assoc, ← h2, ← Category.assoc, ← h1, Category.assoc, ← T.map_comp]
    have h4 : Prod.mkHom (β_ X (𝟙_ C)).hom (β_ (𝟙_ D) Y).hom ≫
        Prod.mkHom (β_ (𝟙_ C) X).hom (β_ Y (𝟙_ D)).hom = 𝟙 ((X, 𝟙_ D) ⊗ (𝟙_ C, Y)) :=
      Prod.ext (TensorCat.centralize_unit_right X) (TensorCat.centralize_unit_left Y)
    rw [h4, T.map_id, Category.comp_id, Category.id_comp]
  exact (cancel_mono (μ T (X, 𝟙_ D) (𝟙_ C, Y))).mp h3

/-- The restriction `X ↦ T (X, 𝟙)` of a functor of two variables that is braided for the
direct product braiding is braided, for the tensor constraint
`T (X, 𝟙) ⊗ T (X', 𝟙) ⟶ T (X ⊗ X', 𝟙 ⊗ 𝟙) ⟶ T (X ⊗ X', 𝟙)`. -/
theorem braided_sectL (hT : TensorCat.IsProdBraided T) (X X' : C) :
    (μ T (X, 𝟙_ D) (X', 𝟙_ D) ≫ T.map (Prod.mkHom (𝟙 (X ⊗ X')) (λ_ (𝟙_ D)).hom)) ≫
        T.map (Prod.mkHom (β_ X X').hom (𝟙 (𝟙_ D))) =
      (β_ (T.obj (X, 𝟙_ D)) (T.obj (X', 𝟙_ D))).hom ≫
        μ T (X', 𝟙_ D) (X, 𝟙_ D) ≫ T.map (Prod.mkHom (𝟙 (X' ⊗ X)) (λ_ (𝟙_ D)).hom) := by
  have h1 := hT X X' (𝟙_ D) (𝟙_ D)
  rw [← Category.assoc (β_ _ _).hom, ← h1, Category.assoc, Category.assoc, ← T.map_comp,
    ← T.map_comp]
  congr 2
  exact Prod.ext (by simp) (by simpa using unitors_equal)

/-- The restriction `Y ↦ T (𝟙, Y)` of a functor of two variables that is braided for the
direct product braiding is braided, for the tensor constraint
`T (𝟙, Y) ⊗ T (𝟙, Y') ⟶ T (𝟙 ⊗ 𝟙, Y ⊗ Y') ⟶ T (𝟙, Y ⊗ Y')`. -/
theorem braided_sectR (hT : TensorCat.IsProdBraided T) (Y Y' : D) :
    (μ T (𝟙_ C, Y) (𝟙_ C, Y') ≫ T.map (Prod.mkHom (λ_ (𝟙_ C)).hom (𝟙 (Y ⊗ Y')))) ≫
        T.map (Prod.mkHom (𝟙 (𝟙_ C)) (β_ Y Y').hom) =
      (β_ (T.obj (𝟙_ C, Y)) (T.obj (𝟙_ C, Y'))).hom ≫
        μ T (𝟙_ C, Y') (𝟙_ C, Y) ≫ T.map (Prod.mkHom (λ_ (𝟙_ C)).hom (𝟙 (Y' ⊗ Y))) := by
  have h1 := hT (𝟙_ C) (𝟙_ C) Y Y'
  rw [← Category.assoc (β_ _ _).hom, ← h1, Category.assoc, Category.assoc, ← T.map_comp,
    ← T.map_comp]
  congr 2
  exact Prod.ext (by simpa using unitors_equal) (by simp)

end ProdBraided

section Centre

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The canonical functor `X ↦ (X, β_{X,-})` from a braided category to its Drinfeld centre
is braided. -/
@[instance_reducible]
noncomputable def ofBraidedBraided : (Center.ofBraided C).Braided where
  braided X Y := by
    ext
    change 𝟙 _ ≫ (β_ X Y).hom = (β_ X Y).hom ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]

omit [BraidedCategory C] in
/-- An isomorphism `e : X ≅ Y` of the Drinfeld centre conjugates the half-braiding of `Y`
into that of `X`. -/
theorem halfBraiding_hom_eq_of_iso {X Y : Center C} (e : X ≅ Y) (U : C) :
    (X.2.β U).hom = (e.hom.f ▷ U) ≫ (Y.2.β U).hom ≫ (U ◁ e.inv.f) := by
  have h := e.hom.comm U
  rw [reassoc_of% h, ← MonoidalCategory.whiskerLeft_comp, ← Center.comp_f, e.hom_inv_id,
    Center.id_f, MonoidalCategory.whiskerLeft_id, Category.comp_id]

variable {C} in
/-- A natural isomorphism from an endofunctor `F` of a braided category, lifted to the
Drinfeld centre, to the canonical functor of the braiding gives, after forgetting the
half-braidings, an isomorphism from `F` to the identity. -/
def ofBraidedForgetIso {F : C ⥤ Center C} (e : F ≅ Center.ofBraided C) :
    F ⋙ Center.forget C ≅ 𝟭 C :=
  NatIso.ofComponents (fun X => (Center.forget C).mapIso (e.app X))
    (fun f => congrArg Center.Hom.f (e.hom.naturality f))

variable {C} in
/-- The isomorphism `ofBraidedForgetIso e` is monoidal when `e` is. -/
theorem isMonoidal_ofBraidedForgetIso {F : C ⥤ Center C} [F.Monoidal]
    (e : F ≅ Center.ofBraided C) (he : NatTrans.IsMonoidal e.hom) :
    NatTrans.IsMonoidal (ofBraidedForgetIso e).hom :=
  ⟨(Category.assoc _ _ _).trans ((Category.id_comp _).trans
      (congrArg Center.Hom.f he.unit)), fun X Y => (Category.assoc _ _ _).trans
      ((Category.id_comp _).trans (congrArg Center.Hom.f (he.tensor X Y)))⟩

/-- The functor `(X, Y) ↦ (X, β_{X,-}) ⊗ (Y, β_{-,Y}⁻¹)` from `C × C` to the Drinfeld centre
of a braided category `C`: the tensor product in the centre of the images of `X` under the
canonical functor of the braiding and of `Y` under that of the reversed braiding. -/
noncomputable def regularFunctor : C × C ⥤ Center C :=
  (Center.ofBraided C).prod (@Center.ofBraided C _ _ (reverseBraiding C)) ⋙ tensor (Center C)

/-- The functor `regularFunctor C` is monoidal for the componentwise tensor product. -/
@[instance_reducible]
noncomputable def regularFunctorMonoidal : (regularFunctor C).Monoidal :=
  inferInstanceAs (((Center.ofBraided C).prod (@Center.ofBraided C _ _ (reverseBraiding C)) ⋙
    tensor (Center C)).Monoidal)

/-- The images of the canonical functors of the braiding and of the reversed braiding
centralize each other in the Drinfeld centre. -/
theorem centralize_ofBraided_ofBraided_reverse (X Y : C) :
    TensorCat.Centralize ((Center.ofBraided C).obj X)
      ((@Center.ofBraided C _ _ (reverseBraiding C)).obj Y) := by
  unfold TensorCat.Centralize
  ext
  change (β_ X Y).hom ≫ (β_ X Y).inv = 𝟙 _
  rw [Iso.hom_inv_id]

/-- The functor `regularFunctor C` is braided, for the braiding of `C` on the first factor
and the reversed braiding on the second. -/
theorem isProdBraided_regularFunctor :
    @TensorCat.IsProdBraided C _ _ _ C _ _ (reverseBraiding C) (Center C) _ _ _
      (regularFunctor C) (regularFunctorMonoidal C) :=
  @TensorCat.isProdBraided_prod_comp_tensor (Center C) _ _ _ C _ _ _ C _ _ (reverseBraiding C)
    (Center.ofBraided C) (@Center.ofBraided C _ _ (reverseBraiding C)) (ofBraidedBraided C)
    (@ofBraidedBraided C _ _ (reverseBraiding C)) (centralize_ofBraided_ofBraided_reverse C)

end Centre

section Linear

open PrTensor

variable (k : Type u) [Field k] {M : Type (u + 1)} [Category.{u} M] [Preadditive M]
  [Linear k M] {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]

/-- A functor isomorphic to a cocontinuous linear functor is cocontinuous linear. -/
theorem isCocontinuousLinear_of_iso {F G : M ⥤ N} (e : F ≅ G)
    (h : IsCocontinuousLinear k F) : IsCocontinuousLinear k G := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  exact ⟨Functor.additive_of_iso e, Functor.linear_of_iso k e,
    CategoryTheory.Limits.preservesColimits_of_natIso e⟩

variable (A : Type (u + 1)) [Category.{u} A] [Preadditive A] [Linear k A] [MonoidalCategory A]

/-- For two braidings of a tensor category `A` in the presentable setting, the functor
`(X, Y) ↦ X ⊗ Y` underlying `(X, Y) ↦ (X, β_{X,-}) ⊗ (Y, β'_{Y,-})` is cocontinuous and
linear in each variable. -/
theorem isCocontinuousBilinear_ofBraided_prod_ofBraided (b b' : BraidedCategory A)
    (h : IsPrTensor k A) :
    IsCocontinuousBilinear k (Functor.curry.obj
      (((@Center.ofBraided A _ _ b).prod (@Center.ofBraided A _ _ b') ⋙ tensor (Center A)) ⋙
        Center.forget A)) := by
  obtain ⟨hl, hr⟩ := h.isCocontinuousBilinear_curriedTensor
  refine ⟨fun X => isCocontinuousLinear_of_iso k ?_ (hl X),
    fun Y => isCocontinuousLinear_of_iso k ?_ (hr Y)⟩
  · exact NatIso.ofComponents (fun Y => Iso.refl _) (by
      intro Y Y' g
      change X ◁ g ≫ 𝟙 (X ⊗ Y') = 𝟙 (X ⊗ Y) ≫ (𝟙 X ⊗ₘ g)
      rw [Category.comp_id, Category.id_comp, id_tensorHom])
  · exact NatIso.ofComponents (fun X => Iso.refl _) (by
      intro X X' f
      change f ▷ Y ≫ 𝟙 (X' ⊗ Y) = 𝟙 (X ⊗ Y) ≫ (f ⊗ₘ 𝟙 Y)
      rw [Category.comp_id, Category.id_comp, tensorHom_id])

variable [BraidedCategory A]

/-- The functor `(X, Y) ↦ X ⊗ Y` underlying `regularFunctor A` is cocontinuous and linear in
each variable when `A` is a tensor category in the presentable setting. -/
theorem isCocontinuousBilinear_regularFunctor (h : IsPrTensor k A) :
    IsCocontinuousBilinear k (Functor.curry.obj (regularFunctor A ⋙ Center.forget A)) :=
  isCocontinuousBilinear_ofBraided_prod_ofBraided k A inferInstance (reverseBraiding A) h

end Linear

section ActionLinear

open PrTensor

variable (k : Type u) [Field k] {A : Type (u + 1)} [Category.{u} A] [Preadditive A]
  [Linear k A] [MonoidalCategory A] {M : Type (u + 1)} [Category.{u} M] [Preadditive M]
  [Linear k M] [MonoidalCategory M]

attribute [local instance] endofunctorMonoidalCategory

/-- The right action `m ⊙ᵣ a = m ⊗ F a` of `A` on a tensor category `M` in the presentable
setting through a cocontinuous linear monoidal functor `F : A ⥤ M` is cocontinuous and
linear in each variable. -/
theorem isCocontinuousBilinear_curriedAction_of_functor (F : A ⥤ M) [F.Monoidal]
    (hF : IsCocontinuousLinear k F) (hM : IsPrTensor k M) :
    letI := MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor
      (F ⋙ MonoidalRightAction.curriedAction M M)
    IsCocontinuousBilinear k (MonoidalRightAction.curriedAction A M) := by
  obtain ⟨hl, hr⟩ := hM.isCocontinuousBilinear_curriedTensor
  refine ⟨fun a => isCocontinuousLinear_of_iso k ?_ (hr (F.obj a)),
    fun m => isCocontinuousLinear_of_iso k ?_ (hF.comp k (hl m))⟩
  · exact NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro X Y f
      exact (Category.comp_id _).trans (Category.id_comp _).symm)
  · exact NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro X Y f
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

end ActionLinear

section Unreversed

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Two objects of a braided category centralize each other as soon as their images under
the canonical functor to the Drinfeld centre do. -/
theorem centralize_of_centralize_ofBraided {X Y : C}
    (h : TensorCat.Centralize ((Center.ofBraided C).obj X) ((Center.ofBraided C).obj Y)) :
    TensorCat.Centralize X Y := by
  unfold TensorCat.Centralize at h ⊢
  exact congrArg (fun f => f.f) h

/-- If the functor `(X, Y) ↦ (X, β_{X,-}) ⊗ (Y, β_{Y,-})`, built from the canonical functor
of the braiding in both variables, is braided for the braiding of `C` on the first factor
and the reversed braiding on the second, then any two objects of `C` centralize each other:
the braiding of `C` is symmetric. -/
theorem centralize_of_isProdBraided_ofBraided_prod_ofBraided
    (h : @TensorCat.IsProdBraided C _ _ _ C _ _ (reverseBraiding C) (Center C) _ _ _
      ((Center.ofBraided C).prod (Center.ofBraided C) ⋙ tensor (Center C)) inferInstance)
    (X Y : C) : TensorCat.Centralize X Y := by
  have h1 := @centralize_sectL_sectR C _ _ _ C _ _ (reverseBraiding C) (Center C) _ _ _ _ _ h
    X Y
  exact centralize_of_centralize_ofBraided C
    ((h1.of_iso_left ((sectLCompProdCompTensorIso _ _).app X)).of_iso_right
      ((sectRCompProdCompTensorIso _ _).app Y))

end Unreversed

section Const

variable (J : Type u₁) [Category.{v₁} J] [MonoidalCategory J]
  (E : Type u₃) [Category.{v₃} E] [MonoidalCategory E]

/-- The constant functor at the unit object is monoidal. -/
@[instance_reducible]
def constUnitMonoidalB : ((Functor.const J).obj (𝟙_ E)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => λ_ (𝟙_ E)
      μIso_hom_natural_left := by
        intros
        simp
      μIso_hom_natural_right := by
        intros
        simp
      associativity := by
        intros
        simp
        monoidal_coherence
      left_unitality := by
        intros
        simp
      right_unitality := by
        intros
        simp [unitors_equal] }

end Const

section ConstBraided

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  (E : Type u₃) [Category.{v₃} E] [MonoidalCategory E] [BraidedCategory E]

/-- The constant functor of two variables at the unit object is braided for the direct
product braiding. -/
theorem isProdBraided_const_unit :
    @TensorCat.IsProdBraided C _ _ _ D _ _ _ E _ _ _ ((Functor.const (C × D)).obj (𝟙_ E))
      (constUnitMonoidalB (C × D) E) := by
  intro X X' Y Y'
  change (λ_ (𝟙_ E)).hom ≫ 𝟙 _ = (β_ (𝟙_ E) (𝟙_ E)).hom ≫ (λ_ (𝟙_ E)).hom
  rw [Category.comp_id, braiding_leftUnitor, unitors_equal]

end ConstBraided

section ConstAdditive

variable {M : Type u₁} [Category.{v₁} M] [Preadditive M] {N : Type u₂} [Category.{v₂} N]
  [Preadditive N]

/-- A constant functor on a nonempty preadditive category is additive only if its value has
zero identity. -/
theorem id_eq_zero_of_additive_const (U : N) (X : M) [((Functor.const M).obj U).Additive] :
    𝟙 U = 0 := by
  have h := ((Functor.const M).obj U).map_zero X X
  simpa using h

end ConstAdditive

end PrTensorLemmas
