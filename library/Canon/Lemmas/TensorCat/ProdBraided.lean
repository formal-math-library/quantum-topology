import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Functors of two variables and the direct product braiding: the tensor product functor

For monoidal functors `F : C ⥤ E` and `G : D ⥤ E` into a braided monoidal category, the
functor `(X, Y) ↦ F X ⊗ G Y` from `C × D` to `E` is monoidal, its tensorator being built from
Mathlib's tensor strength `tensorμ`, which braids the two middle factors.  This file compares
the braiding of `E` at two such tensor products with the pair of braidings of the factors.
The two differ by the double braiding of the first and the last factor
(`TensorCat.braiding_tensor_comp_tensorμ`), so that, when `F` and `G` are braided, the
functor `(X, Y) ↦ F X ⊗ G Y` intertwines the braidings exactly when every `F X` and every
`G Y` have trivial double braiding (`TensorCat.prod_comp_tensor_braiding_iff`).

The compatibility of a monoidal functor `T : C × D ⥤ E` with the braidings is written out
here as the family of equations

`μ_{(X,Y),(X',Y')} ≫ T (c_{X,X'}, c_{Y,Y'}) = c_{T(X,Y),T(X',Y')} ≫ μ_{(X',Y'),(X,Y)}`,

so that the file depends on Mathlib alone.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal BraidedCategory

universe v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]

/-- The first projection of a product of monoidal categories is a monoidal functor, with
identities as structure morphisms. -/
@[instance_reducible]
def prodFstMonoidal : (CategoryTheory.Prod.fst C D).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _ }

/-- The second projection of a product of monoidal categories is a monoidal functor, with
identities as structure morphisms. -/
@[instance_reducible]
def prodSndMonoidal : (CategoryTheory.Prod.snd C D).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _ }

attribute [local instance] prodFstMonoidal prodSndMonoidal

/-- If an endomorphism becomes an identity after whiskering on the left and on the right by
objects isomorphic to the unit object, then it is an identity. -/
theorem eq_id_of_whiskerLeft_whiskerRight_eq_id {Z Z' A : C} (e : Z ≅ 𝟙_ C) (e' : Z' ≅ 𝟙_ C)
    (f : A ⟶ A) (h : Z ◁ f ▷ Z' = 𝟙 _) : f = 𝟙 A := by
  have h1 : (𝟙_ C) ◁ (f ▷ Z') = 𝟙 _ := by
    have h2 : e.hom ▷ (A ⊗ Z') ≫ (𝟙_ C) ◁ (f ▷ Z') = e.hom ▷ (A ⊗ Z') ≫ 𝟙 _ := by
      rw [← whisker_exchange, h, Category.id_comp, Category.comp_id]
    exact (cancel_epi _).mp h2
  have h3 : f ▷ Z' = 𝟙 _ := by
    rw [← whiskerLeft_iff, h1, whiskerLeft_id]
  have h4 : f ▷ (𝟙_ C) = 𝟙 _ := by
    have h5 : A ◁ e'.hom ≫ f ▷ (𝟙_ C) = A ◁ e'.hom ≫ 𝟙 _ := by
      rw [whisker_exchange, h3, Category.id_comp, Category.comp_id]
    exact (cancel_epi _).mp h5
  rw [← whiskerRight_iff, h4, id_whiskerRight]

section Braided

variable [BraidedCategory C] [BraidedCategory D] [BraidedCategory E]

/-- The tensor strength `tensorμ` is an isomorphism, with inverse `tensorδ`. -/
theorem isIso_tensorμ (X Y X' Y' : C) : IsIso (tensorμ X Y X' Y') :=
  ⟨tensorδ X Y X' Y', tensorμ_tensorδ X Y X' Y', tensorδ_tensorμ X Y X' Y'⟩

/-- The braiding of `X ⊗ Y` with `X' ⊗ Y'`, followed by the tensor strength, is the tensor
strength followed by the tensor product of the braidings of `X` with `X'` and of `Y` with
`Y'`, and then by the double braiding of `X` and `Y'` whiskered by `X'` and `Y`. -/
theorem braiding_tensor_comp_tensorμ (X Y X' Y' : C) :
    (β_ (X ⊗ Y) (X' ⊗ Y')).hom ≫ tensorμ X' Y' X Y =
      tensorμ X Y X' Y' ≫ ((β_ X X').hom ⊗ₘ (β_ Y Y').hom) ≫
        (𝟙 _ ⊗≫ X' ◁ ((β_ X Y').hom ≫ (β_ Y' X).hom) ▷ Y ⊗≫ 𝟙 _) := by
  simp only [tensorμ, braiding_tensor_left_hom, braiding_tensor_right_hom, tensorHom_def]
  monoidal

/-- The tensor strength intertwines the tensor product of the braidings of `X` with `X'` and
of `Y` with `Y'` with the braiding of `X ⊗ Y` with `X' ⊗ Y'` exactly when the double braiding
of `X` and `Y'`, whiskered by `X'` and `Y`, is an identity. -/
theorem tensorμ_comp_braiding_iff (X Y X' Y' : C) :
    tensorμ X Y X' Y' ≫ ((β_ X X').hom ⊗ₘ (β_ Y Y').hom) =
        (β_ (X ⊗ Y) (X' ⊗ Y')).hom ≫ tensorμ X' Y' X Y ↔
      X' ◁ ((β_ X Y').hom ≫ (β_ Y' X).hom) ▷ Y = 𝟙 _ := by
  rw [braiding_tensor_comp_tensorμ]
  constructor
  · intro h
    have := isIso_tensorμ X Y X' Y'
    have h1 : (𝟙 _ ⊗≫ X' ◁ ((β_ X Y').hom ≫ (β_ Y' X).hom) ▷ Y ⊗≫ 𝟙 _ :
        (X' ⊗ X) ⊗ (Y' ⊗ Y) ⟶ (X' ⊗ X) ⊗ (Y' ⊗ Y)) = 𝟙 _ := by
      have h2 := h.symm
      rw [← Category.assoc] at h2
      exact (cancel_epi (tensorμ X Y X' Y' ≫ ((β_ X X').hom ⊗ₘ (β_ Y Y').hom))).mp
        (by rw [h2, Category.comp_id])
    have h3 : X' ◁ ((β_ X Y').hom ≫ (β_ Y' X).hom) ▷ Y =
        𝟙 _ ⊗≫ (𝟙 _ ⊗≫ X' ◁ ((β_ X Y').hom ≫ (β_ Y' X).hom) ▷ Y ⊗≫ 𝟙 _ :
        (X' ⊗ X) ⊗ (Y' ⊗ Y) ⟶ (X' ⊗ X) ⊗ (Y' ⊗ Y)) ⊗≫ 𝟙 _ := by
      monoidal
    rw [h3, h1]
    monoidal
  · intro h
    rw [h]
    monoidal

/-- The tensor product functor `C × C ⥤ C` of a braided monoidal category intertwines the
pairs of braidings with the braiding, through its tensorator, exactly when all double
braidings of `C` are identities. -/
theorem tensor_braiding_iff :
    (∀ X X' Y Y' : C,
      μ (tensor C) (X, Y) (X', Y') ≫ (tensor C).map (Prod.mkHom (β_ X X').hom (β_ Y Y').hom) =
        (β_ ((tensor C).obj (X, Y)) ((tensor C).obj (X', Y'))).hom ≫
          μ (tensor C) (X', Y') (X, Y)) ↔
      ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  constructor
  · intro h X Y
    exact eq_id_of_whiskerLeft_whiskerRight_eq_id (Iso.refl _) (Iso.refl _) _
      ((tensorμ_comp_braiding_iff X (𝟙_ C) (𝟙_ C) Y).mp (h X (𝟙_ C) (𝟙_ C) Y))
  · intro h X X' Y Y'
    refine (tensorμ_comp_braiding_iff X Y X' Y').mpr ?_
    rw [h X Y', id_whiskerRight, whiskerLeft_id]

/-- For braided functors `F : C ⥤ E` and `G : D ⥤ E`, the functor `(X, Y) ↦ F X ⊗ G Y`
intertwines the pairs of braidings of `C` and `D` with the braiding of `E`, through its
tensorator, exactly when the double braiding of `F X` and `G Y` is an identity for all
objects `X` of `C` and `Y` of `D`. -/
theorem prod_comp_tensor_braiding_iff (F : C ⥤ E) (G : D ⥤ E) [F.Braided] [G.Braided] :
    (∀ (X X' : C) (Y Y' : D),
      μ (F.prod G ⋙ tensor E) (X, Y) (X', Y') ≫
          (F.prod G ⋙ tensor E).map (Prod.mkHom (β_ X X').hom (β_ Y Y').hom) =
        (β_ ((F.prod G ⋙ tensor E).obj (X, Y)) ((F.prod G ⋙ tensor E).obj (X', Y'))).hom ≫
          μ (F.prod G ⋙ tensor E) (X', Y') (X, Y)) ↔
      ∀ (X : C) (Y : D),
        (β_ (F.obj X) (G.obj Y)).hom ≫ (β_ (G.obj Y) (F.obj X)).hom = 𝟙 (F.obj X ⊗ G.obj Y) := by
  have key : ∀ (X X' : C) (Y Y' : D),
      (μ (F.prod G ⋙ tensor E) (X, Y) (X', Y') ≫
          (F.prod G ⋙ tensor E).map (Prod.mkHom (β_ X X').hom (β_ Y Y').hom) =
        (β_ ((F.prod G ⋙ tensor E).obj (X, Y)) ((F.prod G ⋙ tensor E).obj (X', Y'))).hom ≫
          μ (F.prod G ⋙ tensor E) (X', Y') (X, Y)) ↔
      F.obj X' ◁ ((β_ (F.obj X) (G.obj Y')).hom ≫ (β_ (G.obj Y') (F.obj X)).hom) ▷ G.obj Y =
        𝟙 _ := by
    intro X X' Y Y'
    rw [← tensorμ_comp_braiding_iff]
    have e1 : μ (F.prod G ⋙ tensor E) (X, Y) (X', Y') ≫
          (F.prod G ⋙ tensor E).map (Prod.mkHom (β_ X X').hom (β_ Y Y').hom) =
        (tensorμ (F.obj X) (G.obj Y) (F.obj X') (G.obj Y') ≫
          ((β_ (F.obj X) (F.obj X')).hom ⊗ₘ (β_ (G.obj Y) (G.obj Y')).hom)) ≫
          (μ F X' X ⊗ₘ μ G Y' Y) := by
      change (tensorμ (F.obj X) (G.obj Y) (F.obj X') (G.obj Y') ≫ (μ F X X' ⊗ₘ μ G Y Y')) ≫
        (F.map (β_ X X').hom ⊗ₘ G.map (β_ Y Y').hom) = _
      rw [Category.assoc, Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        Functor.LaxBraided.braided, Functor.LaxBraided.braided]
    have e2 : (β_ ((F.prod G ⋙ tensor E).obj (X, Y)) ((F.prod G ⋙ tensor E).obj (X', Y'))).hom ≫
          μ (F.prod G ⋙ tensor E) (X', Y') (X, Y) =
        ((β_ (F.obj X ⊗ G.obj Y) (F.obj X' ⊗ G.obj Y')).hom ≫
          tensorμ (F.obj X') (G.obj Y') (F.obj X) (G.obj Y)) ≫ (μ F X' X ⊗ₘ μ G Y' Y) := by
      rw [Category.assoc]
      rfl
    rw [e1, e2]
    exact cancel_mono _
  constructor
  · intro h X Y
    exact eq_id_of_whiskerLeft_whiskerRight_eq_id (Functor.Monoidal.εIso F).symm
      (Functor.Monoidal.εIso G).symm _ ((key X (𝟙_ C) (𝟙_ D) Y).mp (h X (𝟙_ C) (𝟙_ D) Y))
  · intro h X X' Y Y'
    refine (key X X' Y Y').mpr ?_
    rw [h X Y', id_whiskerRight, whiskerLeft_id]

/-- For full monoidal subcategories `K` and `L` of a braided monoidal category `C`, the
functor `(X, Y) ↦ X ⊗ Y` from `K × L` to `C` intertwines the pairs of braidings with the
braiding of `C`, through its tensorator, exactly when the double braiding of every object of
`K` with every object of `L` is an identity. -/
theorem ι_prod_ι_comp_tensor_braiding_iff (K L : ObjectProperty C) [K.IsMonoidal]
    [L.IsMonoidal] :
    (∀ (X X' : K.FullSubcategory) (Y Y' : L.FullSubcategory),
      μ (K.ι.prod L.ι ⋙ tensor C) (X, Y) (X', Y') ≫
          (K.ι.prod L.ι ⋙ tensor C).map (Prod.mkHom (β_ X X').hom (β_ Y Y').hom) =
        (β_ ((K.ι.prod L.ι ⋙ tensor C).obj (X, Y))
            ((K.ι.prod L.ι ⋙ tensor C).obj (X', Y'))).hom ≫
          μ (K.ι.prod L.ι ⋙ tensor C) (X', Y') (X, Y)) ↔
      ∀ X Y : C, K X → L Y → (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) :=
  (prod_comp_tensor_braiding_iff K.ι L.ι).trans
    ⟨fun h X Y hX hY => h ⟨X, hX⟩ ⟨Y, hY⟩, fun h X Y => h X.obj Y.obj X.property Y.property⟩

/-- A monoidal functor of the first variable alone intertwines the pairs of braidings with
the braiding of its target, through its tensorator, exactly when it does so as a functor of
one variable, that is, when it satisfies the equation of a braided functor. -/
theorem fst_comp_braiding_iff (F : C ⥤ E) [F.Monoidal] :
    (∀ (X X' : C) (Y Y' : D),
      μ (CategoryTheory.Prod.fst C D ⋙ F) (X, Y) (X', Y') ≫
          (CategoryTheory.Prod.fst C D ⋙ F).map (Prod.mkHom (β_ X X').hom (β_ Y Y').hom) =
        (β_ ((CategoryTheory.Prod.fst C D ⋙ F).obj (X, Y))
            ((CategoryTheory.Prod.fst C D ⋙ F).obj (X', Y'))).hom ≫
          μ (CategoryTheory.Prod.fst C D ⋙ F) (X', Y') (X, Y)) ↔
      ∀ X X' : C, μ F X X' ≫ F.map (β_ X X').hom = (β_ (F.obj X) (F.obj X')).hom ≫ μ F X' X := by
  have key : ∀ (X X' : C) (Y Y' : D),
      (μ (CategoryTheory.Prod.fst C D ⋙ F) (X, Y) (X', Y') ≫
          (CategoryTheory.Prod.fst C D ⋙ F).map (Prod.mkHom (β_ X X').hom (β_ Y Y').hom) =
        (β_ ((CategoryTheory.Prod.fst C D ⋙ F).obj (X, Y))
            ((CategoryTheory.Prod.fst C D ⋙ F).obj (X', Y'))).hom ≫
          μ (CategoryTheory.Prod.fst C D ⋙ F) (X', Y') (X, Y)) ↔
      μ F X X' ≫ F.map (β_ X X').hom = (β_ (F.obj X) (F.obj X')).hom ≫ μ F X' X := by
    intro X X' Y Y'
    have e1 : μ (CategoryTheory.Prod.fst C D ⋙ F) (X, Y) (X', Y') = μ F X X' := by
      change μ F X X' ≫ F.map (𝟙 _) = _
      rw [F.map_id, Category.comp_id]
    have e2 : μ (CategoryTheory.Prod.fst C D ⋙ F) (X', Y') (X, Y) = μ F X' X := by
      change μ F X' X ≫ F.map (𝟙 _) = _
      rw [F.map_id, Category.comp_id]
    rw [e1, e2]
    exact Iff.rfl
  exact ⟨fun h X X' => (key X X' (𝟙_ D) (𝟙_ D)).mp (h X X' (𝟙_ D) (𝟙_ D)),
    fun h X X' Y Y' => (key X X' Y Y').mpr (h X X')⟩

/-- A monoidal functor of the second variable alone intertwines the pairs of braidings with
the braiding of its target, through its tensorator, exactly when it does so as a functor of
one variable, that is, when it satisfies the equation of a braided functor. -/
theorem snd_comp_braiding_iff (G : D ⥤ E) [G.Monoidal] :
    (∀ (X X' : C) (Y Y' : D),
      μ (CategoryTheory.Prod.snd C D ⋙ G) (X, Y) (X', Y') ≫
          (CategoryTheory.Prod.snd C D ⋙ G).map (Prod.mkHom (β_ X X').hom (β_ Y Y').hom) =
        (β_ ((CategoryTheory.Prod.snd C D ⋙ G).obj (X, Y))
            ((CategoryTheory.Prod.snd C D ⋙ G).obj (X', Y'))).hom ≫
          μ (CategoryTheory.Prod.snd C D ⋙ G) (X', Y') (X, Y)) ↔
      ∀ Y Y' : D, μ G Y Y' ≫ G.map (β_ Y Y').hom = (β_ (G.obj Y) (G.obj Y')).hom ≫ μ G Y' Y := by
  have key : ∀ (X X' : C) (Y Y' : D),
      (μ (CategoryTheory.Prod.snd C D ⋙ G) (X, Y) (X', Y') ≫
          (CategoryTheory.Prod.snd C D ⋙ G).map (Prod.mkHom (β_ X X').hom (β_ Y Y').hom) =
        (β_ ((CategoryTheory.Prod.snd C D ⋙ G).obj (X, Y))
            ((CategoryTheory.Prod.snd C D ⋙ G).obj (X', Y'))).hom ≫
          μ (CategoryTheory.Prod.snd C D ⋙ G) (X', Y') (X, Y)) ↔
      μ G Y Y' ≫ G.map (β_ Y Y').hom = (β_ (G.obj Y) (G.obj Y')).hom ≫ μ G Y' Y := by
    intro X X' Y Y'
    have e1 : μ (CategoryTheory.Prod.snd C D ⋙ G) (X, Y) (X', Y') = μ G Y Y' := by
      change μ G Y Y' ≫ G.map (𝟙 _) = _
      rw [G.map_id, Category.comp_id]
    have e2 : μ (CategoryTheory.Prod.snd C D ⋙ G) (X', Y') (X, Y) = μ G Y' Y := by
      change μ G Y' Y ≫ G.map (𝟙 _) = _
      rw [G.map_id, Category.comp_id]
    rw [e1, e2]
    exact Iff.rfl
  exact ⟨fun h Y Y' => (key (𝟙_ C) (𝟙_ C) Y Y').mp (h (𝟙_ C) (𝟙_ C) Y Y'),
    fun h X X' Y Y' => (key X X' Y Y').mpr (h Y Y')⟩

variable {E' : Type u₄} [Category.{v₄} E'] [MonoidalCategory E'] [BraidedCategory E']

/-- If a monoidal functor `T : C × D ⥤ E` intertwines the pairs of braidings with the braiding
of `E`, through its tensorator, then so does its composite with a braided functor out of
`E`. -/
theorem comp_braided_braiding (T : C × D ⥤ E) [T.Monoidal] (F : E ⥤ E') [F.Braided]
    (h : ∀ (X X' : C) (Y Y' : D),
      μ T (X, Y) (X', Y') ≫ T.map (Prod.mkHom (β_ X X').hom (β_ Y Y').hom) =
        (β_ (T.obj (X, Y)) (T.obj (X', Y'))).hom ≫ μ T (X', Y') (X, Y))
    (X X' : C) (Y Y' : D) :
    μ (T ⋙ F) (X, Y) (X', Y') ≫ (T ⋙ F).map (Prod.mkHom (β_ X X').hom (β_ Y Y').hom) =
      (β_ ((T ⋙ F).obj (X, Y)) ((T ⋙ F).obj (X', Y'))).hom ≫ μ (T ⋙ F) (X', Y') (X, Y) := by
  change (μ F (T.obj (X, Y)) (T.obj (X', Y')) ≫ F.map (μ T (X, Y) (X', Y'))) ≫
      F.map (T.map (Prod.mkHom (β_ X X').hom (β_ Y Y').hom)) =
    (β_ (F.obj (T.obj (X, Y))) (F.obj (T.obj (X', Y')))).hom ≫
      μ F (T.obj (X', Y')) (T.obj (X, Y)) ≫ F.map (μ T (X', Y') (X, Y))
  rw [Category.assoc, ← F.map_comp, h, F.map_comp, ← Category.assoc,
    Functor.LaxBraided.braided, Category.assoc]

variable {C' : Type u₄} [Category.{v₄} C'] [MonoidalCategory C'] [BraidedCategory C']
  {D' : Type u₅} [Category.{v₅} D'] [MonoidalCategory D'] [BraidedCategory D']

/-- If a monoidal functor `T : C × D ⥤ E` intertwines the pairs of braidings with the braiding
of `E`, through its tensorator, then so does its composite with a pair of braided functors
into `C` and into `D`. -/
theorem prod_braided_comp_braiding (F : C' ⥤ C) (G : D' ⥤ D) [F.Braided] [G.Braided]
    (T : C × D ⥤ E) [T.Monoidal]
    (h : ∀ (X X' : C) (Y Y' : D),
      μ T (X, Y) (X', Y') ≫ T.map (Prod.mkHom (β_ X X').hom (β_ Y Y').hom) =
        (β_ (T.obj (X, Y)) (T.obj (X', Y'))).hom ≫ μ T (X', Y') (X, Y))
    (X X' : C') (Y Y' : D') :
    μ (F.prod G ⋙ T) (X, Y) (X', Y') ≫
        (F.prod G ⋙ T).map (Prod.mkHom (β_ X X').hom (β_ Y Y').hom) =
      (β_ ((F.prod G ⋙ T).obj (X, Y)) ((F.prod G ⋙ T).obj (X', Y'))).hom ≫
        μ (F.prod G ⋙ T) (X', Y') (X, Y) := by
  change (μ T (F.obj X, G.obj Y) (F.obj X', G.obj Y') ≫
        T.map (Prod.mkHom (μ F X X') (μ G Y Y'))) ≫
      T.map (Prod.mkHom (F.map (β_ X X').hom) (G.map (β_ Y Y').hom)) =
    (β_ (T.obj (F.obj X, G.obj Y)) (T.obj (F.obj X', G.obj Y'))).hom ≫
      μ T (F.obj X', G.obj Y') (F.obj X, G.obj Y) ≫ T.map (Prod.mkHom (μ F X' X) (μ G Y' Y))
  rw [Category.assoc, ← T.map_comp, ← reassoc_of% (h (F.obj X) (F.obj X') (G.obj Y) (G.obj Y')),
    ← T.map_comp]
  congr 2
  exact Prod.ext (Functor.LaxBraided.braided X X') (Functor.LaxBraided.braided Y Y')

end Braided

end TensorCat
