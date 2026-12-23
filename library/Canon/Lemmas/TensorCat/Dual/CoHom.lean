/-
Corepresenting objects for the right action of a monoidal category: the objects `⟨X, Y⟩`
with `(⟨X, Y⟩ ⟶ Z) ≃ (Y ⟶ X ⊙ᵣ Z)`.
-/
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-!
# Internal co-Homs for a right action

Let a monoidal category `B` act on the right on a category `M`. For two objects `X`, `Y` of
`M` the morphisms `Y ⟶ X ⊙ᵣ Z` form a covariant functor of the object `Z` of `B`; an object
of `B` corepresenting it is an internal co-Hom from `X` to `Y`, written `⟨X, Y⟩` in the
comments. For a fixed `X` it is the value at `Y` of a left adjoint of the functor
`Z ↦ X ⊙ᵣ Z`, as an internal Hom (`TensorCat.InternalHom`) is the value of a right adjoint of
`Z ↦ Z ⊙ₗ X`.

## Main definitions

* `TensorCat.CoHom B X Y`: a corepresenting object with its natural bijections.
* `TensorCat.CoHom.coev`: the coevaluation `Y ⟶ X ⊙ᵣ ⟨X, Y⟩`, matched with the identity.
* `TensorCat.CoHom.map ch g f : ⟨X', Y⟩ ⟶ ⟨X, Y'⟩`, for `g : X ⟶ X'` and `f : Y ⟶ Y'` and a
  choice `ch` of co-Homs, and the functor `TensorCat.CoHom.functor ch : Mᵒᵖ ⥤ M ⥤ B`.
* `TensorCat.CoHom.adjunction ch X`: the functor `Y ↦ ⟨X, Y⟩` is left adjoint to
  `Z ↦ X ⊙ᵣ Z`; conversely `TensorCat.CoHom.ofAdjunction` gives the co-Homs out of `X` from
  a left adjoint of `Z ↦ X ⊙ᵣ Z`.

## Main results

* `TensorCat.CoHom.hom_ext_coev`: morphisms out of `⟨X, Y⟩` are equal when they agree after
  the coevaluation.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalRightAction Opposite

universe v₁ u₁ v₂ u₂

/-- An internal co-Hom from `X` to `Y`, for two objects `X`, `Y` of a category `M` on which
the monoidal category `B` acts on the right: an object `obj` of `B` that corepresents the
functor sending an object `Z` of `B` to the set of morphisms `Y ⟶ X ⊙ᵣ Z`, given with the
bijections `homEquiv Z` between the morphisms `Y ⟶ X ⊙ᵣ Z` of `M` and the morphisms
`obj ⟶ Z` of `B`, which are natural in `Z`. -/
structure CoHom (B : Type u₁) [Category.{v₁} B] [MonoidalCategory B] {M : Type u₂}
    [Category.{v₂} M] [MonoidalRightAction B M] (X Y : M) where
  /-- The corepresenting object `⟨X, Y⟩`. -/
  obj : B
  /-- The bijection between the morphisms `Y ⟶ X ⊙ᵣ Z` and the morphisms `⟨X, Y⟩ ⟶ Z`. -/
  homEquiv (Z : B) : (Y ⟶ X ⊙ᵣ Z) ≃ (obj ⟶ Z)
  /-- The bijections are natural in `Z`. -/
  homEquiv_naturality : ∀ {Z Z' : B} (g : Y ⟶ X ⊙ᵣ Z) (f : Z ⟶ Z'),
    homEquiv Z' (g ≫ X ⊴ᵣ f) = homEquiv Z g ≫ f

namespace CoHom

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] {M : Type u₂} [Category.{v₂} M]
  [MonoidalRightAction B M]

/-- The coevaluation `Y ⟶ X ⊙ᵣ ⟨X, Y⟩` of an internal co-Hom from `X` to `Y`: the morphism
that the corepresenting bijection matches with the identity of `⟨X, Y⟩`. -/
def coev {X Y : M} (h : CoHom B X Y) : Y ⟶ X ⊙ᵣ h.obj :=
  (h.homEquiv h.obj).symm (𝟙 h.obj)

/-- The corepresenting bijection is recovered from the coevaluation: the morphism
`Y ⟶ X ⊙ᵣ Z` matched with `f : ⟨X, Y⟩ ⟶ Z` is the coevaluation followed by the action of
`f`. -/
theorem homEquiv_symm_apply {X Y : M} (h : CoHom B X Y) {Z : B} (f : h.obj ⟶ Z) :
    (h.homEquiv Z).symm f = h.coev ≫ X ⊴ᵣ f := by
  apply (h.homEquiv Z).injective
  rw [Equiv.apply_symm_apply, h.homEquiv_naturality, CoHom.coev, Equiv.apply_symm_apply,
    Category.id_comp]

/-- A morphism `g : Y ⟶ X ⊙ᵣ Z` is the coevaluation followed by the action of the morphism
matched with it. -/
@[reassoc]
theorem coev_comp_homEquiv {X Y : M} (h : CoHom B X Y) {Z : B} (g : Y ⟶ X ⊙ᵣ Z) :
    h.coev ≫ X ⊴ᵣ h.homEquiv Z g = g := by
  rw [← homEquiv_symm_apply, Equiv.symm_apply_apply]

/-- Two morphisms out of an internal co-Hom agree as soon as they agree after the
coevaluation. -/
theorem hom_ext_coev {X Y : M} (h : CoHom B X Y) {Z : B} {f g : h.obj ⟶ Z}
    (w : h.coev ≫ X ⊴ᵣ f = h.coev ≫ X ⊴ᵣ g) : f = g := by
  apply (h.homEquiv Z).symm.injective
  rw [homEquiv_symm_apply, homEquiv_symm_apply, w]

section Functor

variable (ch : ∀ X Y : M, CoHom B X Y)

/-- The morphism `⟨X', Y⟩ ⟶ ⟨X, Y'⟩` induced by `g : X ⟶ X'` and `f : Y ⟶ Y'`: the one
that carries the coevaluation of `⟨X', Y⟩` to `f`, followed by the coevaluation of
`⟨X, Y'⟩` and the action of `g`. -/
def map {X X' Y Y' : M} (g : X ⟶ X') (f : Y ⟶ Y') : (ch X' Y).obj ⟶ (ch X Y').obj :=
  (ch X' Y).homEquiv _ (f ≫ (ch X Y').coev ≫ g ⊵ᵣ (ch X Y').obj)

/-- The induced morphism carries the coevaluation to the coevaluation, between the two given
morphisms. -/
@[reassoc]
theorem coev_map {X X' Y Y' : M} (g : X ⟶ X') (f : Y ⟶ Y') :
    (ch X' Y).coev ≫ X' ⊴ᵣ map ch g f = f ≫ (ch X Y').coev ≫ g ⊵ᵣ (ch X Y').obj :=
  coev_comp_homEquiv _ _

/-- The morphism induced by two identities is the identity. -/
theorem map_id (X Y : M) : map ch (𝟙 X) (𝟙 Y) = 𝟙 (ch X Y).obj := by
  apply (ch X Y).hom_ext_coev
  rw [coev_map, Category.id_comp, id_actionHomLeft, Category.comp_id, actionHomRight_id,
    Category.comp_id]

/-- The morphism induced by two composites is the composite of the induced morphisms, in
the opposite order in the first variable. -/
theorem map_comp {X X' X'' Y Y' Y'' : M} (g : X ⟶ X') (g' : X' ⟶ X'') (f : Y ⟶ Y')
    (f' : Y' ⟶ Y'') : map ch (g ≫ g') (f ≫ f') = map ch g' f ≫ map ch g f' := by
  apply (ch X'' Y).hom_ext_coev
  rw [coev_map, actionHomRight_comp, coev_map_assoc, Category.assoc, ← action_exchange,
    coev_map_assoc, comp_actionHomLeft]

/-- The internal co-Hom functor `(X, Y) ↦ ⟨X, Y⟩`, contravariant in `X` and covariant in
`Y`, for a choice `ch` of internal co-Homs. -/
def functor : Mᵒᵖ ⥤ M ⥤ B where
  obj X :=
    { obj := fun Y => (ch X.unop Y).obj
      map := fun f => map ch (𝟙 X.unop) f
      map_id := fun Y => map_id ch X.unop Y
      map_comp := fun f f' => by
        have h := map_comp ch (𝟙 X.unop) (𝟙 X.unop) f f'
        rwa [Category.comp_id] at h }
  map g :=
    { app := fun Y => map ch g.unop (𝟙 Y)
      naturality := fun Y Y' f => by
        have h₁ := map_comp ch g.unop (𝟙 _) f (𝟙 Y')
        have h₂ := map_comp ch (𝟙 _) g.unop (𝟙 Y) f
        rw [Category.comp_id, Category.comp_id] at h₁
        rw [Category.id_comp, Category.id_comp] at h₂
        exact h₁.symm.trans h₂ }
  map_id X := by
    ext Y
    exact map_id ch X.unop Y
  map_comp g g' := by
    ext Y
    have h := map_comp ch g'.unop g.unop (𝟙 Y) (𝟙 Y)
    rwa [Category.comp_id] at h

/-- The coevaluation is natural in the second variable. -/
@[reassoc]
theorem coev_map_id_left (X : M) {Y Y' : M} (f : Y ⟶ Y') :
    (ch X Y).coev ≫ X ⊴ᵣ map ch (𝟙 X) f = f ≫ (ch X Y').coev := by
  rw [coev_map, id_actionHomLeft, Category.comp_id]

/-- The coevaluation is natural in the first variable, from one side to the other. -/
@[reassoc]
theorem coev_map_id_right {X X' : M} (g : X ⟶ X') (Y : M) :
    (ch X' Y).coev ≫ X' ⊴ᵣ map ch g (𝟙 Y) = (ch X Y).coev ≫ g ⊵ᵣ (ch X Y).obj := by
  rw [coev_map, Category.id_comp]

/-- The corepresenting bijections are natural in the second variable. -/
theorem homEquiv_comp {X Y Y' : M} {Z : B} (f : Y' ⟶ Y) (g : Y ⟶ X ⊙ᵣ Z) :
    (ch X Y').homEquiv Z (f ≫ g) = map ch (𝟙 X) f ≫ (ch X Y).homEquiv Z g := by
  apply (ch X Y').hom_ext_coev
  rw [coev_comp_homEquiv, actionHomRight_comp, coev_map_id_left_assoc, coev_comp_homEquiv]

/-- The inverses of the corepresenting bijections are natural in the acting object. -/
theorem homEquiv_symm_comp {X Y : M} {Z Z' : B} (f : (ch X Y).obj ⟶ Z) (g : Z ⟶ Z') :
    ((ch X Y).homEquiv Z').symm (f ≫ g) = ((ch X Y).homEquiv Z).symm f ≫ X ⊴ᵣ g := by
  rw [homEquiv_symm_apply, homEquiv_symm_apply, actionHomRight_comp, Category.assoc]

/-- The functor `Y ↦ ⟨X, Y⟩` is left adjoint to the functor `Z ↦ X ⊙ᵣ Z`; the unit is the
coevaluation. -/
def adjunction (X : M) : (functor ch).obj (op X) ⊣ actionLeft B X :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun Y Z => ((ch X Y).homEquiv Z).symm
      homEquiv_naturality_left_symm := fun f g => homEquiv_comp ch f g
      homEquiv_naturality_right := fun f g => homEquiv_symm_comp ch f g }

end Functor

/-- A left adjoint `L` of the functor `Z ↦ X ⊙ᵣ Z` gives the internal co-Homs out of `X`:
`⟨X, Y⟩` is `L Y`. -/
def ofAdjunction {X : M} {L : M ⥤ B} (adj : L ⊣ actionLeft B X) (Y : M) : CoHom B X Y where
  obj := L.obj Y
  homEquiv Z := (adj.homEquiv Y Z).symm
  homEquiv_naturality g f := adj.homEquiv_naturality_right_symm g f

end CoHom

end TensorCat
