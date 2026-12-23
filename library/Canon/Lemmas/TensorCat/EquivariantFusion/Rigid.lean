/-
Duals of equivariant objects.
-/
import Canon.Lemmas.TensorCat.Equivariantization
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.Center.Mate
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-!
# Duals of equivariant objects

Let `T` be an action of a group `G` on a monoidal category `C`. If the underlying object of an
equivariant object `X` has a right dual `X'` in `C`, then `X'` is an equivariant object, with
structure isomorphisms the mates of the inverses of those of `X` for the images of the pairing
under the functors of the action, and the evaluation and coevaluation are morphisms of
equivariant objects; likewise for left duals. Hence the equivariantization of a rigid monoidal
category is rigid.

* `TensorCat.Equivariant.rightDual X X'`, `TensorCat.Equivariant.leftDual X X'`: the dual
  equivariant objects.
* `TensorCat.Equivariant.exactPairingRightDual`, `TensorCat.Equivariant.exactPairingLeftDual`:
  the exact pairings in the equivariantization.
* `TensorCat.Equivariant.nonempty_rigidCategory`.
-/

universe w v u

open CategoryTheory MonoidalCategory Pivotal CenterInduction
open Functor.LaxMonoidal Functor.OplaxMonoidal

attribute [local instance] Functor.Monoidal.mapExactPairing

namespace TensorCat

section Functor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (F : C ⥤ C) [F.Monoidal]

/-- A monoidal functor carries the right mate of a morphism to the right mate of its image,
for the images of the pairings. -/
theorem map_rightMate (X X' Y Y' : C) [ExactPairing X X'] [ExactPairing Y Y'] (f : X ⟶ Y) :
    F.map (rightMate X X' Y Y' f) =
      rightMate (F.obj X) (F.obj X') (F.obj Y) (F.obj Y') (F.map f) := by
  apply eq_rightMate_of_evaluation
  change F.map (rightMate X X' Y Y' f) ▷ F.obj X ≫ μ F X' X ≫ F.map (ε_ X X') ≫ η F =
    F.obj Y' ◁ F.map f ≫ μ F Y' Y ≫ F.map (ε_ Y Y') ≫ η F
  rw [μ_natural_left_assoc, μ_natural_right_assoc, ← F.map_comp_assoc, ← F.map_comp_assoc,
    rightMate_evaluation]

/-- A monoidal functor carries the left mate of a morphism to the left mate of its image, for
the images of the pairings. -/
theorem map_leftMate (X X' Y Y' : C) [ExactPairing X' X] [ExactPairing Y' Y] (f : X ⟶ Y) :
    F.map (leftMate X X' Y Y' f) =
      leftMate (F.obj X) (F.obj X') (F.obj Y) (F.obj Y') (F.map f) := by
  apply eq_leftMate_of_evaluation
  change F.obj X ◁ F.map (leftMate X X' Y Y' f) ≫ μ F X X' ≫ F.map (ε_ X' X) ≫ η F =
    F.map f ▷ F.obj Y' ≫ μ F Y Y' ≫ F.map (ε_ Y' Y) ≫ η F
  rw [μ_natural_left_assoc, μ_natural_right_assoc, ← F.map_comp_assoc, ← F.map_comp_assoc,
    leftMate_evaluation]

end Functor

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace GroupAction

variable (T : GroupAction G C)

/-- The composition isomorphisms of the action commute with the tensor comparison maps. -/
@[reassoc]
theorem μ_comp_γ_app (g h : G) (X Y : C) :
    μ (T.F g) ((T.F h).obj X) ((T.F h).obj Y) ≫ (T.F g).map (μ (T.F h) X Y) ≫
        (T.γ g h).hom.app (X ⊗ Y) =
      ((T.γ g h).hom.app X ⊗ₘ (T.γ g h).hom.app Y) ≫ μ (T.F (g * h)) X Y := by
  rw [← cancel_mono (δ (T.F (g * h)) X Y)]
  simp only [Category.assoc, T.γ_app_tensor g h X Y, Functor.Monoidal.μ_δ, Category.comp_id]
  rw [← Functor.map_comp_assoc, Functor.Monoidal.μ_δ, CategoryTheory.Functor.map_id,
    Category.id_comp, Functor.Monoidal.μ_δ_assoc]

/-- The composition isomorphisms of the action carry the iterated image of an evaluation to
the image of the evaluation. -/
theorem γ_evaluation (g h : G) (X X' : C) [ExactPairing X X'] :
    (T.γ g h).hom.app X' ▷ (T.F (g * h)).obj X ≫
        ε_ ((T.F (g * h)).obj X) ((T.F (g * h)).obj X') =
      (T.F g).obj ((T.F h).obj X') ◁ (T.γ g h).inv.app X ≫
        ε_ ((T.F g).obj ((T.F h).obj X)) ((T.F g).obj ((T.F h).obj X')) := by
  rw [← cancel_epi ((T.F g).obj ((T.F h).obj X') ◁ (T.γ g h).hom.app X),
    ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id_app,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, ← Category.assoc, ← tensorHom_def']
  change ((T.γ g h).hom.app X' ⊗ₘ (T.γ g h).hom.app X) ≫ μ (T.F (g * h)) X' X ≫
      (T.F (g * h)).map (ε_ X X') ≫ η (T.F (g * h)) =
    μ (T.F g) ((T.F h).obj X') ((T.F h).obj X) ≫
      (T.F g).map (μ (T.F h) X' X ≫ (T.F h).map (ε_ X X') ≫ η (T.F h)) ≫ η (T.F g)
  have h1 := (T.γ g h).hom.naturality (ε_ X X')
  simp only [Functor.comp_map] at h1
  rw [← T.μ_comp_γ_app_assoc, ← reassoc_of% h1, T.γ_app_unit g h]
  simp only [Functor.map_comp, Category.assoc]

/-- The composition isomorphisms of the action carry the iterated image of an evaluation to
the image of the evaluation, for pairings on the other side. -/
theorem γ_evaluation_left (g h : G) (X X' : C) [ExactPairing X' X] :
    (T.F (g * h)).obj X ◁ (T.γ g h).hom.app X' ≫
        ε_ ((T.F (g * h)).obj X') ((T.F (g * h)).obj X) =
      (T.γ g h).inv.app X ▷ (T.F g).obj ((T.F h).obj X') ≫
        ε_ ((T.F g).obj ((T.F h).obj X')) ((T.F g).obj ((T.F h).obj X)) := by
  rw [← cancel_epi ((T.γ g h).hom.app X ▷ (T.F g).obj ((T.F h).obj X')),
    ← comp_whiskerRight_assoc, Iso.hom_inv_id_app, id_whiskerRight, Category.id_comp,
    ← Category.assoc, ← tensorHom_def]
  change ((T.γ g h).hom.app X ⊗ₘ (T.γ g h).hom.app X') ≫ μ (T.F (g * h)) X X' ≫
      (T.F (g * h)).map (ε_ X' X) ≫ η (T.F (g * h)) =
    μ (T.F g) ((T.F h).obj X) ((T.F h).obj X') ≫
      (T.F g).map (μ (T.F h) X X' ≫ (T.F h).map (ε_ X' X) ≫ η (T.F h)) ≫ η (T.F g)
  have h1 := (T.γ g h).hom.naturality (ε_ X' X)
  simp only [Functor.comp_map] at h1
  rw [← T.μ_comp_γ_app_assoc, ← reassoc_of% h1, T.γ_app_unit g h]
  simp only [Functor.map_comp, Category.assoc]

end GroupAction

namespace Equivariant

variable {T : GroupAction G C}

/-- The inverses of the structure isomorphisms of an equivariant object compose like the
structure isomorphisms. -/
theorem u_inv_comp_map_u_inv (X : Equivariant T) (g h : G) :
    (X.u g).inv ≫ (T.F g).map (X.u h).inv = (X.u (g * h)).inv ≫ (T.γ g h).inv.app X.obj := by
  rw [← cancel_epi (X.u (g * h)).hom, Iso.hom_inv_id_assoc,
    ← cancel_epi ((T.γ g h).hom.app X.obj), Iso.hom_inv_id_app, ← Category.assoc, ← X.comm,
    Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id]
  rfl

section RightDual

variable (X : Equivariant T) (X' : C) [ExactPairing X.obj X']

/-- The right dual of the underlying object of an equivariant object, as an equivariant object:
its structure isomorphisms are the mates of the inverses of those of the object. -/
def rightDual : Equivariant T where
  obj := X'
  u g :=
    { hom := rightMate X.obj X' ((T.F g).obj X.obj) ((T.F g).obj X') (X.u g).inv
      inv := rightMate ((T.F g).obj X.obj) ((T.F g).obj X') X.obj X' (X.u g).hom
      hom_inv_id := by
        rw [← rightMate_comp, Iso.hom_inv_id, rightMate_id]
      inv_hom_id := by
        rw [← rightMate_comp, Iso.inv_hom_id, rightMate_id] }
  comm g h := by
    change (T.F g).map (rightMate X.obj X' ((T.F h).obj X.obj) ((T.F h).obj X') (X.u h).inv) ≫
        rightMate X.obj X' ((T.F g).obj X.obj) ((T.F g).obj X') (X.u g).inv =
      (T.γ g h).hom.app X' ≫
        rightMate X.obj X' ((T.F (g * h)).obj X.obj) ((T.F (g * h)).obj X') (X.u (g * h)).inv
    rw [map_rightMate, ← rightMate_comp]
    symm
    refine eq_rightMate_of_evaluation X.obj X' ((T.F g).obj ((T.F h).obj X.obj))
      ((T.F g).obj ((T.F h).obj X')) _ _ ?_
    rw [comp_whiskerRight, Category.assoc, rightMate_evaluation, u_inv_comp_map_u_inv,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, ← T.γ_evaluation g h X.obj X',
      whisker_exchange_assoc]

/-- The evaluation of the right dual of the underlying object is a morphism of equivariant
objects. -/
theorem isHom_evaluation_rightDual :
    IsHom (rightDual X X' ⊗ X) (𝟙_ (Equivariant T)) (ε_ X.obj X') := fun g => by
  change (T.F g).map (ε_ X.obj X') ≫ η (T.F g) =
    (δ (T.F g) X' X.obj ≫ (rightMate X.obj X' ((T.F g).obj X.obj) ((T.F g).obj X') (X.u g).inv ⊗ₘ
      (X.u g).hom)) ≫ ε_ X.obj X'
  rw [Category.assoc, tensorHom_def', Category.assoc, rightMate_evaluation,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]
  change (T.F g).map (ε_ X.obj X') ≫ η (T.F g) =
    δ (T.F g) X' X.obj ≫ μ (T.F g) X' X.obj ≫ (T.F g).map (ε_ X.obj X') ≫ η (T.F g)
  rw [Functor.Monoidal.δ_μ_assoc]

/-- The coevaluation of the right dual of the underlying object is a morphism of equivariant
objects. -/
theorem isHom_coevaluation_rightDual :
    IsHom (𝟙_ (Equivariant T)) (X ⊗ rightDual X X') (η_ X.obj X') := fun g => by
  change (T.F g).map (η_ X.obj X') ≫ δ (T.F g) X.obj X' ≫ ((X.u g).hom ⊗ₘ
      rightMate X.obj X' ((T.F g).obj X.obj) ((T.F g).obj X') (X.u g).inv) =
    η (T.F g) ≫ η_ X.obj X'
  have h1 := coevaluation_rightMate X.obj X' ((T.F g).obj X.obj) ((T.F g).obj X') (X.u g).inv
  change (ε (T.F g) ≫ (T.F g).map (η_ X.obj X') ≫ δ (T.F g) X.obj X') ≫ _ = _ at h1
  rw [tensorHom_def', ← Functor.Monoidal.η_ε_assoc (T.F g) ((T.F g).map (η_ X.obj X') ≫ _)]
  simp only [Category.assoc] at h1 ⊢
  rw [reassoc_of% h1, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, Category.comp_id]

/-- The equivariant object on a right dual of the underlying object of an equivariant object
is a right dual of it in the equivariantization, with the evaluation and coevaluation of
`C`. -/
@[instance_reducible]
def exactPairingRightDual : ExactPairing X (rightDual X X') :=
  letI : ExactPairing ((forget T).obj X) ((forget T).obj (rightDual X X')) :=
    ‹ExactPairing X.obj X'›
  ExactPairing.ofFaithful (forget T) ⟨ε_ X.obj X', isHom_evaluation_rightDual X X'⟩
    ⟨η_ X.obj X', isHom_coevaluation_rightDual X X'⟩
    (by
      change ε_ X.obj X' = 𝟙 _ ≫ ε_ X.obj X' ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id])
    (by
      change η_ X.obj X' = 𝟙 _ ≫ η_ X.obj X' ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id])

end RightDual

section LeftDual

variable (X : Equivariant T) (X' : C) [ExactPairing X' X.obj]

/-- The left dual of the underlying object of an equivariant object, as an equivariant object:
its structure isomorphisms are the left mates of the inverses of those of the object. -/
def leftDual : Equivariant T where
  obj := X'
  u g :=
    { hom := leftMate X.obj X' ((T.F g).obj X.obj) ((T.F g).obj X') (X.u g).inv
      inv := leftMate ((T.F g).obj X.obj) ((T.F g).obj X') X.obj X' (X.u g).hom
      hom_inv_id := by
        rw [← leftMate_comp, Iso.hom_inv_id, leftMate_id]
      inv_hom_id := by
        rw [← leftMate_comp, Iso.inv_hom_id, leftMate_id] }
  comm g h := by
    change (T.F g).map (leftMate X.obj X' ((T.F h).obj X.obj) ((T.F h).obj X') (X.u h).inv) ≫
        leftMate X.obj X' ((T.F g).obj X.obj) ((T.F g).obj X') (X.u g).inv =
      (T.γ g h).hom.app X' ≫
        leftMate X.obj X' ((T.F (g * h)).obj X.obj) ((T.F (g * h)).obj X') (X.u (g * h)).inv
    rw [map_leftMate, ← leftMate_comp]
    symm
    refine eq_leftMate_of_evaluation X.obj X' ((T.F g).obj ((T.F h).obj X.obj))
      ((T.F g).obj ((T.F h).obj X')) _ _ ?_
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, leftMate_evaluation,
      u_inv_comp_map_u_inv, comp_whiskerRight, Category.assoc,
      ← T.γ_evaluation_left g h X.obj X', whisker_exchange_assoc]

/-- The evaluation of the left dual of the underlying object is a morphism of equivariant
objects. -/
theorem isHom_evaluation_leftDual :
    IsHom (X ⊗ leftDual X X') (𝟙_ (Equivariant T)) (ε_ X' X.obj) := fun g => by
  change (T.F g).map (ε_ X' X.obj) ≫ η (T.F g) =
    (δ (T.F g) X.obj X' ≫ ((X.u g).hom ⊗ₘ
      leftMate X.obj X' ((T.F g).obj X.obj) ((T.F g).obj X') (X.u g).inv)) ≫ ε_ X' X.obj
  rw [Category.assoc, tensorHom_def, Category.assoc, leftMate_evaluation,
    ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
  change (T.F g).map (ε_ X' X.obj) ≫ η (T.F g) =
    δ (T.F g) X.obj X' ≫ μ (T.F g) X.obj X' ≫ (T.F g).map (ε_ X' X.obj) ≫ η (T.F g)
  rw [Functor.Monoidal.δ_μ_assoc]

/-- The coevaluation of the left dual of the underlying object is a morphism of equivariant
objects. -/
theorem isHom_coevaluation_leftDual :
    IsHom (𝟙_ (Equivariant T)) (leftDual X X' ⊗ X) (η_ X' X.obj) := fun g => by
  change (T.F g).map (η_ X' X.obj) ≫ δ (T.F g) X' X.obj ≫
      (leftMate X.obj X' ((T.F g).obj X.obj) ((T.F g).obj X') (X.u g).inv ⊗ₘ (X.u g).hom) =
    η (T.F g) ≫ η_ X' X.obj
  have h1 := coevaluation_leftMate X.obj X' ((T.F g).obj X.obj) ((T.F g).obj X') (X.u g).inv
  change (ε (T.F g) ≫ (T.F g).map (η_ X' X.obj) ≫ δ (T.F g) X' X.obj) ≫ _ = _ at h1
  rw [tensorHom_def, ← Functor.Monoidal.η_ε_assoc (T.F g) ((T.F g).map (η_ X' X.obj) ≫ _)]
  simp only [Category.assoc] at h1 ⊢
  rw [reassoc_of% h1, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- The equivariant object on a left dual of the underlying object of an equivariant object
is a left dual of it in the equivariantization, with the evaluation and coevaluation of
`C`. -/
@[instance_reducible]
def exactPairingLeftDual : ExactPairing (leftDual X X') X :=
  letI : ExactPairing ((forget T).obj (leftDual X X')) ((forget T).obj X) :=
    ‹ExactPairing X' X.obj›
  ExactPairing.ofFaithful (forget T) ⟨ε_ X' X.obj, isHom_evaluation_leftDual X X'⟩
    ⟨η_ X' X.obj, isHom_coevaluation_leftDual X X'⟩
    (by
      change ε_ X' X.obj = 𝟙 _ ≫ ε_ X' X.obj ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id])
    (by
      change η_ X' X.obj = 𝟙 _ ≫ η_ X' X.obj ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id])

end LeftDual

/-- The equivariantization of a rigid monoidal category is rigid. -/
theorem nonempty_rigidCategory (h : Nonempty (RigidCategory C)) :
    Nonempty (RigidCategory (Equivariant T)) := by
  obtain ⟨_⟩ := h
  exact ⟨{ rightDual := fun X =>
             { rightDual := rightDual X (X.obj)ᘁ
               exact := exactPairingRightDual X (X.obj)ᘁ }
           leftDual := fun X =>
             { leftDual := leftDual X (ᘁ(X.obj))
               exact := exactPairingLeftDual X (ᘁ(X.obj)) } }⟩

end Equivariant

end TensorCat
