/-
The scalars `d₊ d₋` of isomorphic simple objects, over any field.
-/
import Canon.TensorCat.GlobalDim

/-!
# The scalars `d₊ d₋` of isomorphic objects

An isomorphism `e : X ≅ Y` of simple objects of a fusion category carries each isomorphism of
`X` with its double dual to one of `Y`, and the two loops of `TensorCat.squaredNormOf` do not
change. No hypothesis on the ground field is needed.

* `TensorCat.doubleDualIsoCongr`: the isomorphism `Y ≅ Yᘁᘁ` carried from `ψ : X ≅ Xᘁᘁ`.
* `TensorCat.squaredNormOf_doubleDualIsoCongr`: it gives the same scalar `d₊ d₋` as `ψ`.
* `TensorCat.range_squaredNormOf_eq_of_iso`: isomorphic simple objects have the same set of
  scalars `d₊ d₋`.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

section Congr

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The double dual of the two directions of an isomorphism compose to the identity. -/
theorem rightAdjointMate_rightAdjointMate_hom_inv {X Y : C} (e : X ≅ Y) :
    ((e.homᘁ)ᘁ : ((Xᘁ : C)ᘁ : C) ⟶ ((Yᘁ : C)ᘁ : C)) ≫ (e.invᘁ)ᘁ = 𝟙 _ := by
  rw [← comp_rightAdjointMate, ← comp_rightAdjointMate, e.hom_inv_id, rightAdjointMate_id,
    rightAdjointMate_id]

/-- The isomorphism of `Y` with its double dual carried from an isomorphism `ψ` of `X` with
its double dual along an isomorphism `e : X ≅ Y`: first `e⁻¹`, then `ψ`, then the double dual
of `e`. -/
def doubleDualIsoCongr {X Y : C} (e : X ≅ Y) (ψ : X ≅ ((Xᘁ : C)ᘁ : C)) :
    Y ≅ ((Yᘁ : C)ᘁ : C) where
  hom := e.inv ≫ ψ.hom ≫ (e.homᘁ)ᘁ
  inv := (e.invᘁ)ᘁ ≫ ψ.inv ≫ e.hom
  hom_inv_id := by
    simp only [Category.assoc]
    rw [reassoc_of% rightAdjointMate_rightAdjointMate_hom_inv e]
    simp
  inv_hom_id := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
    exact rightAdjointMate_rightAdjointMate_hom_inv e.symm

/-- The first loop, made with the coevaluation of the object, the isomorphism and the
evaluation of the dual, is the same for `ψ` and for the isomorphism carried from `ψ` along
`e`. -/
theorem coevaluation_doubleDualIsoCongr_evaluation {X Y : C} (e : X ≅ Y)
    (ψ : X ≅ ((Xᘁ : C)ᘁ : C)) :
    η_ Y (Yᘁ : C) ≫ (doubleDualIsoCongr e ψ).hom ▷ (Yᘁ : C) ≫ ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) =
      η_ X (Xᘁ : C) ≫ ψ.hom ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := by
  have h1 : η_ Y (Yᘁ : C) ≫ e.inv ▷ (Yᘁ : C) = η_ X (Xᘁ : C) ≫ X ◁ (e.invᘁ) :=
    (coevaluation_comp_rightAdjointMate e.inv).symm
  have h2 : ((e.homᘁ)ᘁ) ▷ (Yᘁ : C) ≫ ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) =
      ((Xᘁ : C)ᘁ : C) ◁ (e.homᘁ) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) :=
    rightAdjointMate_comp_evaluation (e.homᘁ)
  have h3 : (e.invᘁ : (Xᘁ : C) ⟶ (Yᘁ : C)) ≫ e.homᘁ = 𝟙 _ := by
    rw [← comp_rightAdjointMate, e.hom_inv_id, rightAdjointMate_id]
  calc η_ Y (Yᘁ : C) ≫ (doubleDualIsoCongr e ψ).hom ▷ (Yᘁ : C) ≫
        ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C)
      = (η_ Y (Yᘁ : C) ≫ e.inv ▷ (Yᘁ : C)) ≫ ψ.hom ▷ (Yᘁ : C) ≫
          ((e.homᘁ)ᘁ) ▷ (Yᘁ : C) ≫ ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) := by
        simp [doubleDualIsoCongr, comp_whiskerRight]
    _ = η_ X (Xᘁ : C) ≫ (X ◁ (e.invᘁ) ≫ ψ.hom ▷ (Yᘁ : C)) ≫
          ((Xᘁ : C)ᘁ : C) ◁ (e.homᘁ) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := by
        rw [h1, h2]
        simp only [Category.assoc]
    _ = η_ X (Xᘁ : C) ≫ ψ.hom ▷ (Xᘁ : C) ≫
          ((Xᘁ : C)ᘁ : C) ◁ (e.invᘁ ≫ e.homᘁ) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := by
        rw [whisker_exchange]
        simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
    _ = η_ X (Xᘁ : C) ≫ ψ.hom ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := by
        rw [h3]
        simp

/-- The second loop, made with the coevaluation of the dual, the inverse isomorphism and the
evaluation of the object, is the same for `ψ` and for the isomorphism carried from `ψ` along
`e`. -/
theorem coevaluation_doubleDualIsoCongr_inv_evaluation {X Y : C} (e : X ≅ Y)
    (ψ : X ≅ ((Xᘁ : C)ᘁ : C)) :
    η_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) ≫ (Yᘁ : C) ◁ (doubleDualIsoCongr e ψ).inv ≫ ε_ Y (Yᘁ : C) =
      η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ ψ.inv ≫ ε_ X (Xᘁ : C) := by
  have h1 : η_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) ≫ (Yᘁ : C) ◁ ((e.invᘁ)ᘁ) =
      η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (e.invᘁ) ▷ ((Xᘁ : C)ᘁ : C) :=
    coevaluation_comp_rightAdjointMate (e.invᘁ)
  have h2 : (Yᘁ : C) ◁ e.hom ≫ ε_ Y (Yᘁ : C) = (e.homᘁ) ▷ X ≫ ε_ X (Xᘁ : C) :=
    (rightAdjointMate_comp_evaluation e.hom).symm
  have h3 : (e.invᘁ : (Xᘁ : C) ⟶ (Yᘁ : C)) ≫ e.homᘁ = 𝟙 _ := by
    rw [← comp_rightAdjointMate, e.hom_inv_id, rightAdjointMate_id]
  calc η_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) ≫ (Yᘁ : C) ◁ (doubleDualIsoCongr e ψ).inv ≫
        ε_ Y (Yᘁ : C)
      = (η_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) ≫ (Yᘁ : C) ◁ ((e.invᘁ)ᘁ)) ≫ (Yᘁ : C) ◁ ψ.inv ≫
          (Yᘁ : C) ◁ e.hom ≫ ε_ Y (Yᘁ : C) := by
        simp [doubleDualIsoCongr, MonoidalCategory.whiskerLeft_comp]
    _ = η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ ((e.invᘁ) ▷ ((Xᘁ : C)ᘁ : C) ≫ (Yᘁ : C) ◁ ψ.inv) ≫
          (e.homᘁ) ▷ X ≫ ε_ X (Xᘁ : C) := by
        rw [h1, h2]
        simp only [Category.assoc]
    _ = η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ ψ.inv ≫
          (e.invᘁ ≫ e.homᘁ) ▷ X ≫ ε_ X (Xᘁ : C) := by
        rw [← whisker_exchange]
        simp only [Category.assoc, comp_whiskerRight]
    _ = η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ ψ.inv ≫ ε_ X (Xᘁ : C) := by
        rw [h3]
        simp

end Congr

section Fusion

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [IsFusion k C]

/-- The isomorphism carried from `ψ` along an isomorphism of simple objects gives the same
scalar `d₊ d₋` as `ψ`, over any field. -/
theorem squaredNormOf_doubleDualIsoCongr {X Y : C} [Simple X] [Simple Y] (e : X ≅ Y)
    (ψ : X ≅ ((Xᘁ : C)ᘁ : C)) :
    squaredNormOf k (doubleDualIsoCongr e ψ) = squaredNormOf k ψ := by
  unfold squaredNormOf
  rw [coevaluation_doubleDualIsoCongr_evaluation, coevaluation_doubleDualIsoCongr_inv_evaluation]

/-- Isomorphic simple objects of a fusion category over any field have the same set of scalars
`d₊ d₋`, taken over all the isomorphisms with the double dual. -/
theorem range_squaredNormOf_eq_of_iso {X Y : C} [Simple X] [Simple Y] (e : X ≅ Y) :
    Set.range (fun ψ : X ≅ ((Xᘁ : C)ᘁ : C) => squaredNormOf k ψ) =
      Set.range (fun φ : Y ≅ ((Yᘁ : C)ᘁ : C) => squaredNormOf k φ) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨ψ, rfl⟩
    exact ⟨doubleDualIsoCongr e ψ, squaredNormOf_doubleDualIsoCongr k e ψ⟩
  · rintro _ ⟨φ, rfl⟩
    exact ⟨doubleDualIsoCongr e.symm φ, squaredNormOf_doubleDualIsoCongr k e.symm φ⟩

end Fusion

end TensorCat
