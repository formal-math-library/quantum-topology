import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Maps out of a functor that factors through a left adjoint

Let a functor, followed by a fully faithful one, be a functor followed by a left adjoint.  The maps
out of its values are then the maps to values of the right adjoint, naturally in both arguments.

## Main definitions and results

* `SatakeTheory.factoredHomEquiv`: the bijection.
* `SatakeTheory.factoredHomEquiv_comp`, `SatakeTheory.factoredHomEquiv_map_comp`: it is natural.
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory

namespace SatakeTheory

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] {C : Type u₃}
  [Category.{v₃} C] {D : Type u₄} [Category.{v₄} D] {T : A ⥤ B} {F : B ⥤ D} {G : A ⥤ C}
  {L : C ⥤ D} {R : D ⥤ C} (i : T ⋙ F ≅ G ⋙ L) (adj : L ⊣ R) (hF : F.FullyFaithful)

/-- The maps out of the values of a functor that factors through a left adjoint. -/
def factoredHomEquiv (x : A) (y : B) : (T.obj x ⟶ y) ≃ (G.obj x ⟶ R.obj (F.obj y)) :=
  (hF.homEquiv.trans (Iso.homFromEquiv (i.app x))).trans (adj.homEquiv _ _)

variable {x x' : A} {y y' : B}

/-- Naturality in the target. -/
theorem factoredHomEquiv_comp (φ : T.obj x ⟶ y) (ψ : y ⟶ y') :
    factoredHomEquiv i adj hF x y' (φ ≫ ψ) =
      factoredHomEquiv i adj hF x y φ ≫ R.map (F.map ψ) := by
  simp [factoredHomEquiv, adj.homEquiv_unit]

/-- Naturality in the source. -/
theorem factoredHomEquiv_map_comp (φ : x' ⟶ x) (ψ : T.obj x ⟶ y) :
    factoredHomEquiv i adj hF x' y (T.map φ ≫ ψ) =
      G.map φ ≫ factoredHomEquiv i adj hF x y ψ := by
  have h : i.inv.app x' ≫ F.map (T.map φ) = L.map (G.map φ) ≫ i.inv.app x :=
    (i.inv.naturality φ).symm
  simp [factoredHomEquiv, ← adj.homEquiv_naturality_left, reassoc_of% h]

end SatakeTheory
