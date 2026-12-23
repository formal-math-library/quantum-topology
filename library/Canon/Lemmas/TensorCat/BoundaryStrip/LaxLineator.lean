/-
Lax module functors over objects with duals have invertible lineators.
-/
import Canon.Lemmas.PrTensor.InternalHomAction
import Canon.Lemmas.TensorCat.LaxLineator

/-!
# Lax lineators at dualizable objects

Let `C` act on `M` and on `N` and let `F : M ⥤ N` carry coherent morphisms
`c ⊙ₗ F a ⟶ F (c ⊙ₗ a)`, a lax module structure.

* `TensorCat.BoundaryStrip.μₗ_comp_map_counit`, `unit_comp_μₗ`: the lax structure commutes with
  the counit and the unit of acting by two objects of an exact pairing.
* `TensorCat.BoundaryStrip.isIso_μₗ`: at an object with a dual the lax lineator is invertible.
* `TensorCat.BoundaryStrip.leftLinearOfLax`: over a category with right duals a lax module
  functor is a module functor.
-/

universe v u v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear

noncomputable section

namespace TensorCat.BoundaryStrip

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {M : Type u₁} [Category.{v₁} M]
  [MonoidalLeftAction C M] {N : Type u₂} [Category.{v₂} N] [MonoidalLeftAction C N]
  (F : M ⥤ N) [F.LaxLeftLinear C]

section

variable (X X' : C) [ExactPairing X X']

/-- Two lax lineators followed by the image of the counit of the pairing are the counit. -/
theorem μₗ_comp_map_counit (b : M) :
    X' ⊴ₗ μₗ F X b ≫ μₗ F X' (X ⊙ₗ b) ≫
        F.map ((PrTensorLemmas.actionLeftAdjunction X X').counit.app b) =
      (PrTensorLemmas.actionLeftAdjunction X X').counit.app (F.obj b) := by
  change X' ⊴ₗ μₗ F X b ≫ μₗ F X' (X ⊙ₗ b) ≫
      F.map ((αₗ X' X b).inv ≫ ε_ X X' ⊵ₗ b ≫ (λₗ b).hom) =
    (αₗ X' X (F.obj b)).inv ≫ ε_ X X' ⊵ₗ F.obj b ≫ (λₗ (F.obj b)).hom
  rw [F.map_comp, F.map_comp, μₗ_associativity_inv_assoc, ← μₗ_naturality_left_assoc,
    ← μₗ_unitality]

/-- The unit of the pairing followed by two lax lineators is the image of the unit. -/
theorem unit_comp_μₗ (a : M) :
    (PrTensorLemmas.actionLeftAdjunction X X').unit.app (F.obj a) ≫ X ⊴ₗ μₗ F X' a ≫
        μₗ F X (X' ⊙ₗ a) =
      F.map ((PrTensorLemmas.actionLeftAdjunction X X').unit.app a) := by
  change ((λₗ (F.obj a)).inv ≫ η_ X X' ⊵ₗ F.obj a ≫ (αₗ X X' (F.obj a)).hom) ≫
      X ⊴ₗ μₗ F X' a ≫ μₗ F X (X' ⊙ₗ a) =
    F.map ((λₗ a).inv ≫ η_ X X' ⊵ₗ a ≫ (αₗ X X' a).hom)
  rw [F.map_comp, F.map_comp, ← μₗ_unitality_inv F a, Category.assoc, Category.assoc,
    Category.assoc, ← μₗ_naturality_left_assoc, μₗ_associativity]

end

/-- At an object with a right dual the lineator of a lax module functor is invertible. -/
theorem isIso_μₗ (X X' : C) [ExactPairing X X'] (a : M) : IsIso (μₗ F X a) := by
  let adjM := PrTensorLemmas.actionLeftAdjunction (N := M) X X'
  let adjN := PrTensorLemmas.actionLeftAdjunction (N := N) X X'
  let u : F.obj (X ⊙ₗ a) ⟶ X ⊙ₗ X' ⊙ₗ F.obj (X ⊙ₗ a) := adjN.unit.app (F.obj (X ⊙ₗ a))
  let u' : X ⊙ₗ a ⟶ X ⊙ₗ X' ⊙ₗ X ⊙ₗ a := adjM.unit.app (X ⊙ₗ a)
  let u'' : X ⊙ₗ F.obj a ⟶ X ⊙ₗ X' ⊙ₗ X ⊙ₗ F.obj a := adjN.unit.app (X ⊙ₗ F.obj a)
  let t : X' ⊙ₗ X ⊙ₗ a ⟶ a := adjM.counit.app a
  let t' : X' ⊙ₗ X ⊙ₗ F.obj a ⟶ F.obj a := adjN.counit.app (F.obj a)
  have hu : u ≫ X ⊴ₗ μₗ F X' (X ⊙ₗ a) ≫ μₗ F X (X' ⊙ₗ X ⊙ₗ a) = F.map u' :=
    unit_comp_μₗ F X X' (X ⊙ₗ a)
  have ht : X' ⊴ₗ μₗ F X a ≫ μₗ F X' (X ⊙ₗ a) ≫ F.map t = t' := μₗ_comp_map_counit F X X' a
  have hz : u' ≫ X ⊴ₗ t = 𝟙 _ := adjM.right_triangle_components a
  have hz' : u'' ≫ X ⊴ₗ t' = 𝟙 _ := adjN.right_triangle_components (F.obj a)
  have hn : μₗ F X a ≫ u = u'' ≫ X ⊴ₗ X' ⊴ₗ μₗ F X a := adjN.unit.naturality (μₗ F X a)
  refine ⟨u ≫ X ⊴ₗ (μₗ F X' (X ⊙ₗ a) ≫ F.map t), ?_, ?_⟩
  · rw [reassoc_of% hn, ← actionHomRight_comp, ht, hz']
  · rw [actionHomRight_comp, Category.assoc, Category.assoc, μₗ_naturality_right,
      reassoc_of% hu, ← F.map_comp, hz, F.map_id]

variable (C) in
/-- Over a category with right duals a lax module functor is a module functor. -/
@[instance_reducible]
def leftLinearOfLax [RightRigidCategory C] : F.LeftLinear C :=
  leftLinearOfLaxLineator F
    (fun c a => @asIso _ _ _ _ (μₗ F c a) (isIso_μₗ F c (cᘁ) a))
    (fun f a => μₗ_naturality_left F f a) (fun c _ _ f => μₗ_naturality_right F c f)
    (fun c c' a => μₗ_associativity F c c' a) (fun a => μₗ_unitality F a)

end TensorCat.BoundaryStrip
