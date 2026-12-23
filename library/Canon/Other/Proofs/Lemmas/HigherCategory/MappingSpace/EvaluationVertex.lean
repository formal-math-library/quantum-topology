import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Evaluation of maps at a vertex

The map from a simplicial set of maps to the target which evaluates at a vertex of the source; it
retracts the inclusion of the constant maps.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon

variable {S S' P Q : SSet.{u}}

/-- Evaluation of maps at a vertex of their source. -/
noncomputable abbrev evalVertex (p : P _⦋0⦌) (S : SSet.{u}) : (ihom P).obj S ⟶ S :=
  lift (SSet.const p) (𝟙 _) ≫ (ihom.ev P).app S

/-- Restriction followed by evaluation is evaluation at the image. -/
theorem pre_evalVertex (g : P ⟶ Q) (p : P _⦋0⦌) (S : SSet.{u}) :
    (MonoidalClosed.pre g).app S ≫ evalVertex p S = evalVertex (g.app _ p) S := by
  rw [evalVertex, evalVertex, CartesianMonoidalCategory.comp_lift_assoc, Category.comp_id,
    SSet.comp_const, show lift (SSet.const p) ((MonoidalClosed.pre g).app S) =
      lift (SSet.const p) (𝟙 _) ≫ P ◁ (MonoidalClosed.pre g).app S by simp, Category.assoc,
    MonoidalClosed.id_tensor_pre_app_comp_ev,
    CartesianMonoidalCategory.lift_whiskerRight_assoc, SSet.const_comp]

/-- Evaluation is natural in the target. -/
theorem ihom_map_evalVertex (F : S ⟶ S') (p : P _⦋0⦌) :
    (ihom P).map F ≫ evalVertex p S' = evalVertex p S ≫ F := by
  rw [evalVertex, evalVertex, CartesianMonoidalCategory.comp_lift_assoc, Category.comp_id,
    SSet.comp_const, show lift (SSet.const p) ((ihom P).map F) =
      lift (SSet.const p) (𝟙 _) ≫ P ◁ (ihom P).map F by simp, Category.assoc, ihom.ev_naturality,
    Category.assoc]

/-- A family of maps evaluated at a vertex is its restriction to that vertex. -/
theorem comp_evalVertex {C P S : SSet.{u}} (u : C ⟶ (ihom P).obj S) (p : P _⦋0⦌) :
    u ≫ evalVertex p S = lift (SSet.const p) (𝟙 C) ≫ uncurry u := by
  rw [uncurry_eq, CartesianMonoidalCategory.lift_whiskerLeft_assoc, Category.id_comp,
    CartesianMonoidalCategory.comp_lift_assoc, SSet.comp_const, Category.comp_id]

/-- The constant maps out of a shape. -/
noncomputable abbrev constantFamilyMaps (A K : SSet.{u}) : K ⟶ (ihom A).obj K :=
  curry (snd A K)

/-- Evaluation at a vertex retracts the constant maps. -/
theorem constantFamilyMaps_evalVertex {A : SSet.{u}} (pt : A _⦋0⦌) (K : SSet.{u}) :
    constantFamilyMaps A K ≫ evalVertex pt K = 𝟙 K := by
  have h : constantFamilyMaps A K ≫ lift (SSet.const pt) (𝟙 _) =
      lift (SSet.const pt) (𝟙 K) ≫ A ◁ constantFamilyMaps A K :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  rw [evalVertex, reassoc_of% h, ← uncurry_eq, uncurry_curry, CartesianMonoidalCategory.lift_snd]

end Canon
