import Canon.Lemmas.StringNet.ThreadAppend
import Canon.Lemmas.StringNet.LoopSlide

/-!
# Contracting the strand across an erased edge

When an edge between two faces of a cell decomposition is erased, the strand of a coloured graph
across this edge lies inside the new face, and the two vertices at its ends are contracted along
it. This file gives the pairing of the two legs of a strand and its compatibility with the loops
around the two ends of the strand.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Mate

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The mate of a vertex is natural in the remaining legs of the vertex. -/
theorem contractLeg_comp_whiskerLeft {A B W W' : C} (e : B ⊗ A ⟶ 𝟙_ C) (φ : 𝟙_ C ⟶ A ⊗ W)
    (g : W ⟶ W') : contractLeg e (φ ≫ A ◁ g) = contractLeg e φ ≫ g := by
  calc
    _ = 𝟙 _ ⊗≫ B ◁ φ ⊗≫ ((B ⊗ A) ◁ g ≫ e ▷ W') ⊗≫ 𝟙 _ := by
      dsimp only [contractLeg]
      monoidal
    _ = 𝟙 _ ⊗≫ B ◁ φ ⊗≫ (e ▷ W ≫ (𝟙_ C) ◁ g) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by
      dsimp only [contractLeg]
      monoidal

/-- A morphism on the first leg of a vertex may be moved to the pairing. -/
theorem contractLeg_comp_whiskerRight {A A' B W : C} (e : B ⊗ A' ⟶ 𝟙_ C) (φ : 𝟙_ C ⟶ A ⊗ W)
    (f : A ⟶ A') : contractLeg e (φ ≫ f ▷ W) = contractLeg (B ◁ f ≫ e) φ := by
  dsimp only [contractLeg]
  monoidal

/-- A morphism on the first leg of a vertex may be moved to the pairing, and a morphism on the
remaining legs passes through the mate. -/
theorem contractLeg_comp_tensorHom {A A' B W W' : C} (e : B ⊗ A' ⟶ 𝟙_ C) (φ : 𝟙_ C ⟶ A ⊗ W)
    (f : A ⟶ A') (g : W ⟶ W') :
    contractLeg e (φ ≫ (f ⊗ₘ g)) = contractLeg (B ◁ f ≫ e) φ ≫ g := by
  rw [tensorHom_def, ← Category.assoc, contractLeg_comp_whiskerLeft,
    contractLeg_comp_whiskerRight]

/-- A morphism into the pairing may be moved in front of the mate. -/
theorem contractLeg_whiskerRight_comp {A B B' W : C} (e : B ⊗ A ⟶ 𝟙_ C) (φ : 𝟙_ C ⟶ A ⊗ W)
    (f : B' ⟶ B) : contractLeg (f ▷ A ≫ e) φ = f ≫ contractLeg e φ := by
  calc
    _ = 𝟙 _ ⊗≫ (B' ◁ φ ≫ f ▷ (A ⊗ W)) ⊗≫ e ▷ W ⊗≫ 𝟙 _ := by
      dsimp only [contractLeg]
      monoidal
    _ = 𝟙 _ ⊗≫ (f ▷ 𝟙_ C ≫ B ◁ φ) ⊗≫ e ▷ W ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by
      dsimp only [contractLeg]
      monoidal

/-- The mate of the coevaluation under the evaluation is the identity. -/
theorem contractLeg_evaluation_coevaluation (X Y : C) [ExactPairing X Y] :
    contractLeg (ε_ X Y) (η_ X Y) = 𝟙 Y := by
  dsimp only [contractLeg]
  rw [ExactPairing.coevaluation_evaluation_assoc]
  simp

end Mate

section Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The mate of the coevaluation of a pivotal category under its evaluation is the identity. -/
theorem contractLeg_pivotalEvaluation_pivotalCoevaluation (H : C) :
    contractLeg (pivotalEvaluation H) (pivotalCoevaluation H) = 𝟙 H := by
  dsimp only [pivotalEvaluation, pivotalCoevaluation]
  rw [contractLeg_whiskerRight_comp, contractLeg_comp_whiskerLeft,
    contractLeg_evaluation_coevaluation, Category.id_comp, Iso.hom_inv_id]

end Pivotal

section Pairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The pairing of a strand with the same strand in the other direction: the evaluation of the
colour for a strand in its own direction, and the evaluation of a pivotal category for a strand
against its direction. -/
def signedPairing : ∀ (b : Bool) (Z : C), signed (!b) Z ⊗ signed b Z ⟶ 𝟙_ C
  | true, Z => ε_ Z (Zᘁ : C)
  | false, Z => pivotalEvaluation Z

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)

/-- The pairing of the two legs of the strand across the edge of the dart `d`, at the two
vertices at which the strand ends. -/
noncomputable def legPairing (X : E → C) (d : D) :
    leg M o X (M.flip d) ⊗ leg M o X d ⟶ 𝟙_ C :=
  eqToHom (congrArg₂ (fun b Z => signed b Z ⊗ signed (o.1 d) (X (M.edge d))) (o.2 d)
      (congrArg X (M.edge_flip_eq d))) ≫
    signedPairing (o.1 d) (X (M.edge d))

end Pairing

end StringNet
