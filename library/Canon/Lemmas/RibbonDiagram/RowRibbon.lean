/-
The category of coloured ribbon graphs modulo isotopy is a ribbon category.
-/
import Canon.Lemmas.RibbonDiagram.RowDuality
import Canon.Lemmas.QuantumGroup.UnrolledDuality

/-!
# The category of coloured ribbon graphs is ribbon

The diagrams of coloured ribbon graphs modulo isotopy form a braided category with a twist and
with the dual rows as right duals.  The twist commutes with the duals: for a single entry this is
the move that slides a full twist round a cup, and the general row follows with the balancing
axiom.

* `RibbonDiagramB.Row.isRibbon`: the full twists are a ribbon structure.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Pivotal

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

/-- If two endomorphisms of the two objects of an exact pairing agree on the coevaluation, the
second is the mate of the first. -/
theorem rightMate_eq_of_coevaluation_comp (P N : D) [ExactPairing P N] {f : P ⟶ P} {g : N ⟶ N}
    (h : η_ P N ≫ f ▷ N = η_ P N ≫ P ◁ g) : rightMate P N P N f = g := by
  dsimp only [rightMate]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, h]
  calc
    _ = 𝟙 _ ⊗≫ N ◁ η_ P N ⊗≫ ((N ⊗ P) ◁ g ≫ ε_ P N ▷ N) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (N ◁ η_ P N ⊗≫ ε_ P N ▷ N) ⊗≫ g ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = g := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- If a natural automorphism commutes with one duality, it commutes with that duality swapped
by the braiding and twisted by the automorphism. -/
theorem rightMate_twistedSwap [BraidedCategory D] (θ : 𝟭 D ≅ 𝟭 D) (P N : D) [ExactPairing P N]
    (h : rightMate P N P N (θ.hom.app P) = θ.hom.app N) :
    @rightMate D _ _ N P N P (twistedSwap P N (θ.app P)) (twistedSwap P N (θ.app P))
      (θ.hom.app N) = θ.hom.app P := by
  have key : θ.hom.app N ▷ P ≫ ε_ P N = N ◁ θ.hom.app P ≫ ε_ P N := by
    rw [← h]
    exact rightMate_evaluation P N P N _
  let _ := twistedSwap P N (θ.app P)
  apply eq_of_whiskerRight_comp_evaluation_eq (X := N) (X' := P)
  rw [rightMate_evaluation, twistedSwap_evaluation]
  simp only [swapEvaluation, Iso.app_hom]
  rw [← Category.assoc, whisker_exchange, Category.assoc,
    BraidedCategory.braiding_naturality_right_assoc, BraidedCategory.braiding_naturality_left_assoc,
    BraidedCategory.braiding_naturality_left_assoc, key, BraidedCategory.braiding_naturality_left_assoc]

end Pivotal

namespace RibbonDiagramB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Row

attribute [local instance] rightRigid

/-- The full twist of a row commutes with the passage to the dual row. -/
theorem rightAdjointMate_twist : ∀ X : Row C,
    rightAdjointMate ((twist (C := C)).hom.app X) = (twist (C := C)).hom.app (Xᘁ : Row C)
  | .of (V, true) => Pivotal.rightMate_eq_of_coevaluation_comp (pos V) (neg V)
      (coevaluation_comp_twist V)
  | .of (V, false) => Pivotal.rightMate_twistedSwap twist (pos V) (neg V)
      (Pivotal.rightMate_eq_of_coevaluation_comp (pos V) (neg V) (coevaluation_comp_twist V))
  | .unit => by
    change rightAdjointMate ((twist (C := C)).hom.app (𝟙_ (Row C))) = twist.hom.app (𝟙_ (Row C))
    rw [ModifiedTrace.twist_app_tensorUnit isTwist]
    exact rightAdjointMate_id
  | .tensor X Y => isTwist.rightAdjointMate_app_tensor (X := (X : Row C)) (Y := (Y : Row C))
      (rightAdjointMate_twist X) (rightAdjointMate_twist Y)

/-- **The category of coloured ribbon graphs modulo isotopy is ribbon**: the full twists are a
ribbon structure for the dual rows. -/
theorem isRibbon : TensorCat.IsRibbon (twist (C := C)) :=
  ⟨isTwist, rightAdjointMate_twist⟩

end Row

end RibbonDiagramB
