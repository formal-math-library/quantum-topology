/-
The twist of the tilting comodules of quantum `SL_n` is a ribbon structure, and descends to the
Verlinde category.
-/
import Canon.Lemmas.Pivotal.RigidDuals
import Canon.Lemmas.VerlindeSL.BraidedTilting
import Canon.Lemmas.VerlindeSL.KinkForm

/-!
# The ribbon structure of the tilting comodules

The twist of the tilting comodules commutes with duality, for every choice of duals
(`VerlindeSL.isRibbon_tiltingTwist`): a linear form acts on the two factors of an evaluation up to
the antipode, and the kink form is invariant under the antipode.
-/

open scoped TensorProduct

open CategoryTheory MonoidalCategory QuantumGroup FDComod

namespace VerlindeSL

variable {q : ℂˣ} {n : ℕ} {c : ℂ} (hc : c ^ n * (q : ℂ) = 1)

/-- An exact pairing of tilting comodules is one of comodules. -/
@[instance_reducible]
def underlyingExactPairing {X Y : (tilting q n).FullSubcategory} (p : ExactPairing X Y) :
    ExactPairing X.obj Y.obj where
  coevaluation' := p.coevaluation'.hom
  evaluation' := p.evaluation'.hom
  coevaluation_evaluation' := congrArg InducedCategory.Hom.hom p.coevaluation_evaluation'
  evaluation_coevaluation' := congrArg InducedCategory.Hom.hom p.evaluation_coevaluation'

/-- The twist of the tilting comodules is a ribbon structure, for every choice of duals. -/
theorem isRibbon_tiltingTwist (hR : RightRigidCategory (tilting q n).FullSubcategory) :
    @TensorCat.IsRibbon _ _ _ (tiltingBraided hc) hR (tiltingTwist hc) := by
  let _ := tiltingBraided hc
  refine ⟨isTwist_tiltingTwist hc, fun X => ?_⟩
  let D : (tilting q n).FullSubcategory := Xᘁ
  let θ : X ⟶ X := (tiltingTwist hc).hom.app X
  let θ' : D ⟶ D := (tiltingTwist hc).hom.app D
  have h : (OqSL.rForm hc).kinkForm (pivot q n) ∘ₗ HopfAlgebra.antipode ℂ =
      (OqSL.rForm hc).kinkForm (pivot q n) := LinearMap.ext (kinkForm_antipode hc)
  have h1 : θ' ▷ X ≫ ε_ X D = D ◁ θ ≫ ε_ X D := by
    have h2 := evaluation_act ((OqSL.rForm hc).kinkForm (pivot q n)) (ε_ X D).hom
    rw [h] at h2
    exact ObjectProperty.hom_ext _ (FDComod.hom_ext h2)
  have h3 : rightAdjointMate θ = θ' := Pivotal.RigidDuals.eq_of_whiskerRight_comp_evaluation_eq
    ((rightAdjointMate_comp_evaluation θ).trans h1.symm)
  exact h3

end VerlindeSL
