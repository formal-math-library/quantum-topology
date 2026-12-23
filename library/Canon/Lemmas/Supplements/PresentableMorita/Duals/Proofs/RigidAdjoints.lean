import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.FamilyAdjoints
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.RigidDiagrams

/-!
# Right adjoints from duals in a monoidal infinity-category

A map from a monoidal infinity-category to a simplicial infinity-category takes objects with duals
to arrows with right adjoints.

## Main result

* `Supplements.hasRightAdjointArrow_of_hasAdjointCells`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge InfinityCat
open AdditionalLemmas.InfinityTwo (homValue_ext)
open AdditionalLemmas.SegalCompletion (classifyingFunctor)

noncomputable section

namespace Supplements

/-- The spaces of chains, in two forms. -/
def chainSpacesMap : chainSpaces.{u} ⟶ classifyingFunctor.{u} where
  app C :=
    { app := fun k => 𝟙 ((classifyingDiagram C).obj k)
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

/-- **Objects with duals give arrows with right adjoints.** -/
theorem hasRightAdjointArrow_of_hasAdjointCells {X Φ : SimplicialObject SSet.{u}} (φ : X ⟶ Φ)
    [SSet.Quasicategory (Φ _⦋0⦌)] {x : X _⦋1⦌ _⦋0⦌}
    (h : HasAdjointCells (X ⋙ chainSpaces) (chainPoint x)) :
    HasRightAdjointArrow ((φ.app (op ⦋1⦌)).app (op ⦋0⦌) x) := by
  let ψ : X ⋙ chainSpaces ⟶ chains Φ :=
    Functor.whiskerLeft X chainSpacesMap ≫ Functor.whiskerRight φ classifyingFunctor
  obtain ⟨ω, hω, e⟩ := (h.map ψ).1
  obtain ⟨η, ε, H⟩ := (unitCounitCell_iff_exists_unitCounitCellOf ω).1 hω
  obtain ⟨h₁, h₂⟩ := isTwoMorphism_of_unitCounitCellOf
    (isCompleteSegalSpace_chains_row (Φ := Φ) (op ⦋0⦌)).1 H
  refine ⟨ω, η, ε, H, h₁, h₂, e.trans (congrArg SSet.π₀.mk ?_)⟩
  exact Subtype.ext (homValue_ext fun _ _ c =>
    NatTrans.naturality_apply (φ.app (op ⦋1⦌)) (SSet.stdSimplex.objEquiv c).op x)

end Supplements

end
