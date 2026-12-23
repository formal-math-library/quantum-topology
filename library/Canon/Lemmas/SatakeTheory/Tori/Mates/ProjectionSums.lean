import Canon.Lemmas.CategoryTheory.Monoidal.BaseChangeUnit
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.CategoryTheory.Retract

/-!
# The projection formula and sums

Let `F` be a strong monoidal left adjoint whose right adjoint `G` satisfies the projection formula.
If tensor products preserve sums, so does `G`.  For the values of `G` at the products of an object
`Y` with the values of `F` are products with the value at `Y`, so `G` preserves the sums of copies
of `Y`.  Every family is a direct summand of the constant family of its sum.

## Main results

* `SatakeTheory.isIso_sigmaComparison_of_retract`: sums of direct summands;
* `SatakeTheory.preservesColimitsOfShape_of_projectionMapRight`: sums;
* `SatakeTheory.preservesColimitsOfShape_of_equivalences`: right adjoints along equivalences.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory Limits

namespace SatakeTheory

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]

section Retracts

variable {J : Type*} (G : D ⥤ C) {Y Y' : J → D} [HasCoproduct Y] [HasCoproduct Y']
  [HasCoproduct fun j => G.obj (Y j)] [HasCoproduct fun j => G.obj (Y' j)]

/-- The comparisons with the values at sums are natural. -/
theorem sigmaComparison_naturality (f : ∀ j, Y j ⟶ Y' j) :
    Limits.Sigma.map (fun j => G.map (f j)) ≫ sigmaComparison G Y' =
      sigmaComparison G Y ≫ G.map (Limits.Sigma.map f) := by
  refine Sigma.hom_ext _ _ fun j => ?_
  rw [Sigma.ι_map_assoc, ι_comp_sigmaComparison, ι_comp_sigmaComparison_assoc, ← G.map_comp,
    ← G.map_comp, Sigma.ι_map]

/-- A functor preserves the sum of a family if it preserves that of a family of which it is a direct
summand. -/
theorem isIso_sigmaComparison_of_retract (h : ∀ j, Retract (Y j) (Y' j))
    [IsIso (sigmaComparison G Y')] : IsIso (sigmaComparison G Y) := by
  refine ⟨G.map (Limits.Sigma.map fun j => (h j).i) ≫ inv (sigmaComparison G Y') ≫
    Limits.Sigma.map fun j => G.map (h j).r, ?_, ?_⟩
  · rw [← Category.assoc, ← sigmaComparison_naturality, Category.assoc, IsIso.hom_inv_id_assoc,
      Limits.Sigma.map_comp_map]
    simp_rw [← G.map_comp, (h _).retract, G.map_id, Limits.Sigma.map_id]
  · rw [Category.assoc, Category.assoc, sigmaComparison_naturality, IsIso.inv_hom_id_assoc,
      ← G.map_comp, Limits.Sigma.map_comp_map]
    simp

end Retracts

section Equivalences

variable {C' D' J : Type*} [Category* C'] [Category* D'] [Category* J] {F : C ⥤ D} {G : D ⥤ C}
  (adj : F ⊣ G) {F' : C' ⥤ D'} {G' : D' ⥤ C'} (adj' : F' ⊣ G') {A : C ⥤ C'} {B : D ⥤ D'}
  [A.IsEquivalence] [B.IsEquivalence] (e : A ⋙ F' ≅ F ⋙ B)

include adj adj' e

/-- Right adjoints that correspond along equivalences preserve the same colimits. -/
theorem preservesColimitsOfShape_of_equivalences [PreservesColimitsOfShape J G'] :
    PreservesColimitsOfShape J G :=
  preservesColimitsOfShape_of_natIso (Functor.isoWhiskerLeft B
    (((A.asEquivalence.toAdjunction.comp adj').ofNatIsoLeft e).rightAdjointUniq
      (adj.comp B.asEquivalence.toAdjunction)) ≪≫ (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight B.asEquivalence.unitIso.symm G ≪≫ G.leftUnitor)

end Equivalences

variable [MonoidalCategory C] [MonoidalCategory D] {F : C ⥤ D} [F.Monoidal] {G : D ⥤ C}
  (adj : F ⊣ G)

/-- **Right adjoints with the projection formula preserve sums** if tensor products do. -/
theorem preservesColimitsOfShape_of_projectionMapRight (J : Type*) [HasZeroMorphisms D]
    [HasColimitsOfShape (Discrete J) C] [HasColimitsOfShape (Discrete J) D]
    [∀ X : C, PreservesColimitsOfShape (Discrete J) (tensorLeft X)]
    [∀ Y : D, PreservesColimitsOfShape (Discrete J) (tensorLeft Y)]
    [∀ Y X, IsIso (adj.projectionMapRight Y X)] : PreservesColimitsOfShape (Discrete J) G := by
  have : F.IsLeftAdjoint := adj.isLeftAdjoint
  refine ⟨fun {K} => ?_⟩
  let Y : J → D := fun j => K.obj ⟨j⟩
  let T : C ⥤ D := F ⋙ tensorLeft (∐ Y)
  have := preservesColimitsOfShape_of_natIso (J := Discrete J)
    (NatIso.ofComponents (F := tensorLeft (G.obj (∐ Y))) (G := T ⋙ G)
      (fun X => asIso (adj.projectionMapRight (∐ Y) X)) (adj.projectionMapRight_naturality _))
  let L : Discrete J ⥤ C := Discrete.functor fun _ => 𝟙_ C
  have : PreservesColimit (L ⋙ T) G := preservesColimit_of_preserves_colimit_cocone
    (isColimitOfPreserves T (colimit.isColimit L))
    (isColimitOfPreserves (T ⋙ G) (colimit.isColimit L))
  let i : L ⋙ T ≅ Discrete.functor fun _ => ∐ Y := Discrete.natIso fun _ =>
    whiskerLeftIso (∐ Y) (Functor.Monoidal.εIso F).symm ≪≫ ρ_ _
  have := preservesColimit_of_iso_diagram G i
  have := isIso_sigmaComparison_of_retract G (Y' := fun _ => ∐ Y)
    fun j => ⟨Sigma.ι Y j, retraction (Sigma.ι Y j), IsSplitMono.id _⟩
  have := PreservesCoproduct.of_iso_comparison G Y
  exact preservesColimit_of_iso_diagram G (K₁ := Discrete.functor Y) Discrete.natIsoFunctor.symm

end SatakeTheory
