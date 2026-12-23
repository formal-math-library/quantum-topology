/-
The exchange of the entries of two loops in the algebra of a gluing pattern.
-/
import Canon.Lemmas.CoendAlgebra.PatternProduct
import Canon.Models.FurtherTheory.AGS.GeneratorUnit

/-!
# The exchange of two loops

In the algebra of a gluing pattern the matrices of the `i`-th and of the `j`-th loop, at objects `V`
and `W` with right duals, are exchanged by the crossing of the pairs of strands `Vᘁ`, `V` and `Wᘁ`,
`W` at the levels of the feet of the two handles.

## Main results

* `FurtherTheory.AGS.factorIncl_exchange`
-/

open CategoryTheory MonoidalCategory BraidedCategory
open _root_.AGS

noncomputable section

namespace FurtherTheory.AGS

variable {n : ℕ} (P : GluingPattern n) {C : Type*} [Category C] [MonoidalCategory C]
  [BraidedCategory C] (F : CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint]

/-- The matrices of two loops in the algebra of a gluing pattern are exchanged by the crossing of
their handles. -/
theorem factorIncl_exchange {i j : Fin n} (h : i ≠ j) (V W : C) [HasRightDual V]
    [HasRightDual W] :
    ((F.ι V ≫ factorIncl F.one n i) ⊗ₘ (F.ι W ≫ factorIncl F.one n j)) ≫ (P.algebra F).mon.mul =
      (pairCrossing (P.feet i) (P.feet j) (Vᘁ) V (Wᘁ) W).hom ≫
        ((F.ι W ≫ factorIncl F.one n j) ⊗ₘ (F.ι V ≫ factorIncl F.one n i)) ≫
          (P.algebra F).mon.mul := by
  have key {Z : C} (m : GluingPattern.tensorPow F.X n ⊗ GluingPattern.tensorPow F.X n ⟶ Z)
      {i j : Fin n} (h : j ≠ i) (V W : C) [HasRightDual V] [HasRightDual W]
      (e : (factorIncl F.one n i ⊗ₘ factorIncl F.one n j) ≫ m =
        P.crossing F.linkedCrossing F.nestedCrossing j i ≫
          (factorIncl F.one n j ⊗ₘ factorIncl F.one n i) ≫ m) :
      ((F.ι V ≫ factorIncl F.one n i) ⊗ₘ (F.ι W ≫ factorIncl F.one n j)) ≫ m =
        (pairCrossing (P.feet i) (P.feet j) (Vᘁ) V (Wᘁ) W).hom ≫
          ((F.ι W ≫ factorIncl F.one n j) ⊗ₘ (F.ι V ≫ factorIncl F.one n i)) ≫ m := by
    rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, Category.assoc, Category.assoc, e,
      ← Category.assoc, P.ι_crossing F h, Category.assoc]
  have e {i j : Fin n} (h : j < i) := GluingPatternAlgebraSanity.algebra_incl_cross F P j i h
  simp only [← factorIncl_eq] at e
  rcases lt_or_gt_of_ne h with h' | h'
  · refine Eq.symm ((congrArg (_ ≫ ·) (key _ h W V (e h'))).trans ?_)
    rw [← pairCrossing_symm (P.isApart_feet h), Iso.symm_hom]
    exact Iso.hom_inv_id_assoc _ _
  · exact key _ h.symm V W (e h')

end FurtherTheory.AGS
