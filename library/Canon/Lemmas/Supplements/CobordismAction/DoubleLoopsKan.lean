/-
Double loops are Kan complexes and homotopy invariant.
-/
import Canon.Lemmas.ComplementaryLemmas.SimplicialHomotopical.Basic
import Canon.Lemmas.HigherCat.HomotopyPullbackComparison
import Canon.Lemmas.HigherCat.HomotopyPullbackPasting
import Canon.Lemmas.Supplements.CobordismAction.DoubleLoops

/-!
# Homotopy invariance of double loops

The maps to a Kan complex that are the base point on a part of their source form the fibre of a Kan
fibration, the restriction to this part.  So they form a Kan complex, and weak equivalences of
pointed spaces induce weak equivalences of them.  This applies to the double loops.

## Main results

* `HigherCat.relativeMaps.kanComplex`, `HigherCat.relativeMaps.isWeakEquivalence_map`
* `Supplements.kanComplex_doubleLoops`, `Supplements.isWeakEquivalence_doubleLoops_map`
-/

open CategoryTheory Simplicial Opposite Limits MonoidalCategory MonoidalClosed
open HomotopicalAlgebra SSet.modelCategoryQuillen
open CobordismSingularities.Pullback (isHomotopyPullback_of_isPullback_of_fibration_left)

noncomputable section

namespace HigherCat

namespace relativeMaps

variable {L A Y Y' : SSet.{0}} {i : L ⟶ A} {x : Y _⦋0⦌} {x' : Y' _⦋0⦌}

/-- Relative maps to a Kan complex form a Kan complex. -/
theorem kanComplex [Mono i] [SSet.KanComplex Y] : SSet.KanComplex (relativeMaps i Y x) := by
  have h := fibration_pre_app i Y
  refine (isFibrant_iff_of_isTerminal (pullback.snd _ _ : relativeMaps i Y x ⟶ Δ[0])
    SSet.stdSimplex.isTerminalObj₀).2 ?_
  rw [SSet.modelCategoryQuillen.fibration_iff] at h ⊢
  exact MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) h

/-- A weak equivalence of Kan complexes induces a weak equivalence of relative maps. -/
theorem isWeakEquivalence_map [Mono i] [SSet.KanComplex Y] [SSet.KanComplex Y'] {f : Y ⟶ Y'}
    (h : i ≫ 𝟙 A = 𝟙 L ≫ i) (hf : f.app _ x = x') (hf' : IsWeakEquivalence f) :
    IsWeakEquivalence (map h hf) := by
  have := fibration_pre_app i Y
  have := fibration_pre_app i Y'
  have : SSet.KanComplex Δ[0] := (isFibrant_iff_of_isTerminal (𝟙 _)
    SSet.stdSimplex.isTerminalObj₀).2 inferInstance
  refine IsHomotopyPullback.isWeakEquivalence_of_map
    (isHomotopyPullback_of_isPullback_of_fibration_left (.of_hasPullback _ _))
    (isHomotopyPullback_of_isPullback_of_fibration_left (.of_hasPullback _ _))
    (ComplementaryLemmas.isWeakEquivalence_ihom_map A hf') (isWeakEquivalence_id _)
    (ComplementaryLemmas.isWeakEquivalence_ihom_map L hf') ?_ ?_ ?_ ?_
  · refine Eq.trans ?_ (map_forget h hf).symm
    rw [pre_id, NatTrans.id_app, Category.id_comp]
    rfl
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · exact pre_comm_ihom_map _ _
  · rw [← curry_natural_right, SSet.const_comp, hf, Category.id_comp]

end relativeMaps

variable {J : Type*} [Category* J] {D E : J ⥤ SSet.{0}} (t : D ⟶ E) (j : Jᵒᵖ)

theorem kanComplex_pointedMaps [Mono (t.app j.unop)] (X : PointedSpace) :
    SSet.KanComplex (((pointedMaps t).obj X).obj j) :=
  have := X.kanComplex
  relativeMaps.kanComplex

theorem isWeakEquivalence_pointedMaps_map [Mono (t.app j.unop)] {X X' : PointedSpace} (f : X ⟶ X') :
    IsWeakEquivalence (((pointedMaps t).map f).app j) :=
  have := X.kanComplex
  have := X'.kanComplex
  relativeMaps.isWeakEquivalence_map ((Category.comp_id _).trans (Category.id_comp _).symm)
    f.2.1 f.2.2

end HigherCat

namespace Supplements

open HigherCat

open CobordismProgram in
instance (k : Fin 3 → SimplexCategory) : Mono ((Functor.whiskerRight loopedCell.ι
    ((Functor.whiskeringLeft _ _ (Type)).obj (diagonalIndex 3).op)).app k) :=
  have (q : SimplexCategoryᵒᵖ) : Mono (((Functor.whiskerRight loopedCell.ι
      ((Functor.whiskeringLeft _ _ (Type)).obj (diagonalIndex 3).op)).app k).app q) :=
    (mono_iff_injective _).2 Subtype.val_injective
  NatTrans.mono_of_mono_app _

/-- The double loops of a multi-index form a Kan complex. -/
theorem kanComplex_doubleLoops (X : PointedSpace) (k : (Fin 3 → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((doubleLoops.obj X).obj k) :=
  kanComplex_pointedMaps _ k X

/-- Double loops are homotopy invariant. -/
theorem isWeakEquivalence_doubleLoops_map {X X' : PointedSpace} (f : X ⟶ X')
    (k : (Fin 3 → SimplexCategory)ᵒᵖ) : IsWeakEquivalence ((doubleLoops.map f).app k) :=
  isWeakEquivalence_pointedMaps_map _ k f

end Supplements

end
