/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.CobordismGeneral.Values.Proofs.Reverse.Duals
import Canon.CobordismLurie.LiftedFramed.Proofs.Bordisms
import Canon.Lemmas.CobordismProgram.Realization.UnitEquivalence
import Canon.Lemmas.InfinityCat.LeftStraighten.Lifting
import Canon.Lemmas.Supplements.PresentableMorita.FibreChains
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.Adjointable
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.PresheafObjects

/-!
# The objects of a rigid braided category as points

The objects of a rigid braided category have duals.  So as points of the algebra of presheaves they
have all iterated adjoints.

## Main results

* `Supplements.mapπ₀_mem_adjointableCells_of_span`
* `Supplements.PresheafObjects.range_b_subset_adjointableCells`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat InfinityCat
open Bridge (AdmitsAdjointCells)
open CobordismGeneral.FirstVertex (firstObject)

noncomputable section

namespace Supplements

/-- Morphisms with adjoints give adjointable ones along spans whose first leg is an equivalence. -/
theorem mapπ₀_mem_adjointableCells_of_span {L M N : NUpleSimplicialSpace.{u} 3} {a : M ⟶ N}
    (b : M ⟶ L) (ha : ∀ K, IsWeakEquivalence (a.app K)) (hL : ∀ K, SSet.KanComplex (L.obj K))
    (h : AdmitsAdjointCells (N.cells 2)) {K : (Fin 3 → SimplexCategory)ᵒᵖ} (c : SSet.π₀ (M.obj K)) :
    SSet.mapπ₀ (b.app K) c ∈ adjointableCells L K := by
  let R : SSet.{u} ⥤ SSet.{u} := SSet.toTop ⋙ TopCat.toSSet
  let η (X : NUpleSimplicialSpace.{u} 3) : X ⟶ X ⋙ R := Functor.whiskerLeft X sSetTopAdj.unit
  have hη (X K) : IsWeakEquivalence ((η X).app K) :=
    CobordismProgram.Realization.isWeakEquivalence_sSetTopAdj_unit (X.obj K)
  have kR (X : NUpleSimplicialSpace.{u} 3) (K) : SSet.KanComplex ((X ⋙ R).obj K) :=
    inferInstanceAs (SSet.KanComplex (TopCat.toSSet.obj (SSet.toTop.obj (X.obj K))))
  have hη' {X Y : NUpleSimplicialSpace.{u} 3} (f : X ⟶ Y) :
      f ≫ η Y = η X ≫ Functor.whiskerRight f R :=
    NatTrans.ext (funext fun K => sSetTopAdj.unit.naturality (f.app K))
  have e {X Y : NUpleSimplicialSpace.{u} 3} (f : X ⟶ Y) (c : SSet.π₀ (X.obj K)) :
      SSet.mapπ₀ ((η Y).app K) (SSet.mapπ₀ (f.app K) c) =
        SSet.mapπ₀ ((Functor.whiskerRight f R).app K) (SSet.mapπ₀ ((η X).app K) c) := by
    rw [← SSet.mapπ₀_comp_apply, ← NatTrans.comp_app, hη', NatTrans.comp_app,
      SSet.mapπ₀_comp_apply]
  have ha' (K) : IsWeakEquivalence ((Functor.whiskerRight a R).app K) :=
    (hη M K).of_comp_left
      ((congrArg IsWeakEquivalence (NatTrans.congr_app (hη' a) K)).mp ((ha K).comp (hη N K)))
  refine (mem_adjointableCells_iff_of_isWeakEquivalence (η L) hL (kR L) (hη L)).1 ?_
  rw [e b]
  refine mapπ₀_mem_adjointableCells _ ((mem_adjointableCells_iff_of_isWeakEquivalence
    (Functor.whiskerRight a R) (kR M) (kR N) ha').1 ?_)
  rw [← e a]
  exact mapπ₀_mem_adjointableCells (η N) fun θ => mem_adjointable_of_admitsAdjointCells h _

/-- The morphisms of a rigid braided category have adjoints. -/
theorem admitsAdjointCells_liftedDiagram (C : RigidBraided) :
    AdmitsAdjointCells ((liftedDiagram.obj C).cells 2) :=
  CobordismLurie.LiftedFramed.admitsAdjointCells_uliftFunctor
    (CobordismGeneral.Values.admitsAdjointCells_of_forall_isAdjointPair
      (CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (by decide)
        (C.property.1.1.2.2.1 2 (by decide)) _) (C.property.2 2 (by decide) (by decide)))

variable {S : PrLModel} {T : CatInfty.{1} ⟶ CatInfty.{1}} {P : PresentableMorita S T}

/-- **The objects of a rigid braided category have all iterated adjoints** as points of the algebra
of presheaves. -/
theorem PresheafObjects.range_b_subset_adjointableCells (X : PresheafObjects P) (x) (K) :
    Set.range (SSet.mapπ₀ ((X.b.app x).app K)) ⊆
      adjointableCells ((chainLifts (X.r ▷ _ ≫ P.values) (S.pointsProj T)).obj x) K := by
  have := S.isSymmetricMonoidal.isCoCartesianFibration.1
  have : SSet.Quasicategory NFin.{1} := inferInstanceAs (SSet.Quasicategory (nerve _))
  have : SSet.Quasicategory S.V := SSet.quasicategory_of_innerFibration S.proj
  have hw : IsCoCartesianFibration (S.pointsProj T) := isCoCartesianFibration_catElementsProj _
  rintro _ ⟨c, rfl⟩
  exact mapπ₀_mem_adjointableCells_of_span _ (X.isWeakEquivalence_a x)
    (fun _ => (leftFibrations_fibreChains hw _).kanComplex_mapOver _)
    (admitsAdjointCells_liftedDiagram _) c

end Supplements

end
