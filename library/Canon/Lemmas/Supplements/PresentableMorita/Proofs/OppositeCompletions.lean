import Canon.Lemmas.ComplementaryLemmas.CartierDuality.Corepresented
import Canon.Lemmas.InfinityCat.SolutionSet.SmallFillersOp
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.AtomicObjects

/-!
# Opposites of free cocompletions

Let the opposite of an infinity-category be a free cocompletion of the opposite of a small one.  The
objects of the small infinity-category are the atomic objects of the opposite, up to retracts.

## Main results

* `Supplements.isAtomic_op_of_iso`
* `Supplements.exists_retract_of_isAtomic_op`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Simplicial Opposite HigherCat
  InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace Supplements

/-- Retracts in the opposite infinity-category are retracts. -/
theorem nonempty_retract_of_op {X : SSet.{u}} [Quasicategory X] {a b : X _⦋0⦌}
    (r : Retract (hoObj (opObjEquiv.symm a : X.op _⦋0⦌)) (hoObj (opObjEquiv.symm b))) :
    Nonempty (Retract (hoObj a) (hoObj b)) := by
  have := JoyalHorn.quasicategory_op (S := X)
  obtain ⟨i, hi⟩ := TwoCells.exists_homMk_eq r.i
  obtain ⟨p, hp⟩ := TwoCells.exists_homMk_eq r.r
  obtain ⟨i, rfl⟩ := exists_opEdge_eq i
  obtain ⟨p, rfl⟩ := exists_opEdge_eq p
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (opEdge i) (opEdge p) (Edge.id _)).2
    ((congrArg₂ (· ≫ ·) hi hp).trans (r.retract.trans (HomotopyCategory.homMk_id _).symm))
  let s' : Edge.CompStruct (X := X) (x₀ := a) (x₂ := a) p i (Edge.id a) :=
    Edge.CompStruct.mk (opObjEquiv s.simplex)
      ((δ_opObjEquiv X 2 s.simplex).trans (congrArg opObjEquiv s.d₀))
      ((δ_opObjEquiv X 0 s.simplex).trans (congrArg opObjEquiv s.d₂))
      ((δ_opObjEquiv X 1 s.simplex).trans ((congrArg opObjEquiv s.d₁).trans
        (congrArg opObjEquiv (op_σ X 0 (opObjEquiv.symm a)))))
  exact ⟨⟨HomotopyCategory.homMk p.toTruncated, HomotopyCategory.homMk i.toTruncated,
    (HomotopyCategory.homMk_comp_homMk s'.toTruncated).trans (HomotopyCategory.homMk_id _)⟩⟩

section Opposite

variable {A D : SSet.{w + 1}} [Quasicategory A] [Quasicategory D] [∀ n, Small.{w} (A.obj n)]
  {j : A ⟶ D} (hj : IsFreeCocompletion.{w} (opFunctor.map j))
  (hD : HasSmallColimits.{w} (opFunctor.obj D)) {p : D _⦋0⦌}

include hj hD

/-- The objects of a small infinity-category are atomic in the opposite of a free cocompletion. -/
theorem isAtomic_op_of_iso {a : A _⦋0⦌} (i : hoObj (j.app _ a) ≅ hoObj p) :
    IsAtomic.{w} (C := opFunctor.obj D) (opObjEquiv.symm p) := by
  have : Quasicategory (opFunctor.obj A) := JoyalHorn.quasicategory_op
  have : Quasicategory (opFunctor.obj D) := JoyalHorn.quasicategory_op
  have (n : SimplexCategoryᵒᵖ) : Small.{w} ((opFunctor.obj A).obj n) := small_map opObjEquiv
  obtain ⟨i'⟩ := ComplementaryLemmas.CartierDuality.vertexIso_op_iff.2 ⟨i⟩
  exact (hj.isAtomic hD (opObjEquiv.symm a)).of_retract (Retract.ofIso i')

/-- Atomic objects in the opposite of a free cocompletion are retracts of the given objects. -/
theorem exists_retract_of_isAtomic_op
    (hp : IsAtomic.{w} (C := opFunctor.obj D) (opObjEquiv.symm p)) :
    ∃ a, Nonempty (Retract (hoObj p) (hoObj (j.app _ a))) := by
  have : Quasicategory (opFunctor.obj A) := JoyalHorn.quasicategory_op
  have : Quasicategory (opFunctor.obj D) := JoyalHorn.quasicategory_op
  have (n : SimplexCategoryᵒᵖ) : Small.{w} ((opFunctor.obj A).obj n) := small_map opObjEquiv
  obtain ⟨a, ⟨r⟩⟩ := hj.exists_retract hD hp
  exact ⟨opObjEquiv a, nonempty_retract_of_op r⟩

/-- The opposite of a free cocompletion has small spaces of arrows. -/
theorem hasSmallFillers_of_isFreeCocompletion_op : HasSmallFillers.{w} D := by
  have : Quasicategory (opFunctor.obj A) := JoyalHorn.quasicategory_op
  have : Quasicategory (opFunctor.obj D) := JoyalHorn.quasicategory_op
  have : Quasicategory ((opFunctor ⋙ opFunctor).obj D) :=
    JoyalHorn.quasicategory_op (S := opFunctor.obj D)
  have : Quasicategory ((𝟭 SSet.{w + 1}).obj D) := ‹Quasicategory D›
  have (n : SimplexCategoryᵒᵖ) : Small.{w} ((opFunctor.obj A).obj n) := small_map opObjEquiv
  have : Quasicategory kanComplexNerve.{w} := quasicategory_kanComplexNerve
  have : Quasicategory (presheaves.{w} (opFunctor.obj A)) := inferInstance
  obtain ⟨y, hy⟩ := InfinityFoundations.exists_isYonedaEmbedding (opFunctor.obj A)
  obtain ⟨F, hF, -⟩ := hj.exists_isEquivalence (isFreeCocompletion_of_isYonedaEmbedding hy) hD
    (isPresentable_presheaves_small _ ‹_›).1
  have hs := (hasSmallFillers_presheaves (C := opFunctor.obj A)).of_isEquivalence hF
  exact hs.op.of_isEquivalence (isEquivalence_of_isIso (opFunctorCompOpFunctorIso.inv.app D))

end Opposite

end Supplements

end
