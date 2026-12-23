/-
Adjoints and duals: conditions on a higher category and on its objects.
-/
import Canon.CobordismGeneral.Algebras.Proofs.FromDuals
import Canon.CobordismGeneral.DualPart.Proofs.CellsLevels
import Canon.HigherCat.CategoryWithAdjoints
import Canon.HigherCat.DualizableObject
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.CompleteObjects
import Canon.Lemmas.HigherFusion.GappedBoundary.DualizableDuals

/-!
# Higher categories with adjoints and with duals

`HigherCat.HasAdjoints` is a condition on any n-uple simplicial space, and
`HigherCat.IsCategoryWithAdjoints` is the same condition on an `(∞, n)`-category.
`HigherCat.IsFullyDualizable` is a condition on an object of a symmetric monoidal
`(∞, n)`-category, and `HigherCat.IsFullyDualizableCategory` is one on the whole category: all
objects are fully dualizable, and all morphisms below the top dimension have adjoints.

## Main results

* `SharedLemmasB.isCategoryWithAdjoints_iff`
* `SharedLemmasB.isFullyDualizableCategory_iff`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace SharedLemmasB

variable {n : ℕ}

/-- An `(∞, n)`-category with adjoints is an `(∞, n)`-category that has adjoints. -/
theorem isCategoryWithAdjoints_iff (X : NUpleSimplicialSpace.{u} n) :
    IsCategoryWithAdjoints X ↔ IsInftyNCategory X ∧ HasAdjoints X :=
  Iff.rfl

/-- Every 1-morphism of the bar construction is an object of `A⟨1⟩`. -/
theorem deloopingArrow_surjective (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    Function.Surjective (deloopingArrow A) := by
  have h : (fun i : Fin n => (cellIndexFunctor 1 (n + 1)).obj (⦋1⦌, ⦋0⦌) i.succ) =
      zeroIndex n := funext fun i => by
    simp only [cellIndexFunctor, Functor.pi'_obj, Fin.val_succ]
    split_ifs <;> first | rfl | omega
  have : IsIso (toZero fun i : Fin n => (cellIndexFunctor 1 (n + 1)).obj (⦋1⦌, ⦋0⦌) i.succ) := by
    rw [← hom_zeroIndex_ext (eqToHom h) (toZero _)]
    infer_instance
  exact ((isIso_iff_bijective (((A.obj (1 : ℕ)).map (toZero fun i : Fin n =>
    (cellIndexFunctor 1 (n + 1)).obj (⦋1⦌, ⦋0⦌) i.succ).op).app (op ⦋0⦌))).1 inferInstance).2

/-- **The objects of a fully dualizable category.** For `n ≥ 1` a symmetric monoidal
`(∞, n)`-category is fully dualizable exactly when all its objects are, and its morphisms of every
dimension below `n` have adjoints. -/
theorem isFullyDualizableCategory_iff (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) :
    IsFullyDualizableCategory A ↔ IsSymmetricMonoidalComplete A ∧ (∀ x, IsFullyDualizable A x) ∧
      HasAdjoints (A.obj (1 : ℕ)) := by
  rw [HigherFusion.isFullyDualizableCategory_iff_complete_and_hasDuals A n.succ_pos]
  refine and_congr_right fun hA => ?_
  have he := isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 (1 : ℕ))
  refine ⟨fun hd => ⟨fun x => ⟨A, 𝟙 A, x, hA.1, hd, (he _ _).2 rfl⟩, hd.2⟩,
    fun hd => ⟨fun f => ?_, hd.2⟩⟩
  obtain ⟨x, rfl⟩ := deloopingArrow_surjective A f
  obtain ⟨D, F, d, hD, hd', hx⟩ := hd.1 x
  have hc : IsCompleteSegalSpace (((deloopingSpace A).cells 1) _⦋1⦌) :=
    CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (by omega)
      (CobordismGeneral.DualPart.satisfiesCSS_deloopingSpace_succ (i := 0)
        fun m => (hA.2 m).2.2 0) _
  let θ := (toZero fun i : Fin (n + 1) => (cellIndexFunctor 1 (n + 2)).obj (⦋1⦌, ⦋0⦌) i.succ).op
  have key : SSet.π₀.mk ((((Bridge.cellsMap 1 ((deloopingSpaceFunctor (n + 1)).map F)).app
      (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (deloopingArrow D d)) =
        SSet.π₀.mk (deloopingArrow A x) :=
    (congrArg (fun φ => SSet.π₀.mk (φ.app (op ⦋0⦌) d)) ((F.app (1 : ℕ)).naturality θ)).trans
      (CobordismGeneral.Algebras.π₀_mk_map_eq ((A.obj (1 : ℕ)).map θ) ((he _ _).1 hx))
  exact ⟨CobordismGeneral.Algebras.exists_isAdjointPair_left_of_π₀_eq _ hc key (hd'.1 _).1,
    CobordismGeneral.Algebras.exists_isAdjointPair_right_of_π₀_eq _ hc key (hd'.1 _).2⟩

end SharedLemmasB
