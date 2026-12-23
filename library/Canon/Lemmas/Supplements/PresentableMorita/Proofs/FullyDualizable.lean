import Canon.CobordismLurie.DualizablePart.Proofs.AnyDimension
import Canon.Lemmas.Supplements.PresentableMorita.Basic
import Canon.StandardForms.AnySize.ConformalNets.Proofs.AdjointsAmong

/-!
# Fully dualizable algebras with points

The part with duals of a symmetric monoidal (∞,n)-category contains its fully dualizable objects.
So it contains an algebra with a point that lies in a family of cells of all dimensions each of
which has both adjoints in the family, with their units and counits.  These adjoints are to be found
among the composite algebras, before the completion.

## Main results

* `CobordismLurie.DualizablePart.mem_range_dualPartIncl_of_isFullyDualizable`
* `Supplements.PointedMorita.mem_range_dualPartIncl`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge InfinityCat CobordismLurie
open StandardForms.AnySize (HasAdjointsAmong isFullyDualizable_of_adjointsAmong
  mapCells_deloopingArrow)

noncomputable section

namespace CobordismLurie.DualizablePart

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- The part with duals contains the fully dualizable objects. -/
theorem mem_range_dualPartIncl_of_isFullyDualizable (hn : 1 ≤ n)
    (hC : IsSymmetricMonoidalComplete C) {x : (C.obj (1 : ℕ)).Obj} (h : IsFullyDualizable C x) :
    x ∈ Set.range ((((dualPartIncl C).app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌)) := by
  obtain ⟨D, i, hD, hd, -, hx⟩ := exists_universalPart hC
  obtain ⟨y, rfl⟩ := hx x h
  exact mem_range_part_of_map isPathComponentInclusion_dualPartIncl
    (isWeakEquivalence_funPostcomp_dualPartIncl hn hC hD hd) i ((1 : ℕ), op (zeroIndex n)) y

end CobordismLurie.DualizablePart

namespace Supplements

variable {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V} {n : ℕ}

/-- An algebra with a point that lies in a family of cells with adjoints among them is fully
dualizable. -/
theorem PointedMorita.mem_range_dualPartIncl (P : PointedMorita q w n)
    (hP : IsSymmetricMonoidalComplete P.source)
    {G : ∀ k, Set (SSet.π₀ ((((deloopingSpace (P.pointed ⋙ underlyingSegal (n + 1))).cells k)
      _⦋1⦌) _⦋0⦌))} (hG : HasAdjointsAmong G) (x : P.pointedFold.Obj)
    (hx : SSet.π₀.mk (deloopingArrow (P.pointed ⋙ underlyingSegal (n + 1)) x) ∈ G 1) :
    ((P.sourceCompletion.app (1 : ℕ)).app (op (zeroIndex (n + 1)))).app (op ⦋0⦌) x ∈
      Set.range ((((DualizablePart.dualPartIncl P.source).app (1 : ℕ)).app
        (op (zeroIndex (n + 1)))).app (op ⦋0⦌)) :=
  DualizablePart.mem_range_dualPartIncl_of_isFullyDualizable n.succ_pos hP
    (isFullyDualizable_of_adjointsAmong P.source hP _
      (hG.map ((deloopingSpaceFunctor (n + 1)).map P.sourceCompletion)) _
      ⟨_, hx, mapCells_deloopingArrow P.sourceCompletion x⟩)

end Supplements

end
