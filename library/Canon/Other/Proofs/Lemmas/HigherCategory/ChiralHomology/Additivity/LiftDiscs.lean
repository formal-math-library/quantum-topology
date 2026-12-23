import Canon.Other.Proofs.HigherCategory.FactorizationHomology.Algebra
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.AlignedDiscs
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.PartialGrid
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Sigma.Order

/-!
# Discs and inert lifts over a partial grid

A map of pointed sets from `m` to the occupied cells of a partial grid `Y` names a disc of `Y` for
each of its active points. Aligned discs in these are compared with the inert lifts: partial grids
over `Y` with an inert map of pointed sets from `m`.

## Main definitions

* `Canon.PartialGrid.LiftDiscs`, the aligned discs over all maps of pointed sets
* `Canon.PartialGrid.InertLift`, the partial grids over `Y` with an inert map from `m`
-/

open CategoryTheory

namespace Canon.PartialGrid

variable {n : ℕ} {m : SegalGamma} (Y : PartialGrid n) (α : m ⟶ Y.size)

/-- The points with a target. -/
def activePoints : Finset (Fin m.card) :=
  Finset.univ.filter fun i ↦ α.toFun i ≠ none

/-- The number of points with a target. -/
abbrev activeCard : ℕ :=
  (activePoints Y α).card

/-- The `s`-th point with a target. -/
def active (s : Fin (activeCard Y α)) : Fin m.card :=
  (activePoints Y α).orderEmbOfFin rfl s

theorem active_injective : Function.Injective (active Y α) :=
  ((activePoints Y α).orderEmbOfFin rfl).injective

theorem toFun_active_ne_none (s : Fin (activeCard Y α)) : α.toFun (active Y α s) ≠ none :=
  (Finset.mem_filter.1 ((activePoints Y α).orderEmbOfFin_mem rfl s)).2

theorem exists_active {i : Fin m.card} (h : α.toFun i ≠ none) : ∃ s, active Y α s = i := by
  have hi : i ∈ activePoints Y α := Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩
  rw [← Finset.mem_coe, ← (activePoints Y α).range_orderEmbOfFin rfl] at hi
  exact hi

/-- The disc of `Y` to which the `s`-th point with a target goes. -/
def target (s : Fin (activeCard Y α)) : Fin Y.size.card :=
  (α.toFun (active Y α s)).get (Option.ne_none_iff_isSome.1 (toFun_active_ne_none Y α s))

theorem toFun_active (s : Fin (activeCard Y α)) :
    α.toFun (active Y α s) = some (target Y α s) :=
  (Option.some_get _).symm

/-- The centres of the discs to which the points go. -/
noncomputable def targetCentres (s : Fin (activeCard Y α)) : EuclideanSpace ℝ (Fin n) :=
  Y.centre (target Y α s)

/-- Along each axis the discs to which the points go are aligned. -/
theorem targetCentres_apply_eq_or (s s' : Fin (activeCard Y α)) (i : Fin n) :
    targetCentres Y α s i = targetCentres Y α s' i ∨
      2 * Y.radius ≤ |targetCentres Y α s i - targetCentres Y α s' i| := by
  show Y.coord i _ = Y.coord i _ ∨ 2 * Y.radius ≤ |Y.coord i _ - Y.coord i _|
  rcases lt_trichotomy (finPiFinEquiv.symm (Y.cell (target Y α s)) i)
    (finPiFinEquiv.symm (Y.cell (target Y α s')) i) with h | h | h
  · refine .inr (le_trans (by linarith [Y.spaced i _ _ h]) (neg_le_abs _))
  · exact .inl (congrArg (Y.coord i) h)
  · exact .inr (le_trans (by linarith [Y.spaced i _ _ h]) (le_abs_self _))

/-- The aligned discs in the discs to which the points go. -/
abbrev DiscsOver : Type :=
  AlignedDiscs (targetCentres Y α) Y.radius

variable (m)

/-- The aligned discs over the maps of pointed sets, disjointly. -/
abbrev LiftDiscs : Type :=
  Σ β : m ⟶ Y.size, DiscsOver Y β

/-- The arrows from `m` into grids over `Y` whose maps are inert. -/
def isInertLift : ObjectProperty (StructuredArrow m (Over.forget Y ⋙ occupied n)) :=
  fun w ↦ SegalGamma.IsInert w.hom

/-- The partial grids over `Y` with an inert map from `m`. -/
abbrev InertLift : Type :=
  (isInertLift m Y).FullSubcategory

end Canon.PartialGrid
