import Canon.Lemmas.HigherFusion.GappedBoundary.PlanarStates
import Canon.Lemmas.HigherFusion.GappedBoundary.PlanarSurfaces
import Canon.Lemmas.RefinedNotions.OnceExtended.StrictLoops

/-!
# Planar surfaces without boundary in the first direction

The bounding circle and the planar surfaces have empty ends in the first direction, so they are
cells of the strict loops of the framed bordisms.

## Main definitions

* `RefinedNotions.OnceExtended.closedCircle`: the bounding circle.
* `RefinedNotions.OnceExtended.closedSurface Z`: the planar surfaces.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherBord
open AdditionalLemmas AdditionalLemmas.Discs HigherFusion

noncomputable section

namespace RefinedNotions.OnceExtended

variable {k : (Fin 2 → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}

/-- The end `i` in the first direction of a bordism. -/
abbrev bordEnd (T : ((curry ((PBordFrGamma 3 3).obj (1 : ℕ)) _⦋1⦌).obj k).obj l) (i : Fin 2) :
    ((curry ((PBordFrGamma 3 3).obj (1 : ℕ)) _⦋0⦌).obj k).obj l :=
  (((curry ((PBordFrGamma 3 3).obj (1 : ℕ))).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app k).app l
    T

/-- An end of a bordism without points in it is the empty manifold. -/
theorem hasUnitEnd_of_isEmpty
    {T : ((curry ((PBordFrGamma 3 3).obj (1 : ℕ)) _⦋1⦌).obj k).obj l} {i : Fin 2}
    (h : (bordEnd T i).1.2 = fun _ => ∅) :
    HasUnitEnd (PBordFrGamma 3 3) (1 : ℕ) T i := by
  let q := bordEnd T i
  refine ⟨⟨(q.1.1, fun β => β.elim0), ⟨0, fun β => β.elim0⟩, fun β => β.elim0⟩, ?_⟩
  refine Subtype.ext (Prod.ext rfl (Eq.trans ?_ h.symm))
  funext β
  refine Set.eq_empty_iff_forall_notMem.2 fun z hz => ?_
  obtain ⟨β', -⟩ := Set.mem_iUnion.1 hz
  exact β'.elim0

/-- Planar surfaces have empty ends in the first direction. -/
theorem bordEnd_bordism {l : ℕ} (Z : SurfaceFamily l) (i : Fin 2) :
    (bordEnd Z.bordism i).1.2 = fun _ => ∅ := by
  funext β
  obtain rfl : β = 0 := @Subsingleton.elim (Fin 1) inferInstance _ _
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro z ⟨hz, hbox⟩
  rw [Z.graph] at hz
  obtain ⟨x, u, hx, hh, -, rfl⟩ := hz
  have h₁ := SurfaceFamily.circleHeight_lt_of_mem Z.cut_one Z.isCut_zero hx hh
  have h₂ := hbox 0
  have h₃ := Z.cut_zero i x.2.2
  fin_cases i
  · have h₄ : x.2.1 0 < 1 / 4 := h₂.2.trans_eq h₃.2
    nlinarith
  · have h₄ : 3 / 4 < x.2.1 0 := h₃.1.symm.trans_lt h₂.1
    nlinarith

/-- The bounding circle, as a cell of the strict loops without steps. -/
def closedCircle : (curry ((strictLoops (PBordFrGamma 3 3)).obj (1 : ℕ)) _⦋0⦌).Obj :=
  (((strictLoops (PBordFrGamma 3 3)).obj (1 : ℕ)).map
    (toZero ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))).op).app _
      (bordLoop boundingCircle hasEmptyEnds_boundingCircle)

theorem closedCircle_val : closedCircle.1 = circle :=
  rfl

/-- Planar surfaces, as cells of the strict loops with one step. -/
def closedSurface {l : ℕ} (Z : SurfaceFamily l) :
    ((curry ((strictLoops (PBordFrGamma 3 3)).obj (1 : ℕ)) _⦋1⦌).obj (op (zeroIndex 1))) _⦋l⦌ :=
  ⟨Z.bordism, fun i => hasUnitEnd_of_isEmpty (bordEnd_bordism Z i)⟩

end RefinedNotions.OnceExtended

end
