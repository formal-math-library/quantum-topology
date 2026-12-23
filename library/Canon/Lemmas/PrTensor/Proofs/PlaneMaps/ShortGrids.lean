import Canon.Lemmas.PrTensor.Proofs.LineReadings.ShortChains
import Canon.PrTensor.Presentation.Proofs.GridPoints.PlanePoints

/-!
# Points of planes with given cells

Every family of cells at the unit boxes of a grid is that of a point.

## Main results

* `BraidedDualizability.BrTensModel.PlanePoint.exists_spine_eq`: the point with given cells at the
  unit boxes.
-/

universe u

open CategoryTheory PrTensor

namespace BraidedDualizability.BrTensModel.PlanePoint

open TensModel

variable {k : Type u} [Field k] {a b : ℕ} {A : Plane k (Fin (a + 1)) (Fin (b + 1))}

/-- Every family of cells at the unit boxes is that of a point. -/
theorem exists_spine_eq (s : ∀ (t : Fin b) (i : Fin a), A.Cell i.castSucc i.succ
      Fin.castSucc_lt_succ.le t.castSucc t.succ Fin.castSucc_lt_succ.le) :
    ∃ e, (spine A).obj e = s := by
  choose ρ hρ using fun t => PrTensor.exists_spine_eq
    (B := A.row t.castSucc t.succ Fin.castSucc_lt_succ.le) (s t)
  let o (q : Fin (b + 1)) : Plane.Rows A := ⟨q⟩
  let S : ∀ t : Fin b, o t.castSucc ⟶ o t.succ := fun t => ⟨Fin.castSucc_lt_succ.le, ρ t⟩
  have h : (OrderFamily.spine o).obj ((OrderFamily.ofSpine o).obj S) = S :=
    Functor.congr_obj (OrderFamily.ofSpine_comp_spine o) S
  exact ⟨ofFamily ((OrderFamily.ofSpine o).obj S), funext fun t =>
    (congrArg (fun f : Plane.RowArrow (A := A) ⟨t.castSucc⟩ ⟨t.succ⟩ => (CollagePoint.spine
      (A.row t.castSucc t.succ Fin.castSucc_lt_succ.le)).obj f.point) (congrFun h t)).trans (hρ t)⟩

end BraidedDualizability.BrTensModel.PlanePoint
