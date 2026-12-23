/-
The code of a decomposition read as pieces in the banded list.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.PieceUnion
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.PieceSpace.Basic

/-!
# The code as pieces

An entry of a code is a component of the list with the signs and the colours, and its space is
that part of the space of the list.

## Main definitions and results

* `LowDimensionalTopology.DiscDatum.pieceOf`, `LowDimensionalTopology.DiscDatum.pieceEquiv`.
* `LowDimensionalTopology.DiscDatum.exists_pieceOf`: the entries of the code.
-/

open Set Topology
open LowDimensionalTopology.ListedGroup
open Manifold3 (tetrahedraSpace IsTetrahedronList)
open NormalSurfaces (tetraList)
open NormalSurfaces.Haken (componentList)

noncomputable section

namespace LowDimensionalTopology.DiscDatum

/-- The coded piece of a component. -/
abbrev pieceOf (D : DiscDatum) (r : List ℕ) : PieceInput :=
  (componentList (D.1.1, tetraList D.1) r, signsOn D (componentList (D.1.1, tetraList D.1) r),
    colours D)

variable {D : DiscDatum}

/-- The entries of the code are the coded pieces. -/
theorem exists_pieceOf (i : Fin (pieceLists D).length) (i' : Fin (code D).2.length)
    (hi : (i : ℕ) = i') :
    ∃ r ∈ componentStarts (D.1.1, tetraList D.1),
      (pieceLists D)[i] = componentList (D.1.1, tetraList D.1) r ∧
      (code D).2[i'] = pieceOf D r := by
  obtain ⟨r, hr, hir, -⟩ := exists_componentStart i
  refine ⟨r, hr, hir, ?_⟩
  have h : (code D).2[i'] = ((pieceLists D)[i], signsOn D (pieceLists D)[i], colours D) := by
    show (code D).2[(i' : ℕ)]'i'.2 = _
    simp [code, Fin.getElem_fin, hi]
  rw [h, hir]

variable (hP : IsTetrahedronList D.1)

/-- A piece of the space of the list is the space of the coded piece. -/
def pieceEquiv {i : Fin (pieceLists D).length} {r : List ℕ} (hr : r ∈ tetraList D.1)
    (hir : (pieceLists D)[i] = componentList (D.1.1, tetraList D.1) r) :
    pieceSet D i ≃ₜ (pieceOf D r).space where
  toFun p := ⟨p.1.1, (mem_pieceSet hir p.1).1 p.2⟩
  invFun q := ⟨⟨q.1, (tetrahedraSpace_tetraList hP).subset
      (NormalSurfaces.Haken.tetrahedraSpace_componentList_subset
        (d := (D.1.1, tetraList D.1)) hr q.2)⟩, (mem_pieceSet hir _).2 q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end LowDimensionalTopology.DiscDatum
