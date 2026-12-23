/-
Functions on cylinders over manifolds of dimension zero.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.CutConditions
import Canon.Lemmas.StatementNotions.PLFields.Functions
import Canon.Lemmas.StatementNotions.PLManifold.CubeManifold

/-!
# Functions on cylinders over manifolds of dimension zero

## Main definitions

* `PLBlob.ZeroDim.value Y b`: the constant functions, as boundary values.

## Main results

* `PLBlob.ZeroDim.bd_mem_iff`: the boundary conditions of a function on a cylinder.
-/

open Set

noncomputable section

namespace PLBlob.ZeroDim

variable (Y : Manifold 0) (J : OneBall)

instance : IsEmpty Y.bdry := ⟨fun y => y.2.elim fun _ h => h.1⟩

instance : IsEmpty (Y.bdry.cylinder J) := ⟨fun q => isEmptyElim (Y.bdry.cylinderProj J q)⟩

/-- The field on the empty boundary. -/
def empty : (functions 1 Bool).Field Y.bdry := ⟨isEmptyElim, Nat.zero_le _⟩

/-- The constant functions. -/
def value (b : Bool) : {x : (functions 1 Bool).Field Y //
    (functions 1 Bool).Restricts Y.bdryIncl x (empty Y)} :=
  ⟨⟨fun _ => b, Nat.zero_le _⟩, funext isEmptyElim⟩

variable {Y J}

theorem bd_mem_iff {u : (functions 1 Bool).Field (Y.cylinder J)} {b a : Bool} :
    (functions 1 Bool).bd u ∈ (functions 1 Bool).boundaryConditions J (Y.cylinderStart J)
      (Y.cylinderEnd J) (Y.cylinderSide J) (value Y b).1 (value Y a).1 (empty Y) ↔
    (∀ y, u.1 (Y.cylinderStart J y) = b) ∧ ∀ y, u.1 (Y.cylinderEnd J y) = a := by
  rw [SystemOfFields.bd_mem_cylinder_iff]
  refine and_congr ⟨fun h y => (congrFun h y).symm, fun h => funext fun y => (h y).symm⟩ ?_
  refine ⟨fun h y => (congrFun h.1 y).symm, fun h => ⟨funext fun y => (h y).symm, ?_⟩⟩
  exact ⟨⟨isEmptyElim, le_rfl⟩, funext isEmptyElim, funext isEmptyElim⟩

end PLBlob.ZeroDim

end
