/-
Reversing an arc system and restricting it to an open and closed part.
-/
import Canon.Lemmas.OpenClosedTFT.Boundary.ArcSystem
import Canon.Lemmas.Bordism.Components

/-!
# Parts of arc systems

An arc system may be read backwards, first points as last points; the successor is inverted and
the windows stay.  It restricts to an open and closed part which contains all end points, with
the same successor, and its windows there are the windows that lie in the part.

## Main definitions and results

* `OpenClosedTFT.mk_eq_mk_iff_of_isClopen`: components of an open and closed subset.
* `OpenClosedTFT.BoundaryArcs.reverse`, `OpenClosedTFT.BoundaryArcs.reverse_succ`.
* `OpenClosedTFT.BoundaryArcs.restrict`, `OpenClosedTFT.BoundaryArcs.restrict_succ`.
-/

open Function Set

noncomputable section

namespace OpenClosedTFT

/-- Two points of an open and closed subset are connected in it exactly when they are connected
in the whole space. -/
theorem mk_eq_mk_iff_of_isClopen {X : Type*} [TopologicalSpace X] {U : Set X} (hU : IsClopen U)
    {x y : U} :
    ConnectedComponents.mk x = ConnectedComponents.mk y ↔
      ConnectedComponents.mk (x : X) = ConnectedComponents.mk (y : X) := by
  refine ⟨fun h => congrArg (Continuous.connectedComponentsMap continuous_subtype_val) h,
    fun h => ?_⟩
  have hx : (x : X) ∈ connectedComponent (y : X) := ConnectedComponents.coe_eq_coe'.1 h
  exact ConnectedComponents.coe_eq_coe'.2
    (BordismB.ClosedOrientedManifold.mem_connectedComponent_subtype hU y.2 x.2 hx)

namespace BoundaryArcs

variable {F : Type*} [TopologicalSpace F] {I : Type*} (A : BoundaryArcs F I)

/-- An arc system read backwards. -/
def reverse : BoundaryArcs F I where
  start := A.finish
  finish := A.start
  existsUnique_start i := by simpa only [eq_comm] using A.existsUnique_finish i
  existsUnique_finish j := by simpa only [eq_comm] using A.existsUnique_start j

/-- Read backwards, the successor is inverted. -/
theorem reverse_succ : A.reverse.succ = A.succ⁻¹ := by
  ext i
  rw [succ_eq_iff]
  show ConnectedComponents.mk (A.start i) = ConnectedComponents.mk (A.finish (A.succ⁻¹ i))
  rw [A.mk_finish_eq_mk_start_succ, Equiv.Perm.inv_def, Equiv.apply_symm_apply]

/-- The restriction of an arc system to an open and closed part which contains all end points. -/
def restrict {U : Set F} (hU : IsClopen U) (hs : ∀ i, A.start i ∈ U) (hf : ∀ i, A.finish i ∈ U) :
    BoundaryArcs U I where
  start i := ⟨A.start i, hs i⟩
  finish i := ⟨A.finish i, hf i⟩
  existsUnique_start i := by simpa only [mk_eq_mk_iff_of_isClopen hU] using A.existsUnique_start i
  existsUnique_finish j := by simpa only [mk_eq_mk_iff_of_isClopen hU] using A.existsUnique_finish j

/-- The restriction has the same successor. -/
theorem restrict_succ {U : Set F} (hU : IsClopen U) (hs : ∀ i, A.start i ∈ U)
    (hf : ∀ i, A.finish i ∈ U) : (A.restrict hU hs hf).succ = A.succ := by
  ext i
  rw [succ_eq_iff, mk_eq_mk_iff_of_isClopen hU]
  exact A.mk_finish_eq_mk_start_succ i

end BoundaryArcs

end OpenClosedTFT
