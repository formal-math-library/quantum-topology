/-
The manifold with no points as a twisted link.
-/
import Canon.TopologicalTheories.Excision.Setting
import Canon.Lemmas.InstantonFloer.Webs.EmptyModel

/-!
# The empty twisted link

The manifold with no points, with empty link and empty curve.
-/

noncomputable section

namespace FarTopology.Excision.EmptyLink

open scoped Manifold ContDiff
open Set
open InstantonWeb InstantonWeb.EmptyModel

/-- The manifold with no points is compact. -/
theorem compactSpace_noPoints : CompactSpace NoPoints :=
  haveI : IsEmpty NoPoints := ⟨no_point⟩
  inferInstance

/-- The empty link in the manifold with no points. -/
abbrev emptyLink : TwistedLink where
  Y := NoPoints
  compactSpace := compactSpace_noPoints
  orientation := { toFun := fun x => (no_point x).elim, locally_const := fun x =>
      (no_point x).elim }
  link := ∅
  curve := ∅
  isSmoothLink := ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩
  isLinkLocus := ⟨isClosed_empty, fun x hx => (no_point x).elim, fun x hx => (no_point x).elim⟩

end FarTopology.Excision.EmptyLink

end
