import Canon.Lemmas.ThreeDIndex.Relabelling
import Canon.Published3.Triangulation.Relabelling

/-!
# Triangulations with their tetrahedra and vertices renamed

The relabelled triangulation of the proofs is the official one.

## Main results

* `Published3.Links.Relabelling.relabel_eq`
-/

open TuraevViro

namespace Published3.Links.Relabelling

/-- The two relabelled triangulations agree. -/
theorem relabel_eq {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) (e : Equiv.Perm T.Tet)
    (σ : T.Tet → Equiv.Perm (Fin 4)) : T.relabel e σ = relabelledTriangulation T e σ :=
  rfl

end Published3.Links.Relabelling
