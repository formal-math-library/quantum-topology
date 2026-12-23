/-
Bases of the cellular chains of a triangulated space.
-/
import Canon.Lemmas.CWComplex.CellularComparison
import Canon.Lemmas.Triangulation.CellBarycentre
import Canon.Lemmas.Triangulation.HomologyVanishing
import Canon.Lemmas.Triangulation.Realization
import Canon.Lemmas.Triangulation.SimplicialBasis

/-!
# The cellular chains of a triangulated space

* `TriangulationB.exists_bases_cellularChainComplexB_d`: bases indexed by the simplices in which
  the cellular differential is the simplicial boundary.
-/

open CategoryTheory Set Topology Topology.RelCWComplex AlgebraicTopology

universe v

namespace TriangulationB

variable (R : Type v) [CommRing R] {X : Type} [TopologicalSpace X] [T2Space X]

/-- The cellular chain complex of a triangulated space has bases indexed by the simplices, one
in each degree, in which the differential is the simplicial boundary. -/
theorem exists_bases_cellularChainComplexB_d (T : TriangulationB X) :
    letI := T.cwComplex
    ∃ b : ∀ n, Module.Basis (T.Simplex n) R
        ((cellularChainComplexB R (id : X → X) (univ : Set X)).X n),
      ∀ (n : ℕ) (q : T.Simplex (n + 1)),
        ((cellularChainComplexB R (id : X → X) (univ : Set X)).d (n + 1) n).hom (b (n + 1) q) =
          ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • b n (q.face i) := by
  let _ := T.cwComplex
  choose c h using fun n => exists_basis_cellularChainComplex_id R (univ : Set X) n
  have hb : ∀ (n : ℕ) (s : T.Simplex n), (c n).reindex Equiv.ulift s =
      cellClass R (id : X → X) (univ : Set X) n (ballLift s.toSingular) := fun n s => by
    rw [Module.Basis.reindex_apply]
    exact h n _ _ fun x => (s.cellFun_coe x).symm
  refine ⟨fun n => (c n).reindex Equiv.ulift, fun n q => ?_⟩
  rw [hb, T.cellularChainComplexB_d_cellClass_ballLift R (id : X → X) q q.toSingular
    fun _ => rfl]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hb]
  have hface : q.toSingular.comp (stdFace i) = (q.face i).toSingular :=
    ContinuousMap.ext fun x => q.toSingular_stdFace i x
  rw [hface]

end TriangulationB
