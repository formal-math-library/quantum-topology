import Canon.Other.Proofs.Lemmas.Manifold.DiscPattern.Acyclic
import Mathlib.Data.Set.Card

/-!
# A spanning disc in general position gives an acyclic pattern

## Main results

* `Canon.DiscPattern.exists_pattern`: a generic spanning disc whose parts outside a placed complex
  reach its rim gives an acyclic pattern with as many points on a set of edges as the disc meets
  it in.
-/

noncomputable section

namespace Canon.DiscPattern

open Finset TriangleSurface TetraComplex

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {x : V → E} [DecidableEq E]
  {T : Finset (Finset E)}

/-- A spanning disc in general position to a placed complex, each of whose points outside is
joined outside to the rim, gives an acyclic pattern. On any set of edges it has as many points as
the disc has there. -/
theorem exists_pattern (hK : K.IsEmbeddedAt x) {n : ℕ} {q : ℕ → E}
    (h : PLDisc.IsSpanningDisc T id n q) (hq : Polygon.IsEmbedded n q) (hgen : IsGeneric K x T)
    (hr : ReachesRim K x T) :
    ∃ P : K.Pattern, P.IsAcyclic ∧ ∀ m ⊆ K.edges, P.countOn m =
      (support T ∩ ⋃ e ∈ m, convexHull ℝ (x '' (e : Set V))).ncard := by
  classical
  obtain ⟨T', hT⟩ := exists_isCutDisc hK h hq hgen
  refine ⟨hT.pattern, hT.isAcyclic_pattern hr, fun m hm => ?_⟩
  rw [hT.countOn_pattern hm, ← Set.ncard_coe_finset]
  congr 1
  ext v
  simp only [coe_filter, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
  refine ⟨fun ⟨hv, hve⟩ => ⟨hT.vertices_subset_support (mem_coe.2 hv), hve⟩,
    fun ⟨hv, e, he, hve⟩ => ⟨?_, e, he, hve⟩⟩
  obtain ⟨s, hs, hes, he2⟩ := K.mem_edges.1 (hm he)
  exact hT.mem_vertices_of_mem_edge hs hes he2 hv hve

end Canon.DiscPattern
