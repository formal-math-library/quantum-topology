/-
The cut times of an edge-transverse closed curve.
-/
import Canon.Lemmas.Surface.NormalCurve
import Canon.Lemmas.Skein.Cut.Segments
import Canon.Lemmas.Skein.Punctured.Equispaced
import Canon.Lemmas.Surface.IdealRealization.BoundaryComponents

/-!
# The cut times of an edge-transverse closed curve

A closed curve of a triangulated surface which crosses the edges transversally lies on an edge
at finitely many parameters of a period: the edges are finitely many closed sets, and a
transversal crossing is isolated.  So the parameters at which it lies on an edge are the values
of a strictly increasing sequence, indexed by the integers, which advances by one period every
`m` steps.

## Main statement

* `Surface.IdealTriangulation.IsEdgeTransverse.exists_strictMono_times`
-/

open scoped Manifold ContDiff
open Set

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {F E : Type*}
  {lam : IdealTriangulation S F E}

/-- A continuous curve which crosses the edges of an ideal triangulation transversally lies on
an edge at finitely many parameters of `[0, 1]`. -/
theorem IsEdgeTransverse.finite_setOf_mem_edgeSet {γ : ℝ → S} (hγ : Continuous γ)
    (ht : lam.IsEdgeTransverse γ) :
    {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ ∃ e, γ s ∈ lam.edgeSet e}.Finite := by
  have : Finite E := lam.finite_edges
  refine (Set.finite_iUnion fun e : E => Skein.finite_setOf_mem_of_isTransverseAtB
    (lam.isClosed_edgeSet e) hγ.continuousOn fun τ _ hτ => ht τ e hτ).subset ?_
  rintro s ⟨hs, e, he⟩
  exact mem_iUnion.2 ⟨e, hs, he⟩

/-- The parameters at which an edge-transverse closed curve which meets an edge lies on an edge
are the values of a strictly increasing sequence `t`, indexed by the integers, with `m` terms in
each period: `t (j + m) = t j + 1`. -/
theorem IsEdgeTransverse.exists_strictMono_times {γ : ℝ → S} (hγ : Continuous γ)
    (hp : Function.Periodic γ 1) (ht : lam.IsEdgeTransverse γ)
    (hm : ∃ s e, γ s ∈ lam.edgeSet e) :
    ∃ (m : ℕ) (t : ℤ → ℝ), 0 < m ∧ StrictMono t ∧ (∀ j, t (j + m) = t j + 1) ∧
      ∀ s, (∃ e, γ s ∈ lam.edgeSet e) ↔ s ∈ range t := by
  have hfin : {s : ℝ | s ∈ Ico (0 : ℝ) 1 ∧ ∃ e, γ s ∈ lam.edgeSet e}.Finite :=
    (ht.finite_setOf_mem_edgeSet hγ).subset fun s hs => ⟨Ico_subset_Icc_self hs.1, hs.2⟩
  obtain ⟨hpos, t, hmono, hadd, hiff⟩ := Skein.Punctured.exists_strictMono_forall_add_eq
    (P := fun s => ∃ e, γ s ∈ lam.edgeSet e) (fun s => by rw [hp s]) hfin hm
  refine ⟨_, t, hpos, hmono, hadd, fun s => (hiff s).trans ?_⟩
  exact ⟨fun ⟨k, hk⟩ => ⟨k, hk.symm⟩, fun ⟨k, hk⟩ => ⟨k, hk.symm⟩⟩

end IdealTriangulation

end Surface
