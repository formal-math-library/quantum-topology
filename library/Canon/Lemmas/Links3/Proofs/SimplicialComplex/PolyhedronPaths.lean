/-
Edge paths of simplicial complexes and complexes of chains.
-/
import Canon.Lemmas.GarsideBaxter.Polyhedron.Chains
import Canon.Lemmas.GarsideBaxter.Polyhedron.Components
import Canon.Lemmas.Links3.SimplicialComplex.OneSkeleton
import Canon.Published2.OrderComplex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Edge paths and chains

The proofs on Artin groups move from vertex to vertex of a simplicial complex through its faces.
That is a walk in the one-skeleton, except that the proofs also let a vertex of the complex be next
to itself.  They also use the complex of the finite families in a partially ordered set whose
values form a chain; it is pulled back from the order complex.

## Main results

* `Published3.Links.PolyhedronPaths.adj_iff`: adjacent vertices.
* `Published3.Links.PolyhedronPaths.reach_iff`: vertices joined by a path.
* `Published3.Links.PolyhedronPaths.mem_chainComplex_iff`, `chainComplex_id`: the complex of chains.
-/

open GarsideBaxter.Polyhedron

namespace Published3.Links.PolyhedronPaths

open Published2.OrderComplex (orderComplex)

section Paths

open SimplicialComplex

variable {V : Type*} (K : PreAbstractSimplicialComplex V) (u v : V)

/-- **Adjacent vertices** of the proofs are adjacent in the one-skeleton or are the same vertex of
the complex. -/
theorem adj_iff : Adj K u v ↔ (∃ hu hv, (oneSkeleton K).Adj ⟨u, hu⟩ ⟨v, hv⟩) ∨
    u = v ∧ {v} ∈ K.faces := by
  constructor
  · intro h
    obtain ⟨σ, hσ, hu, hv⟩ := h
    by_cases huv : u = v
    · exact .inr ⟨huv, singleton_mem hσ hv⟩
    · exact .inl ⟨mem_vertices hσ hu, mem_vertices hσ hv, fun h => huv (congrArg Subtype.val h),
        σ, hσ, hu, hv⟩
  · rintro (⟨_, _, h⟩ | ⟨rfl, h⟩)
    · exact h.2
    · exact ⟨{u}, h, Finset.mem_singleton_self u, Finset.mem_singleton_self u⟩

/-- **Paths.** One point is reached from another through faces when the two are equal or the
one-skeleton has a walk between them. -/
theorem reach_iff :
    Reach K u v ↔ u = v ∨ ∃ hu hv, (oneSkeleton K).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  constructor
  · intro h
    induction h with
    | refl => exact .inl rfl
    | tail _ h ih =>
      rcases (adj_iff K _ _).1 h with ⟨hb, hc, h⟩ | ⟨rfl, -⟩
      · refine .inr ?_
        rcases ih with rfl | ⟨hu, _, ih⟩
        exacts [⟨hb, hc, h.reachable⟩, ⟨hu, hc, ih.trans h.reachable⟩]
      · exact ih
  · rintro (rfl | ⟨_, _, h⟩)
    · exact .refl
    · rw [SimpleGraph.reachable_iff_reflTransGen] at h
      exact h.lift Subtype.val fun _ _ h => h.2

end Paths

section Chains

variable {ι P : Type*} [PartialOrder P]

/-- **The complex of chains** of a family of points of a partially ordered set: a finite set of
indices is a face when its points form a simplex of the order complex. -/
theorem mem_chainComplex_iff [DecidableEq P] (ρ : ι → P) (s : Finset ι) :
    s ∈ (chainComplex ρ).faces ↔ s.image ρ ∈ (orderComplex P).faces := by
  refine and_congr Finset.image_nonempty.symm ⟨fun h => ?_, fun h a ha b hb => ?_⟩
  · intro x hx y hy _
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
    exact h a ha b hb
  · exact h.total (Finset.mem_image_of_mem ρ ha) (Finset.mem_image_of_mem ρ hb)

/-- The complex of chains of all points is the order complex. -/
theorem chainComplex_id :
    chainComplex (id : P → P) = (orderComplex P).toPreAbstractSimplicialComplex := by
  classical
  refine PreAbstractSimplicialComplex.ext (Set.ext fun s => ?_)
  rw [mem_chainComplex_iff, Finset.image_id]

end Chains

end Published3.Links.PolyhedronPaths
