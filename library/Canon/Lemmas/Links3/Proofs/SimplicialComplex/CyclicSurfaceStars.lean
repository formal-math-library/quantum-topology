/-
The open stars and the turning of the triangulated Fermat surface.
-/
import Canon.Lemmas.Links3.Proofs.SimplicialComplex.CyclicSurface
import Canon.Published3.SimplicialComplex.OpenStar

/-!
# Open stars and colours of the triangulated Fermat surface

The vertices of the triangulated Fermat surface have three colours. The open stars of the vertices
and the symmetry that turns the colours round, as the proofs describe them, are the official open
stars and the official map of a simplicial map, for the official surface.

## Main results

* `Published3.Links.CyclicSurface.star_eq_preimage`: the open stars.
* `Published3.Links.CyclicSurface.point_turn`: the turning of the colours.
-/

open Knot.CassonGordon

namespace Published3.Links.CyclicSurface

variable {N : ℕ}

/-- **The open stars agree**: a point is in the open star of a vertex exactly when its image in the
official surface is in the official open star of this vertex. -/
theorem star_eq_preimage [NeZero N] (k : Fin 3) (x : ZMod N) :
    Knot.CassonGordon.CyclicSurface.star k x =
      homeo ⁻¹' openStar (tripartiteSurface N) {(k, x)} := by
  classical
  ext p
  refine ⟨fun hp => ?_, fun ⟨s, _, hs, h⟩ =>
    ((h (k, x)).1 (hs (Finset.mem_singleton_self _))).trans_eq (homeo_apply p (k, x))⟩
  obtain ⟨⟨t, l⟩, rfl⟩ := Knot.CassonGordon.CyclicSurface.surjective_point p
  have hp' : ∀ v, (homeo (Knot.CassonGordon.CyclicSurface.point t l)).1 v =
      if v.2 = t.vertex v.1 then l.1 v.1 else 0 := homeo_apply _
  refine ⟨Finset.univ.filter fun v => 0 < if v.2 = t.vertex v.1 then l.1 v.1 else 0,
    ⟨⟨(k, x), Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩⟩, t.vertex, ?_, fun v hv => ?_⟩,
    Finset.singleton_subset_iff.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩), fun v =>
      ⟨fun hv => (Finset.mem_filter.1 hv).2.trans_eq (hp' v).symm, fun hv => ?_⟩⟩
  · rw [Triangle.sum_vertex, Triangle.level]
    cases t.2 <;> simp
  · by_contra hne
    simp [hne] at hv
  · have h0 : 0 ≤ if v.2 = t.vertex v.1 then l.1 v.1 else 0 := by
      split_ifs
      exacts [l.2.1 _, le_rfl]
    exact (hp' v).trans (le_antisymm
      (not_lt.1 fun h => hv (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)) h0)

/-- Turning the colours of the vertices round is a simplicial map of the official surface. -/
theorem isCombinatorial_turn : (tripartiteSurface N).IsCombinatorial
    (tripartiteSurface N).toPreAbstractSimplicialComplex fun v => (v.1 - 1, v.2) := by
  rintro s ⟨hs, a, ha, h⟩
  refine ⟨hs.image _, fun k => a (k + 1), ?_, fun w hw => ?_⟩
  · rwa [show ∑ k, (fun k => a (k + 1)) k = ∑ k, a k from
      Equiv.sum_comp (Equiv.addRight (1 : Fin 3)) a]
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    simpa using h v hv

/-- **Turning the colours round** is the official map of the surface that belongs to this simplicial
map. -/
theorem point_turn [NeZero N] (p : Knot.CassonGordon.CyclicSurface N) :
    point (Knot.CassonGordon.CyclicSurface.turn p) =
      Published2.SimplicialRealization.map (fun v => (v.1 - 1, v.2)) isCombinatorial_turn
        (point p) := by
  refine Subtype.ext (Convexity.StdSimplex.ext (Finsupp.ext fun w => ?_))
  have hw : (Finset.univ.filter fun v : Fin 3 × ZMod N => (v.1 - 1, v.2) = w) =
      {(w.1 + 1, w.2)} := by
    ext v
    simp [Prod.ext_iff, sub_eq_iff_eq_add]
  rw [Published2.SimplicialRealization.weights_map _ _ (Finset.subset_univ _), hw,
    Finset.sum_singleton, weights_point, weights_point]
  rfl

end Published3.Links.CyclicSurface
