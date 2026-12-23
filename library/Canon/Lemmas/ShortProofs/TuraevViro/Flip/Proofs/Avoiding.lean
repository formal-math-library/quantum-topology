/-
A triangulated cobordism in which the moves of the target can be layered.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Composition.Proofs.ClassMap

/-!
# Triangulated cobordisms that avoid new simplices of the target

A bistellar move of the target is realised on a triangulated cobordism in which the new simplex
spans none already.  Over a source without chords every cobordism has such a triangulation, for
all moves at once.

## Main results

* `notMem_faces_of_isEndFull`: full ends add no simplex on the vertices of the target.
* `exists_avoiding`: a triangulation with no simplex on the target other than its own.
-/

open Set Function BordismB TuraevViro
open TuraevViro.SurfaceTriangulation (map_pos exists_pos_of_map_pos)

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {N : ClosedOrientedManifold 1} {reversed : Bool} {ι : Type} {p : ι → N.carrier}
  {S S' : BordismB (ClosedOrientedManifold.empty 1) N} {W : TwoBordism S S'}
  {T : SurfaceTriangulation reversed S p} {T' : SurfaceTriangulation reversed S' p}

open Classical in
/-- **With full ends and no chord in the source, only simplices of the target span simplices on
its vertices.** -/
theorem notMem_faces_of_isEndFull {K : CobordismTriangulation W T T'} (hK : IsEndFull K)
    (hT : T.IsChordFree) {A : Finset (Fin T'.triangulation.numVertices)}
    (hA : A ∉ T'.triangulation.faces) (hne : A.Nonempty) :
    A.image K.relative.target ∉ K.triangulation.faces := by
  intro h
  rcases hK _ h (fun v hv => Or.inr ((Finset.mem_image.1 hv).imp fun _ ha => ha.2)) with
    ⟨t, ht, he⟩ | ⟨t, ht, he⟩
  · -- the simplex of the source lies on the circles, so in a simplex of the target there
    have hv : ∀ x ∈ t, T.OnCircles {x} := fun x hx => by
      obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (he ▸ Finset.mem_image_of_mem _ hx :
        K.relative.source x ∈ A.image K.relative.target)
      obtain ⟨y, hy, -⟩ := K.exists_circlePoint_of_map_eq
        (vertex_mem_stdRealization T.triangulation x)
        (vertex_mem_stdRealization T'.triangulation a)
        (by rw [stdSimplex.map_vertex, stdSimplex.map_vertex, ha])
      exact ⟨_, y, hy, fun w hw => by simp [Finset.mem_singleton.1 hw]⟩
    obtain ⟨x, y, hxy, hpos⟩ := hT t ht hv
    obtain ⟨x', hx'⟩ := T'.exists_isCirclePoint y
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx'.1
    refine hA (T'.triangulation.down_closed s hs A (fun a ha => ?_) hne)
    obtain ⟨v, hv', hva⟩ := Finset.mem_image.1 (he.ge (Finset.mem_image_of_mem _ ha))
    have hpv := map_pos K.relative.source x (hpos v hv')
    rw [K.map_eq_of_isCirclePoint hxy hx', hva] at hpv
    obtain ⟨w, hw, hwpos⟩ := exists_pos_of_map_pos _ x' hpv
    rw [← K.relative.target_strictMono.injective hw]
    exact by_contra fun hws => hwpos.ne' (hxs.2 w hws)
  · exact hA (Finset.image_injective K.relative.target_strictMono.injective he ▸ ht)

open Classical in
/-- **A triangulation avoiding the new simplices of all moves of the target.** -/
theorem exists_avoiding (K : CobordismTriangulation W T T') (hT : T.IsChordFree) :
    ∃ K' : CobordismTriangulation W T T', ∀ A : Finset (Fin T'.triangulation.numVertices),
      A.Nonempty → A ∉ T'.triangulation.faces →
        A.image K'.relative.target ∉ K'.triangulation.faces := by
  obtain ⟨K', hK'⟩ := exists_isEndFull K
  exact ⟨K', fun A hne hA => notMem_faces_of_isEndFull hK' hT hA hne⟩

end ShortProofs.TuraevViroExtended
