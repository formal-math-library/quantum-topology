/-
Edges on the circles are sides of the disc of a spine.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.RelativeFields.Circles
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.CutSphere
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.PairEdges
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.Proofs.Labelled

/-!
# Circles in a spine

A spine of a sphere contains the edges on the circles.  So a triangulation with the points of the
sides of the disc of a spine has those of the edges on the circles.

## Main results

* `edge_mem_of_onCircles`: the edges.
* `samePoints_circles`: the points.
-/

open Set Function TuraevViro BordismB TriangulationB AbstractSimplicialComplex
open PreAbstractSimplicialComplex

noncomputable section

namespace ShortProofs.TuraevViroExtended

open DiscMoves

variable {N : ClosedOrientedManifold 1} {reversed : Bool} {ι : Type} {p : ι → N.carrier}
  {S : BordismB (ClosedOrientedManifold.empty 1) N} {T T' : SurfaceTriangulation reversed S p}
  {Γ : Set T.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge}

/-- A spine of a sphere contains the edges on the circles. -/
theorem edge_mem_of_onCircles (hs : IsSphereSpine T.closure.toMap (range Sum.inl) Γ)
    {d : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
    (hd : T.OnCircles {d.1.1, d.1.2}) : d.edge ∈ Γ := by
  obtain ⟨j, d', hj, hsub⟩ := exists_discDart_of_onCircles d.2.2 hd
  have hd' : d'.edge ∈ Γ := by
    by_contra he
    obtain ⟨t, ht⟩ := hs.face_mem d' he
    exact Sum.inl_ne_inr (ht.trans hj)
  have e : d.edge = d'.edge := by
    refine (Dart.edge_eq_iff d d').2 ?_
    have e' : ({d.1.1, d.1.2} : Set (Fin T.triangulation.numVertices)) = {d'.1.1, d'.1.2} := by
      have := Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_pair d.2.1, Finset.card_pair d'.2.1])
      simpa using Finset.coe_inj.2 this
    rcases Set.pair_eq_pair_iff.1 e' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    exacts [Or.inl (Subtype.ext (Prod.ext h₁.symm h₂.symm)),
      Or.inr (Subtype.ext (Prod.ext h₂.symm h₁.symm))]
  exact e ▸ hd'

variable {V : Type*} [LinearOrder V] {ρ : Fin T.triangulation.numVertices → V}
  {ρ' : Fin T'.triangulation.numVertices → V} {U : Type*}
  {π : U → Fin T.triangulation.numVertices} {w : List U}

open Classical in
/-- **The points of the edges on the circles are kept** with those of the sides of the disc. -/
theorem samePoints_circles (hs : IsSphereSpine T.closure.toMap (range Sum.inl) Γ)
    (hpairs : pairEdges T.triangulation.complex.toPreAbstractSimplicialComplex
      (sides (w.map π)) = Γ)
    (hsame : SamePoints T.triangulation T'.triangulation ρ ρ'
      {y | ∃ s ∈ sides (w.map (ρ ∘ π)), y = {s.1, s.2}}) :
    SamePoints T.triangulation T'.triangulation ρ ρ'
      {e | ∃ i j, i ≠ j ∧ T.OnCircles {i, j} ∧ e = {ρ i, ρ j}} := by
  intro i j i' j' hi hj ⟨a, b, hne, hab, e⟩ z hz hz'
  obtain ⟨x, y, ⟨hx, hxy⟩, hpos⟩ := id hab
  obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hx
  have hface : {a, b} ∈ T.triangulation.faces := T.triangulation.down_closed t ht _
    (fun u hu => by_contra fun e => (hpos u hu).ne' (hxt.2 u e)) (Finset.insert_nonempty _ _)
  let d : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart := ⟨(a, b), hne, hface⟩
  have hd := edge_mem_of_onCircles hs (d := d) hab
  rw [← hpairs, edge_mem_pairEdges, sides_map, List.mem_map, List.mem_map] at hd
  refine hsame i j i' j' hi hj ?_ z hz hz'
  rw [e]
  rcases hd with ⟨s, hs', e'⟩ | ⟨s, hs', e'⟩ <;>
    simp only [d, Prod.swap, Prod.mk.injEq] at e'
  · refine ⟨(ρ (π s.1), ρ (π s.2)), ?_, by rw [e'.1, e'.2]⟩
    rw [sides_map, List.mem_map]
    exact ⟨s, hs', rfl⟩
  · refine ⟨(ρ (π s.1), ρ (π s.2)), ?_, by rw [e'.1, e'.2, Finset.pair_comm]⟩
    rw [sides_map, List.mem_map]
    exact ⟨s, hs', rfl⟩

end ShortProofs.TuraevViroExtended

end
