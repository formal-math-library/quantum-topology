/-
Handlebodies as regular neighbourhoods of graphs in three-space.
-/
import Canon.Lemmas.Manifold3.HandlebodyForms.Proofs.Graphs
import Canon.Lemmas.Manifold3.Proofs.StandardWedge
import Canon.Manifold3.WaldhausenSphere.Proofs.StandardChoices

/-!
# Handlebodies as regular neighbourhoods of graphs

The handlebody of genus `g` is a regular neighbourhood of a connected finite graph in three-space
with first Betti number `g`: of a wedge of circles in a plane, made of segments, for example.  By
`Manifold3.IsSmoothRegularNeighbourhood.isSmoothHandlebody` all such neighbourhoods are handlebodies
of this genus.

## Main results

* `Manifold3.exists_graph`: a graph for each genus.
* `Manifold3.nonempty_homeomorph_handlebody_iff_graph`: the handlebodies are the regular
  neighbourhoods of graphs.
-/

noncomputable section

open AlgebraicTopology Geometry Metric Set Topology
open scoped Manifold

namespace Manifold3

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Wedges of round circles in a plane are connected. -/
theorem IsPlanarCircleWedge.isConnected {g : ℕ} {Γ : Set E3} (hΓ : IsPlanarCircleWedge g Γ) :
    IsConnected Γ := by
  obtain ⟨p, c, hp, hc, -, rfl⟩ := hΓ
  have hcirc : ∀ i, IsPreconnected {x : E3 | x 2 = 0 ∧ dist x (c i) = dist p (c i)} := fun i => by
    have h : {x : E3 | x 2 = 0 ∧ dist x (c i) = dist p (c i)} =
        (fun y : E2 => !₂[y 0, y 1, 0]) '' sphere !₂[c i 0, c i 1] (dist p (c i)) := by
      ext x
      simp only [mem_image, mem_sphere, mem_ofPred_eq, EuclideanSpace.dist_eq x,
        EuclideanSpace.dist_eq (n := Fin 2), Fin.sum_univ_three, Fin.sum_univ_two]
      constructor
      · rintro ⟨h0, h⟩
        exact ⟨!₂[x 0, x 1], by simpa [h0, (hc i).1] using h, by ext j; fin_cases j <;> simp [h0]⟩
      · rintro ⟨y, hy, rfl⟩
        simpa [(hc i).1] using hy
    rw [h]
    exact (isPreconnected_sphere (by rw [← Module.finrank_eq_rank]; simp) _ _).image _
      (by fun_prop)
  refine ⟨⟨p, .inl rfl⟩, ?_⟩
  refine isPreconnected_of_forall p fun x hx => ?_
  rcases hx with rfl | hx
  · exact ⟨{x}, by simp, rfl, rfl, isPreconnected_singleton⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact ⟨_, (subset_iUnion _ i).trans (subset_insert _ _), ⟨hp, rfl⟩, hi, hcirc i⟩

/-- **A graph for each genus.**  In three-space there is a connected finite graph with first Betti
number `g`. -/
theorem exists_graph (g : ℕ) : ∃ L : SimplicialComplex ℝ E3, L.faces.Finite ∧
    (∀ s ∈ L.faces, s.card ≤ 2) ∧ IsConnected L.space ∧ bettiNumber 1 L.space = g := by
  obtain ⟨Γ, N, hΓ, hN⟩ := WaldhausenSphere.exists_wedge_regularNeighbourhood g
  have := isConnected_iff_connectedSpace.1 hΓ.isConnected
  -- the neighbourhood is a side of the standard splitting of the three-sphere
  obtain ⟨Φ, -⟩ := (isStandardHeegaardSplitting_iff_exists_isPlanarCircleWedge.2
    ⟨Γ, N, hΓ, hN, .refl _ _ _, image_id _, image_id _⟩
      ).isSmoothHeegaardSplitting.isSmoothHandlebody_fst.exists_homeomorph_handlebody
  obtain ⟨p, c, hp, hc, hcc, rfl⟩ := id hΓ
  obtain ⟨h, L, hL, hcard, hh⟩ := PlanarWedge.exists_graph hp hc hcc
  obtain ⟨g', hg', hN'⟩ := hN.isSmoothHandlebody h hL hcard hh
  obtain ⟨Φ', -⟩ := hN'.exists_homeomorph_handlebody
  refine ⟨L, hL, hcard, hh ▸ hΓ.isConnected.image h h.continuous.continuousOn, ?_⟩
  rw [← bettiNumber_eq_of_homotopyEquiv 1
    ((h.image _).trans (Homeomorph.setCongr hh)).toHomotopyEquiv]
  refine hg'.trans ((HandleCalculus.bettiNumber_one_of_homeomorph_handlebody Φ').symm.trans
    (HandleCalculus.bettiNumber_one_of_homeomorph_handlebody
      ((Knot.isOpenEmbedding_stereoInv.isEmbedding.homeomorphImage N).trans Φ)))

/-- **Handlebodies as neighbourhoods of graphs.**  A space is homeomorphic to the handlebody of
genus `g` exactly if it is homeomorphic to a smooth regular neighbourhood of a connected finite
graph in three-space with first Betti number `g`. -/
theorem nonempty_homeomorph_handlebody_iff_graph {X : Type*} [TopologicalSpace X] {g : ℕ} :
    Nonempty (X ≃ₜ handlebody g) ↔ ∃ (L : SimplicialComplex ℝ E3) (N : Set E3), L.faces.Finite ∧
      (∀ s ∈ L.faces, s.card ≤ 2) ∧ IsConnected L.space ∧ bettiNumber 1 L.space = g ∧
        IsSmoothRegularNeighbourhood L.space N ∧ Nonempty (X ≃ₜ N) := by
  constructor
  · rintro ⟨Φ⟩
    obtain ⟨L, hL, hcard, hc, hg⟩ := exists_graph g
    have := isConnected_iff_connectedSpace.1 hc
    obtain ⟨g', N, hg', hN, ⟨Ψ⟩⟩ := exists_homeomorph_handlebody_of_graph hL hcard
    obtain rfl : g = g' := by exact_mod_cast hg.symm.trans hg'
    exact ⟨L, N, hL, hcard, hc, hg, hN, ⟨Φ.trans Ψ.symm⟩⟩
  · rintro ⟨L, N, hL, hcard, hc, hg, hN, ⟨e⟩⟩
    have := isConnected_iff_connectedSpace.1 hc
    obtain ⟨g', hg', hN'⟩ := hN.isSmoothHandlebody (.refl _) hL hcard (image_id _)
    obtain rfl : g = g' := by exact_mod_cast hg.symm.trans hg'
    obtain ⟨Φ, -⟩ := hN'.exists_homeomorph_handlebody
    exact ⟨e.trans Φ⟩

end Manifold3
