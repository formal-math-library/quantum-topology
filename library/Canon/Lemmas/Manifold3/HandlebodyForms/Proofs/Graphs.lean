/-
The regular neighbourhoods of connected graphs in three-space are handlebodies.
-/
import Canon.Lemmas.FurtherTheory.RegionGleam.Dimension
import Canon.Lemmas.HandleCalculus.Euler.SecondBetti
import Canon.Lemmas.Manifold3.HandlebodyForms.Proofs.GraphNeighbourhood
import Canon.Lemmas.Manifold3.HandlebodyForms.Proofs.JoinedBalls
import Canon.Lemmas.Manifold3.HandlebodyForms.Proofs.OneHandles
import Canon.Lemmas.Manifold3.HandlebodyForms.Proofs.SmoothSublevel
import Canon.Lemmas.RegularNeighbourhood.Deformation
import Canon.Lemmas.RegularNeighbourhood.Proofs.Image
import Canon.Lemmas.RegularNeighbourhood.SmoothNeighbourhood
import Canon.Lemmas.RegularNeighbourhood.SublevelManifold

/-!
# Graphs in space and handlebodies

A smooth regular neighbourhood of a connected finite graph in three-space is a handlebody, and its
genus is the first Betti number of the graph.  The edges may be polygonal or curved: the graph is
carried onto a finite simplicial complex of dimension at most one by a homeomorphism of space.

## Main results

* `Manifold3.exists_homeomorph_handlebody_of_graph`: the neighbourhoods of a straight graph.
* `Manifold3.IsSmoothRegularNeighbourhood.isSmoothHandlebody`: the smooth neighbourhoods.
-/

noncomputable section

open AlgebraicTopology Geometry Geometry.SimplicialComplex Set Topology
open ComparisonTheorems.RegularNeighbourhood
open scoped Manifold ContDiff

namespace Manifold3

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A simplex in a finite polyhedron has no more vertices than the faces of a triangulation have. -/
theorem card_le_of_convexHull_subset_space {E : Type*} [AddCommGroup E] [Module ℝ E]
    {L : SimplicialComplex ℝ E} (hL : L.faces.Finite) {n : ℕ} (hn : ∀ s ∈ L.faces, s.card ≤ n)
    {t : Finset E} (ht : AffineIndependent ℝ ((↑) : t → E)) (hne : t.Nonempty)
    (h : convexHull ℝ (t : Set E) ⊆ L.space) : t.card ≤ n := by
  classical
  have := hL.to_subtype
  obtain ⟨s, q, hq, hqs⟩ := FurtherTheory.RegionGleam.exists_affineIndependent_of_cover ht hne
    (P := fun s : L.faces => convexHull ℝ ((s : Finset E) : Set E)) fun x hx => by
      obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 (h hx)
      exact mem_iUnion.2 ⟨⟨s, hs⟩, hxs⟩
  have hcard := AffineIndependent.card_le_card_of_subset_affineSpan (k := ℝ)
    (s := Finset.univ.image q) (t := s)
    (hq.range.mono (s := (Finset.univ.image q : Finset E))
      (by rw [Finset.coe_image, Finset.coe_univ, image_univ])) fun y hy => by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      exact convexHull_subset_affineSpan _ (hqs k).2
  rw [Finset.card_image_of_injective _ hq.injective, Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard.trans (hn s s.2)

/-- **The neighbourhoods of a straight graph.**  A connected finite simplicial complex of dimension
at most one in space has a smooth regular neighbourhood which is homeomorphic to a handlebody, and
the genus is the first Betti number of the polyhedron. -/
theorem exists_homeomorph_handlebody_of_graph {L : SimplicialComplex ℝ E3} (hL : L.faces.Finite)
    (hcard : ∀ s ∈ L.faces, s.card ≤ 2) [ConnectedSpace L.space] :
    ∃ (g : ℕ) (N : Set E3), bettiNumber 1 L.space = g ∧ IsSmoothRegularNeighbourhood L.space N ∧
      Nonempty (N ≃ₜ handlebody g) := by
  obtain ⟨K, L', hK, hX, hLK, hLX, hfull⟩ := exists_full_subcomplex ⟨L, hL, rfl⟩
  have hfn : IsFullNeighbourhood K L.space := by
    rw [← hLX] at hX ⊢
    exact isFullNeighbourhood_of_full hK (subset_interior_iff_mem_nhdsSet.1 hX) hLK hfull
  have h2 : ∀ s ∈ K.faces, (s : Set E3) ⊆ L.space → s.card ≤ 2 := fun s hs hsX =>
    card_le_of_convexHull_subset_space hL hcard (K.indep hs) (K.nonempty_of_mem_faces hs)
      fun x hx => (hfn.mem_iff x (K.convexHull_subset_space hs hx)).2 fun v hv =>
        hsX (support_coord_subset hs hx hv)
  obtain ⟨b, k, H⟩ := exists_isBallsWithHandles_graph hfn h2
  obtain ⟨N, hN, F, -, -, -, hF⟩ := exists_isSmoothRegularNeighbourhood hfn hL
  let e : N ≃ₜ {x | 1 / 2 ≤ weight K L.space x} :=
    ((F 1).image N).trans (Homeomorph.setCongr hF)
  have hM : Canon.IsOrientableManifold 3 {x | 1 / 2 ≤ weight K L.space x} := by
    obtain ⟨_, -⟩ := exists_isManifold hN
    exact isOrientableManifold_of_injective
      (Canon.isTopologicalManifoldWithBoundary_of_chartedSpace.of_homeomorph e)
      Canon.isOrientableManifold_euclideanSpace continuous_subtype_val Subtype.val_injective
  have := hfn.connectedSpace
  have := hK.to_subtype
  have hV : Finite {v : E3 // {v} ∈ K.faces ∧ v ∈ L.space} :=
    .of_injective (fun v => (⟨{v.1}, v.2.1⟩ : K.faces)) fun v w h =>
      Subtype.ext (Finset.singleton_injective (congrArg Subtype.val h))
  have hE : Finite {s : Finset E3 // s ∈ K.faces ∧ s.card = 2 ∧ (s : Set E3) ⊆ L.space} :=
    .of_injective (fun s => (⟨s.1, s.2.1⟩ : K.faces)) fun s t h =>
      Subtype.ext (congrArg (fun u : K.faces => (u : Finset E3)) h)
  obtain ⟨Φ⟩ := H.nonempty_homeomorph_handlebody hM
  obtain ⟨D⟩ := hfn.nonempty_homotopyEquiv
  exact ⟨_, N, (bettiNumber_eq_of_homotopyEquiv 1 D).symm.trans
    (HandleCalculus.bettiNumber_one_of_homeomorph_handlebody Φ), hN, ⟨e.trans Φ⟩⟩

/-- **The regular neighbourhoods of a graph in space are handlebodies.**  Let a homeomorphism `h` of
space carry the connected set `Γ` onto a finite simplicial complex of dimension at most one.  Then
every smooth regular neighbourhood of `Γ` is a smooth handlebody, and its genus is the first Betti
number of `Γ`. -/
theorem IsSmoothRegularNeighbourhood.isSmoothHandlebody {Γ N : Set E3}
    (hN : IsSmoothRegularNeighbourhood Γ N) (h : E3 ≃ₜ E3) {L : SimplicialComplex ℝ E3}
    (hL : L.faces.Finite) (hcard : ∀ s ∈ L.faces, s.card ≤ 2) (hΓ : h '' Γ = L.space)
    [ConnectedSpace Γ] : ∃ g : ℕ, bettiNumber 1 Γ = g ∧ IsSmoothHandlebody g N := by
  let e : Γ ≃ₜ L.space := (h.image Γ).trans (Homeomorph.setCongr hΓ)
  have : ConnectedSpace L.space := e.surjective.connectedSpace e.continuous
  obtain ⟨g, N', hg, hN', ⟨Φ⟩⟩ := exists_homeomorph_handlebody_of_graph hL hcard
  obtain ⟨F, -, -, -, hF⟩ := hN.isotopic_image h (hΓ ▸ hN')
  let Ψ : N ≃ₜ N' := (h.image N).trans (((F 1).image _).trans (Homeomorph.setCongr hF))
  refine ⟨g, (bettiNumber_eq_of_homotopyEquiv 1 e.toHomotopyEquiv).trans hg, ?_⟩
  obtain ⟨-, hc, ρ, ε, hε, hρ, -, hρΓ, rfl, hreg⟩ := hN
  exact isSmoothHandlebody_sublevel hρ hc
    (fun x hx => hreg x hx.le fun hxΓ => hε.ne' (hx.symm.trans ((hρΓ x).2 hxΓ))) (Ψ.trans Φ)

end Manifold3
