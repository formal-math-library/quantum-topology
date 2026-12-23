/-
The H-triangulation of a D-triangulation of a tame link.
-/
import Canon.QuantumHyperbolic.DTriangulation
import Canon.Lemmas.SpineCalculus.DTriangulation.ArcsAtPoint
import Canon.Lemmas.SpineCalculus.Derived.LinkCurves
import Canon.Lemmas.SpineCalculus.Moves.Flip.QuasiRegular

/-!
# D-triangulations as H-triangulations

In a D-triangulation the vertices of every tetrahedron are distinct, so every tetrahedron is
embedded. A tame link is a union of circles, so exactly two of its edges end at each vertex, and
the triangulation with these edges is an H-triangulation of the link.

## Main definitions

* `QuantumHyperbolic.DecoratedTriangulation.toHTriangulation`: the H-triangulation.

## Main results

* `QuantumHyperbolic.DecoratedTriangulation.ncard_linkEdges_at`: two link edges at every vertex.
-/

noncomputable section

open Set TuraevViro QuantumHyperbolic Topology
open scoped unitInterval

namespace QuantumHyperbolic.DecoratedTriangulation

open SpineCalculus

universe u

variable {W : Type u} [TopologicalSpace W] {L : Set W} {x₀ : W}
  {ρ : FundamentalGroup W x₀ →* PSL2} (T : DecoratedTriangulation W L ρ)

/-- Every tetrahedron of a D-triangulation is embedded. -/
theorem isQuasiRegular : T.tri.IsQuasiRegular :=
  isQuasiRegular_of_corner_injective T.not_ideal fun t a b h =>
    by_contra fun hab => T.corner_ne t a b hab h

/-- The link is the union of the sets of the edges of `H`. -/
theorem iUnion_edgeSet : ⋃ e ∈ T.H, T.tri.edgeSet e = L := by
  conv_rhs => rw [T.link_eq]
  refine Set.ext fun p => ⟨fun hp => ?_, fun ⟨t, a, b, hab, he, r, hr⟩ => ?_⟩
  · obtain ⟨e, he, t, s, x, rfl, hx, rfl⟩ := mem_iUnion₂.1 hp
    obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.1 s.2
    obtain ⟨s, hs2⟩ := s
    dsimp only at hs
    subst hs
    obtain ⟨r, hr⟩ := exists_segmentPoint_eq T.not_ideal hab x fun c hca hcb =>
      hx c (by simp [hca, hcb])
    exact ⟨t, a, b, hs2, he, r,
      congrArg (T.tri.tetrahedronMap t) hr⟩
  · refine mem_iUnion₂.2 ⟨_, he, t, _, segmentPoint T.not_ideal t a b r, rfl, fun c hc => ?_, hr⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    simp [segmentPoint, hc.1, hc.2]

/-- Exactly two edges of the link end at every vertex. -/
theorem ncard_linkEdges_at [T2Space W] (hL : IsTameLink L) (t : T.tri.Tet) (a : Fin 4) :
    {e ∈ T.H | cornerPoint T.isQuasiRegular t a ∈
      edgeEnds T.isQuasiRegular e}.ncard = 2 := by
  classical
  set hT := T.isQuasiRegular
  set p := cornerPoint hT t a
  obtain ⟨n, K, hdis, hun, htube⟩ := hL
  choose ν hν using htube
  let k : Fin n → Circle → W := fun i z => ν i (z, ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
  have hk : ∀ i, IsEmbedding (k i) := fun i => (hν i).1.comp (isEmbedding_prodMkLeft _)
  have hrange : ∀ i, range (k i) = K i := fun i => by
    rw [← (hν i).2.1]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, rfl, rfl⟩
    · rintro ⟨⟨z, w⟩, hw, rfl⟩
      exact ⟨z, by simp [k, show w = ⟨0, Metric.mem_closedBall_self zero_le_one⟩ from
        Subtype.ext hw]⟩
  have hp : p ∈ L := T.corner_mem t a
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hun.symm.subset hp)
  obtain ⟨z, hz⟩ := (hrange i).symm.subset hi
  let C : Set W := ⋃ j ∈ {j | j ≠ i}, K j
  have hC : IsClosed C := (Set.toFinite _).isClosed_biUnion fun j _ =>
    hrange j ▸ (isCompact_range (hk j).continuous).isClosed
  have hzC : k i z ∉ C := fun h => by
    obtain ⟨j, hj, hjz⟩ := mem_iUnion₂.1 h
    exact Set.disjoint_left.1 (hdis hj) hjz (hz ▸ hi)
  obtain ⟨c, U, θ, hc0, hcr, hU, hpU, hθ, hθc, hcθ⟩ := exists_circle_coordinate (hk i) hC z hzC
  have hsubL : L ⊆ range (k i) ∪ C := fun x hx => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hun.symm.subset hx)
    rcases eq_or_ne j i with rfl | h
    · exact Or.inl ((hrange j).symm.subset hj)
    · exact Or.inr (mem_iUnion₂.2 ⟨j, h, hj⟩)
  let ι := {e : T.tri.Edge // e ∈ T.H ∧ p ∈ edgeEnds hT e}
  have hex : ∀ e : ι, ∃ (u : T.tri.Tet) (i j : Fin 4) (hij : i ≠ j),
      T.tri.edge u ⟨{i, j}, Finset.card_pair hij⟩ = e.1 ∧ cornerPoint hT u i = p := by
    intro e
    obtain ⟨u, i, j, hij, he⟩ := exists_edgeOf_eq e.1
    have hm := e.2.2
    rw [← he, edgeEnds_edgeOf hT hij, Sym2.mem_iff] at hm
    rcases hm with h | h
    · exact ⟨u, i, j, hij, (edgeOf_eq (T := T.tri) hij).symm.trans he, h.symm⟩
    · refine ⟨u, j, i, hij.symm, ?_, h.symm⟩
      rwa [← edgeOf_eq (T := T.tri) hij.symm, edgeOf_swap]
  choose u ea eb hne hue hup using hex
  let γ : ι → C(I, W) := fun e => (edgePath T.tri T.not_ideal (u e) (ea e) (eb e)).toContinuousMap
  let F : Set W := ⋃ x ∈ {x : T.tri.Tet × Fin 4 × Fin 4 | edgeOf T.tri x.1 x.2.1 x.2.2 ∈ T.H ∧
    x.2.1 ≠ x.2.2 ∧ p ∉ range (edgePath T.tri T.not_ideal x.1 x.2.1 x.2.2)},
    range (edgePath T.tri T.not_ideal x.1 x.2.1 x.2.2)
  have hF : IsClosed F := (Set.toFinite _).isClosed_biUnion fun x _ =>
    (isCompact_range (edgePath T.tri T.not_ideal x.1 x.2.1 x.2.2).continuous).isClosed
  have hpF : p ∉ F := fun h => by
    obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.1 h
    exact hx.2.2 hpx
  have hcov : L ⊆ F ∪ ⋃ e, range (γ e) := fun x hx => by
    rw [T.link_eq] at hx
    obtain ⟨v, i, j, hij, he, hx⟩ := hx
    have hne' : i ≠ j := fun h => by simp [h] at hij
    by_cases hpr : p ∈ range (edgePath T.tri T.not_ideal v i j)
    · obtain ⟨r, hr⟩ := hpr
      have hpe : p ∈ edgeEnds hT (T.tri.edge v ⟨{i, j}, hij⟩) := by
        refine (cornerPoint_mem_edgeSet_iff hT t a _).1
          ⟨v, _, segmentPoint T.not_ideal v i j r, rfl, fun c hc => ?_, hr⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
        simp [segmentPoint, hc.1, hc.2]
      let e : ι := ⟨_, he, hpe⟩
      refine Or.inr (mem_iUnion.2 ⟨e, ?_⟩)
      obtain ⟨c', d', hcd, hh⟩ := (edgeCurves_eq_of_edge_eq T.not_ideal (hue e)).symm.subset
        ⟨i, j, rfl, rfl⟩
      obtain ⟨r', hr'⟩ := hx
      rcases eq_or_swap_of_pair_eq _ _ c' d' (hne e) hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨r', (congrFun hh r').symm.trans hr'⟩
      · exact ⟨unitInterval.symm r',
          ((edgePath_symm T.not_ideal (u e) (ea e) (eb e) r').symm.trans
            (congrFun hh r').symm).trans hr'⟩
    · exact Or.inl (mem_iUnion₂.2 ⟨(v, i, j), ⟨by rwa [edgeOf_eq hne'], hne', hpr⟩, hx⟩)
  rw [← Nat.card_coe_set_eq]
  exact card_arcs_eq_two (ι := ι) (γ := γ)
    (fun e => (edgePath T.tri T.not_ideal (u e) (ea e) (eb e)).source.trans (hup e))
    (fun e r r' h => Subtype.ext (by
      have := congrArg (fun x : TuraevViro.truncatedTetrahedron (T.tri.ideal (u e)) =>
        (x : Fin 4 → ℝ) (eb e)) (hT.2 (u e) (a₁ := segmentPoint T.not_ideal (u e) (ea e) (eb e) r)
          (a₂ := segmentPoint T.not_ideal (u e) (ea e) (eb e) r') h)
      simpa [segmentPoint, (hne e).symm] using this))
    (fun e r => by
      rw [T.link_eq]
      exact ⟨u e, ea e, eb e, _, (hue e).symm ▸ e.2.1, r, rfl⟩)
    (fun e e' r r' h0 h1 h => Subtype.ext ((hue e).symm.trans
      ((edge_eq_of_edgePath_eq T.not_ideal (hne e) (hne e') h0 h1 h).1.trans (hue e'))))
    hF hpF hcov (hc0.trans hz) (fun s => hun.subset (mem_iUnion.2 ⟨i, (hrange i).subset (hcr s)⟩))
    hU (hz ▸ hpU) (hθ.mono (inter_subset_inter_left _ hsubL))
    (fun x hx => hθc x ⟨hsubL hx.1, hx.2⟩) hcθ

/-- The H-triangulation of a D-triangulation of a tame link: the same tetrahedra and the edges of
the link. -/
def toHTriangulation [T2Space W] (hL : IsTameLink L) : HTriangulation W L where
  tri := T.tri
  quasiRegular := T.isQuasiRegular
  linkEdges := T.H
  two_edges t a x hx := by
    have hp : T.tri.tetrahedronMap t x = cornerPoint T.isQuasiRegular t a :=
      congrArg (T.tri.tetrahedronMap t) (Subtype.ext hx)
    simp only [hp, cornerPoint_mem_edgeSet_iff]
    exact T.ncard_linkEdges_at hL t a
  union_edges := T.iUnion_edgeSet

end QuantumHyperbolic.DecoratedTriangulation

end
