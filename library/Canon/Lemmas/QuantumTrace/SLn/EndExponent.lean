/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.SLn.FaceTorus
import Canon.Lemmas.QuantumTrace.SLn.InteriorEdges
import Canon.Lemmas.QuantumTrace.SLn.SideExponent
import Canon.Lemmas.Skein.Cut.GluingMaps
import Canon.Lemmas.Skein.SLnCut.EndDirection

/-!
# The exponents on the edges of a value of a web

The value of a web in the torus of the faces is homogeneous when all its monomials agree at glued
small vertices and have at each small vertex of a boundary edge the exponent that the ends of the
web over this edge prescribe.  This property passes through a cut: the two ends over a crossing
have the same state and opposite directions, so the exponents on the two sides of the cut agree,
and over the other boundary edges the ends of a lift are those of the web.

## Main definitions

* `SLnTriangle.IsEndExponent`, `SLnTriangle.IsHomogeneous`.

## Main statements

* `SLnTriangle.isEndExponent_of_mem_lifts`: homogeneity passes through a cut.
-/

open scoped Manifold ContDiff
open Set Surface

universe u v w

noncomputable section

namespace SLnTriangle

variable {n : ℕ} {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F : Type v} {E : Type w} (lam : IdealTriangulation S F E) {nE : ℕ}
  (e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (s : Fin nE → Bool → Fin n)

open Classical in
/-- The exponent that the ends over the edge of the side `k` of the face `f` prescribe at the
small vertex `b` of this side. -/
def endSum (f : F) (k : Fin 3) (b : SmallVertex n) : ℤ :=
  ∑ x ∈ Finset.univ.filter
      (fun x : Fin nE × Bool => (Skein.endFrame e x).proj.1 ∈ lam.edgeSet (lam.side f k)),
    sideExponent n (s x.1 x.2) (bif x.2 then (b.1 k : ℕ) else (b.1 (k + 1) : ℕ))

/-- The exponent `x` of the faces agrees at glued small vertices and is on every boundary edge
the one prescribed by the ends. -/
def IsEndExponent (x : F × SmallVertex n → ℤ) : Prop :=
  IsGlueInvariant lam x ∧ ∀ (f : F) (k : Fin 3) (b : SmallVertex n),
    lam.IsBoundaryEdge (lam.side f k) → (b.1 (k + 2) : ℕ) = 0 → x (f, b) = endSum lam e s f k b

/-- A homomorphism into the torus of the faces is homogeneous when the values of the webs
transverse to the interior edges have only the exponents prescribed by the ends. -/
def IsHomogeneous [Fintype F] {o : Manifold.Orientation (𝓡∂ 2) S} {R : Type*} [CommRing R]
    (w : Rˣ) (Φ : Skein.StatedSLnSkein n o R (w ^ n) →ₐ[R]
      Skein.QuantumTorus R w (faceForm n F)) : Prop :=
  ∀ W : Skein.FramedWeb (𝓡∂ 2) S n, W.IsTransverse lam.interiorEdgeSet →
    ∀ (nC nE : ℕ) (c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
      (e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
      (s : Fin nE → Bool → Fin n), Skein.IsWebParam n c e → W.frames = Skein.webFrames c e →
      W.vertices = Skein.webVertices e → W.states = Skein.webStates e s →
      Φ (Skein.StatedSLnSkein.mk o R (w ^ n) W) ∈ Submodule.span R
        (Skein.QuantumTorus.e w (faceForm n F) '' {x | IsEndExponent lam e s x})

variable {S₁ : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] {E₁ : Type w} {lam₁ : IdealTriangulation S₁ F E₁} {lam}
  {e} {s} {nC nC₁ nE₁ : ℕ}
  {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {c₁ : Fin nC₁ → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S₁ × ℝ)}
  {e₁ : Fin nE₁ → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S₁ × ℝ)}
  {s₁ : Fin nE₁ → Bool → Fin n}

/-- **Homogeneity passes through a cut.**  An exponent prescribed by the ends of a lift is
prescribed by the ends of the web. -/
theorem isEndExponent_of_mem_lifts (G : IdealTriangulation.SelfGluing lam₁ lam)
    (hid : G.faceMap = id) (hj : Skein.IsCutMap G.map (lam.edgeSet (G.edgeMap G.edge₁)))
    {W : Skein.FramedWeb (𝓡∂ 2) S n} (hW : W.IsTransverse (lam.edgeSet (G.edgeMap G.edge₁)))
    {U : Skein.FramedWeb (𝓡∂ 2) S₁ n} (hU : U ∈ W.lifts G.map) (hp : Skein.IsWebParam n c e)
    (hf : W.frames = Skein.webFrames c e) (hs : W.states = Skein.webStates e s)
    (hp₁ : Skein.IsWebParam n c₁ e₁) (hf₁ : U.frames = Skein.webFrames c₁ e₁)
    (hs₁ : U.states = Skein.webStates e₁ s₁) {x : F × SmallVertex n → ℤ}
    (hx : IsEndExponent lam₁ e₁ s₁ x) : IsEndExponent lam e s x := by
  have := lam.t2Space
  have hside : ∀ f k, lam.side f k = G.edgeMap (lam₁.side f k) := fun f k => by
    simpa [hid] using G.side_faceMap f k
  have hopp : ∀ {f g : F} {k l : Fin 3} {b d : SmallVertex n}, lam₁.side f k = G.edge₁ →
      lam₁.side g l = G.edge₂ → (b.1 (k + 2) : ℕ) = 0 → (d.1 (l + 2) : ℕ) = 0 →
      (d.1 l : ℕ) = b.1 (k + 1) → x (f, b) = x (g, d) := by
    intro f g k l b d hfk hgl hb hd hdb
    rw [hx.2 f k b (hfk ▸ G.isBoundaryEdge₁) hb, hx.2 g l d (hgl ▸ G.isBoundaryEdge₂) hd]
    unfold endSum
    rw [hfk, hgl]
    have hd1 : (d.1 (l + 1) : ℕ) = b.1 k := by
      have h1 := coord_sum k b
      have h2 := coord_sum l d
      omega
    refine (hj.sum_ends_eq hW hU hp₁ hf₁ hs₁ (lam₁.edgeSet_disjoint G.edge_ne)
      (G.image_edgeSet _) (by rw [G.image_edgeSet, ← G.edgeMap_edge₁]) ?_ ?_
      (fun st dir => sideExponent n st (bif dir then (b.1 k : ℕ) else (b.1 (k + 1) : ℕ)))).trans
      (Finset.sum_congr rfl fun y _ => ?_)
    · exact fun p hp' q hq h => (G.eq_or_mem_of_map_eq h).resolve_right fun h' => h'.elim
        (fun h' => Set.disjoint_left.1 (lam₁.edgeSet_disjoint G.edge_ne) hq h'.2)
        fun h' => Set.disjoint_left.1 (lam₁.edgeSet_disjoint G.edge_ne) hp' h'.1
    · exact fun p hp' q hq h => (G.eq_or_mem_of_map_eq h).resolve_right fun h' => h'.elim
        (fun h' => Set.disjoint_left.1 (lam₁.edgeSet_disjoint G.edge_ne) h'.1 hp')
        fun h' => Set.disjoint_left.1 (lam₁.edgeSet_disjoint G.edge_ne) h'.2 hq
    · cases y.2 <;> simp [hdb, hd1]
  refine ⟨fun f g k l b d hne hs' hb hd hdb => ?_, fun f k b hbd hb => ?_⟩
  · rw [hside, hside, G.edgeMap_eq_iff] at hs'
    rcases hs' with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact hx.1 f g k l b d hne h hb hd hdb
    · exact hopp h h' hb hd hdb
    · have h1 := coord_sum k b
      have h2 := coord_sum l d
      exact (hopp h' h hd hb (by omega)).symm
  · rw [hside, G.isBoundaryEdge_edgeMap_iff] at hbd
    rw [hx.2 f k b hbd.1 hb]
    unfold endSum
    rw [hside f k]
    exact hj.sum_ends_boundary_eq hp hf hs hU hp₁ hf₁ hs₁ (G.image_edgeSet _)
      (fun z hz => by
        rw [lam.boundary_eq_iUnion_edgeSet]
        exact mem_iUnion₂.2 ⟨_, (G.isBoundaryEdge_edgeMap_iff _).2 hbd, hz⟩)
      (fun st dir => sideExponent n st (bif dir then (b.1 k : ℕ) else (b.1 (k + 1) : ℕ)))

end SLnTriangle
