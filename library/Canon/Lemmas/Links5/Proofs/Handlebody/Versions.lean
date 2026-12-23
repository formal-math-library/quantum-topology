/-
Handlebodies, closing functions and Kirby diagrams: how two versions differ.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Closed.Main
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Exists
import Canon.Published5.ClosingFunction

/-!
# Two versions of handlebodies, closing functions and Kirby diagrams

The existence proof of Kirby diagrams in `Canon/Other/Proofs` has notions of its own for what
`Published5.StandardDiagram` and `HandleCalculus.KirbyDiagram` say after the sources.  They differ
from the published ones as follows.

* `Canon.SpatialFramedLink.IsHandlebodyEmbedding`, published
  `Published5.StandardDiagram.IsHandlebodyEmbedding`.  The framed link lies in space, not in the
  3-sphere.  Its dotted circles bound any disjoint discs, which are pushed into the ball with an
  edge, and only the discs are taken out of the ball; published are round circles with flat discs,
  whose closed neighbourhoods are taken out.  A 2-handle is a copy of `ℂ × ℂ` that overlaps the ball
  in a collar, with a smooth map; published is a copy of `D² × D²` glued to the ball along a solid
  torus, and the two maps need only be smooth up to the solid torus, so that they may meet there in
  an edge.
* `Canon.SpatialFramedLink.IsClosingFunction`, published
  `Published5.StandardDiagram.IsClosingFunction`.  The closed sublevel set of the level lies inside
  the open handlebody; published is that the open sublevel set is the open handlebody.  So the level
  of the proofs is lower (`Links5.not_isClosingFunction_of_isClosingFunction`).  The handles of
  index at most two come below the level in any order, where the published ones are ordered by
  their indices.  The function falls along the cores of the 2-handles and rises along the radii near
  the boundary of the ball; published is that on each 2-handle it falls along the radii of the first
  factor and rises along those of the second.
* `Canon.SpatialFramedLink.IsKirbyDiagram`, published `HandleCalculus.KirbyDiagram.Presents` for a
  closed manifold.  The open handlebody is the complement of a wedge of circles and has a closing
  function, and the surgery on the link is also one on a zero-framed unlink; published is that the
  handlebody of an isotopic diagram is capped off by a boundary connected sum of copies of
  `S¹ × B³`.  Every closed connected oriented 4-manifold has diagrams of both kinds.

## Main results

* `Links5.exists_isKirbyDiagram_and_exists_presents`
* `Links5.not_isClosingFunction_of_isClosingFunction`
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Links5

variable {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W] [ConnectedSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W]

/-- Every closed connected oriented four-manifold has Kirby diagrams of both kinds. -/
theorem exists_isKirbyDiagram_and_exists_presents (o : Canon.ManifoldOrientation (𝓡 4) W)
    (o' : Manifold.Orientation (𝓡 4) W) :
    (∃ (F : Canon.SpatialFramedLink) (S : Finset (Fin F.numComponents)), F.IsKirbyDiagram S o) ∧
      ∃ D : HandleCalculus.KirbyDiagram, D.IsClosed ∧ D.Presents W o' :=
  ⟨Canon.exists_isKirbyDiagram o, HandleCalculus.exists_isClosed_presents o'⟩

/-- The published version asks that the open sublevel set below `b` be the open handlebody, that of
the proofs that the closed one lie inside it: no function has both properties for the same
handlebody and the same level. -/
theorem not_isClosingFunction_of_isClosingFunction {X : Published5.StandardDiagram}
    {o : Manifold.Orientation (𝓡 4) W} {g : EuclideanSpace ℝ (Fin 4) → W}
    {η : Fin X.numHandles → ℂ × ℂ → W} {f : W → ℝ} {b : ℝ} (h : X.IsClosingFunction o g η f b)
    {F : Canon.SpatialFramedLink} {S : Finset (Fin F.numComponents)}
    {Δ : Fin F.numComponents → ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : EuclideanSpace ℝ (Fin 4) → W}
    {σ : {i // i ∉ S} → ℂ × ℂ → W}
    (himage : ψ '' F.toLink.dottedBall S Δ ∪ ⋃ i, range (σ i) = X.handlebodyImage g η) :
    ¬F.IsClosingFunction S Δ ψ σ f b := by
  rintro ⟨-, hsub, -⟩
  rw [himage, ← h.setOf_lt] at hsub
  obtain ⟨x, hx⟩ := encard_eq_one.1 h.encard_zero
  obtain ⟨y, hy⟩ := encard_eq_one.1 h.encard_four
  have hx' := hx.superset rfl
  have hy' := hy.superset rfl
  have hy3 : b < f y := h.lt_of_three_le y hy'.1 (by rw [hy'.2]; norm_num)
  have hxb : f x < b := by
    obtain ⟨p, -, hp, rfl⟩ := h.mem_ball x hx'.1 (by rw [hx'.2]; norm_num)
    exact h.setOf_lt.superset (Or.inl ⟨p, hp, rfl⟩)
  obtain ⟨z, hz⟩ := mem_range_of_exists_le_of_exists_ge h.contMDiff.continuous ⟨x, hxb.le⟩
    ⟨y, hy3.le⟩
  exact (hsub hz.le).ne hz

end Links5

end
