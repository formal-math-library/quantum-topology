/-
Diffeomorphisms of surfaces that are glued from strips and discs.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Components
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.StripPieces
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.StripsDiscs
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Proofs.FillingStabilizer

/-!
# Rigidity of surfaces glued from strips and discs

The seams along which a surface is glued from strips and discs fill it. Every part of its boundary
meets a seam or belongs to a disc without open boundaries. So a diffeomorphism that keeps the seams,
up to homotopy, and these discs is isotopic to the identity.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.AreStripsDiscs.mem_isotopies`
-/

open ChainFactorization Set Function Topology Manifold
open scoped ContDiff unitInterval

universe u

noncomputable section

namespace StatementNotions.OpenModuli.SurfaceFamily

variable {L : Type u} {α β γ : OpenClosedBoundary L}

/-- **Rigidity of surfaces glued from strips and discs.** A diffeomorphism that keeps the classes of
the seams and the discs without open boundaries is isotopic to the identity. -/
theorem AreStripsDiscs.mem_isotopies {B : SurfaceFamily α γ 0} {D : SurfaceFamily γ β 0}
    {Z : SurfaceFamily α β 0} {i j} (hBD : AreStripsDiscs B D) (h : IsComposite B D Z i j)
    (hZ : Z.IsThick) (hβ : β.numOpen = 0) {g : Z.diffeomorphisms} (b : ExtendedSimplex 0)
    (hg : ∀ s, g • h.right.isEmbeddingFamily.arcs (.mk (D.collarStrip b (.inl s)).arc) =
      h.right.isEmbeddingFamily.arcs (.mk (D.collarStrip b (.inl s)).arc))
    (hg' : ∀ x : D.carrier, D.endsAt x = ∅ → g.1 (j b x) ∈ connectedComponent (j b x)) :
    g ∈ Z.isotopies := by
  have : LocallyConnectedSpace D.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) D.carrier
  have hgs : IsSmoothIso Z Z fun _ => g.1 := g.2
  have hgc : Continuous g.1 := (hgs.isEmbeddingFamily.isOpenEmbedding b).continuous
  have hgb := fun x => hgs.isEmbeddingFamily.mem_boundary_iff b (x := x)
  have hA := h.isFilling (leastArcs_eq_univ_of_next_next hBD.left hBD.next_next ▸
    isFilling_leastArcs_of_components fun x => (hBD.left x).1)
    (isFilling_leastArcs_of_components hBD.right)
  rw [image_univ, h.range_arcs_union_eq hBD.left hBD.next_next hBD.isRight_next b] at hA
  -- the parts of the boundary are kept
  have hmap : ∀ {x y}, JoinedIn ((𝓡∂ 2).boundary Z.carrier) x y →
      JoinedIn ((𝓡∂ 2).boundary Z.carrier) (g.1 y) y →
        JoinedIn ((𝓡∂ 2).boundary Z.carrier) (g.1 x) x := fun {x y} hxy hy => by
    refine ((hxy.map hgc).mono ?_).trans (hy.trans hxy.symm)
    rintro _ ⟨z, hz, rfl⟩
    exact (hgb z).2 hz
  have hseam : ∀ s, JoinedIn ((𝓡∂ 2).boundary Z.carrier) (g.1 ((h.seams b s).arc.1 0))
      ((h.seams b s).arc.1 0) ∧ JoinedIn ((𝓡∂ 2).boundary Z.carrier)
        (g.1 ((h.seams b s).arc.1 1)) ((h.seams b s).arc.1 1) := fun s => by
    have h1 := hg s
    rw [h.arcs_right_inl] at h1
    obtain ⟨Γ⟩ : Joined _ _ := Quotient.exact h1
    have hΓ : ∀ r : I, Continuous fun t => (Γ t).1 r := fun r => by fun_prop
    exact ⟨⟨⟨⟨_, hΓ 0⟩, congrArg (fun δ => δ.1 0) Γ.source, congrArg (fun δ => δ.1 0) Γ.target⟩,
      fun t => (Γ t).2.1⟩, ⟨⟨_, hΓ 1⟩, congrArg (fun δ => δ.1 1) Γ.source,
        congrArg (fun δ => δ.1 1) Γ.target⟩, fun t => (Γ t).2.2⟩
  have hpart : ∀ x ∈ (𝓡∂ 2).boundary Z.carrier, JoinedIn ((𝓡∂ 2).boundary Z.carrier) (g.1 x) x := by
    intro x hx
    rcases h.mem_range b x with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · replace hx := (h.left.isEmbeddingFamily.mem_boundary_iff b).1 hx
      have hi : ∀ {y}, JoinedIn ((𝓡∂ 2).boundary B.carrier) x y →
          JoinedIn ((𝓡∂ 2).boundary Z.carrier) (i b x) (i b y) := fun hy => by
        refine (hy.map (h.left.isEmbeddingFamily.isOpenEmbedding b).continuous).mono ?_
        rintro _ ⟨z, hz, rfl⟩
        exact (h.left.isEmbeddingFamily.mem_boundary_iff b).2 hz
      obtain ⟨hS, e, he⟩ := hBD.left x
      obtain ⟨k, -, hk⟩ := exists_side_eq_mk (x := ⟨x, hx⟩) hS
        ((mem_endsAt_iff b (middlePoint 0)).1 he)
      obtain ⟨s, r, hs⟩ : ∃ s r, B.side (.inr s) r = ConnectedComponents.mk ⟨x, hx⟩ := by
        rcases k with o | s
        · obtain ⟨s, hs⟩ := Sum.isRight_iff.1 (hBD.isRight_next o)
          exact ⟨s, _, hs ▸ (side_next (.inl o)).trans hk⟩
        · exact ⟨s, _, hk⟩
      have h1 := mk_arc_collarStrip_eq_side B b (.inr s)
      have h2 := hseam s
      rw [h.seams_eq] at h2
      cases r
      · exact hmap (hi (mk_eq_mk_iff_joinedIn.1 (hs.symm.trans h1.2.symm))) h2.2
      · exact hmap (hi (mk_eq_mk_iff_joinedIn.1 (hs.symm.trans h1.1.symm))) h2.1
    · replace hx := (h.right.isEmbeddingFamily.mem_boundary_iff b).1 hx
      have hj : ∀ {z}, JoinedIn ((𝓡∂ 2).boundary D.carrier) y z →
          JoinedIn ((𝓡∂ 2).boundary Z.carrier) (j b y) (j b z) := fun hz => by
        refine (hz.map (h.right.isEmbeddingFamily.isOpenEmbedding b).continuous).mono ?_
        rintro _ ⟨z, hz, rfl⟩
        exact (h.right.isEmbeddingFamily.mem_boundary_iff b).2 hz
      rcases (D.endsAt y).eq_empty_or_nonempty with h0 | ⟨e, he⟩
      · obtain ⟨_, ⟨⟩, -⟩ | ⟨y', hy', h1⟩ := (h.isClopen_image_union (b := b) isClopen_empty
          isClopen_connectedComponent fun k z => iff_of_false id fun hz =>
            h0.le ((mem_endsAt_iff (e := .inl k) b z).2 hz)).connectedComponent_subset
              (.inr ⟨y, mem_connectedComponent, rfl⟩) (hg' y h0)
        have hyb : y' ∈ (𝓡∂ 2).boundary D.carrier := (h.right.isEmbeddingFamily.mem_boundary_iff
          b).1 (h1 ▸ (hgb _).2 ((h.right.isEmbeddingFamily.mem_boundary_iff b).2 hx))
        exact h1 ▸ (hj (mk_eq_mk_iff_joinedIn.1 (mk_eq_mk_of_endsAt_eq_empty (x := ⟨y, hx⟩)
          (y := ⟨y', hyb⟩) (hBD.right y) h0 hy'))).symm
      · obtain ⟨s | o, -, hk⟩ := exists_side_eq_mk (x := ⟨y, hx⟩) (hBD.right y)
          ((mem_endsAt_iff b (middlePoint 0)).1 he)
        · have h1 := (mk_arc_collarStrip_eq_side D b (.inl s)).2
          exact hmap (hj (mk_eq_mk_iff_joinedIn.1 (hk.symm.trans h1.symm))) (hseam s).2
        · exact (Fin.cast hβ o).elim0
  refine hZ.mem_isotopies hA fun a ha => ?_
  rcases ha with ⟨x, rfl⟩ | ⟨c, hc, rfl⟩
  · obtain ⟨p, hp⟩ := hpart x x.2
    exact ArcClass.mk_eq_mk_of_homotopy ⟨fun z => p z.1, by fun_prop⟩ (fun _ => p.source)
      (fun _ => p.target) fun t => ⟨hp t, hp t⟩
  · obtain ⟨s | o, hc⟩ := mem_iUnion.1 hc
    · rcases hc with rfl | rfl
      · exact hg s
      · rw [IsEmbeddingFamily.arcs_reverse]
        exact congrArg ArcClass.reverse (hg s)
    · exact (Fin.cast hβ o).elim0

end StatementNotions.OpenModuli.SurfaceFamily

end
