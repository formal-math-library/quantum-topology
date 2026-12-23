/-
The union of two ribbon diagrams over a surface that have no point in common.
-/
import Canon.Lemmas.RibbonGraph.Surface.DiscUnion.Part

/-!
# The union of two diagrams over a surface

Two ribbon diagrams over a surface with no point in common form one diagram, between the unions
of their boundaries: the graph is the disjoint union of the two graphs, and the figure is the
union of the two figures, as `RibbonGraphB.Diagram.union` over the square.

## Main definitions

* `RibbonGraphB.SurfaceBoundary.union`: the union of two boundaries with no position in common.
* `RibbonGraphB.SurfaceDiagram.union`: the union of two diagrams.

## Main statements

* `RibbonGraphB.SurfaceDiagram.figure_union`: the figure of the union.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] {U : Opens M}

omit [Category.{v} C] in
/-- The union of two boundaries that have no position in common. -/
def SurfaceBoundary.union (A A' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C)
    (h : ∀ a ∈ A.pts, ∀ b ∈ A'.pts, a.1.proj ≠ b.1.proj) : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C where
  pts := A.pts ∪ A'.pts
  finite := A.finite.union A'.finite
  mem_surface a ha := ha.elim (A.mem_surface a) (A'.mem_surface a)
  framing_ne_zero a ha := ha.elim (A.framing_ne_zero a) (A'.framing_ne_zero a)
  position_injective a ha b hb e := by
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact A.position_injective a ha b hb e
    · exact absurd e (h a ha b hb)
    · exact absurd e.symm (h b hb a ha)
    · exact A'.position_injective a ha b hb e

variable [MonoidalCategory C] [RightRigidCategory C] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M]

namespace SurfaceDiagram

variable {A B A' B' X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- Every point of a ribbon of a diagram is a point of the diagram. -/
theorem strand_mem_support (D : SurfaceDiagram U A B) (r : Fin D.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : D.strand r s ∈ D.support :=
  Or.inl (mem_iUnion.2 ⟨r, mem_image_of_mem _ hs⟩)

/-- Every point of a coupon of a diagram is a point of the diagram. -/
theorem plaque_mem_support (D : SurfaceDiagram U A B) (c : Fin D.graph.coupons) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) : D.plaque c q ∈ D.support :=
  Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩)

/-- The union of two diagrams that have no point in common, between the unions of their
boundaries. -/
def union (F : SurfaceDiagram U A B) (G : SurfaceDiagram U A' B')
    (hdisj : Disjoint F.support G.support)
    (hX : X.pts = A.pts ∪ A'.pts) (hY : Y.pts = B.pts ∪ B'.pts) : SurfaceDiagram U X Y where
  graph := F.graph.sum G.graph
  colouring := F.colouring.sum G.colouring
  strand := Fin.addCases F.strand G.strand
  framing := Fin.addCases F.framing G.framing
  plaque := Fin.addCases F.plaque G.plaque
  boundary_covered top a ha := by
    have ha' : a ∈ (if top then B else A).pts ∨ a ∈ (if top then B' else A').pts := by
      cases top
      · simpa [hX] using ha
      · simpa [hY] using ha
    rcases ha' with h | h
    · obtain ⟨b, hb, hb'⟩ := F.boundary_covered top a h
      exact ⟨(Fin.castAdd _ b.1, b.2), (sum_isFree_castAdd _ _ b).2 hb, by simpa using hb'⟩
    · obtain ⟨b, hb, hb'⟩ := G.boundary_covered top a h
      exact ⟨(Fin.natAdd _ b.1, b.2), (sum_isFree_natAdd _ _ b).2 hb, by simpa using hb'⟩
  plaque_upward c q hq := by
    refine Fin.addCases (fun c => ?_) (fun c => ?_) c
    · simpa using F.plaque_upward c q hq
    · simpa using G.plaque_upward c q hq
  strand_contMDiff r := by
    refine Fin.addCases (fun r => ?_) (fun r => ?_) r
    · simpa using F.strand_contMDiff r
    · simpa using G.strand_contMDiff r
  framing_contMDiff r := by
    refine Fin.addCases (fun r => ?_) (fun r => ?_) r
    · rw [Fin.addCases_left, Fin.addCases_left]
      exact F.framing_contMDiff r
    · rw [Fin.addCases_right, Fin.addCases_right]
      exact G.framing_contMDiff r
  plaque_contMDiff c := by
    refine Fin.addCases (fun c => ?_) (fun c => ?_) c
    · simpa using F.plaque_contMDiff c
    · simpa using G.plaque_contMDiff c
  framing_independent r s hs := by
    refine Fin.addCases (fun r => ?_) (fun r => ?_) r
    · simpa using F.framing_independent r s hs
    · simpa using G.framing_independent r s hs
  plaque_immersion c q hq := by
    refine Fin.addCases (fun c => ?_) (fun c => ?_) c
    · simpa using F.plaque_immersion c q hq
    · simpa using G.plaque_immersion c q hq
  annular_periodic r := by
    refine Fin.addCases (fun r => ?_) (fun r => ?_) r
    · simpa using F.annular_periodic r
    · simpa using G.annular_periodic r
  strand_injective r r' s s' hs hs' := by
    refine Fin.addCases (fun r => ?_) (fun r => ?_) r <;>
      refine Fin.addCases (fun r' => ?_) (fun r' => ?_) r'
    · intro h
      simp only [Fin.addCases_left] at h
      obtain ⟨h1, h2⟩ := F.strand_injective r r' s s' hs hs' h
      exact ⟨by rw [h1], by simpa using h2⟩
    · intro h
      simp only [Fin.addCases_left, Fin.addCases_right] at h
      exact absurd (h ▸ F.strand_mem_support r hs)
        (fun h' => disjoint_left.1 hdisj h' (G.strand_mem_support r' hs'))
    · intro h
      simp only [Fin.addCases_left, Fin.addCases_right] at h
      exact absurd (h ▸ G.strand_mem_support r hs)
        (fun h' => disjoint_right.1 hdisj h' (F.strand_mem_support r' hs'))
    · intro h
      simp only [Fin.addCases_right] at h
      obtain ⟨h1, h2⟩ := G.strand_injective r r' s s' hs hs' h
      exact ⟨by rw [h1], by simpa using h2⟩
  plaque_injective c c' q q' hq hq' := by
    refine Fin.addCases (fun c => ?_) (fun c => ?_) c <;>
      refine Fin.addCases (fun c' => ?_) (fun c' => ?_) c'
    · intro h
      simp only [Fin.addCases_left] at h
      obtain ⟨h1, h2⟩ := F.plaque_injective c c' q q' hq hq' h
      exact ⟨by rw [h1], h2⟩
    · intro h
      simp only [Fin.addCases_left, Fin.addCases_right] at h
      exact absurd (h ▸ F.plaque_mem_support c hq)
        (fun h' => disjoint_left.1 hdisj h' (G.plaque_mem_support c' hq'))
    · intro h
      simp only [Fin.addCases_left, Fin.addCases_right] at h
      exact absurd (h ▸ G.plaque_mem_support c hq)
        (fun h' => disjoint_right.1 hdisj h' (F.plaque_mem_support c' hq'))
    · intro h
      simp only [Fin.addCases_right] at h
      obtain ⟨h1, h2⟩ := G.plaque_injective c c' q q' hq hq' h
      exact ⟨by rw [h1], h2⟩
  strand_plaque r c s q hs hq := by
    refine Fin.addCases (fun r => ?_) (fun r => ?_) r <;>
      refine Fin.addCases (fun c => ?_) (fun c => ?_) c
    · intro h
      simp only [Fin.addCases_left] at h
      obtain ⟨e, top, hmem, h1, h2⟩ := F.strand_plaque r c s q hs hq h
      refine ⟨e, top, ?_, h1, h2⟩
      rw [sum_legs_castAdd]
      exact List.mem_map.2 ⟨(r, e), hmem, rfl⟩
    · intro h
      simp only [Fin.addCases_left, Fin.addCases_right] at h
      exact absurd (h ▸ F.strand_mem_support r hs)
        (fun h' => disjoint_left.1 hdisj h' (G.plaque_mem_support c hq))
    · intro h
      simp only [Fin.addCases_left, Fin.addCases_right] at h
      exact absurd (h ▸ G.strand_mem_support r hs)
        (fun h' => disjoint_right.1 hdisj h' (F.plaque_mem_support c hq))
    · intro h
      simp only [Fin.addCases_right] at h
      obtain ⟨e, top, hmem, h1, h2⟩ := G.strand_plaque r c s q hs hq h
      refine ⟨e, top, ?_, h1, h2⟩
      rw [sum_legs_natAdd]
      exact List.mem_map.2 ⟨(r, e), hmem, rfl⟩
  legs_attached c top := by
    refine Fin.addCases (fun c => ?_) (fun c => ?_) c
    · obtain ⟨xs, h1, h2, h3⟩ := F.legs_attached c top
      refine ⟨xs, h1, h2, ?_⟩
      rw [sum_legs_castAdd, List.forall₂_map_left_iff]
      simpa using h3
    · obtain ⟨xs, h1, h2, h3⟩ := G.legs_attached c top
      refine ⟨xs, h1, h2, ?_⟩
      rw [sum_legs_natAdd, List.forall₂_map_left_iff]
      simpa using h3
  strand_mem r s hs := by
    refine Fin.addCases (fun r => ?_) (fun r => ?_) r
    · intro h
      simp only [Fin.addCases_left]
      exact F.strand_mem r s hs fun e he =>
        h e ((sum_isFree_castAdd _ _ (r, e)).2 he)
    · intro h
      simp only [Fin.addCases_right]
      exact G.strand_mem r s hs fun e he =>
        h e ((sum_isFree_natAdd _ _ (r, e)).2 he)
  plaque_mem c q hq := by
    refine Fin.addCases (fun c => ?_) (fun c => ?_) c
    · simpa using F.plaque_mem c q hq
    · simpa using G.plaque_mem c q hq
  free_end b := by
    obtain ⟨r, e⟩ := b
    refine Fin.addCases (fun r => ?_) (fun r => ?_) r
    · intro hb
      obtain ⟨top, a, ha, h1, h2, h3⟩ := F.free_end (r, e) ((sum_isFree_castAdd _ _ (r, e)).1 hb)
      refine ⟨top, a, ?_, ?_, ?_, ?_⟩
      · cases top
        · simpa [hX] using Or.inl ha
        · simpa [hY] using Or.inl ha
      · simpa [Colouring.sum] using h1
      · rw [h2]
        exact (sum_upward_castAdd _ _ (r, e) top).symm
      · simpa using h3
    · intro hb
      obtain ⟨top, a, ha, h1, h2, h3⟩ := G.free_end (r, e) ((sum_isFree_natAdd _ _ (r, e)).1 hb)
      refine ⟨top, a, ?_, ?_, ?_, ?_⟩
      · cases top
        · simpa [hX] using Or.inr ha
        · simpa [hY] using Or.inr ha
      · simpa [Colouring.sum] using h1
      · rw [h2]
        exact (sum_upward_natAdd _ _ (r, e) top).symm
      · simpa using h3

/-- The figure of the union of two diagrams is the union of their figures. -/
theorem figure_union (F : SurfaceDiagram U A B) (G : SurfaceDiagram U A' B')
    (hdisj : Disjoint F.support G.support)
    (hX : X.pts = A.pts ∪ A'.pts) (hY : Y.pts = B.pts ∪ B'.pts) :
    (F.union G hdisj hX hY).figure = F.figure ⊔ G.figure := by
  refine Prod.ext ?_ ?_
  · ext z
    simp only [figure, Prod.fst_sup, sup_eq_union, mem_union, mem_ofPred_eq]
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      revert r
      refine fun r => Fin.addCases (fun r => ?_) (fun r => ?_) r
      · exact Or.inl ⟨r, s, hs, a, ha, b, hb, c, by simp [union, Colouring.sum]⟩
      · exact Or.inr ⟨r, s, hs, a, ha, b, hb, c, by simp [union, Colouring.sum]⟩
    · rintro (⟨r, s, hs, a, ha, b, hb, c, rfl⟩ | ⟨r, s, hs, a, ha, b, hb, c, rfl⟩)
      · exact ⟨Fin.castAdd _ r, s, hs, a, ha, b, hb, c, by simp [union, Colouring.sum]⟩
      · exact ⟨Fin.natAdd _ r, s, hs, a, ha, b, hb, c, by simp [union, Colouring.sum]⟩
  · ext w
    simp only [figure, Prod.snd_sup, sup_eq_union, mem_union, mem_range]
    have hl : ∀ c : Fin F.graph.coupons,
        (unitSquare.domRestrict ((F.union G hdisj hX hY).plaque (Fin.castAdd _ c)),
          Arrow.mk ((F.union G hdisj hX hY).colouring.coupon (Fin.castAdd _ c))) =
        (unitSquare.domRestrict (F.plaque c), Arrow.mk (F.colouring.coupon c)) := fun c =>
      Prod.ext (by simp [union]) (Colouring.sum_coupon_castAdd F.colouring G.colouring c)
    have hr : ∀ c : Fin G.graph.coupons,
        (unitSquare.domRestrict ((F.union G hdisj hX hY).plaque (Fin.natAdd _ c)),
          Arrow.mk ((F.union G hdisj hX hY).colouring.coupon (Fin.natAdd _ c))) =
        (unitSquare.domRestrict (G.plaque c), Arrow.mk (G.colouring.coupon c)) := fun c =>
      Prod.ext (by simp [union]) (Colouring.sum_coupon_natAdd F.colouring G.colouring c)
    constructor
    · rintro ⟨c, rfl⟩
      revert c
      refine fun c => Fin.addCases (fun c => ?_) (fun c => ?_) c
      · exact Or.inl ⟨c, (hl c).symm⟩
      · exact Or.inr ⟨c, (hr c).symm⟩
    · rintro (⟨c, rfl⟩ | ⟨c, rfl⟩)
      · exact ⟨Fin.castAdd _ c, hl c⟩
      · exact ⟨Fin.natAdd _ c, hr c⟩

/-- The points of the union of two diagrams are the points of both. -/
theorem support_union (F : SurfaceDiagram U A B) (G : SurfaceDiagram U A' B')
    (hdisj : Disjoint F.support G.support) (hX : X.pts = A.pts ∪ A'.pts)
    (hY : Y.pts = B.pts ∪ B'.pts) :
    (F.union G hdisj hX hY).support = F.support ∪ G.support := by
  simp only [support_eq_figure, figure_union, Prod.fst_sup, Prod.snd_sup, sup_eq_union,
    image_union, biUnion_union]
  exact union_union_union_comm _ _ _ _

end SurfaceDiagram

end RibbonGraphB

end
