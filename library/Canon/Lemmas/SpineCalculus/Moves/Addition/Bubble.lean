/-
A 1–4 move is a bubble followed by one growing move.
-/
import Canon.Lemmas.SpineCalculus.Moves.Addition.Add
import Canon.Lemmas.SpineCalculus.Moves.Addition.Chart
import Canon.Lemmas.SpineCalculus.Moves.Bubble.Linked
import Canon.Lemmas.SpineCalculus.Moves.ChartCarrying
import Canon.Lemmas.SpineCalculus.Moves.Grow

/-!
# A 1–4 move is a bubble followed by one growing move

A free bubble at a face, with its centre marked, grows across either outer side of the pillow. The
state after that is isotopic to the 1–4 move at the tetrahedron on that side, by an isotopy that
carries the centre to the centre and fixes the link and all other free vertices.

## Main definitions

* `SpineCalculus.LinkedTriangulation.bubbleMarked`: a free bubble with its centre marked.

## Main results

* `SpineCalculus.LinkedTriangulation.exists_isotopy_pillow`: the isotopy.
-/

noncomputable section

open Set Finset TuraevViro TuraevViro.GluedTetrahedra QuantumHyperbolic SpineCalculus.Flip
open scoped unitInterval

namespace SpineCalculus.LinkedTriangulation

variable {M : Type*} [TopologicalSpace M] [T2Space M] (X : LinkedTriangulation M) (f : X.tri.Face)

omit [T2Space M] in
/-- A vertex lies on an edge. -/
theorem exists_edgeSet_mem_of_isFree {X : LinkedTriangulation M} {p : M} (h : X.IsFree p) :
    ∃ e, p ∈ X.tri.edgeSet e := by
  obtain ⟨⟨t, o, rfl⟩, -⟩ := h
  obtain ⟨o', ho'⟩ := exists_ne o
  refine ⟨edgeOf X.tri t o o', ?_⟩
  rw [cornerPoint_mem_edgeSet_iff, edgeEnds_edgeOf _ ho'.symm]
  exact Sym2.mem_mk_left _ _

/-- A free bubble at a face with its centre marked. -/
def bubbleMarked : Marked M :=
  ⟨X.freeBubble f, bubbleCentre X.quasiRegular f, (X.isFree_freeBubble_iff f).2 (Or.inr rfl)⟩

/-- The outer side of each tetrahedron of the pillow leads out of the star of the centre. -/
theorem isGrowPatch_pillowPatch (b : Bool) :
    IsGrowPatch (X.freeBubble f).quasiRegular (bubbleCentre X.quasiRegular f)
      (pillowPatch X.quasiRegular f b) := by
  constructor
  · show pillowTet f b nearPole ∈ _
    rw [pillowTet_nearPole]
    exact mem_vertexStar.2 ⟨_, cornerPoint_bubble_apex X.quasiRegular f b⟩
  · show pillowTet f b farPole ∉ _
    rw [pillowTet_farPole]
    intro h
    obtain ⟨o, ho⟩ := mem_vertexStar.1 h
    exact bubbleCentre_ne X.quasiRegular f (bubbleBase f b) o
      (ho.symm.trans (cornerPoint_bubble_inl X.quasiRegular f _ o))

/-- The site of the growing move of a marked bubble over one of the two tetrahedra at the face. -/
abbrev pillowSite (b : Bool) : (X.freeBubble f).FlipSite poles :=
  growSite (X := X.freeBubble f) (X.isGrowPatch_pillowPatch f b)

/-- The marked bubble grows over each of the two tetrahedra at the face. -/
theorem grow_pillowSite (b : Bool) :
    Marked.Grow (X.bubbleMarked f)
      ((X.bubbleMarked f).grown (X.pillowSite f b) (sideOrders (bubbleApex f b))) :=
  Marked.grow_grown _ _ _ (X.isGrowPatch_pillowPatch f b)

/-- The grown bubble is isotopic to the 1–4 move at the tetrahedron on its side, by an isotopy
that carries centre to centre and fixes every edge of the triangulation before. -/
theorem exists_isotopy_pillow (b : Bool) :
    ∃ h : I → M ≃ₜ M, Continuous (fun p : I × M => h p.1 p.2) ∧ h 0 = Homeomorph.refl M ∧
      Nonempty (Carrying (h 1)
        ((X.centreSite (bubbleBase f b) (sideOrder (bubbleApex f b) 0)).flip
          (sideOrders (bubbleApex f b)))
        ((X.pillowSite f b).flip (sideOrders (bubbleApex f b)))) ∧
      h 1 (X.centreSite (bubbleBase f b) (sideOrder (bubbleApex f b) 0)).centre =
        bubbleCentre X.quasiRegular f ∧
      ∀ s e, ∀ p ∈ X.tri.edgeSet e, h s p = p := by
  set A := (X.centreSite (bubbleBase f b) (sideOrder (bubbleApex f b) 0)).flip
    (sideOrders (bubbleApex f b)) with hA
  set B := (X.pillowSite f b).flip (sideOrders (bubbleApex f b)) with hB
  obtain ⟨Θ, hΘ, hball⟩ := exists_ball_sideChart
  have hin : ∀ {z : stdSimplex ℝ (Fin 4)}, ‖(Θ z : EuclideanSpace ℝ (Fin 3))‖ < 1 →
      ∀ i, (z : Fin 4 → ℝ) i ≠ 0 := fun {z} hz => (Set.ext_iff.1 hball z).1 hz
  have hoff : ∀ {p : M} {e : X.tri.Edge}, p ∈ X.tri.edgeSet e →
      p ∉ sideChart X.quasiRegular (faceSide f b) ''
        {z | ‖(Θ z : EuclideanSpace ℝ (Fin 3))‖ < 1} := fun {p e} hp => by
    rw [hball]
    exact notMem_image_sideChart X.quasiRegular (faceSide f b) hp
  have hcarrier : A.carrier = X.carrier := FlipSite.carrier_flip _ _
  obtain ⟨h, hc, h0, ⟨C, -⟩, hfix⟩ := exists_carrying_of_chart Θ (X := A) (Y := B)
    (continuous_sideChart X.quasiRegular (faceSide f b))
    (fun x y hx => sideChart_inj X.quasiRegular _ (hin hx))
    (by rw [hball]; exact isOpen_image_sideChart X.quasiRegular (faceSide f b))
    (pillowEquiv X.quasiRegular f b) (pillowTurn f b)
    (tetMap_eq_iff_of_keepsGluing A.quasiRegular B.quasiRegular
      (keepsGluing_pillowEquiv X.quasiRegular f b))
    (moved f b)
    (fun t ht x =>
      tetMap_pillowEquiv_of_notMem f b X.quasiRegular A.quasiRegular B.quasiRegular t ht x)
    (g := fun p => additionPlace f b p.1.1 p.2) (g' := fun p => bubblePlace f b p.1.1 p.2)
    (continuous_sigma fun y => continuous_additionPlace f b y.1)
    (continuous_sigma fun y => continuous_bubblePlace f b y.1)
    (fun z => by
      obtain ⟨y, hy, x, hx⟩ := exists_additionPlace_eq f b X.quasiRegular z
      exact ⟨⟨⟨y, hy⟩, x⟩, hx⟩)
    (fun p => sideChart_additionPlace f b X.quasiRegular A.quasiRegular p.1.1 p.1.2 p.2)
    (fun p => sideChart_bubblePlace f b X.quasiRegular B.quasiRegular p.1.1 p.1.2 p.2)
    (fun p hp => bubblePlace_eq_of_boundary f b p.1.1 p.2 ((hΘ _).1 hp))
    ((FlipSite.carrier_flip _ _).trans ((X.carrier_freeBubble f).trans hcarrier.symm))
    (by
      rw [hcarrier, Set.disjoint_left]
      intro p hp
      obtain ⟨e, -, he⟩ := Set.mem_iUnion₂.1 hp
      exact hoff he)
  have hedge : ∀ s e, ∀ p ∈ X.tri.edgeSet e, h s p = p := fun s e p hp => hfix s p (hoff hp)
  refine ⟨h, hc, h0, ⟨C⟩, ?_, hedge⟩
  set c := (X.centreSite (bubbleBase f b) (sideOrder (bubbleApex f b) 0)).centre
  have hcfree : A.IsFree c := (FlipSite.isFree_flip_iff_or_centre _ _ (by decide) _).2 (Or.inr rfl)
  rcases (X.isFree_freeBubble_iff f).1
    (((X.pillowSite f b).isFree_flip_iff (sideOrders (bubbleApex f b)) (by decide) (by decide) _).1
      (C.isFree_apply hcfree)) with hq | hq
  · obtain ⟨e, he⟩ := exists_edgeSet_mem_of_isFree hq
    have he : h 1 c = c := (h 1).injective (hedge 1 e _ he)
    exact absurd (he ▸ hq) (FlipSite.not_isFree_centre _)
  · exact hq

end SpineCalculus.LinkedTriangulation

end
