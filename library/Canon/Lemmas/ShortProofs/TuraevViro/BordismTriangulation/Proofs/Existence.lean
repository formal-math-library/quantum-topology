/-
Triangulated cobordisms between given triangulations of the two surfaces.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.Proofs.Ends
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.Proofs.SmoothedTriangulation
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.RelativeFields.EndOrientation
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.RelativeFields.Proofs.Boundary
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.RelativeFields.Proofs.DiscSides

/-!
# Triangulations of a cobordism with given ends

A smooth triangulation of a collapsed cobordism into which increasing maps of vertices carry the
triangulations of the two surfaces in barycentric coordinates is a triangulation of the cobordism
relative to them. When the triangulations of the surfaces agree on the circles and have no common
chord there is one.

## Main results

* `ShortProofs.TuraevViroExtended.exists_relativeComplex_of_points`
* `ShortProofs.TuraevViroExtended.nonempty_cobordismTriangulation`
-/

open Set Function Topology BordismB TuraevViro Manifold PreAbstractSimplicialComplex
open scoped Manifold

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {N : ClosedOrientedManifold 1} {reversed : Bool} {ι : Type} {p : ι → N.carrier}
  {S S' : BordismB (ClosedOrientedManifold.empty 1) N} (W : BordismB.TwoBordism S S')
  {T : SurfaceTriangulation reversed S p} {T' : SurfaceTriangulation reversed S' p}

/-- **A triangulation that restricts to the two ends is one of the cobordism.**  With the relative
complex `R` it is the `CobordismTriangulation` `⟨U, R, hsp, htp⟩`. -/
theorem exists_relativeComplex_of_points (U : TriangulationB W.Collapsed)
    (hU : U.IsSmoothlyOrientable (orientBy reversed W.orientation) (Quot.mk _) 3)
    (src : Fin T.triangulation.numVertices → Fin U.numVertices)
    (tgt : Fin T'.triangulation.numVertices → Fin U.numVertices)
    (hsrc : StrictMono src) (htgt : StrictMono tgt)
    (himg : ∀ a ∈ T.triangulation.faces, a.image src ∈ U.faces)
    (himg' : ∀ a ∈ T'.triangulation.faces, a.image tgt ∈ U.faces)
    (hsp : ∀ (x : stdSimplex ℝ (Fin T.triangulation.numVertices))
      (hx : (x : Fin T.triangulation.numVertices → ℝ) ∈ T.triangulation.complex.stdRealization)
      (hy : (stdSimplex.map src x : Fin U.numVertices → ℝ) ∈ U.complex.stdRealization),
      U.toHomeomorph ⟨_, hy⟩ =
        Quot.mk _ (W.sourceCollar (⟨0, le_rfl⟩, T.triangulation.toHomeomorph ⟨_, hx⟩)))
    (htp : ∀ (x : stdSimplex ℝ (Fin T'.triangulation.numVertices))
      (hx : (x : Fin T'.triangulation.numVertices → ℝ) ∈ T'.triangulation.complex.stdRealization)
      (hy : (stdSimplex.map tgt x : Fin U.numVertices → ℝ) ∈ U.complex.stdRealization),
      U.toHomeomorph ⟨_, hy⟩ =
        Quot.mk _ (W.targetCollar (⟨0, le_rfl⟩, T'.triangulation.toHomeomorph ⟨_, hx⟩))) :
    ∃ R : RelativeComplex T.closure T'.closure U.complex.toPreAbstractSimplicialComplex
        {s | U.IsPositiveOrderingOver (orientBy reversed W.orientation) (Quot.mk _) s},
      R.source = src ∧ R.target = tgt := by
  classical
  have hX := isTopologicalManifold_collapsed W
  set A : Set (Finset (Fin U.numVertices)) := {s | (∃ a ∈ T.triangulation.faces, a.image src = s) ∨
    ∃ a ∈ T'.triangulation.faces, a.image tgt = s} with hA_def
  have hA : A ⊆ U.faces := by
    rintro s (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    exacts [himg a ha, himg' a ha]
  have hA3 : ∀ s ∈ A, s.card ≤ 3 := by
    rintro s (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    exacts [Finset.card_image_le.trans (T.smooth a ha).1,
      Finset.card_image_le.trans (T'.smooth a ha).1]
  have hbd : ∀ (s : Finset (Fin U.numVertices)) (z : U.complex.stdRealization),
      (∀ v, 0 < (z : Fin U.numVertices → ℝ) v ↔ v ∈ s) →
        (U.toHomeomorph z ∈ TopManifold.boundary 3 W.Collapsed ↔ s ∈ A) :=
    toHomeomorph_mem_boundary_iff_of_points W hsrc htgt himg himg' hsp htp
  have hfaces := mem_boundary_faces_iff_of_triangulation hX U hA hbd
  have hQ := isOrientation_collapsed W U hU hA hA3 hbd
  have hor := source_orientation (V := W) (U := U) hU T hsrc
    fun x hx => ⟨map_mem_stdRealization hsrc.injective himg hx, hsp x hx _⟩
  have hor' := target_orientation (V := W) (U := U) hU T' htgt
    fun x hx => ⟨map_mem_stdRealization htgt.injective himg' hx, htp x hx _⟩
  have hfree : ∀ s : Finset (Fin U.numVertices), s.card = 3 → s ∈ U.faces →
      ((∃! b, b ∈ U.faces ∧ s ⊆ b ∧ b.card = 4) ↔
        (∃ a ∈ T.triangulation.faces, a.image src = s) ∨
          ∃ a ∈ T'.triangulation.faces, a.image tgt = s) := fun s hs hsU =>
    ⟨fun h => (hfaces s).1 ((boundary_triangle_iff hs).2 ⟨hsU, h⟩),
      fun h => ((boundary_triangle_iff hs).1 ((hfaces s).2 h)).2⟩
  have hcirc : ∀ a ∈ T.triangulation.faces, ∀ a' ∈ T'.triangulation.faces,
      a.image src = a'.image tgt → T.OnCircles a := fun a ha a' ha' he =>
    onCircles_of_image_eq W hsrc htgt himg himg' hsp htp ha ha' he
  have hshare : ∀ (d : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart) (j : ι),
      T.closure.face d = Sum.inr j →
        ∃ d' : T'.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
          tgt d'.1.1 = src d.1.1 ∧ tgt d'.1.2 = src d.1.2 := by
    intro d j hd
    obtain ⟨a', ha', he⟩ := exists_image_eq_of_onCircles W hsrc htgt himg himg' hsp htp
      (Finset.insert_nonempty _ _) ((onCircles_pair_iff d).2 (Or.inl ⟨j, hd⟩))
    obtain ⟨u, hu, hue⟩ := Finset.mem_image.1 (he.symm ▸ Finset.mem_image_of_mem src
      (Finset.mem_insert_self _ _) : src d.1.1 ∈ a'.image tgt)
    obtain ⟨w, hw, hwe⟩ := Finset.mem_image.1 (he.symm ▸ Finset.mem_image_of_mem src
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) : src d.1.2 ∈ a'.image tgt)
    have hne : u ≠ w := fun e => d.2.1 (hsrc.injective (by rw [← hue, e, hwe]))
    exact ⟨⟨(u, w), hne, T'.triangulation.down_closed a' ha' _ (Finset.insert_subset hu
      (Finset.singleton_subset_iff.2 hw)) (Finset.insert_nonempty _ _)⟩, hue, hwe⟩
  refine ⟨
    { source := src
      target := tgt
      source_strictMono := hsrc
      target_strictMono := htgt
      singleton_mem := U.singleton_mem
      isManifold := isCombinatorialManifoldWithBoundary_of_triangulation hX U
      isOrientation := hQ
      boundary_faces := hfaces
      common_faces := fun a ha a' ha' he => ?_
      source_orientation := hor
      target_orientation := hor'
      disc_sides := disc_sides_of_orientations hQ T.closure T'.closure hsrc htgt hfree himg himg'
        (fun a ha a' ha' he => card_le_two_of_onCircles (hcirc a ha a' ha' he)) hor hor' hshare
        fun j => apply_marked_eq W hsrc htgt himg himg' hsp htp j },
    rfl, rfl⟩
  obtain ⟨j, d, hd, had⟩ := exists_discDart_of_onCircles ha (hcirc a ha a' ha' he)
  exact ⟨j, d, (StringNet.mem_walk_base_iff T.closure.toMap T.closure.base.2 _ d).2 hd, had⟩

/-- **Surfaces that agree on the circles and share no chord bound a triangulated cobordism.** -/
theorem nonempty_cobordismTriangulation (hagree : T.AgreeOnCircles T')
    (hno : T.HaveNoCommonChord T') : Nonempty (CobordismTriangulation W T T') := by
  obtain ⟨U, src, tgt, hsrc, htgt, hU, himg, himg', -, -, hsp, htp⟩ :=
    exists_smoothedTriangulation W hagree hno
  obtain ⟨R, rfl, rfl⟩ :=
    exists_relativeComplex_of_points W U hU src tgt hsrc htgt himg himg' hsp htp
  exact ⟨⟨U, R, hsp, htp⟩⟩

end ShortProofs.TuraevViroExtended
