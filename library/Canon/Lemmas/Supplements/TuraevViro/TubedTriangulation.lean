/-
The decomposition of a triangulated cobordism with tubes.
-/
import Canon.Lemmas.Supplements.TuraevViro.CirclePoint
import Canon.Lemmas.Supplements.TuraevViro.Circles
import Canon.Lemmas.Supplements.TuraevViro.ImageFaces
import Canon.Lemmas.Supplements.TuraevViro.TubeDecomposition
import Canon.Lemmas.FurtherNotions.TuraevViro.DiscsAndCircles
import Canon.Lemmas.ShortProofs.TuraevViro.Composition.GluedTriangulation

/-!
# The decomposition of a triangulated cobordism with tubes

A triangulation of a cobordism with collapsed sides that restricts to one of its target decomposes
the cobordism with tubes: the circles run along edges of the target, and the marked points are
vertices.

## Main result

* `Supplements.Tubes.exists_decomposition_tubedCobordism`
-/

open BordismB ShortProofs.TuraevViroExtended TuraevViro Set Function Topology

namespace Supplements.Tubes

variable {N : ClosedOrientedManifold 1} {reversed : Bool}
  {S S' : BordismB (ClosedOrientedManifold.empty 1) N} {ι : Type} {p : ι → N.carrier}

/-- **A triangulated cobordism with tubes** is decomposed into the simplices of the triangulation,
the products of those of the target with the interval, the tubes and their end discs, and the marked
points on the rims of these discs are vertices. -/
theorem exists_decomposition_tubedCobordism {W : TwoBordism S S'}
    (T' : SurfaceTriangulation reversed S' p) {m : ℕ} {L : AbstractSimplicialComplex (Fin m)}
    (h : L.stdRealization ≃ₜ W.Collapsed) {target : Fin T'.triangulation.numVertices → Fin m}
    (hg : Injective target)
    (htarget : ∀ (x : stdSimplex ℝ (Fin T'.triangulation.numVertices))
      (hx : (x : Fin T'.triangulation.numVertices → ℝ) ∈ T'.triangulation.complex.stdRealization),
      ∃ hy : (stdSimplex.map target x : Fin m → ℝ) ∈ L.stdRealization, h ⟨_, hy⟩ =
        Quot.mk _ (W.targetCollar (⟨0, le_rfl⟩, T'.triangulation.toHomeomorph ⟨_, hx⟩))) :
    ∃ D : CellDecomposition (TubedCobordism W),
      D.cells = (⋃ s ∈ L.faces, {(s.card - 1, layer (openSimplex h s) {0})}) ∪
        (⋃ s ∈ T'.triangulation.complex.faces,
          {(s.card, layer (openSimplex h (s.image target)) (Ioo 0 1)),
            (s.card - 1, layer (openSimplex h (s.image target)) {1})}) ∪
        (⋃ j : ι, {(3, layer (openDisc (p j)) (Ioo 0 1)), (2, layer (openDisc (p j)) {0}),
          (2, layer (openDisc (p j)) {1})}) ∧
      ∀ j : ι, ∀ t ∈ ({0, 1} : Set unitInterval),
        (0, layer {Sum.inl (circlePoint W (p j))} {t}) ∈ D.cells := by
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  have : Finite ι := Finite.of_injective T'.closure.discBase fun i j h => Sum.inr_injective
    ((T'.closure.face_discBase i).symm.trans ((congrArg _ h).trans (T'.closure.face_discBase j)))
  obtain ⟨e, he⟩ := exists_circles (FurtherNotions.SurfaceCircles.bijective_mk_marked T')
  have hpos : ∀ {n : ℕ} (x : stdSimplex ℝ (Fin n)) i, 0 < x i ↔ i ∈ carrier x := fun x i =>
    (LE.le.lt_iff_ne' (x.2.1 i)).trans mem_carrier.symm
  -- a point of the target lies in the open simplex of its coordinates
  have key : ∀ (x : stdSimplex ℝ (Fin T'.triangulation.numVertices))
      (hx : (x : Fin T'.triangulation.numVertices → ℝ) ∈ T'.triangulation.complex.stdRealization)
      (q : S'.carrier), T'.triangulation.toHomeomorph ⟨_, hx⟩ = q →
      carrier x ∈ T'.triangulation.complex.faces ∧
        (Sum.inl (Quot.mk _ (W.targetCollar (⟨0, le_rfl⟩, q))) :
          W.Collapsed ⊕ N.carrier × unitInterval) ∈ openSimplex h ((carrier x).image target) := by
    rintro x hx _ rfl
    obtain ⟨hy, e⟩ := htarget x hx
    refine ⟨(mem_stdRealization_iff _ x).1 hx, ⟨_, hy⟩, fun i => ?_, congrArg Sum.inl e⟩
    rw [← carrier_map hg]
    exact hpos (stdSimplex.map target x) i
  refine exists_decomposition_withTubes h hg
    (fun s hs => image_mem_of_map_mem_stdRealization target (fun x hx => (htarget x hx).1) hs)
    (fun x => ?_) (continuous_circlePoint W) (circlePoint_injective W) e
    (fun j => by rw [← he j, e.symm_apply_apply]) (fun y => ?_) fun j => ?_
  · constructor
    · rintro ⟨q, hq⟩
      obtain ⟨z, hz⟩ := T'.triangulation.toHomeomorph.surjective q
      obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.1 z.2
      obtain ⟨hf, y, hy, e⟩ := key ⟨z, hzs.1⟩ z.2 q hz
      obtain rfl : y = x := h.injective ((Sum.inl_injective e).trans hq)
      exact ⟨_, hf, hy⟩
    · rintro ⟨s, hs, hx⟩
      obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 x.2
      have h0 : ∀ i ∉ s.image target, (x : Fin m → ℝ) i = 0 := fun i hi =>
        le_antisymm (not_lt.1 fun h' => hi ((hx i).1 h')) (hxt.1.1 i)
      let z : stdSimplex ℝ (Fin T'.triangulation.numVertices) :=
        ⟨(x : Fin m → ℝ) ∘ target, fun i => hxt.1.1 _, by
          refine (Finset.sum_image (s := Finset.univ) hg.injOn).symm.trans
            ((Finset.sum_subset (Finset.subset_univ _) fun i _ hi => h0 i fun h' => hi ?_).trans
              hxt.1.2)
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h'
          exact Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
      have hz : (z : Fin T'.triangulation.numVertices → ℝ) ∈
          T'.triangulation.complex.stdRealization := by
        refine mem_iUnion₂.2 ⟨s, hs, z.2, fun i hi => h0 _ fun h' => hi ?_⟩
        obtain ⟨j, hj, e⟩ := Finset.mem_image.1 h'
        exact hg e ▸ hj
      obtain ⟨hy, e⟩ := htarget z hz
      refine ⟨_, e.symm.trans (congrArg h (Subtype.ext (funext fun i => ?_)))⟩
      by_cases hi : i ∈ range target
      · obtain ⟨j, rfl⟩ := hi
        exact map_apply_injective hg z j
      · refine Eq.trans ?_ (h0 i fun h' => hi ?_).symm
        · by_contra h'
          obtain ⟨j, hj, -⟩ := exists_of_map_ne_zero h'
          exact hi ⟨j, hj⟩
        · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h'
          exact ⟨j, hj⟩
  · obtain ⟨j, d, -, z, hz, e⟩ := FurtherNotions.SurfaceCircles.exists_mem_edgePoints T' y
    obtain ⟨hf, hy⟩ := key ⟨z, hz.1⟩ z.2 _ e
    refine ⟨_, hf, (Finset.card_le_card fun i hi => ?_).trans
      (Finset.card_le_two (a := d.1.1) (b := d.1.2)), circlePoint_eq_targetCollar W y ▸ hy⟩
    by_contra h'
    exact mem_carrier.1 hi (hz.2 i h')
  · obtain ⟨z, hz, e⟩ := (T'.simplex_marked j).symm.subset (mem_singleton _)
    obtain ⟨hf, hy⟩ := key ⟨z, hz.1⟩ z.2 _ e
    refine ⟨_, hf, le_antisymm ((Finset.card_le_card fun i hi => ?_).trans
      (Finset.card_singleton (T'.marked j)).le) (carrier_nonempty _).card_pos,
      circlePoint_eq_targetCollar W (p j) ▸ hy⟩
    by_contra h'
    exact mem_carrier.1 hi (hz.2 i h')

end Supplements.Tubes
