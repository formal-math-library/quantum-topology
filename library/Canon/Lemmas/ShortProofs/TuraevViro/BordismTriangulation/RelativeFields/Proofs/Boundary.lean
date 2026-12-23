/-
The boundary and the orientation of a triangulated collapsed cobordism.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.CollapsedManifold
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.RelativeFields.Proofs.Manifold
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.RelativeFields.SignTool
import Canon.Lemmas.ShortProofs.TuraevViro.Composition.GluedTriangulation
import Canon.Lemmas.ShortProofs.TuraevViro.Composition.Proofs.GluedBoundary
import Canon.Lemmas.ShortProofs.TuraevViro.Invariance.CollapsedTopology
import Canon.TuraevViro.ExtendedTheory.Proofs.Invariance.RealisationManifold

/-!
# The boundary of a triangulated 3-manifold, and the orientation of a collapsed cobordism

If the simplices whose open parts lie in the boundary of a triangulated 3-manifold are known,
they are the boundary of the combinatorial manifold.  In a collapsed cobordism the positive
orderings of the tetrahedra are then an orientation of the complex.

## Main results

* `ShortProofs.TuraevViroExtended.isCombinatorialManifoldWithBoundary_of_triangulation`
* `ShortProofs.TuraevViroExtended.mem_boundary_faces_iff_of_triangulation`
* `ShortProofs.TuraevViroExtended.isOrientation_collapsed`
-/

open Set Function Topology BordismB TuraevViro Manifold
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended

/-- The complex of a triangulated topological 3-manifold is a combinatorial 3-manifold. -/
theorem isCombinatorialManifoldWithBoundary_of_triangulation {X : Type} [TopologicalSpace X]
    (hX : TopManifold.IsTopologicalManifold 3 X) (U : TriangulationB X) :
    (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) U.complex.toPreAbstractSimplicialComplex
      ).IsCombinatorialManifoldWithBoundary 3 :=
  isCombinatorialManifoldWithBoundary_onFinsupp (hX.toOther.of_homeomorph U.toHomeomorph.symm)

open Classical in
/-- **The boundary of the complex of a triangulated 3-manifold** consists of the simplices whose
open parts lie in the boundary of the manifold. -/
theorem mem_boundary_faces_iff_of_triangulation {X : Type} [TopologicalSpace X]
    (hX : TopManifold.IsTopologicalManifold 3 X) (U : TriangulationB X)
    {A : Set (Finset (Fin U.numVertices))} (hA : A ⊆ U.faces)
    (hbd : ∀ (s : Finset (Fin U.numVertices)) (z : U.complex.stdRealization),
      (∀ v, 0 < (z : Fin U.numVertices → ℝ) v ↔ v ∈ s) →
        (U.toHomeomorph z ∈ TopManifold.boundary 3 X ↔ s ∈ A)) (s : Finset (Fin U.numVertices)) :
    (s.image fun x => Finsupp.single x (1 : ℝ)) ∈
        ((Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ)
          U.complex.toPreAbstractSimplicialComplex).boundary 3).faces ↔ s ∈ A := by
  by_cases hs : s ∈ U.faces
  swap
  · exact iff_of_false (fun h => hs (RelativeComplex.mem_of_image_single_mem h.1))
      fun h => hs (hA h)
  -- the barycentre of the simplex
  set y : Fin U.numVertices → ℝ := fun i => if i ∈ s then (s.card : ℝ)⁻¹ else 0 with hy
  have hc : (0 : ℝ) < s.card :=
    Nat.cast_pos.2 (Finset.card_pos.2 (U.nonempty_of_mem _ hs))
  have hys : y ∈ stdSimplex ℝ (Fin U.numVertices) := by
    refine ⟨fun i => ?_, ?_⟩
    · rw [hy]
      dsimp only
      split <;> positivity
    · simp [hy, Finset.sum_ite_mem, hc.ne']
  have hcar : carrier (⟨y, hys⟩ : stdSimplex ℝ (Fin U.numVertices)) = s := by
    ext i
    rw [mem_carrier]
    show y i ≠ 0 ↔ _
    simp [hy, hc.ne']
  have hyL : y ∈ U.complex.stdRealization :=
    (mem_stdRealization_iff U.complex ⟨y, hys⟩).2 (hcar ▸ hs)
  have hpos : ∀ v, 0 < y v ↔ v ∈ s := fun v => by
    by_cases hv : v ∈ s <;> simp [hy, hv, hc]
  rw [← hbd s ⟨y, hyL⟩ hpos, hX.boundary_eq_other,
    ← Canon.image_manifoldBoundary U.toHomeomorph, U.toHomeomorph.injective.mem_set_image,
    ShortProofs.TVInvariance.mem_manifoldBoundary_stdRealization_iff _
      (isCombinatorialManifoldWithBoundary_of_triangulation hX U)]
  refine ⟨fun h => ⟨s, h, fun i hi => by_contra fun hv => hi (if_neg hv)⟩, ?_⟩
  rintro ⟨b, hb, hsb⟩
  obtain ⟨-, u, hu, hbu, hu3, huniq⟩ := (mem_boundary_onFinsupp_iff _ b).1 hb
  exact (mem_boundary_onFinsupp_iff _ s).2
    ⟨hs, u, hu, fun i hi => hbu (hsb i ((hpos i).2 hi).ne'), hu3, huniq⟩

variable {N : ClosedOrientedManifold 1} {S S' : BordismB (ClosedOrientedManifold.empty 1) N}
  (W : BordismB.TwoBordism S S')

open Classical in
/-- **The positive orderings orient a triangulated collapsed cobordism** when every tetrahedron
has one and the simplices in the boundary have at most three vertices. -/
theorem isOrientation_collapsed
    {o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ 2)) W.carrier} (U : TriangulationB W.Collapsed)
    (hU : U.IsSmoothlyOrientable o (Quot.mk _) 3) {A : Set (Finset (Fin U.numVertices))}
    (hA : A ⊆ U.faces) (hA3 : ∀ s ∈ A, s.card ≤ 3)
    (hbd : ∀ (s : Finset (Fin U.numVertices)) (z : U.complex.stdRealization),
      (∀ v, 0 < (z : Fin U.numVertices → ℝ) v ↔ v ∈ s) →
        (U.toHomeomorph z ∈ TopManifold.boundary 3 W.Collapsed ↔ s ∈ A)) :
    U.complex.toPreAbstractSimplicialComplex.IsOrientation
      {s : Fin 4 → Fin U.numVertices | U.IsPositiveOrderingOver o (Quot.mk _) s} := by
  have hX := isTopologicalManifold_collapsed W
  -- a point whose simplex is outside the boundary comes from the interior
  have hint : ∀ (z : U.complex.stdRealization),
      (Finset.univ.filter fun v => 0 < (z : Fin U.numVertices → ℝ) v) ∉ A →
        ∃ p, ((𝓡∂ 1).prod (𝓡∂ 2)).IsInteriorPoint p ∧
          Quot.mk W.SameSegment p = U.toHomeomorph z := by
    intro z hz
    have h : U.toHomeomorph z ∈ (TopManifold.boundary 3 W.Collapsed)ᶜ :=
      fun h => hz ((hbd _ z fun v => by simp).1 h)
    rw [← range_mk_interior W] at h
    obtain ⟨p, hp⟩ := h
    exact ⟨p, (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint (x := (p : W.carrier))).2
      p.2, hp⟩
  refine isOrientation_isPositiveOrderingOver (fun p q hp h => ?_) ?_
    (by simp [Module.finrank_prod]) hU (fun v hv hvf z hz => hint z fun h => ?_)
    (fun v w hv hvf hw hwf h0 hsucc z hz => hint z fun h => ?_)
  · refine ((collapsed_mk_eq_iff W).1 h.symm).elim (fun e => (show p = q from e).symm) ?_
    rintro ⟨y, u, _, hu, _⟩
    exact absurd (outSide_subset_boundary W ⟨(u, y), hu.symm⟩)
      ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint (x := p)).1 hp)
  · have e : ((𝓡∂ 1).prod (𝓡∂ 2)).interior W.carrier ⊆
        (((𝓡∂ 1).prod (𝓡∂ 2)).boundary W.carrier)ᶜ := fun p hp =>
      (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint (x := p)).1 hp
    exact (isOpenEmbedding_mk_interior W).isInducing.comp (IsEmbedding.inclusion e).isInducing
  · have hc : (Finset.univ.image v).card ≤ 3 := le_trans
      (Finset.card_le_card (fun i hi => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hz j⟩)) (hA3 _ h)
    rw [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin] at hc
    omega
  · obtain ⟨-, u, hu, hsu, hu3, t, -, huniq⟩ := (mem_boundary_onFinsupp_iff _ _).1
      ((mem_boundary_faces_iff_of_triangulation hX U hA hbd _).2 h)
    have hvu : Finset.univ.image (fun i : Fin 3 => v i.succ) = u := by
      refine Finset.eq_of_subset_of_card_le (fun i hi => hsu ?_) ?_
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hz j⟩
      · have hi : Injective fun i : Fin 3 => v i.succ := fun i j e => Fin.succ_injective _ (hv e)
        rw [hu3, Finset.card_image_of_injective _ hi]
        simp
    have hsub : ∀ x : Fin 4 → Fin U.numVertices, (∀ i : Fin 3, v i.succ = x i.succ) →
        u ⊆ Finset.univ.image x := fun x hx i hi => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (hvu.symm ▸ hi)
      exact Finset.mem_image.2 ⟨j.succ, Finset.mem_univ _, (hx j).symm⟩
    have e : Finset.univ.image v = Finset.univ.image w :=
      (huniq _ ⟨hvf, hsub v fun i => rfl, by simp [Finset.card_image_of_injective _ hv]⟩).trans
        (huniq _ ⟨hwf, hsub w hsucc, by simp [Finset.card_image_of_injective _ hw]⟩).symm
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (e ▸ Finset.mem_image_of_mem v (Finset.mem_univ 0) :
      v 0 ∈ Finset.univ.image w)
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
    · exact h0 hj.symm
    · exact Fin.succ_ne_zero i (hv ((hsucc i).trans hj))

end ShortProofs.TuraevViroExtended
