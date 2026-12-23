/-
The disc with three marked points as an ideal triangle.
-/
import Canon.Bridge.Proofs.MullerSkein.Triangulation
import Canon.Bridge.Proofs.Surface.IdealTriangulationExceptional
import Canon.Lemmas.Links5.Proofs.StatedCut.Edge
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.BoundaryEdges
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.OpenFace
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.TriangleCount
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.FacePiece

/-!
# The disc with three marked points is an ideal triangle

A connected surface with boundary is given by its marked points or as the complement of these
points.  For the ideal triangle both agree.

## Main results

* `Links5.exists_diffeomorph_triangle`: the complement of the marked points of an ideal triangle is
  diffeomorphic to every smooth ideal triangle, with the same numbers of the sides.
-/

open Set Canon
open scoped Manifold ContDiff

noncomputable section

namespace Links5

variable {P : MarkedSurface}

/-- The complement of the marked points of an ideal triangle is connected. -/
theorem connectedSpace_punctured (hP : P.IsIdealTriangle) (T : IdealTriangulation P) :
    ConnectedSpace P.punctured := by
  obtain ⟨hF, -⟩ := hP.numFaces_eq_one_and_side_injective T
  let f₀ : Fin T.numFaces := ⟨0, by omega⟩
  have hsub : T.openFace f₀ ⊆ P.punctured := by
    rintro _ ⟨z, hz, rfl⟩
    exact T.notMem_marked f₀ z hz
  have hA : IsPreconnected (Subtype.val ⁻¹' T.openFace f₀ : Set P.punctured) :=
    (T.isPreconnected_openFace f₀).preimage_of_isOpenMap Subtype.val_injective
      P.punctured.2.isOpenMap_subtype_val (by simpa using hsub)
  have hd : Dense (Subtype.val ⁻¹' T.openFace f₀ : Set P.punctured) := by
    refine ((𝓡∂ 2).dense_interior (M := P.punctured)).mono fun x hx => ?_
    rcases T.cover x with h | ⟨i, hi⟩ | ⟨f, hf⟩
    · exact absurd h x.2
    · exact absurd ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 (hP.edge_isBoundary T i hi))
        ((𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left hx)
    · obtain rfl : f = f₀ := Fin.ext (by omega)
      exact hf
  obtain ⟨x, hx⟩ := T.openFace_nonempty f₀
  exact connectedSpace_iff_univ.2 ⟨⟨⟨x, hsub hx⟩, trivial⟩,
    hA.subset_closure (subset_univ _) hd.closure_eq.ge⟩

/-- The boundary of an ideal triangle is not covered by two connected sets. -/
theorem not_boundary_subset (hP : P.IsIdealTriangle) (T : IdealTriangulation P)
    {L : Bool → Set P.punctured} (hL : ∀ b, IsPreconnected (L b))
    (hb : ∀ b, L b ⊆ (𝓡∂ 2).boundary P.punctured) :
    ¬ (𝓡∂ 2).boundary P.punctured ⊆ ⋃ b, L b := by
  intro h
  obtain ⟨hF, hinj⟩ := hP.numFaces_eq_one_and_side_injective T
  let f₀ : Fin T.numFaces := ⟨0, by omega⟩
  have hx : ∀ k : Fin 3, ∃ b, ∃ x ∈ L b, (x : P.carrier) ∈ (T.edge (T.side f₀ k)).inner := by
    intro k
    obtain ⟨z, hz⟩ := (T.edge (T.side f₀ k)).inner_nonempty
    have hm : z ∉ P.marked := by
      obtain ⟨t, ht, rfl⟩ := hz
      exact (T.edge (T.side f₀ k)).notMem_marked t ht
    obtain ⟨b, hb⟩ := mem_iUnion.1 (h (show (⟨z, hm⟩ : P.punctured) ∈ _ from
      (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 (hP.edge_isBoundary T _ hz)))
    exact ⟨b, _, hb, hz⟩
  choose b x hxb hxe using hx
  obtain ⟨j, k, hjk, he⟩ := Fintype.exists_ne_map_eq_of_card_lt b (by simp)
  obtain ⟨i, hi, -⟩ := T.exists_inner_subset_of_isPreconnected (C := Subtype.val '' L (b j))
    ⟨_, mem_image_of_mem _ (hxb j)⟩ ((hL _).image _ continuous_subtype_val.continuousOn)
    (by
      rintro _ ⟨y, hy, rfl⟩
      exact (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 (hb _ hy))
    (by
      rintro _ ⟨y, -, rfl⟩
      exact y.2)
  have key : ∀ l, b l = b j → T.side f₀ l = i := fun l hl => by
    by_contra hne
    exact disjoint_left.1 (T.edge_disjoint hne) (hxe l) (hi ⟨_, hl ▸ hxb l, rfl⟩)
  exact hjk (hinj f₀ ((key j rfl).trans (key k he.symm).symm))

/-- An ideal triangle without its marked points is not the half-plane, with or without the
origin. -/
theorem false_of_isLocalDiffeomorph (hP : P.IsIdealTriangle) (T : IdealTriangulation P)
    {j : P.punctured → EuclideanHalfSpace 2} (hj : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j)
    (hi : Function.Injective j) (hr : {0}ᶜ ⊆ range j) : False := by
  let r : ℝ → EuclideanHalfSpace 2 := fun t => ⟨!₂[0, t], le_rfl⟩
  have hrc : Continuous r := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have h0 : ∀ t ≠ 0, r t ∈ range j := fun t ht => hr fun h => ht (congrArg (fun x => x.1 1) h)
  let A : Bool → Set ℝ := fun b => {t | r t ∈ range j ∧ if b then 0 ≤ t else t ≤ 0}
  have hA : ∀ b, IsPreconnected (A b) := fun b => by
    refine OrdConnected.isPreconnected (ordConnected_def.2 fun s hs t ht u hu => ?_)
    rcases eq_or_ne u 0 with rfl | hu0
    · cases b
      · obtain rfl : t = 0 := le_antisymm ht.2 hu.2
        exact ht
      · obtain rfl : s = 0 := le_antisymm hu.1 hs.2
        exact hs
    · refine ⟨h0 u hu0, ?_⟩
      cases b
      · exact hu.2.trans ht.2
      · exact le_trans hs.2 hu.1
  refine not_boundary_subset hP T (L := fun b => j ⁻¹' (r '' A b)) (fun b => ?_) (fun b x => ?_)
    fun x hx => ?_
  · exact ((hA b).image r hrc.continuousOn).preimage_of_isOpenMap hi hj.isOpenMap
      (image_subset_iff.2 fun t ht => ht.1)
  · rintro ⟨t, ht, hx⟩
    rw [← hj.preimage_boundary (by simp), mem_preimage, ← hx, Surface.HalfSpace.mem_boundary_iff]
    rfl
  · rw [← hj.preimage_boundary (by simp), mem_preimage, Surface.HalfSpace.mem_boundary_iff] at hx
    have hx' : r ((j x).1 1) = j x := Subtype.ext (by ext i; fin_cases i <;> simp [r, hx])
    refine mem_iUnion.2 ⟨decide (0 ≤ (j x).1 1), (j x).1 1, ⟨hx'.symm ▸ ⟨x, rfl⟩, ?_⟩, hx'⟩
    by_cases h : 0 ≤ (j x).1 1
    · simp [h]
    · simp [h, le_of_not_ge h]

/-- The complement of the marked points of an ideal triangle has a smooth ideal triangulation. -/
theorem exists_isSmooth (hP : P.IsIdealTriangle) (T : IdealTriangulation P) :
    ∃ (F E : Type) (lam : Surface.IdealTriangulation P.punctured F E),
      lam.IsSmooth (𝓡∂ 2) (puncturedOrientation P) := by
  have := connectedSpace_punctured hP T
  have hbd : ((𝓡∂ 2).boundary P.punctured).Nonempty := nonempty_iff_ne_empty.2 fun h =>
    not_boundary_subset hP T (L := fun _ => ∅) (fun _ => isPreconnected_empty)
      (fun _ => empty_subset _) (h.trans_subset (empty_subset _))
  obtain ⟨x⟩ : Nonempty P.punctured := inferInstance
  rcases (isPuncturedBordered T (hS := ⟨x⟩)).exists_idealTriangulation_isSmooth_or_halfPlane hbd
    (Module.finBasis ℝ _).orientation with h | ⟨Φ, -⟩ | ⟨V, Φ, hV, -⟩
  · exact h
  · exact (false_of_isLocalDiffeomorph hP T Φ.isLocalDiffeomorph Φ.injective
      (Φ.surjective.range_eq ▸ subset_univ _)).elim
  · refine (false_of_isLocalDiffeomorph hP T (j := fun x => Φ x) (fun x =>
      (Φ.isLocalDiffeomorph x).comp (𝓡∂ 2) _ (Manifold.isLocalDiffeomorph_subtype_val V (Φ x)))
      (Subtype.val_injective.comp Φ.injective) ?_).elim
    rw [← hV]
    exact fun v hv => ⟨Φ.symm ⟨v, hv⟩, congrArg Subtype.val (Φ.apply_symm_apply _)⟩

variable {D : Type*} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {o' : Manifold.Orientation (𝓡∂ 2) D}
  {τ : Surface.IdealTriangulation D Unit (Fin 3)}

/-- **Ideal triangles.**  An ideal triangle given by marked points has a triangulation, and a
diffeomorphism of the complement of these points with any smooth ideal triangle that keeps the
numbers of the sides. -/
theorem exists_diffeomorph_triangle (hP : P.IsIdealTriangle) (T : IdealTriangulation P)
    (hτ : τ.IsSmooth (𝓡∂ 2) o') :
    ∃ (φ : P.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ D) (U : IdealTriangulation P),
      (puncturedOrientation P).Preserves o' φ ∧ ∀ f k (x : P.punctured),
        (x : P.carrier) ∈ (U.edge (U.side f k)).inner ↔ φ x ∈ τ.edgeSet (τ.side () k) := by
  obtain ⟨F, E, lam, hl⟩ := exists_isSmooth hP T
  have := lam.finite_faces
  have := lam.finite_edges
  have := Fintype.ofFinite F
  have := Fintype.ofFinite E
  obtain ⟨U, eE, eF, hside, -, hedge⟩ := lam.exists_other
    ((Manifold.Orientation.preserves_ofOther_iff _ _ _).2
      (P.orientation.isOrientationPreserving_restrict P.punctured)) hl
  obtain ⟨hF, hinj⟩ := hP.numFaces_eq_one_and_side_injective U
  have hs : Subsingleton F := eF.symm.subsingleton_congr.2 (by rw [hF]; infer_instance)
  let f₀ : Fin U.numFaces := ⟨0, by omega⟩
  have hi : Function.Injective (lam.side (eF f₀)) := fun j k h =>
    hinj f₀ (eE.injective ((hside f₀ j).trans (h.trans (hside f₀ k).symm)))
  obtain ⟨χ, χ', h1, h2, h3, h4, h5, -, h6, -⟩ := hl.exists_inverse_pair hτ (eF f₀) hi ()
    τ.side_unit_injective
  refine ⟨⟨⟨χ, χ', h1, h2⟩, h3, h4⟩, U, h5, fun f k x => ?_⟩
  obtain rfl : f = f₀ := Fin.ext (by omega)
  have hx : (x : P.carrier) ∈ (U.edge (U.side f₀ k)).inner ↔
      x ∈ lam.edgeSet (lam.side (eF f₀) k) := by
    rw [hedge, hside, Subtype.val_injective.mem_set_image]
  refine hx.trans ⟨?_, ?_⟩
  · rintro ⟨f, l, y, hlk, hy, rfl⟩
    obtain rfl := Subsingleton.elim f (eF f₀)
    obtain rfl := hi hlk
    exact ⟨(), l, y, rfl, hy, (h6 y).symm⟩
  · rintro ⟨⟨⟩, l, y, hlk, hy, hyx⟩
    obtain rfl := τ.side_unit_injective hlk
    exact ⟨eF f₀, l, y, rfl, hy, Function.LeftInverse.injective h1 ((h6 y).trans hyx)⟩

end Links5
