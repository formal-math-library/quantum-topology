/-
The star subdivision of a face of an ideal triangulation is an ideal triangulation of the surface
minus a point; removing finitely many boundary points from a triangulated surface.
-/
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Canon.Lemmas.Manifold.Orientation.OpensTop
import Canon.Lemmas.QuantumTrace.Components.Smooth
import Canon.Lemmas.Surface.IdealTriangulation.CongrDiffeomorph
import Canon.Lemmas.Surface.IdealTriangulation.SmoothOpens
import Canon.Lemmas.Surface.IdealTriangulation.StarSubdivision
import Canon.Lemmas.Surface.IdealTriangulationBoundary

/-!
# Removing a point from a triangulated surface

Let `T` be an ideal triangulation of a surface `S` and `x₀` a point of the face `f₀` which is
the only point of the triangles with its image `z` in `S`: a point inside the face, or a point
of a side on a boundary edge.  The faces of the star subdivision of `f₀` at `x₀`
(`Surface.IdealTriangulation.starFaceMap`) miss `z`, cover the rest of `S`, and form a closed
map up to the point `z`; with the description of their fibres this makes them the faces of an
ideal triangulation of `S ∖ {z}`, in which `z` has become a puncture.  The cones being affine
with positive determinant in the plane, the star subdivision of a smooth ideal triangulation is
smooth.

Applied to the points of a finite set of boundary points, one after the other, this gives a
smooth ideal triangulation of the complement of the set.

## Main definitions

* `Surface.IdealTriangulation.starSubdivision`: the star subdivision, an ideal triangulation of
  the complement of the point.

## Main statements

* `Surface.IdealTriangulation.IsSmooth.starSubdivision`: it is smooth if `T` is.
* `Surface.IdealTriangulation.IsSmooth.exists_isSmooth_compl_singleton`: a smooth ideal
  triangulation of the complement of a point of a boundary edge.
* `Surface.IdealTriangulation.IsSmooth.exists_isSmooth_compl_finite`: a smooth ideal
  triangulation of the complement of a finite set of boundary points.
-/

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Surface

namespace IdealTriangulation

variable {F E : Type*} {S : Type*} [TopologicalSpace S] {T : IdealTriangulation S F E}
  {f₀ : F} {x₀ : idealTriangle}

/-- No face of the star subdivision passes through the image of `x₀`. -/
theorem starFaceMap_ne (hx₀ : ∀ g y, T.faceMap g y = T.faceMap f₀ x₀ → g = f₀ ∧ y = x₀)
    (P : (_ : StarFace f₀ x₀) × idealTriangle) : T.starFaceMap f₀ x₀ P ≠ T.faceMap f₀ x₀ := by
  obtain ⟨p, y⟩ := P
  intro h
  rcases p with g | j
  · exact g.2 (hx₀ g.1 y h).1
  · exact coneVec_ne j.2 y.2 (congrArg Subtype.val (hx₀ _ _ h).2)

/-- The faces of the star subdivision cover the surface minus the image of `x₀`. -/
theorem exists_starFaceMap_eq (T : IdealTriangulation S F E) (f₀ : F) (x₀ : idealTriangle) {s : S}
    (hs : s ≠ T.faceMap f₀ x₀) : ∃ P, T.starFaceMap f₀ x₀ P = s := by
  obtain ⟨g, u, rfl⟩ := T.exists_faceMap_eq s
  by_cases hg : g = f₀
  · subst hg
    have hu : (u : Fin 3 → ℝ) ≠ x₀ := fun h => hs (congrArg (T.faceMap g) (Subtype.ext h))
    obtain ⟨j, hj, y, hy, hyu⟩ := exists_coneVec_eq x₀.2 u.2 hu
    exact ⟨⟨Sum.inr ⟨j, hj⟩, ⟨y, hy⟩⟩, congrArg (T.faceMap g) (Subtype.ext hyu)⟩
  · exact ⟨⟨Sum.inl ⟨g, hg⟩, u⟩, rfl⟩

/-- The faces of the star subdivision are continuous. -/
theorem continuous_starFaceMap (T : IdealTriangulation S F E) (f₀ : F) (x₀ : idealTriangle) :
    Continuous (T.starFaceMap f₀ x₀) := by
  refine continuous_sigma fun p => ?_
  rcases p with g | j
  · exact T.continuous_faceMap g.1
  · exact (T.continuous_faceMap f₀).comp
      (Continuous.subtype_mk ((continuous_coneVec x₀ j.1).comp continuous_subtype_val) _)

/-- The image of a closed set of points of the faces of the star subdivision is closed up to
the image of `x₀`. -/
theorem isClosed_insert_image_starFaceMap (T : IdealTriangulation S F E) (f₀ : F)
    (x₀ : idealTriangle) {C : Set ((_ : StarFace f₀ x₀) × idealTriangle)} (hC : IsClosed C) :
    IsClosed (insert (T.faceMap f₀ x₀) (T.starFaceMap f₀ x₀ '' C)) := by
  have := T.finite_faces
  have := T.t2Space
  rw [isClosed_sigma_iff] at hC
  have key : insert (T.faceMap f₀ x₀) (T.starFaceMap f₀ x₀ '' C) =
      {T.faceMap f₀ x₀} ∪ ⋃ p : StarFace f₀ x₀,
        Sum.elim (fun g : {g : F // g ≠ f₀} =>
            T.faceMap g.1 '' (Sigma.mk (β := fun _ => idealTriangle) (Sum.inl g) ⁻¹' C))
          (fun j : {j : Fin 3 // 0 < (x₀ : Fin 3 → ℝ) j} =>
            T.faceMap f₀ '' {v : idealTriangle | (v : Fin 3 → ℝ) = x₀ ∨
              ∃ c ∈ Sigma.mk (β := fun _ => idealTriangle) (Sum.inr j) ⁻¹' C,
                (v : Fin 3 → ℝ) = coneVec x₀ j.1 c}) p := by
    ext s
    simp only [mem_insert_iff, mem_image, singleton_union, mem_iUnion, Sigma.exists]
    constructor
    · rintro (h | ⟨p, y, hy, rfl⟩)
      · exact Or.inl h
      · refine Or.inr ⟨p, ?_⟩
        rcases p with g | j
        · exact ⟨y, hy, rfl⟩
        · exact ⟨_, Or.inr ⟨y, hy, rfl⟩, rfl⟩
    · rintro (h | ⟨p, hp⟩)
      · exact Or.inl h
      · rcases p with g | j
        · obtain ⟨y, hy, rfl⟩ := hp
          exact Or.inr ⟨Sum.inl g, y, hy, rfl⟩
        · obtain ⟨v, hv | ⟨c, hc, hv⟩, rfl⟩ := hp
          · exact Or.inl (congrArg (T.faceMap f₀) (Subtype.ext hv))
          · exact Or.inr ⟨Sum.inr j, c, hc, congrArg (T.faceMap f₀) (Subtype.ext hv.symm)⟩
  rw [key]
  refine isClosed_singleton.union (isClosed_iUnion_of_finite fun p => ?_)
  rcases p with g | j
  · exact T.isClosedMap_faceMap g.1 _ (hC _)
  · exact T.isClosedMap_faceMap f₀ _ (isClosed_insert_image_coneVec x₀ j.1 (hC _))

/-- The faces of the star subdivision as a map into the complement `U` of the image of `x₀`. -/
def starOpensMap (T : IdealTriangulation S F E) (f₀ : F) (x₀ : idealTriangle)
    (hx₀ : ∀ g y, T.faceMap g y = T.faceMap f₀ x₀ → g = f₀ ∧ y = x₀) (U : Opens S)
    (hU : (U : Set S) = {T.faceMap f₀ x₀}ᶜ) (P : (_ : StarFace f₀ x₀) × idealTriangle) : U :=
  ⟨T.starFaceMap f₀ x₀ P, by
    have h : T.starFaceMap f₀ x₀ P ∈ (U : Set S) := by
      rw [hU]
      exact starFaceMap_ne hx₀ P
    exact h⟩

/-- The faces of the star subdivision form a quotient map onto the complement of the image of
`x₀`. -/
theorem isQuotientMap_starOpensMap (T : IdealTriangulation S F E) (f₀ : F) (x₀ : idealTriangle)
    (hx₀ : ∀ g y, T.faceMap g y = T.faceMap f₀ x₀ → g = f₀ ∧ y = x₀) (U : Opens S)
    (hU : (U : Set S) = {T.faceMap f₀ x₀}ᶜ) : IsQuotientMap (T.starOpensMap f₀ x₀ hx₀ U hU) := by
  have hne : ∀ u : U, (u : S) ≠ T.faceMap f₀ x₀ := fun u => by
    have h : (u : S) ∈ (U : Set S) := u.2
    rw [hU] at h
    exact h
  refine IsClosedMap.isQuotientMap (fun C hC => ?_)
    (Continuous.subtype_mk (T.continuous_starFaceMap f₀ x₀) _) fun u => ?_
  · have h : T.starOpensMap f₀ x₀ hx₀ U hU '' C =
        Subtype.val ⁻¹' insert (T.faceMap f₀ x₀) (T.starFaceMap f₀ x₀ '' C) := by
      ext u
      constructor
      · rintro ⟨P, hP, rfl⟩
        exact Or.inr ⟨P, hP, rfl⟩
      · rintro (h | ⟨P, hP, h⟩)
        · exact absurd h (hne u)
        · exact ⟨P, hP, Subtype.ext h⟩
    rw [h]
    exact (T.isClosed_insert_image_starFaceMap f₀ x₀ hC).preimage continuous_subtype_val
  · obtain ⟨P, hP⟩ := T.exists_starFaceMap_eq f₀ x₀ (hne u)
    exact ⟨P, Subtype.ext hP⟩

/-- **The star subdivision.**  Let `x₀` be a point of the face `f₀` of an ideal triangulation of
`S` which is the only point of the triangles with its image in `S`, and `U` the complement of
that image.  The faces of the triangulation other than `f₀` and the cones from `x₀` over the
sides of `f₀` form an ideal triangulation of `U`. -/
noncomputable def starSubdivision (T : IdealTriangulation S F E) (f₀ : F) (x₀ : idealTriangle)
    (hx₀ : ∀ g y, T.faceMap g y = T.faceMap f₀ x₀ → g = f₀ ∧ y = x₀) (U : Opens S)
    (hU : (U : Set S) = {T.faceMap f₀ x₀}ᶜ) :
    IdealTriangulation U (StarFace f₀ x₀) (StarEdge T.side f₀ x₀) where
  side := starSide T.side f₀ x₀
  finite_faces := by
    have := T.finite_faces
    infer_instance
  side_surjective e := by
    obtain ⟨p, m, h⟩ := e.2
    exact ⟨p, m, Subtype.ext h⟩
  side_le_two := sideLeTwo_starSide T.sideLeTwo f₀ x₀
  toHomeomorph := IdealRealization.homeomorphOfIsQuotientMap (T.starOpensMap f₀ x₀ hx₀ U hU)
    (T.isQuotientMap_starOpensMap f₀ x₀ hx₀ U hU) fun P Q => by
      rw [← starFaceMap_eq_iff hx₀ P Q]
      exact Subtype.ext_iff

/-- A face of the star subdivision is its position in a face of the triangulation followed by
the characteristic map of that face. -/
theorem coe_starSubdivision_faceMap (T : IdealTriangulation S F E) (f₀ : F) (x₀ : idealTriangle)
    (hx₀ : ∀ g y, T.faceMap g y = T.faceMap f₀ x₀ → g = f₀ ∧ y = x₀) (U : Opens S)
    (hU : (U : Set S) = {T.faceMap f₀ x₀}ᶜ) (p : StarFace f₀ x₀) (y : idealTriangle) :
    ((T.starSubdivision f₀ x₀ hx₀ U hU).faceMap p y : S) =
      T.faceMap (starBase f₀ x₀ p) (starMap f₀ x₀ p y) :=
  rfl

section Smooth

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  [ChartedSpace H S] [IsManifold I ∞ S] {o : Manifold.Orientation I S}

/-- **The star subdivision of a smooth ideal triangulation is smooth**, for an orientation of
the complement of the removed point which the inclusion carries to the orientation of the
surface: the cones are affine in the plane, with positive determinant. -/
theorem IsSmooth.starSubdivision (h : T.IsSmooth I o)
    (hx₀ : ∀ g y, T.faceMap g y = T.faceMap f₀ x₀ → g = f₀ ∧ y = x₀) (U : Opens S)
    (hU : (U : Set S) = {T.faceMap f₀ x₀}ᶜ) {o' : Manifold.Orientation I U}
    (ho' : o'.Preserves o (Subtype.val : U → S)) :
    (T.starSubdivision f₀ x₀ hx₀ U hU).IsSmooth I o' := by
  refine IsSmooth.of_coe_faceMap_eq ho' h (starBase f₀ x₀) (starMap f₀ x₀)
    (Sum.elim (fun _ => id) fun j => planeCone x₀ j.1)
    (T.coe_starSubdivision_faceMap f₀ x₀ hx₀ U hU) ?_ ?_
  · rintro (g | j) p hp
    · rfl
    · exact planeToTriangle_planeCone (idealTriangle_sum_three x₀.2) j.1 p
  · rintro (g | j) p -
    · refine ⟨contDiffAt_id, ?_⟩
      have h1 : fderiv ℝ (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) p =
          ContinuousLinearMap.id ℝ _ := fderiv_id
      change 0 < (fderiv ℝ (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) p).det
      rw [h1, ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id]
      exact one_pos
    · refine ⟨(contDiff_planeCone x₀ j.1).contDiffAt, ?_⟩
      change 0 < (fderiv ℝ (planeCone x₀ j.1) p).det
      rw [(hasFDerivAt_planeCone x₀ j.1 p).fderiv, det_coneLinear (idealTriangle_sum_three x₀.2)]
      exact j.2

/-- **Removing a point of a boundary edge.**  Let `T` be a smooth ideal triangulation of the
oriented surface `S` and `z` a point of a boundary edge of `T`.  The complement `U` of `z`,
oriented so that the inclusion preserves the orientations, has a smooth ideal triangulation:
the face of `T` with `z` on a side is cut into two triangles by the segment from `z` to the
opposite vertex. -/
theorem IsSmooth.exists_isSmooth_compl_singleton (h : T.IsSmooth I o) {e : E}
    (he : T.IsBoundaryEdge e) {z : S} (hz : z ∈ T.edgeSet e) (U : Opens S)
    (hU : (U : Set S) = {z}ᶜ) {o' : Manifold.Orientation I U}
    (ho' : o'.Preserves o (Subtype.val : U → S)) :
    ∃ (F₁ E₁ : Type) (T₁ : IdealTriangulation U F₁ E₁), T₁.IsSmooth I o' := by
  obtain ⟨⟨f₀, x₀⟩, hp, huniq⟩ := (T.isBoundaryEdge_iff_existsUnique e).1 he z hz
  obtain rfl : T.faceMap f₀ x₀ = z := hp
  have hx₀ : ∀ g y, T.faceMap g y = T.faceMap f₀ x₀ → g = f₀ ∧ y = x₀ := fun g y hgy => by
    have h1 := huniq ⟨g, y⟩ hgy
    rw [Sigma.mk.injEq] at h1
    exact ⟨h1.1, eq_of_heq h1.2⟩
  have hsm := h.starSubdivision hx₀ U hU ho'
  have := (T.starSubdivision f₀ x₀ hx₀ U hU).finite_faces
  have := (T.starSubdivision f₀ x₀ hx₀ U hU).finite_edges
  exact ⟨_, _, _, hsm.reindexBoth (Finite.equivFin (StarFace f₀ x₀)).symm
    (Finite.equivFin (StarEdge T.side f₀ x₀)).symm⟩

end Smooth

section HalfPlane

variable [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}

/-- **Removing finitely many boundary points.**  Let `S` be an oriented surface with a smooth
ideal triangulation and `Z` a finite set of boundary points of `S`.  The complement of `Z`, with
the restricted orientation, has a smooth ideal triangulation: the points are removed one at a
time, each one cutting the triangle with that point on a side into two. -/
theorem IsSmooth.exists_isSmooth_compl_finite (h : T.IsSmooth (𝓡∂ 2) o) {Z : Set S}
    (hZ : Z.Finite) (hZb : Z ⊆ (𝓡∂ 2).boundary S) (U : Opens S) (hU : (U : Set S) = Zᶜ) :
    ∃ (F₁ E₁ : Type) (T₁ : IdealTriangulation U F₁ E₁),
      T₁.IsSmooth (𝓡∂ 2) (o.restrictOpens U) := by
  have := T.t2Space
  induction Z, hZ using Set.Finite.induction_on generalizing U with
  | empty =>
    obtain rfl : U = ⊤ := SetLike.coe_injective (by rw [hU, compl_empty]; rfl)
    have := T.finite_faces
    have := T.finite_edges
    have hsm := (h.congr_diffeomorph (Manifold.diffeomorphOpensTop (𝓡∂ 2) S ∞)
      o.preserves_diffeomorphOpensTop)
    exact ⟨_, _, _, hsm.reindexBoth (Finite.equivFin F).symm (Finite.equivFin E).symm⟩
  | @insert z Z' hzZ' hZ' ih =>
    let U' : Opens S := ⟨Z'ᶜ, hZ'.isClosed.isOpen_compl⟩
    obtain ⟨F', E', T', hT'⟩ := ih (fun x hx => hZb (mem_insert_of_mem z hx)) U' rfl
    let z' : U' := ⟨z, hzZ'⟩
    obtain ⟨e, he, hze⟩ := (T'.coe_mem_boundary_iff z').1 (hZb (mem_insert z Z'))
    let W : Opens U' := ⟨{z'}ᶜ, isOpen_compl_singleton⟩
    obtain ⟨F₁, E₁, T₁, hT₁⟩ := hT'.exists_isSmooth_compl_singleton he hze W rfl
      ((o.restrictOpens U').restrictOpens_preserves W)
    have himg : (Subtype.val : U' → S) '' (W : Set U') = (U : Set S) := by
      rw [hU]
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        rintro (hx | hx)
        · exact hy (Subtype.ext hx)
        · exact y.2 hx
      · intro hx
        exact ⟨⟨x, fun hx' => hx (mem_insert_of_mem z hx')⟩,
          fun hx' => hx (mem_insert_iff.2 (Or.inl (congrArg Subtype.val hx'))), rfl⟩
    obtain ⟨Φ, hΦ⟩ := Manifold.exists_diffeomorph_opens (I := 𝓡∂ 2) (J := 𝓡∂ 2) (n := ∞)
      (j := (Subtype.val : U' → S)) (V := W) (U := U)
      (fun x _ => Manifold.isLocalDiffeomorph_subtype_val U' x)
      Subtype.val_injective.injOn himg
    have hpres : ((o.restrictOpens U').restrictOpens W).Preserves (o.restrictOpens U) Φ :=
      Manifold.Orientation.preserves_restrictOpens_of_comp hΦ
        (fun v => Φ.contMDiff.mdifferentiableAt (by simp))
        (fun x _ => (Manifold.isLocalDiffeomorph_subtype_val (n := 1) U' x).mdifferentiableAt
          one_ne_zero)
        (fun x _ => o.restrictOpens_preserves U' x)
    exact ⟨F₁, E₁, T₁.congr Φ.toHomeomorph, hT₁.congr_diffeomorph Φ hpres⟩

end HalfPlane

end IdealTriangulation

end Surface
