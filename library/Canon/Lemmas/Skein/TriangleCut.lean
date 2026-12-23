/-
The faces of an ideal triangulation cut the surface along its interior edges.
-/
import Canon.Lemmas.Skein.StripGluing
import Canon.Surface.IdealTriangulation.FaceMapFamily

/-!
# Cutting a triangulated surface into its faces

Let `T` be an ideal triangulation of a surface `S`, and let the faces be read on one copy `D` of
the ideal triangle through their characteristic maps `χ f : D → S`
(`Surface.IdealTriangulation.IsFaceMapFamily`).  This file shows that these maps cut `S` into
copies of `D` along the interior edges of `T`: taken together they form a quotient map, only
boundary points of `D` are identified, and the images of the boundary components of `D` that do
not go to the boundary of `S` are exactly the interior edges.

## Main results

* `Surface.IdealTriangulation.isHomeomorph_faceMap_unit`: a space triangulated with one face and
  three edges is one ideal triangle; `isBoundaryEdge_unit`: all its edges are boundary edges.
* `Surface.IdealTriangulation.IsFaceMapFamily.eq`: the characteristic maps of the faces are
  determined by the two triangulations; `self`: a triangle read on itself gives the identity.
* `Surface.IdealTriangulation.IsFaceMapFamily.isQuotientMap`,
  `Surface.IdealTriangulation.IsFaceMapFamily.eq_or_mem_boundary`: the characteristic maps of the
  faces form a quotient map that is injective away from the boundary of the triangle.
* `Surface.IdealTriangulation.IsFaceMapFamily.image_edgeSet`: the side `k` of the triangle goes
  onto the edge of the side `k` of the face.
* `Surface.IdealTriangulation.IsFaceMapFamily.forall_cut_iff`: a property holds for the image of
  every boundary component of the triangle that does not go to the boundary of the surface
  exactly when it holds for every interior edge.
* `Surface.IdealTriangulation.IsFaceMapFamily.range_cut`: these images, taken together, are the
  interior edges.
-/

open Set Topology

open scoped Manifold

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {D : Type*} [TopologicalSpace D]

/-! ### One face with three edges -/

/-- In a triangulation with one face and three edges, the three sides of the face lie on three
different edges. -/
theorem side_unit_injective (τ : IdealTriangulation D Unit (Fin 3)) :
    Function.Injective (τ.side ()) :=
  Finite.injective_iff_surjective.2 fun e => by
    obtain ⟨_, k, h⟩ := τ.side_surjective e
    exact ⟨k, h⟩

/-- In a triangulation with one face and three edges the characteristic map of the face is a
homeomorphism from the ideal triangle onto the space. -/
theorem isHomeomorph_faceMap_unit (τ : IdealTriangulation D Unit (Fin 3)) :
    IsHomeomorph (τ.faceMap ()) := by
  rw [isHomeomorph_iff_isQuotientMap_injective]
  refine ⟨?_, fun x x' h => ?_⟩
  · have h1 : IsQuotientMap fun x : idealTriangle => (⟨(), x⟩ : (_ : Unit) × idealTriangle) :=
      IsQuotientMap.of_inverse (f := fun p : (_ : Unit) × idealTriangle => p.2)
        (continuous_sigma fun _ => continuous_id)
        (continuous_sigmaMk (σ := fun _ : Unit => idealTriangle) (i := ())) fun _ => rfl
    exact τ.toHomeomorph.isQuotientMap.comp (IdealRealization.isQuotientMap_mk.comp h1)
  · rcases τ.faceMap_eq_faceMap_iff.1 h with h | ⟨k, l, hne, hs, -⟩
    · exact h.2
    · exact (hne (Prod.ext rfl (side_unit_injective τ hs))).elim

/-- In a triangulation with one face and three edges every edge is a boundary edge. -/
theorem isBoundaryEdge_unit (τ : IdealTriangulation D Unit (Fin 3)) (e : Fin 3) :
    τ.IsBoundaryEdge e := by
  obtain ⟨_, k, h⟩ := τ.side_surjective e
  refine ⟨((), k), h, fun p hp => Prod.ext rfl (side_unit_injective τ (hp.trans h.symm))⟩

/-- The boundary points of a triangle are the points of its three sides. -/
theorem mem_boundary_unit_iff [ChartedSpace (EuclideanHalfSpace 2) D]
    (τ : IdealTriangulation D Unit (Fin 3)) {d : D} :
    d ∈ (𝓡∂ 2).boundary D ↔
      ∃ (k : Fin 3) (x : idealTriangle), (x : Fin 3 → ℝ) (k + 2) = 0 ∧ τ.faceMap () x = d := by
  rw [mem_boundary_iff (T := τ)]
  constructor
  · rintro ⟨e, -, _, k, x, -, hx, rfl⟩
    exact ⟨k, x, hx, rfl⟩
  · rintro ⟨k, x, hx, rfl⟩
    exact ⟨_, isBoundaryEdge_unit τ _, τ.faceMap_mem_edgeSet hx⟩

/-- The boundary component of a triangle through a point of its side `k` is that side. -/
theorem connectedComponentIn_boundary_unit [ChartedSpace (EuclideanHalfSpace 2) D]
    (τ : IdealTriangulation D Unit (Fin 3)) {k : Fin 3} {x : idealTriangle}
    (hx : (x : Fin 3 → ℝ) (k + 2) = 0) :
    connectedComponentIn ((𝓡∂ 2).boundary D) (τ.faceMap () x) = τ.edgeSet (τ.side () k) :=
  connectedComponentIn_boundary_eq (isBoundaryEdge_unit τ _) (τ.faceMap_mem_edgeSet hx)

/-! ### The characteristic maps of the faces -/

namespace IsFaceMapFamily

variable {T : IdealTriangulation S F E} {τ : IdealTriangulation D Unit (Fin 3)} {χ : F → D → S}

/-- The characteristic maps of the faces are determined by the two triangulations. -/
theorem eq {χ' : F → D → S} (h : T.IsFaceMapFamily τ χ) (h' : T.IsFaceMapFamily τ χ') :
    χ = χ' := by
  funext f d
  obtain ⟨x, rfl⟩ := (isHomeomorph_faceMap_unit τ).surjective d
  rw [h f x, h' f x]

/-- The identity is the characteristic map of the face of a triangle read on itself. -/
theorem self (τ : IdealTriangulation D Unit (Fin 3)) : τ.IsFaceMapFamily τ fun _ => id :=
  fun _ _ => rfl

/-- The characteristic map of a face is continuous. -/
theorem continuous (h : T.IsFaceMapFamily τ χ) (f : F) : Continuous (χ f) :=
  (isHomeomorph_faceMap_unit τ).isQuotientMap.continuous_iff.2
    ((T.continuous_faceMap f).congr fun x => (h f x).symm)

/-- Taken together, the characteristic maps of the faces form a quotient map from the disjoint
union of copies of the triangle onto the surface. -/
theorem isQuotientMap (h : T.IsFaceMapFamily τ χ) :
    IsQuotientMap fun p : (_ : F) × D => χ p.1 p.2 := by
  have hΦ : Continuous fun p : (_ : F) × idealTriangle =>
      (⟨p.1, τ.faceMap () p.2⟩ : (_ : F) × D) :=
    continuous_sigma fun f => (continuous_sigmaMk (σ := fun _ : F => D) (i := f)).comp
      (τ.continuous_faceMap ())
  have hχ : Continuous fun p : (_ : F) × D => χ p.1 p.2 :=
    continuous_sigma fun f => h.continuous f
  refine IsQuotientMap.of_comp hΦ hχ ?_
  have : ((fun p : (_ : F) × D => χ p.1 p.2) ∘ fun p : (_ : F) × idealTriangle =>
      (⟨p.1, τ.faceMap () p.2⟩ : (_ : F) × D)) = fun p => T.faceMap p.1 p.2 :=
    funext fun p => h p.1 p.2
  rw [this]
  exact T.isQuotientMap_faceMap

/-- Two different points of the copies of the triangle have the same image in the surface only
if both are boundary points of the triangle. -/
theorem eq_or_mem_boundary [ChartedSpace (EuclideanHalfSpace 2) D] (h : T.IsFaceMapFamily τ χ)
    {f g : F} {x y : D} (hxy : χ f x = χ g y) :
    (f = g ∧ x = y) ∨ (x ∈ (𝓡∂ 2).boundary D ∧ y ∈ (𝓡∂ 2).boundary D) := by
  obtain ⟨x', rfl⟩ := (isHomeomorph_faceMap_unit τ).surjective x
  obtain ⟨y', rfl⟩ := (isHomeomorph_faceMap_unit τ).surjective y
  rw [h f x', h g y'] at hxy
  rcases T.faceMap_eq_faceMap_iff.1 hxy with ⟨rfl, rfl⟩ | ⟨k, l, -, -, hk, hl, -, -⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨(mem_boundary_unit_iff τ).2 ⟨k, x', hk, rfl⟩,
      (mem_boundary_unit_iff τ).2 ⟨l, y', hl, rfl⟩⟩

/-- The characteristic map of the face `f` sends the side `k` of the triangle onto the edge of
the surface on which the side `k` of the face `f` lies. -/
theorem image_edgeSet (h : T.IsFaceMapFamily τ χ) (f : F) (k : Fin 3) :
    χ f '' τ.edgeSet (τ.side () k) = T.edgeSet (T.side f k) := by
  ext s
  constructor
  · rintro ⟨d, ⟨_, l, x, hl, h0, rfl⟩, rfl⟩
    obtain rfl := side_unit_injective τ hl
    exact ⟨f, l, x, rfl, h0, (h f x).symm⟩
  · intro hs
    obtain ⟨f', k', t, he, hside⟩ := mem_edgeSet_iff_isSidePoint.1 hs
    have hside' : ∃ t', T.IsSidePoint f k t' s := by
      by_cases hne : (f', k') = (f, k)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hne
        exact ⟨t, hside⟩
      · exact ⟨1 - t, hside.opposite hne he⟩
    obtain ⟨t', x, hx, -, rfl⟩ := hside'
    exact ⟨τ.faceMap () x, τ.faceMap_mem_edgeSet hx, h f x⟩

/-- A point of the side `k` of the triangle goes to the boundary of the surface under the
characteristic map of the face `f` exactly when the side `k` of `f` lies on a boundary edge. -/
theorem mem_boundary_iff_isBoundaryEdge [ChartedSpace (EuclideanHalfSpace 2) S]
    (h : T.IsFaceMapFamily τ χ) (f : F) {k : Fin 3} {x : idealTriangle}
    (hx : (x : Fin 3 → ℝ) (k + 2) = 0) :
    χ f (τ.faceMap () x) ∈ (𝓡∂ 2).boundary S ↔ T.IsBoundaryEdge (T.side f k) := by
  rw [h f x]
  have hmem : T.faceMap f x ∈ T.edgeSet (T.side f k) := T.faceMap_mem_edgeSet hx
  constructor
  · intro hb
    obtain ⟨e, he, hs⟩ := mem_boundary_iff.1 hb
    have : e = T.side f k := by
      by_contra hne
      exact Set.disjoint_left.1 (T.edgeSet_disjoint hne) hs hmem
    exact this ▸ he
  · exact fun hb => edgeSet_subset_boundary hb hmem

/-- **The faces cut the surface along its interior edges.**  A property of subsets of the
surface holds for the image, under a characteristic map of a face, of every boundary component
of the triangle that does not go to the boundary of the surface, exactly when it holds for every
interior edge of the triangulation. -/
theorem forall_cut_iff [ChartedSpace (EuclideanHalfSpace 2) D]
    [ChartedSpace (EuclideanHalfSpace 2) S] (h : T.IsFaceMapFamily τ χ) (P : Set S → Prop) :
    (∀ f, ∀ x ∈ (𝓡∂ 2).boundary D, χ f x ∉ (𝓡∂ 2).boundary S →
        P (χ f '' connectedComponentIn ((𝓡∂ 2).boundary D) x)) ↔
      ∀ e, ¬ T.IsBoundaryEdge e → P (T.edgeSet e) := by
  constructor
  · intro hP e he
    obtain ⟨f, k, rfl⟩ := T.side_surjective e
    have hx : ((⟨sideAt k (1 / 2), sideAt_mem k (by norm_num) (by norm_num)⟩ : idealTriangle) :
        Fin 3 → ℝ) (k + 2) = 0 := sideAt_add_two k _
    have := hP f _ ((mem_boundary_unit_iff τ).2 ⟨k, _, hx, rfl⟩)
      ((h.mem_boundary_iff_isBoundaryEdge f hx).not.2 he)
    rwa [connectedComponentIn_boundary_unit τ hx, h.image_edgeSet f k] at this
  · intro hP f d hd hnot
    obtain ⟨k, x, hx, rfl⟩ := (mem_boundary_unit_iff τ).1 hd
    rw [connectedComponentIn_boundary_unit τ hx, h.image_edgeSet f k]
    exact hP _ fun hb => hnot ((h.mem_boundary_iff_isBoundaryEdge f hx).2 hb)

/-- **The cuts are the interior edges.**  The images, under the characteristic maps of the
faces, of the boundary components of the triangle that do not go to the boundary of the surface
are exactly the interior edges of the triangulation: the two families of subsets of the surface
have the same members. -/
theorem range_cut [ChartedSpace (EuclideanHalfSpace 2) D]
    [ChartedSpace (EuclideanHalfSpace 2) S] (h : T.IsFaceMapFamily τ χ) :
    (range fun e : {e : F × D // e.2 ∈ (𝓡∂ 2).boundary D ∧ χ e.1 e.2 ∉ (𝓡∂ 2).boundary S} =>
        χ e.1.1 '' connectedComponentIn ((𝓡∂ 2).boundary D) e.1.2) =
      range fun e : {e : E // ¬ T.IsBoundaryEdge e} => T.edgeSet e := by
  apply Subset.antisymm
  · rintro _ ⟨⟨⟨f, x⟩, hx, hf⟩, rfl⟩
    exact (h.forall_cut_iff fun c =>
      c ∈ range fun e : {e : E // ¬ T.IsBoundaryEdge e} => T.edgeSet e).2
        (fun e he => ⟨⟨e, he⟩, rfl⟩) f x hx hf
  · rintro _ ⟨⟨e, he⟩, rfl⟩
    exact (h.forall_cut_iff fun c => c ∈ range
      fun e : {e : F × D // e.2 ∈ (𝓡∂ 2).boundary D ∧ χ e.1 e.2 ∉ (𝓡∂ 2).boundary S} =>
        χ e.1.1 '' connectedComponentIn ((𝓡∂ 2).boundary D) e.1.2).1
          (fun f x hx hf => ⟨⟨(f, x), hx, hf⟩, rfl⟩) e he

end IsFaceMapFamily

end IdealTriangulation

end Surface
