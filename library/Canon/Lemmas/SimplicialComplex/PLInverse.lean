/-
The inverse of a bijection that is affine on the faces of a finite subdivision.
-/
import Canon.Lemmas.SimplicialComplex.Barycentric

/-!
# Inverses of bijective piecewise affine maps

Let `K` and `L` be simplicial complexes in real vector spaces `E` and `F`, and let `e` be a
bijection between their polyhedra.

* `Geometry.SimplicialComplex.exists_subdivision_inverse`, and
  `Geometry.SimplicialComplex.exists_subdivision_inverse_image` for an image not yet known to be
  a polyhedron: if `e` agrees with an affine map on the
  convex hull of each face of a complex `T` with finitely many faces and the polyhedron of `K`,
  then the inverse of `e` agrees with an affine map on the convex hull of each face of a complex
  with finitely many faces and the polyhedron of `L`.

The complex for the inverse consists of the images of the faces of `T`. It is the image of the
standard realisation of the abstract complex under `T` by the linear map that sends the basis
vector of a vertex `v` to `e v` (`Geometry.SimplicialComplex.imageOfInjOn`); this map is `e` after
the weighted sum (`Geometry.SimplicialComplex.weightedSum`), hence injective on the polyhedron.

The file rests on Mathlib and on lemma files of this folder alone.
-/

open Set

namespace Geometry.SimplicialComplex

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- An affine map takes a weighted sum of points with weights of sum `1` to the weighted sum of
the images. -/
theorem affineMap_sum_smul (a : E →ᵃ[ℝ] F) (s : Finset E) (w : E → ℝ) (hw : ∑ i ∈ s, w i = 1) :
    a (∑ i ∈ s, w i • i) = ∑ i ∈ s, w i • a i := by
  rw [← s.affineCombination_eq_linear_combination (fun i => i) w hw,
    s.map_affineCombination _ w hw a, s.affineCombination_eq_linear_combination _ w hw]
  rfl

/-- The inverse of a bijection from a polyhedron onto a set that is affine on the faces
of a finite subdivision is affine on the faces of a finite subdivision: the images of the faces.  In
particular the set is a polyhedron. -/
theorem exists_subdivision_inverse_image {K : SimplicialComplex ℝ E} {S : Set F}
    (e : K.space ≃ S)
    (he : ∃ T : SimplicialComplex ℝ E, T.faces.Finite ∧ T.space = K.space ∧
      ∀ s ∈ T.faces, ∃ a : E →ᵃ[ℝ] F,
        ∀ x : K.space, (x : E) ∈ convexHull ℝ (s : Set E) → (e x : F) = a x) :
    ∃ T' : SimplicialComplex ℝ F, T'.faces.Finite ∧ T'.space = S ∧
      ∀ u ∈ T'.faces, ∃ h : F →ᵃ[ℝ] E,
        ∀ y : S, (y : F) ∈ convexHull ℝ (u : Set F) → (e.symm y : E) = h y := by
  classical
  obtain ⟨T, hT, hTK, heT⟩ := he
  choose! a ha using heT
  -- `e` as a map of the ambient spaces, and the linear map given by its values at the vertices
  set f : E → F := fun x => if h : x ∈ K.space then (e ⟨x, h⟩ : F) else 0 with hf
  have hfe : ∀ x : K.space, f x = e x := fun x => by
    rw [hf]
    simp only [x.2, dite_true]
  set Λ : (E →₀ ℝ) →ₗ[ℝ] F := Finsupp.linearCombination ℝ f with hΛ
  have hsK : ∀ s ∈ T.faces, convexHull ℝ (s : Set E) ⊆ K.space := fun s hs =>
    hTK ▸ T.convexHull_subset_space hs
  -- on the standard realisation, `Λ` is `e` after the weighted sum
  have hkey : ∀ s ∈ T.faces, ∀ w ∈ convexHull ℝ
      ((s.image fun i => Finsupp.single i (1 : ℝ) : Finset (E →₀ ℝ)) : Set (E →₀ ℝ)),
      weightedSum E w ∈ convexHull ℝ (s : Set E) ∧ Λ w = f (weightedSum E w) := by
    intro s hs w hw
    have hmem : weightedSum E w ∈ convexHull ℝ (s : Set E) :=
      image_weightedSum_convexHull s ▸ mem_image_of_mem _ hw
    refine ⟨hmem, ?_⟩
    obtain ⟨-, h1, hzero⟩ := (mem_convexHull_image_single s w).1 hw
    have hsub : w.support ⊆ s := fun i hi => by
      by_contra h
      exact Finsupp.mem_support_iff.1 hi (hzero i h)
    have hfa : ∀ x ∈ convexHull ℝ (s : Set E), f x = a s x := fun x hx =>
      (hfe ⟨x, hsK s hs hx⟩).trans (ha s hs ⟨x, hsK s hs hx⟩ hx)
    rw [hfa _ hmem, weightedSum_eq_sum hzero, affineMap_sum_smul (a s) s w h1, hΛ,
      Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset w hsub (fun i c => c • f i) fun _ _ => zero_smul ℝ _]
    exact Finset.sum_congr rfl fun i hi => by rw [hfa i (subset_convexHull ℝ _ hi)]
  have hface : ∀ w ∈ (onFinsupp (𝕜 := ℝ) T.toPreAbstractSimplicialComplex).space,
      ∃ s ∈ T.faces, w ∈ convexHull ℝ
        ((s.image fun i => Finsupp.single i (1 : ℝ) : Finset (E →₀ ℝ)) : Set (E →₀ ℝ)) := by
    intro w hw
    obtain ⟨t, ht, hwt⟩ := mem_space_iff.1 hw
    obtain ⟨s, hs, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp ht
    exact ⟨s, hs, hwt⟩
  have hΛf : ∀ w ∈ (onFinsupp (𝕜 := ℝ) T.toPreAbstractSimplicialComplex).space,
      ∃ hx : weightedSum E w ∈ K.space, Λ w = e ⟨weightedSum E w, hx⟩ := by
    intro w hw
    obtain ⟨s, hs, hws⟩ := hface w hw
    obtain ⟨hmem, hΛw⟩ := hkey s hs w hws
    exact ⟨hsK s hs hmem, hΛw.trans (hfe ⟨_, hsK s hs hmem⟩)⟩
  have hinj : InjOn Λ (onFinsupp (𝕜 := ℝ) T.toPreAbstractSimplicialComplex).space := by
    intro w hw w' hw' h
    obtain ⟨hx, e1⟩ := hΛf w hw
    obtain ⟨hx', e2⟩ := hΛf w' hw'
    rw [e1, e2] at h
    exact injOn_weightedSum T hw hw' (congrArg Subtype.val (e.injective (Subtype.ext h)))
  refine ⟨(onFinsupp (𝕜 := ℝ) T.toPreAbstractSimplicialComplex).imageOfInjOn Λ hinj,
    finite_faces_imageOfInjOn _ _ _ (hT.image _), ?_, ?_⟩
  · rw [space_imageOfInjOn]
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨hx, e1⟩ := hΛf w hw
      rw [e1]
      exact (e ⟨_, hx⟩).2
    · intro hy
      have hx : ((e.symm ⟨y, hy⟩ : K.space) : E) ∈ T.space := by
        rw [hTK]
        exact (e.symm ⟨y, hy⟩).2
      rw [← image_weightedSum_space] at hx
      obtain ⟨w, hw, hwx⟩ := hx
      refine ⟨w, hw, ?_⟩
      obtain ⟨hx', e1⟩ := hΛf w hw
      rw [e1]
      have : (⟨weightedSum E w, hx'⟩ : K.space) = e.symm ⟨y, hy⟩ := Subtype.ext hwx
      rw [this, Equiv.apply_symm_apply]
  · rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    have hsub : convexHull ℝ
        ((s.image fun i => Finsupp.single i (1 : ℝ) : Finset (E →₀ ℝ)) : Set (E →₀ ℝ)) ⊆
        (onFinsupp (𝕜 := ℝ) T.toPreAbstractSimplicialComplex).space :=
      convexHull_subset_space ((image_single_mem_faces_onFinsupp _ s).2 hs)
    obtain ⟨g, hg⟩ := (convex_convexHull ℝ _).exists_affineMap_leftInverse_of_injOn Λ
      (hinj.mono hsub)
    refine ⟨(weightedSum E).toAffineMap.comp g, fun y hy => ?_⟩
    rw [Finset.coe_image, ← Λ.image_convexHull] at hy
    obtain ⟨w, hw, hwy⟩ := hy
    obtain ⟨hx, e1⟩ := hΛf w (hsub hw)
    have hsymm : e.symm y = ⟨weightedSum E w, hx⟩ :=
      (Equiv.symm_apply_eq e).2 (Subtype.ext (hwy.symm.trans e1))
    rw [hsymm, ← hwy]
    show weightedSum E w = weightedSum E (g (Λ w))
    rw [hg w hw]

/-- The inverse of a bijection between polyhedra that is affine on the faces of a finite
subdivision is affine on the faces of a finite subdivision. -/
theorem exists_subdivision_inverse {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}
    (e : K.space ≃ L.space)
    (he : ∃ T : SimplicialComplex ℝ E, T.faces.Finite ∧ T.space = K.space ∧
      ∀ s ∈ T.faces, ∃ a : E →ᵃ[ℝ] F,
        ∀ x : K.space, (x : E) ∈ convexHull ℝ (s : Set E) → (e x : F) = a x) :
    ∃ T' : SimplicialComplex ℝ F, T'.faces.Finite ∧ T'.space = L.space ∧
      ∀ u ∈ T'.faces, ∃ h : F →ᵃ[ℝ] E,
        ∀ y : L.space, (y : F) ∈ convexHull ℝ (u : Set F) → (e.symm y : E) = h y :=
  exists_subdivision_inverse_image e he

end Geometry.SimplicialComplex
