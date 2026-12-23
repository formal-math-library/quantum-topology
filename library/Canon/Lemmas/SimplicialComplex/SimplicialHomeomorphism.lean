/-
Piecewise linear homeomorphisms are simplicial on subdivisions.
-/
import Canon.Lemmas.ComparisonTheorems.OrientedPL.Subdivision
import Canon.Lemmas.HandleCalculus.Collapse.Image

/-!
# Piecewise linear homeomorphisms and simplicial isomorphisms of subdivisions

* `Geometry.SimplicialComplex.nonempty_plEquiv_iff_exists_subdivisions`: two finite complexes are
  piecewise linearly homeomorphic exactly when some bijection of their polyhedra is simplicial from
  a subdivision of the one to a subdivision of the other.
-/

open Set

namespace Geometry.SimplicialComplex

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- **Piecewise linear homeomorphisms are simplicial on subdivisions.**  Two finite complexes `K`
and `L` are piecewise linearly homeomorphic exactly when there are a subdivision `T` of `K`, a
subdivision `T'` of `L` and a bijection of the polyhedra that is affine on every simplex of `T` and
takes the simplices of `T` to those of `T'`. -/
theorem nonempty_plEquiv_iff_exists_subdivisions [DecidableEq F] {K : SimplicialComplex ℝ E}
    {L : SimplicialComplex ℝ F} (hK : K.faces.Finite) (hL : L.faces.Finite) :
    Nonempty (PLEquiv K L) ↔
      ∃ (T : SimplicialComplex ℝ E) (T' : SimplicialComplex ℝ F) (f : E → F),
        (T.faces.Finite ∧ T.space = K.space ∧
          ∀ s ∈ T.faces, ∃ t ∈ K.faces, convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)) ∧
        (T'.faces.Finite ∧ T'.space = L.space ∧
          ∀ s ∈ T'.faces, ∃ t ∈ L.faces, convexHull ℝ (s : Set F) ⊆ convexHull ℝ (t : Set F)) ∧
        BijOn f K.space L.space ∧ T'.faces = (fun s => s.image f) '' T.faces ∧
        ∀ s ∈ T.faces, ∃ a : E →ᵃ[ℝ] F, EqOn f a (convexHull ℝ (s : Set E)) := by
  classical
  constructor
  · rintro ⟨e⟩
    obtain ⟨T, hT, hTK, hsub, himg⟩ :=
      ComparisonTheorems.OrientedPL.exists_subdivision_into hL e.isPLMap_toFun
    choose! t ht a ha using himg
    have hsK : ∀ s ∈ T.faces, convexHull ℝ (s : Set E) ⊆ K.space := fun s hs =>
      hTK ▸ T.convexHull_subset_space hs
    set f : E → F := fun x => if h : x ∈ K.space then (e.toEquiv ⟨x, h⟩ : F) else 0 with hf
    have hfe : ∀ x (h : x ∈ K.space), f x = e.toEquiv ⟨x, h⟩ := fun x h => dif_pos h
    have hbij : BijOn f K.space L.space := by
      refine ⟨fun x hx => hfe x hx ▸ (e.toEquiv ⟨x, hx⟩).2, fun x hx y hy h => ?_, fun y hy => ?_⟩
      · rw [hfe x hx, hfe y hy] at h
        exact congrArg Subtype.val (e.toEquiv.injective (Subtype.ext h))
      · exact ⟨e.toEquiv.symm ⟨y, hy⟩, (e.toEquiv.symm ⟨y, hy⟩).2, by simp [hfe]⟩
    have haff : ∀ s ∈ T.faces, EqOn f (a s) (convexHull ℝ (s : Set E)) := fun s hs x hx =>
      (hfe x (hsK s hs hx)).trans (ha s hs ⟨x, hsK s hs hx⟩ hx).1
    obtain ⟨img, h, -⟩ := HandleCalculus.exists_imageComplex T f (hTK ▸ hbij.injOn)
      fun s hs => ⟨a s, haff s hs⟩
    obtain ⟨h₁, h₂⟩ := h T subset_rfl
    refine ⟨T, img T, f, ⟨hT, hTK, hsub⟩, ⟨h₁ ▸ hT.image _, ?_, ?_⟩, hbij, h₁,
      fun s hs => ⟨a s, haff s hs⟩⟩
    · rw [h₂, hTK, hbij.image_eq]
    · rw [h₁]
      rintro _ ⟨s, hs, rfl⟩
      refine ⟨t s, ht s hs, convexHull_min (fun y hy => ?_) (convex_convexHull ℝ _)⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      have hx' := subset_convexHull ℝ (s : Set E) hx
      rw [haff s hs hx']
      exact (ha s hs ⟨x, hsK s hs hx'⟩ hx').2
  · rintro ⟨T, -, f, ⟨hT, hTK, -⟩, -, hbij, -, haff⟩
    have hpl : ∃ T : SimplicialComplex ℝ E, T.faces.Finite ∧ T.space = K.space ∧
        ∀ s ∈ T.faces, ∃ a : E →ᵃ[ℝ] F, ∀ x : K.space, (x : E) ∈ convexHull ℝ (s : Set E) →
          (hbij.equiv f x : F) = a x :=
      ⟨T, hT, hTK, fun s hs => (haff s hs).imp fun a ha x hx => ha hx⟩
    exact ⟨⟨hbij.equiv f, ⟨hK, hpl⟩, ⟨hL, exists_subdivision_inverse _ hpl⟩⟩⟩

end Geometry.SimplicialComplex
