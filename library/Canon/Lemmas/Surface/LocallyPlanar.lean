/-
Surfaces which are and which are not locally planar.
-/
import Canon.Surface.LocallyPlanar
import Canon.Lemmas.FurtherNotions.LocallyPlanar.Comparison
import Canon.Lemmas.FurtherNotions.LocallyPlanar.EdgeEnds
import Canon.Lemmas.Surface.TetrahedralSphereType
import Canon.Lemmas.Surface.TypeGenus

/-!
# Locally planar surfaces: examples

To show that a surface is locally planar it is enough to know the corners of the triangles of one
ideal triangulation: the two corners of each side have to be different, and a pair of punctures may
be joined by one edge only.  So the tetrahedron shows it for the sphere with four punctures.  Local
planarity is a property of the genus and the number of punctures, as homeomorphisms carry
triangulations and the ends of their edges along.

## Main results

* `Surface.isLocallyPlanar_of_corners`, `Surface.IsLocallyPlanar.of_isPuncturedSurface`.
* `Surface.TetrahedralSphere.isLocallyPlanar_val`.
* `Surface.not_isLocallyPlanar_of_three`.
-/

open Set Topology FurtherNotions.LocallyPlanar

namespace Surface

section

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}

/-- **A triangulation with known corners**: the side `k` of the triangle `f` goes from `c f k` to
`c f (k + 1)`.  If these are different, and determine the edge on which the side lies, then the
surface is locally planar. -/
theorem isLocallyPlanar_of_corners (h : IsPuncturedSurface ι g n) (hgn : ¬ (g = 0 ∧ n = 3))
    {F E : Type} (T : IdealTriangulation S F E) {c : F → Fin 3 → Sbar}
    (hc : ∀ f k, T.ends ι (T.side f k) = {c f k, c f (k + 1)})
    (h1 : ∀ f k, c f k ≠ c f (k + 1))
    (h2 : ∀ f k f' k', ({c f k, c f (k + 1)} : Set Sbar) = {c f' k', c f' (k' + 1)} →
      T.side f k = T.side f' k') : IsLocallyPlanar ι := by
  refine ⟨⟨g, n, h, hgn⟩, F, E, T, fun a ha => ?_, fun a b hab => ?_⟩
  · obtain ⟨f, k, rfl⟩ := T.side_surjective a
    rw [hc] at ha
    exact h1 f k (ha (mem_insert _ _) (mem_insert_of_mem _ rfl))
  · obtain ⟨f, k, rfl⟩ := T.side_surjective a
    obtain ⟨f', k', rfl⟩ := T.side_surjective b
    simp only [hc] at hab
    exact h2 f k f' k' hab

variable {S' Sbar' : Type*} [TopologicalSpace S'] [TopologicalSpace Sbar'] {ι' : S' → Sbar'}

/-- The ends of the edges of a triangulation that is carried to another surface. -/
theorem IdealTriangulation.ends_congr {F E : Type*} (T : IdealTriangulation S F E)
    {H : Sbar ≃ₜ Sbar'} {e : S ≃ₜ S'} (he : ∀ x, H (ι x) = ι' (e x)) (a : E) :
    (T.congr e).ends ι' a = H '' T.ends ι a := by
  have hι : H ∘ ι = ι' ∘ e := funext he
  have h1 : ι' '' (T.congr e).edgeSet a = H '' (ι '' T.edgeSet a) := by
    rw [T.congr_edgeSet, ← image_comp, ← image_comp, hι]
  have h2 : (range ι')ᶜ = H '' (range ι)ᶜ := by
    rw [image_compl_eq H.bijective, ← range_comp, hι, e.surjective.range_comp]
  rw [ends, ends, h1, h2, ← H.image_closure, ← image_inter H.injective]

/-- **Local planarity depends on the type only**, the genus and the number of punctures. -/
theorem IsLocallyPlanar.of_isPuncturedSurface (h : IsLocallyPlanar ι)
    (hS : IsPuncturedSurface ι g n) (hS' : IsPuncturedSurface ι' g n) : IsLocallyPlanar ι' := by
  obtain ⟨H, e, he⟩ := exists_homeomorph_comp hS hS'
  obtain ⟨⟨g₀, n₀, h₀, hgn⟩, F, E, T, hloop, hpair⟩ := h
  have hends : (T.congr e).ends ι' = image H ∘ T.ends ι := funext fun a => T.ends_congr he a
  have hg : g₀ = g := h₀.1.genus_unique hS.1
  have hn : n₀ = n := h₀.2.2.2.symm.trans hS.2.2.2
  refine ⟨⟨g, n, hS', hg ▸ hn ▸ hgn⟩, F, E, T.congr e, fun a ha => hloop a ?_, ?_⟩
  · rw [hends] at ha
    exact H.injective.subsingleton_image_iff.1 ha
  · rw [hends]
    exact H.injective.image_injective.comp hpair

end

/-- **Example**: the sphere with four punctures is locally planar. -/
theorem TetrahedralSphere.isLocallyPlanar_val :
    IsLocallyPlanar
      (Subtype.val : ↥((TetrahedralSphere.corners : Set TetrahedralSphere.Space)ᶜ) →
        TetrahedralSphere.Space) := by
  have hedge : ∀ f k f' k', s(vertex f k, vertex f (k + 1)) = s(vertex f' k', vertex f' (k' + 1)) →
      side f k = side f' k' := by decide
  refine isLocallyPlanar_of_corners isPuncturedSurface_val (by simp) triangulation
    (c := fun f k => corner (vertex f k)) (fun f k => ?_) (fun f k => corner_injective.ne ?_)
    fun f k f' k' h => hedge f k f' k' ?_
  · rw [← map_single, ← map_single]
    refine closure_edgeSet_inter triangulation continuous_map (fun _ _ => rfl) (fun f k => ?_) f k
    rw [Subtype.range_coe, notMem_compl_iff, map_mem_corners_iff]
    exact ⟨k, Pi.single_eq_same k 1⟩
  · revert f k
    decide
  · rwa [pair_eq_pair_iff, corner_injective.eq_iff, corner_injective.eq_iff,
      corner_injective.eq_iff, corner_injective.eq_iff, ← Sym2.eq_iff] at h

/-- **A failure**: the sphere with three punctures is not locally planar. -/
theorem not_isLocallyPlanar_of_three {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
    {ι : S → Sbar} (h : IsPuncturedSurface ι 0 3) : ¬ IsLocallyPlanar ι := by
  rintro ⟨⟨g, n, h', hne⟩, -⟩
  exact hne ⟨h'.1.genus_unique h.1, h'.2.2.2.symm.trans h.2.2.2⟩

end Surface
