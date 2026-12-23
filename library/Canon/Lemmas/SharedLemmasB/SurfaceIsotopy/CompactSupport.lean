import Canon.Lemmas.SharedLemmasB.SurfaceIsotopy
import Canon.Lemmas.SurfaceDiagram.HalfPlane
import Canon.Skein.AmbientIsotopyB

/-!
# Isotopies of a surface with compact support

`Surface.SmoothIsotopic` moves subsets of a surface by any smooth isotopy, `Skein.AmbientIsotopic`
by those with compact support.  On a compact surface the two relations agree.  On the half-plane
they do not: a translation moves a ray to a parallel one, and no isotopy with compact support does.
-/

open scoped Manifold ContDiff
open Set Skein SurfaceDiagram

namespace SharedLemmasB

section Surface

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F] {C D : Set F}

/-- An isotopy with compact support is a smooth isotopy of the surface. -/
theorem smoothIsotopic_of_ambientIsotopic (h : Skein.AmbientIsotopic (𝓡∂ 2) C D) :
    Surface.SmoothIsotopic C D :=
  let ⟨Φ, h1, h0, _, hD⟩ := h
  ⟨Φ, h1, h0, hD⟩

/-- On a compact surface every smooth isotopy has compact support. -/
theorem smoothIsotopic_iff_ambientIsotopic [CompactSpace F] :
    Surface.SmoothIsotopic C D ↔ Skein.AmbientIsotopic (𝓡∂ 2) C D :=
  ⟨fun ⟨Φ, h1, h0, hD⟩ =>
    ⟨Φ, h1, h0, ⟨univ, isCompact_univ, fun _ _ hx => absurd (mem_univ _) hx⟩, hD⟩,
    smoothIsotopic_of_ambientIsotopic⟩

end Surface

attribute [local instance] t2Space_halfPlane

/-- A translation of the half-plane moves a ray to a parallel one. -/
theorem smoothIsotopic_ray :
    Surface.SmoothIsotopic {x : EuclideanHalfSpace 2 | x.1 1 = 0} {x | x.1 1 = 1} := by
  let v : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have h (t : ℝ) (x : EuclideanHalfSpace 2) :
      (slide v (by simp [v]) (t, x)).2.1 = x.1 + t • v := rfl
  refine ⟨slide v (by simp [v]), fun _ => rfl, fun p => Prod.ext rfl (Subtype.ext ?_), ?_⟩
  · rw [h, zero_smul, add_zero]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change (slide v _ (1, x)).2.1 1 = 1
    rw [h]
    simp [v, show x.1 1 = 0 from hx]
  · intro hy
    refine ⟨⟨y.1 - v, by simpa [v] using y.2⟩, ?_, Subtype.ext ?_⟩
    · simp [v, show y.1 1 = 1 from hy]
    · rw [h, one_smul, sub_add_cancel]

/-- No isotopy with compact support does. -/
theorem not_ambientIsotopic_ray :
    ¬ Skein.AmbientIsotopic (𝓡∂ 2) {x : EuclideanHalfSpace 2 | x.1 1 = 0} {x | x.1 1 = 1} := by
  rintro ⟨Φ, -, -, ⟨K, hK, hΦ⟩, hD⟩
  obtain ⟨r, hr⟩ := (hK.image (f := fun x : EuclideanHalfSpace 2 => x.1 0)
    (by fun_prop)).bddAbove
  let x : EuclideanHalfSpace 2 := ⟨!₂[|r| + 1, 0], by simpa using by positivity⟩
  have hx : x ∉ K := fun h => by
    have h1 : |r| + 1 ≤ r := hr (mem_image_of_mem _ h)
    linarith [le_abs_self r]
  have h : (Φ (1, x)).2.1 1 = 1 := by
    have := mem_image_of_mem (fun x => (Φ (1, x)).2) (show x ∈ {x | x.1 1 = 0} by simp [x])
    rwa [hD] at this
  rw [hΦ 1 x hx] at h
  simp [x] at h

end SharedLemmasB
