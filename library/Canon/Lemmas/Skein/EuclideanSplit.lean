/-
The thickened Euclidean plane and Euclidean 3-space: the inverse of the splitting.
-/
import Canon.Lemmas.Skein.Algebra
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.SurfaceChart

/-!
# The thickened Euclidean plane is Euclidean 3-space

The splitting `p ↦ (!₂[p 0, p 1], p 2)` of `ℝ³` into the plane of the first two coordinates and
the line of the third preserves orientation (`Skein.preserves_splitEuclidean`).  This file gives
its inverse `Skein.joinEuclidean`, which is smooth, injective and orientation-preserving, so that
it induces a linear map from the skein algebra of the Euclidean plane to the skein module of
`ℝ³` sending the class of the image of a framed link under the splitting back to the class of
the link.  Hence framed links of `ℝ³` with different classes have images with different classes
in the skein algebra of the plane.

## Main definitions and results

* `Skein.joinEuclidean`, `Skein.joinEuclidean_split`, `Skein.split_joinEuclidean`: the inverse of
  the splitting.
* `Skein.contMDiff_joinEuclidean`, `Skein.injective_joinEuclidean`,
  `Skein.preserves_joinEuclidean`: it is smooth, injective and orientation-preserving.
* `Skein.contMDiff_splitEuclidean`, `Skein.injective_splitEuclidean`: the splitting is smooth and
  injective.
* `Skein.SkeinModule.mk_ne_mk_of_image_splitEuclidean`: different classes in `ℝ³` give different
  classes in the thickened plane.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-- The identification of the thickened Euclidean plane with `ℝ³`: the point at the height `t`
over the point `x` of the plane is sent to `(x 0, x 1, t)`. -/
def joinEuclidean (q : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q.1 0, q.1 1, q.2]

/-- Joining after splitting is the identity of `ℝ³`. -/
theorem joinEuclidean_split (p : EuclideanSpace ℝ (Fin 3)) :
    joinEuclidean ((!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)), p 2) = p := by
  ext i
  fin_cases i <;> simp [joinEuclidean]

/-- Splitting after joining is the identity of the thickened plane. -/
theorem split_joinEuclidean (q : EuclideanSpace ℝ (Fin 2) × ℝ) :
    ((!₂[joinEuclidean q 0, joinEuclidean q 1] : EuclideanSpace ℝ (Fin 2)), joinEuclidean q 2) =
      q := by
  refine Prod.ext ?_ (by simp [joinEuclidean])
  ext i
  fin_cases i <;> simp [joinEuclidean]

/-- The identification `Skein.joinEuclidean` is injective. -/
theorem injective_joinEuclidean : Function.Injective joinEuclidean := fun q q' h => by
  rw [← split_joinEuclidean q, ← split_joinEuclidean q', h]

/-- The identification `Skein.joinEuclidean` is smooth, as a map of normed spaces. -/
theorem contDiff_joinEuclidean : ContDiff ℝ ∞ joinEuclidean := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).comp
      contDiff_fst
  · exact ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).comp
      contDiff_fst
  · exact contDiff_snd

/-- The identification `Skein.joinEuclidean` is smooth, as a map of manifolds. -/
theorem contMDiff_joinEuclidean : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ joinEuclidean := by
  have h := contDiff_joinEuclidean.contMDiff
  rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h

/-- The identification `Skein.joinEuclidean` carries the orientation of the thickened plane to the
standard orientation of `ℝ³`. -/
theorem preserves_joinEuclidean :
    (thickenedOrientation (Manifold.Orientation.euclidean 2)).Preserves
      (Manifold.Orientation.euclidean 3) joinEuclidean := by
  intro q
  have hid : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      (joinEuclidean ∘ fun p : EuclideanSpace ℝ (Fin 3) =>
        ((!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)), p 2)) (joinEuclidean q) := by
    have h : (joinEuclidean ∘ fun p : EuclideanSpace ℝ (Fin 3) =>
        ((!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)), p 2)) = id := funext joinEuclidean_split
    rw [h]
    exact Manifold.Orientation.preservesAt_id _ _
  have key := Manifold.Orientation.PreservesAt.of_comp_right
    (preserves_splitEuclidean (joinEuclidean q)) hid
    (contMDiff_joinEuclidean.mdifferentiableAt (by simp))
    (hasMFDerivAt_splitEuclidean (joinEuclidean q)).mdifferentiableAt
  rwa [split_joinEuclidean] at key

section Transport

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The splitting `p ↦ (!₂[p 0, p 1], p 2)` of `ℝ³` is smooth. -/
theorem contMDiff_splitEuclidean :
    ContMDiff (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : EuclideanSpace ℝ (Fin 3) => ((!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)), p 2)) := by
  have h : ContDiff ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin 3) => ((!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)), p 2)) :=
    (planeCoordinates.prod (EuclideanSpace.proj (2 : Fin 3))).contDiff
  have h' := h.contMDiff
  rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h'

/-- The splitting `p ↦ (!₂[p 0, p 1], p 2)` of `ℝ³` is injective. -/
theorem injective_splitEuclidean : Function.Injective
    (fun p : EuclideanSpace ℝ (Fin 3) => ((!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)), p 2)) :=
  Function.LeftInverse.injective joinEuclidean_split

/-- **Classes of framed links of `ℝ³` that differ stay different in the thickened plane.**  If two
framed links `K`, `K'` of Euclidean 3-space have different classes in its skein module, then
framed links `L`, `L'` of the thickened Euclidean plane whose underlying sets are the images of
`K` and `K'` under the splitting `p ↦ (!₂[p 0, p 1], p 2)` have different classes in the skein
algebra of the plane. -/
theorem SkeinModule.mk_ne_mk_of_image_splitEuclidean
    {K K' : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    {L L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hL : (L : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) =
      (fun p : EuclideanSpace ℝ (Fin 3) => ((!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)), p 2)) ''
        (K : Set (EuclideanSpace ℝ (Fin 3))))
    (hL' : (L' : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) =
      (fun p : EuclideanSpace ℝ (Fin 3) => ((!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)), p 2)) ''
        (K' : Set (EuclideanSpace ℝ (Fin 3))))
    (h : SkeinModule.mk (Manifold.Orientation.euclidean 3) R A K ≠
      SkeinModule.mk (Manifold.Orientation.euclidean 3) R A K') :
    SkeinModule.mk (thickenedOrientation (Manifold.Orientation.euclidean 2)) R A L ≠
      SkeinModule.mk (thickenedOrientation (Manifold.Orientation.euclidean 2)) R A L' := by
  have key : ∀ {K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
      {L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ)},
      (L : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) =
        (fun p : EuclideanSpace ℝ (Fin 3) => ((!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)), p 2)) ''
          (K : Set (EuclideanSpace ℝ (Fin 3))) →
      SkeinModule.map (thickenedOrientation (Manifold.Orientation.euclidean 2))
          (Manifold.Orientation.euclidean 3) R A joinEuclidean
          (SkeinModule.mk (thickenedOrientation (Manifold.Orientation.euclidean 2)) R A L) =
        SkeinModule.mk (Manifold.Orientation.euclidean 3) R A K := fun {K L} hL => by
    refine SkeinModule.map_mk_of_coe_eq contMDiff_joinEuclidean injective_joinEuclidean
      preserves_joinEuclidean ?_
    rw [hL, image_image]
    simp only [joinEuclidean_split, image_id']
  intro heq
  exact h (by rw [← key hL, ← key hL', heq])

end Transport

end Skein
