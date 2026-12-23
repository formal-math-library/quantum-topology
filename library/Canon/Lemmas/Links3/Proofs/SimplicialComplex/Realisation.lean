/-
Realisations of abstract complexes and the boundary of the standard simplex.
-/
import Canon.Lemmas.SimplicialComplex.LinearBijOn
import Canon.Lemmas.SimplicialComplex.OnFinsuppMap
import Canon.Lemmas.Topology.SpineModels.Realisation
import Canon.Topology.PiecewiseLinear.Triangulated
import Mathlib.LinearAlgebra.Finsupp.Pi

/-!
# Realisations of abstract complexes

The standard realisation of an abstract complex `P` (`PreAbstractSimplicialComplex.realization`)
lies in the finitely supported functions on the vertices.

## Main results

* `Published3.Links.realization_properFaces`, `Published3.Links.eq_properFaces_iff`: the boundary
  of the standard simplex realises the abstract complex of the nonempty proper sets of its
  vertices, and no other.
* `Published3.Links.image_mem_faces_realise_iff`, `Published3.Links.apply_mem_space_realise_iff`:
  on a finite set `ι` of vertices, the realisation `SpineModels.realise P` in `ι → ℝ` and the
  standard one in `ι →₀ ℝ` have the same faces and the same points, under the linear equivalence
  of the two spaces.
* `Published3.Links.realisePLEquiv`: that equivalence, as a piecewise linear homeomorphism.
-/

namespace Published3.Links

open Geometry.SimplicialComplex

/-- The abstract complex of the nonempty proper subsets of `Fin (n + 1)` has the boundary of the
standard `n`-simplex as its standard realisation. -/
theorem realization_properFaces (n : ℕ) :
    (properFaces n).realization = stdSimplexBoundary n :=
  rfl

/-- An abstract complex is determined by its standard realisation. -/
theorem realization_injective {V : Type*} [DecidableEq V] :
    Function.Injective (PreAbstractSimplicialComplex.realization (V := V)) := fun P Q h => by
  ext s
  rw [← image_single_mem_faces_onFinsupp P, ← image_single_mem_faces_onFinsupp Q]
  exact iff_of_eq (congrArg (_ ∈ ·.faces) h)

/-- The only abstract complex with the boundary of the standard `n`-simplex as its standard
realisation is that of the nonempty proper subsets of `Fin (n + 1)`. -/
theorem eq_properFaces_iff {n : ℕ} {P : PreAbstractSimplicialComplex (Fin (n + 1))} :
    P = properFaces n ↔ P.realization = stdSimplexBoundary n :=
  realization_injective.eq_iff.symm

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (P : PreAbstractSimplicialComplex ι)

/-- A set of points of `ι →₀ ℝ` is a face of the standard realisation exactly when its image in
`ι → ℝ` is a face of the realisation there. -/
theorem image_mem_faces_realise_iff (s : Finset (ι →₀ ℝ)) :
    s.image (Finsupp.linearEquivFunOnFinite ℝ ℝ ι) ∈ (SpineModels.realise P).faces ↔
      s ∈ P.realization.faces :=
  (Finset.image_injective (Finsupp.linearEquivFunOnFinite ℝ ℝ ι).injective).mem_set_image

/-- The linear equivalence of `ι →₀ ℝ` with `ι → ℝ` takes the polyhedron of the standard
realisation onto that of the realisation in `ι → ℝ`. -/
theorem bijOn_space_realise : Set.BijOn (Finsupp.linearEquivFunOnFinite ℝ ℝ ι)
    P.realization.space (SpineModels.realise P).space := by
  have h := (Finsupp.linearEquivFunOnFinite ℝ ℝ ι).injective.injOn.bijOn_image
    (s := P.realization.space)
  rwa [SpineModels.realise, space_imageOfInjOn]

/-- A point of `ι →₀ ℝ` lies in the standard realisation exactly when the same point of `ι → ℝ`
lies in the realisation there. -/
theorem apply_mem_space_realise_iff (x : ι →₀ ℝ) :
    Finsupp.linearEquivFunOnFinite ℝ ℝ ι x ∈ (SpineModels.realise P).space ↔
      x ∈ P.realization.space := by
  rw [← (bijOn_space_realise P).image_eq]
  exact (Finsupp.linearEquivFunOnFinite ℝ ℝ ι).injective.mem_set_image

/-- The standard realisation and the realisation in `ι → ℝ` are piecewise linearly homeomorphic,
by the linear equivalence of the two spaces. -/
noncomputable def realisePLEquiv : PLEquiv P.realization (SpineModels.realise P) :=
  PLEquiv.ofLinearBijOn (finite_faces_onFinsupp P) (SpineModels.finite_faces_realise P)
    (Finsupp.linearEquivFunOnFinite ℝ ℝ ι).toLinearMap (bijOn_space_realise P)

/-- The piecewise linear homeomorphism keeps the coordinates of a point. -/
@[simp]
theorem coe_realisePLEquiv_apply (x : P.realization.space) :
    ((realisePLEquiv P).toEquiv x : ι → ℝ) = (x : ι →₀ ℝ) :=
  rfl

end Published3.Links
