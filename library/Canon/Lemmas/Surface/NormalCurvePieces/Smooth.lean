/-
A continuous lift of a smooth curve to the triangle of a face is smooth.
-/
import Canon.Lemmas.Skein.Cut.Inverse
import Canon.Lemmas.Surface.ModelTriangle
import Canon.Lemmas.Surface.TriangleDiffeomorph

/-!
# A continuous lift through a face map is smooth

Let a curve of a surface with a smooth ideal triangulation be lifted, on a set of parameters, to
the triangle of a face: the lift is given in barycentric coordinates and is continuous on the
set.  If the curve is smooth on the set, so is the lift, at the parameters where the lift is on
a side of the triangle as well.  The reason is that the characteristic map of the face, read on
a smooth triangle, is smooth with invertible differential up to the sides, so a continuous lift
through it is smooth; and the barycentric coordinates are smooth functions on the triangle.

## Main statement

* `Surface.IdealTriangulation.IsSmooth.contDiffOn_of_faceMap_eq`
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {lam : IdealTriangulation S F E}

/-- **A continuous lift of a smooth curve through a face map is smooth.**  Let `lam` be a smooth
ideal triangulation, and let `y`, continuous on a set `s` of parameters, give in barycentric
coordinates a lift of the curve `γ` to the triangle of the face `f`.  If `γ` is smooth on `s`,
then `y` is smooth on `s`; in particular a lift on a closed interval is smooth up to the two
ends, where it may lie on the sides of the triangle. -/
theorem IsSmooth.contDiffOn_of_faceMap_eq {o : Manifold.Orientation (𝓡∂ 2) S}
    (h : lam.IsSmooth (𝓡∂ 2) o) {γ : ℝ → S} {s : Set ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ s) {f : F} {y : ℝ → Fin 3 → ℝ}
    (hy : ContinuousOn y s)
    (hl : ∀ t ∈ s, ∃ h : y t ∈ idealTriangle, lam.faceMap f ⟨y t, h⟩ = γ t) :
    ContDiffOn ℝ ∞ y s := by
  -- the characteristic map of the face, read on the model triangle, is an immersion
  obtain ⟨χ, hχ⟩ := lam.exists_isFaceMapFamily ModelTriangle.triangulation.{0}
  have hj : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (χ f) :=
    hχ.contMDiff ModelTriangle.isSmooth_triangulation h f
  have hd : ∀ x, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) (χ f) x) := fun x => by
    obtain ⟨A, hA, -⟩ := hχ.preserves ModelTriangle.isSmooth_triangulation h f x
    have hA' : ⇑(mfderiv (𝓡∂ 2) (𝓡∂ 2) (χ f) x) = A := funext fun v => (hA v).symm
    rw [hA']
    exact A.injective
  -- the lift to the model triangle
  set g : ℝ → ModelTriangle.{0} := fun t =>
    IdealRealization.mkOfPlane modelTriangleSide PUnit.unit (y t) with hg
  have hgm : ∀ t ∈ s, ∃ h1 : y t ∈ idealTriangle,
      g t = ModelTriangle.triangulation.faceMap () ⟨y t, h1⟩ := fun t ht =>
    ⟨(hl t ht).1, IdealRealization.mkOfPlane_of_mem PUnit.unit (hl t ht).1⟩
  have hgc : ContinuousOn g s :=
    (IdealRealization.continuousOn_mkOfPlane modelTriangleSide PUnit.unit).comp hy
      fun t ht => (hl t ht).1
  have hgl : ∀ t ∈ s, (χ f ∘ g) t = γ t := fun t ht => by
    obtain ⟨h1, h2⟩ := hgm t ht
    rw [Function.comp_apply, h2, hχ f ⟨y t, h1⟩]
    exact (hl t ht).2
  have hgs : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ g s :=
    Skein.contMDiffOn_of_comp hj hd hgc (hγ.congr hgl)
  -- the plane coordinates of the model triangle
  obtain ⟨pl, hpl, hplv⟩ := ModelTriangle.isSmooth_triangulation.{0}.exists_contMDiff_planeChart
    () fun _ _ hpq => hpq
  have hpg : ContDiffOn ℝ ∞ (pl ∘ g) s :=
    contMDiffOn_iff_contDiffOn.1 (hpl.comp_contMDiffOn hgs)
  have hp : ContDiff ℝ ∞ planeToTriangle := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · change ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 2) => 1 - p 0 - p 1
      fun_prop
    · change ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 2) => p 0
      fun_prop
    · change ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 2) => p 1
      fun_prop
  refine (hp.comp_contDiffOn hpg).congr fun t ht => ?_
  obtain ⟨h1, h2⟩ := hgm t ht
  rw [Function.comp_apply, Function.comp_apply, h2, hplv ⟨y t, h1⟩,
    planeToTriangle_triangleToPlane h1]

end IdealTriangulation

end Surface
