/-
An oriented coordinate ball in the thickened closed half-plane.
-/
import Canon.Skein.Algebra
import Canon.Lemmas.Skein.HalfPlaneBand
import Canon.Lemmas.Skein.SurfaceChart
import Canon.Lemmas.Skein.TrivialKnot
import Canon.Lemmas.Skein.Embedding
import Canon.Lemmas.Manifold.Orientation.Descent

/-!
# An oriented coordinate ball in the thickened closed half-plane

The closed half-plane `EuclideanHalfSpace 2` carries the orientation of the plane, and the map
`(u, v) ↦ (exp u, v)` is an orientation-preserving chart of its interior by the plane.
Thickened, it gives an explicit oriented coordinate ball of `EuclideanHalfSpace 2 × ℝ`, in which
skein relations of the half-plane can be exhibited.

## Main definitions and results

* `Skein.HalfPlaneBand.halfPlaneOrientation`: the standard orientation of the closed half-plane.
* `Skein.HalfPlaneBand.halfPlaneChart`, `Skein.HalfPlaneBand.preserves_halfPlaneChart`: the
  chart `(u, v) ↦ (exp u, v)` preserves orientation.
* `Skein.HalfPlaneBand.halfPlaneBall`, `Skein.HalfPlaneBand.isOrientedBall_halfPlaneBall`: the
  oriented coordinate ball `(u, v, w) ↦ ((exp u, v), w)` of the thickened half-plane.
* `Skein.HalfPlaneBand.disjoint_image_standardBall`: the image of the standard ball misses every
  set of points at heights outside `[-3, 3]`.
* `Skein.HalfPlaneBand.isBandFamily_halfPlaneBall_tiltedBand`: the trivial framed knot of the
  coordinate ball.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.HalfPlaneBand

/-- The standard orientation of the closed half-plane: every tangent space is the plane, with
the orientation of its standard basis, as for `Manifold.Orientation.euclidean 2`. -/
def halfPlaneOrientation : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2) :=
  Manifold.Orientation.ofModel (𝓡∂ 2)
    (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2))
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation)

/-- A chart of the open half-plane by the plane: the point `(u, v)` goes to `(exp u, v)`. -/
def halfPlaneChart (q : EuclideanSpace ℝ (Fin 2)) : EuclideanHalfSpace 2 :=
  pt (Real.exp (q 0)) (q 1)

/-- The chart is smooth. -/
theorem contMDiff_halfPlaneChart : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ halfPlaneChart := by
  have h := contMDiffOn_pt (E' := EuclideanSpace ℝ (Fin 2)) (n := ∞) (T := univ)
    (x := fun q => Real.exp (q 0)) (y := fun q => q 1)
    (by fun_prop) (by fun_prop) (fun q _ => (Real.exp_pos _).le)
  exact contMDiffOn_univ.1 h

/-- The differential of the chart at `x` is the diagonal map with entries `exp (x 0)` and `1`. -/
theorem mfderiv_halfPlaneChart (x : EuclideanSpace ℝ (Fin 2)) :
    mfderiv (𝓡 2) (𝓡∂ 2) halfPlaneChart x =
      planeMap (Real.exp (x 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)))
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) := by
  have hx : HasFDerivWithinAt (fun q : EuclideanSpace ℝ (Fin 2) => Real.exp (q 0))
      (Real.exp (x 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) univ x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.exp).hasFDerivWithinAt
  have hy : HasFDerivWithinAt (fun q : EuclideanSpace ℝ (Fin 2) => q 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) univ x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.hasFDerivWithinAt
  have h := hasMFDerivWithinAt_pt (mem_univ x) hx hy (fun q _ => (Real.exp_pos _).le)
  exact (hasMFDerivWithinAt_univ.1 h).mfderiv

/-- The determinant of the differential of the chart. -/
theorem det_planeMap_exp (x : EuclideanSpace ℝ (Fin 2)) :
    LinearMap.det ((planeMap (Real.exp (x 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)))
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = Real.exp (x 0) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, planeMap_apply_zero, planeMap_apply_one]

/-- The chart preserves orientation. -/
theorem preserves_halfPlaneChart :
    (Manifold.Orientation.euclidean 2).Preserves halfPlaneOrientation halfPlaneChart := fun x =>
  Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl (mfderiv_halfPlaneChart x)
    (by rw [det_planeMap_exp]; exact Real.exp_pos _)

/-- The chart is injective. -/
theorem injective_halfPlaneChart : Function.Injective halfPlaneChart := by
  intro q q' h
  rw [halfPlaneChart, halfPlaneChart, pt_eq_iff, max_eq_left (Real.exp_pos _).le,
    max_eq_left (Real.exp_pos _).le] at h
  ext k
  fin_cases k
  · exact Real.exp_injective h.1
  · exact h.2

/-- An oriented coordinate ball of the thickened closed half-plane: the point `(u, v, w)` of
`ℝ³` goes to the point over `(exp u, v)` at height `w`. -/
def halfPlaneBall (p : EuclideanSpace ℝ (Fin 3)) : EuclideanHalfSpace 2 × ℝ :=
  (halfPlaneChart !₂[p 0, p 1], p 2)

/-- The map `halfPlaneBall` parametrises an oriented coordinate ball of the thickened closed
half-plane. -/
theorem isOrientedBall_halfPlaneBall :
    IsOrientedBall (thickenedOrientation halfPlaneOrientation) halfPlaneBall :=
  isOrientedBall_surfaceChart contMDiff_halfPlaneChart preserves_halfPlaneChart
    (injective_halfPlaneChart.injOn)

/-- The height of the point `halfPlaneBall p` is the third coordinate of `p`. -/
theorem halfPlaneBall_snd (p : EuclideanSpace ℝ (Fin 3)) : (halfPlaneBall p).2 = p 2 := rfl

/-- The coordinate ball in terms of the coordinates of the half-plane. -/
theorem halfPlaneBall_eq_band (p : EuclideanSpace ℝ (Fin 3)) :
    halfPlaneBall p = band (fun p : EuclideanSpace ℝ (Fin 3) => Real.exp (p 0)) (fun p => p 1)
      (fun p => p 2) p := by
  simp [halfPlaneBall, halfPlaneChart, band]

/-- The coordinate ball is injective on all of `ℝ³`. -/
theorem injective_halfPlaneBall : Function.Injective halfPlaneBall := by
  intro p q h
  have h1 : (!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)) = !₂[q 0, q 1] :=
    injective_halfPlaneChart (congrArg Prod.fst h)
  have h2 : p 2 = q 2 := congrArg Prod.snd h
  ext k
  fin_cases k
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h1
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h1
  · exact h2

/-- The coordinate ball lies in the interior of the thickened half-plane. -/
theorem halfPlaneBall_notMem_boundary (p : EuclideanSpace ℝ (Fin 3)) :
    halfPlaneBall p ∉ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ) := by
  rw [halfPlaneBall_eq_band, band_mem_boundary_iff, not_le]
  exact Real.exp_pos _

/-- The image of the standard ball lies at heights between `-3` and `3`. -/
theorem abs_snd_le_of_mem_image_standardBall {q : EuclideanHalfSpace 2 × ℝ}
    (hq : q ∈ halfPlaneBall '' standardBall) : |q.2| ≤ 3 := by
  obtain ⟨p, hp, rfl⟩ := hq
  exact hp 2

/-- The image of the standard ball misses every set all of whose points have height outside
`[-3, 3]`. -/
theorem disjoint_image_standardBall {L : Set (EuclideanHalfSpace 2 × ℝ)}
    (hL : ∀ q ∈ L, 3 < |q.2|) : Disjoint (halfPlaneBall '' standardBall) L :=
  Set.disjoint_left.2 fun q hq hqL =>
    absurd (abs_snd_le_of_mem_image_standardBall hq) (not_le.2 (hL q hqL))

/-- The image of a tilted standard annulus under the coordinate ball is an embedded annulus in
the thickened half-plane: a trivial framed knot. -/
theorem isBandFamily_halfPlaneBall_tiltedBand (a : ℝ) :
    IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (fun (_ : Fin 1) (p : ℝ × ℝ) => halfPlaneBall (tiltedBand a p)) :=
  (isBandFamily_tiltedBand a).comp_of_preserves isOrientedBall_halfPlaneBall.1
    injective_halfPlaneBall isOrientedBall_halfPlaneBall.2.1

/-- The flat trivial knot of the coordinate ball is the image of the standard annulus. -/
theorem bandSet_halfPlaneBall_tiltedBand_zero :
    bandSet (fun (_ : Fin 1) (p : ℝ × ℝ) => halfPlaneBall (tiltedBand 0 p)) =
      halfPlaneBall '' standardAnnulus := by
  rw [bandSet_comp halfPlaneBall fun _ : Fin 1 => tiltedBand 0, bandSet_tiltedBand_zero]

end Skein.HalfPlaneBand
