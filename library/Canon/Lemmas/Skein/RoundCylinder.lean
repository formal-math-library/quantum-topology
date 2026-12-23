/-
The round cylinder over the unit circle of the plane is a trivial framed knot.
-/
import Canon.Lemmas.Skein.CylinderBands
import Canon.Lemmas.Skein.TrivialKnot

/-!
# The round cylinder is a trivial framed knot

In the thickened plane `(ℝ × ℝ) × ℝ` the round cylinder over the unit circle, between the heights
`-1` and `1`, is the image of a vertical cylinder of `ℝ³` under a linear isomorphism. Hence it is
a trivial framed knot: in the Kauffman bracket skein module of the thickened plane, for any
orientation, its class is `-(A² + A⁻²)` times the class of the empty link.

## Main definitions and results

* `Skein.cylinderChart`: the linear isomorphism `(x, y, z) ↦ ((2x/3, 2y/3), 2z)`.
* `Skein.cylinderChart_tiltedBand`: it carries the vertical cylinder `Skein.tiltedBand (π / 2)`
  to the round cylinder over the unit circle.
* `Skein.SkeinModule.mk_roundCylinder`: the class of the round cylinder.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

/-- The linear map of `ℝ³` onto the thickened plane that carries the vertical cylinder around the
circle of radius `3 / 2`, between the heights `-1 / 2` and `1 / 2`, to the cylinder around the
unit circle between the heights `-1` and `1`. -/
noncomputable def cylinderChart (p : EuclideanSpace ℝ (Fin 3)) : (ℝ × ℝ) × ℝ :=
  ((2 / 3 * p 0, 2 / 3 * p 1), 2 * p 2)

/-- The map `cylinderChart` carries the vertical cylinder `tiltedBand (π / 2)` to the vertical
band of half-height `1` over the unit circle at height `0`. -/
theorem cylinderChart_tiltedBand (p : ℝ × ℝ) :
    cylinderChart (tiltedBand (Real.pi / 2) p) =
      verticalBand unitCircleCurve (fun _ => 0) 1 p := by
  rw [tiltedBand_pi_div_two]
  simp only [cylinderChart, verticalBand_apply, unitCircleCurve, zero_add, one_mul]
  refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp <;> ring

/-- The map `cylinderChart` is injective. -/
theorem injective_cylinderChart : Function.Injective cylinderChart := by
  intro p q h
  simp only [cylinderChart, Prod.mk.injEq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  ext i
  fin_cases i
  · show p 0 = q 0
    linarith
  · show p 1 = q 1
    linarith
  · show p 2 = q 2
    linarith

/-- The map `cylinderChart` is smooth. -/
theorem contMDiff_cylinderChart :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ cylinderChart := by
  have h1 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => (2 / 3 * p 0, 2 / 3 * p 1) := by
    fun_prop
  have h2 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => 2 * p 2 := by fun_prop
  exact h1.contMDiff.prodMk h2.contMDiff

/-- The differential of `cylinderChart`. -/
theorem hasMFDerivAt_cylinderChart (x : EuclideanSpace ℝ (Fin 3)) :
    HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) cylinderChart x
      ((((2 / 3 : ℝ) • (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).prod
        ((2 / 3 : ℝ) • (EuclideanSpace.proj (1 : Fin 3)))).prod
          ((2 : ℝ) • (EuclideanSpace.proj (2 : Fin 3)))) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ × ℝ)
      (fun p : EuclideanSpace ℝ (Fin 3) => (2 / 3 * p 0, 2 / 3 * p 1)) x
      (((2 / 3 : ℝ) • (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).prod
        ((2 / 3 : ℝ) • (EuclideanSpace.proj (1 : Fin 3)))) :=
    hasMFDerivAt_iff_hasFDerivAt.2
      ((((2 / 3 : ℝ) • (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).prod
        ((2 / 3 : ℝ) • (EuclideanSpace.proj (1 : Fin 3)))).hasFDerivAt (x := x))
  have h2 : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ)
      (fun p : EuclideanSpace ℝ (Fin 3) => 2 * p 2) x
      ((2 : ℝ) • (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) :=
    hasMFDerivAt_iff_hasFDerivAt.2
      (((2 : ℝ) • (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).hasFDerivAt
        (x := x))
  exact h1.prodMk h2

/-- The differential of `cylinderChart` is invertible at every point. -/
theorem bijective_mfderiv_cylinderChart (x : EuclideanSpace ℝ (Fin 3)) :
    Function.Bijective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) cylinderChart x) := by
  rw [(hasMFDerivAt_cylinderChart x).mfderiv]
  constructor
  · intro p q h
    exact injective_cylinderChart h
  · intro y
    refine ⟨!₂[3 / 2 * y.1.1, 3 / 2 * y.1.2, y.2 / 2], ?_⟩
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · show 2 / 3 * (3 / 2 * y.1.1) = y.1.1
      ring
    · show 2 / 3 * (3 / 2 * y.1.2) = y.1.2
      ring
    · show 2 * (y.2 / 2) = y.2
      ring

/-- In the skein module of the thickened plane, with any orientation, the class of the round
cylinder around the unit circle between the heights `-1` and `1` is `-(A² + A⁻²)` times the class
of the empty link: the cylinder is a trivial framed knot. -/
theorem SkeinModule.mk_roundCylinder
    (o : Manifold.Orientation (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ((ℝ × ℝ) × ℝ)) (R : Type*) [CommRing R]
    (A : Rˣ) {L : FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ((ℝ × ℝ) × ℝ)}
    (hL : (L : Set ((ℝ × ℝ) × ℝ)) =
      bandSet fun _ : Fin 1 => verticalBand unitCircleCurve (fun _ => 0) 1) :
    SkeinModule.mk o R A L =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • SkeinModule.mk o R A ∅) := by
  refine SkeinModule.mk_tiltedBand_of_bijective o R A contMDiff_cylinderChart
    bijective_mfderiv_cylinderChart injective_cylinderChart.injOn (Real.pi / 2) ?_
  rw [hL]
  congr 1
  funext _ p
  exact (cylinderChart_tiltedBand p).symm

end Skein
