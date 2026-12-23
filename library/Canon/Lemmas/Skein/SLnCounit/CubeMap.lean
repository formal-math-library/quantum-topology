/-
The thickened half-plane as a cube.
-/
import Canon.Skein.SLn.Pictures
import Canon.RibbonGraph.Boundary
import Canon.Lemmas.Manifold.HalfSpaceCurve
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The thickened half-plane as a cube

For the evaluation of webs in the thickened half-plane as ribbon diagrams the point with the
coordinates `(x₀, x₁)` at the height `h` is sent to the point `(σ h, σ x₁, τ x₀)` of the cube
`(0, 1)²  × [0, 1]`, where `σ u = 1/2 + arctan u / π` and `τ u = 1/2 - arctan u / π`.  The wall
becomes the middle level `t = 1/2`, the interior lies below it, upward vertical vectors become
positive multiples of the first coordinate direction, and the orientation is kept.

## Main definitions

* `Skein.SLnCounit.cubeMap`: the map, on all of `ℝ² × ℝ`.
* `Skein.SLnCounit.cubeInv`: its inverse, on the open cube.
* `Skein.SLnCounit.cubeCoord`: the map on the thickened half-plane.
* `Skein.SLnCounit.cubeDeriv`: its derivative.
-/

open scoped Manifold ContDiff
open Set Real

noncomputable section

namespace Skein.SLnCounit

/-- The increasing change of a coordinate from the line to `(0, 1)`. -/
def squash (u : ℝ) : ℝ :=
  1 / 2 + arctan u / π

/-- The inverse of `Skein.SLnCounit.squash`. -/
def unsquash (w : ℝ) : ℝ :=
  tan (π * (w - 1 / 2))

/-- `unsquash` undoes `squash`. -/
@[simp]
theorem unsquash_squash (u : ℝ) : unsquash (squash u) = u := by
  rw [unsquash, squash, show π * (1 / 2 + arctan u / π - 1 / 2) = arctan u by field_simp; ring,
    tan_arctan]

/-- `squash` undoes `unsquash` on `(0, 1)`. -/
theorem squash_unsquash {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) : squash (unsquash w) = w := by
  have h : arctan (tan (π * (w - 1 / 2))) = π * (w - 1 / 2) :=
    arctan_tan (by nlinarith [pi_pos, hw.1]) (by nlinarith [pi_pos, hw.2])
  rw [squash, unsquash, h]
  field_simp
  ring

/-- The values of `squash` lie in `(0, 1)`. -/
theorem squash_mem_Ioo (u : ℝ) : squash u ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h₁, h₂⟩ := arctan_mem_Ioo u
  have h₃ : -(1 / 2) < arctan u / π := (lt_div_iff₀ pi_pos).2 (by linarith)
  have h₄ : arctan u / π < 1 / 2 := (div_lt_iff₀ pi_pos).2 (by linarith)
  constructor <;> simp only [squash] <;> linarith

/-- `squash` is smooth. -/
theorem contDiff_squash : ContDiff ℝ ∞ squash :=
  contDiff_const.add (contDiff_arctan.div_const _)

/-- `squash` is strictly increasing. -/
theorem strictMono_squash : StrictMono squash := fun _ _ h =>
  by
    simp only [squash]
    gcongr

/-- The derivative of `squash` at `u`. -/
def squashDeriv (u : ℝ) : ℝ :=
  1 / (1 + u ^ 2) / π

/-- The derivative of `squash` is positive. -/
theorem squashDeriv_pos (u : ℝ) : 0 < squashDeriv u := by
  unfold squashDeriv
  positivity

/-- The derivative of `squash`. -/
theorem hasDerivAt_squash (u : ℝ) : HasDerivAt squash (squashDeriv u) u :=
  ((hasDerivAt_arctan u).div_const π).const_add _

/-- The cube coordinates of the point with the coordinates `z.1` at the height `z.2`. -/
def cubeMap (z : EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ × ℝ × ℝ :=
  (squash z.2, squash (z.1 1), squash (-z.1 0))

/-- The inverse of `Skein.SLnCounit.cubeMap` on the open cube. -/
def cubeInv (w : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  (!₂[-unsquash w.2.2, unsquash w.2.1], unsquash w.1)

/-- `cubeInv` undoes `cubeMap`. -/
@[simp]
theorem cubeInv_cubeMap (z : EuclideanSpace ℝ (Fin 2) × ℝ) : cubeInv (cubeMap z) = z := by
  refine Prod.ext (PiLp.ext fun i => ?_) (unsquash_squash _)
  fin_cases i <;> simp [cubeInv, cubeMap]

/-- The cube map is injective. -/
theorem injective_cubeMap : Function.Injective cubeMap :=
  Function.LeftInverse.injective cubeInv_cubeMap

/-- The values of the cube map lie in the open cube. -/
theorem cubeMap_mem_openCube (z : EuclideanSpace ℝ (Fin 2) × ℝ) :
    cubeMap z ∈ RibbonGraphB.openCube :=
  ⟨⟨squash_mem_Ioo _, squash_mem_Ioo _⟩, squash_mem_Ioo _⟩

/-- The cube map is smooth. -/
theorem contDiff_cubeMap : ContDiff ℝ ∞ cubeMap := by
  have h : ∀ i, ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) × ℝ => z.1 i := fun i =>
    (contDiff_piLp_apply (p := 2)).comp contDiff_fst
  exact (contDiff_squash.comp contDiff_snd).prodMk
    ((contDiff_squash.comp (h 1)).prodMk (contDiff_squash.comp (h 0).neg))

/-- The derivative of the cube map. -/
def cubeMapDeriv (z : EuclideanSpace ℝ (Fin 2) × ℝ) :
    EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
  (squashDeriv z.2 • ContinuousLinearMap.snd ℝ _ ℝ).prod
    ((squashDeriv (z.1 1) •
        (EuclideanSpace.proj (1 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ ℝ)).prod
      (squashDeriv (-z.1 0) •
        -((EuclideanSpace.proj (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ ℝ))))

/-- The cube map has its derivative. -/
theorem hasFDerivAt_cubeMap (z : EuclideanSpace ℝ (Fin 2) × ℝ) :
    HasFDerivAt cubeMap (cubeMapDeriv z) z := by
  have h : ∀ i : Fin 2, HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) × ℝ => z.1 i)
      ((EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ _ ℝ)) z := fun i =>
    ((EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ _ ℝ)).hasFDerivAt
  exact ((hasDerivAt_squash z.2).comp_hasFDerivAt z hasFDerivAt_snd).prodMk
    (((hasDerivAt_squash _).comp_hasFDerivAt z (h 1)).prodMk
      ((hasDerivAt_squash _).comp_hasFDerivAt z (h 0).neg))

/-- The derivative of the cube map is injective. -/
theorem injective_cubeMapDeriv (z : EuclideanSpace ℝ (Fin 2) × ℝ) :
    Function.Injective (cubeMapDeriv z) := by
  intro v w h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg (fun q => q.2.1) h
  have h₃ := congrArg (fun q => q.2.2) h
  simp [cubeMapDeriv, (squashDeriv_pos _).ne'] at h₁ h₂ h₃
  refine Prod.ext (PiLp.ext fun i => ?_) h₁
  fin_cases i
  · exact h₃
  · exact h₂

/-- A thickened half-plane point in cube coordinates. -/
def cubeCoord (p : EuclideanHalfSpace 2 × ℝ) : ℝ × ℝ × ℝ :=
  cubeMap (p.1.1, p.2)

/-- The derivative of `Skein.SLnCounit.cubeCoord`. -/
def cubeDeriv (p : EuclideanHalfSpace 2 × ℝ) :
    EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
  cubeMapDeriv (p.1.1, p.2)

/-- The cube coordinates are injective. -/
theorem injective_cubeCoord : Function.Injective cubeCoord := fun p q h => by
  have h' := injective_cubeMap h
  simp only [Prod.mk.injEq] at h'
  exact Prod.ext (Subtype.ext h'.1) h'.2

/-- The cube coordinates are continuous. -/
theorem continuous_cubeCoord : Continuous cubeCoord :=
  contDiff_cubeMap.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    continuous_snd)

/-- The cube coordinates are smooth. -/
theorem contMDiff_cubeCoord :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ cubeCoord :=
  contDiff_cubeMap.contMDiff.comp
    ((((𝓡∂ 2).contMDiff).comp contMDiff_fst).prodMk_space contMDiff_snd)

/-- The cube coordinates have their derivative. -/
theorem hasMFDerivAt_cubeCoord (p : EuclideanHalfSpace 2 × ℝ) :
    HasMFDerivAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) cubeCoord p (cubeDeriv p) := by
  refine ⟨continuous_cubeCoord.continuousAt,
    ((hasFDerivAt_cubeMap (p.1.1, p.2)).hasFDerivWithinAt).congr' (fun z hz => ?_)
      (mem_range_self _)⟩
  obtain ⟨q, rfl⟩ := hz
  obtain ⟨q₁, q₂⟩ := q
  have e₁ : ∀ x : EuclideanHalfSpace 2, chartAt (EuclideanHalfSpace 2) x =
      OpenPartialHomeomorph.refl _ := fun x => chartAt_self_eq
  have e₂ : ∀ x : ℝ, chartAt ℝ x = OpenPartialHomeomorph.refl _ := fun x => chartAt_self_eq
  have e₃ : ∀ x : ℝ × ℝ × ℝ, chartAt (ℝ × ℝ × ℝ) x = OpenPartialHomeomorph.refl _ :=
    fun x => chartAt_self_eq
  simp [writtenInExtChartAt, extChartAt, cubeCoord, Function.comp_def, prodChartedSpace_chartAt,
    e₁, e₂, e₃]
  exact congrArg (fun z : EuclideanHalfSpace 2 => cubeMap (z.1, q₂)) ((𝓡∂ 2).left_inv q₁)

/-- The level of a point in cube coordinates: the middle one on the wall, below it otherwise. -/
theorem cubeCoord_level_eq_half_iff (p : EuclideanHalfSpace 2 × ℝ) :
    (cubeCoord p).2.2 = 1 / 2 ↔ p.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
  have h : squash 0 = 1 / 2 := by simp [squash]
  rw [show (cubeCoord p).2.2 = squash (-p.1.1 0) from rfl, ← h,
    strictMono_squash.injective.eq_iff, neg_eq_zero]
  exact (Manifold.mem_boundary_euclideanHalfSpace_iff p.1).symm

/-- No point is above the middle level. -/
theorem cubeCoord_level_le (p : EuclideanHalfSpace 2 × ℝ) : (cubeCoord p).2.2 ≤ 1 / 2 := by
  have h : squash 0 = 1 / 2 := by simp [squash]
  rw [← h]
  exact strictMono_squash.monotone (neg_nonpos.2 p.1.2)

/-- An upward vertical vector becomes a positive multiple of the first coordinate direction. -/
theorem cubeDeriv_vertical (p : EuclideanHalfSpace 2 × ℝ) (r : ℝ) :
    cubeDeriv p (0, r) = (squashDeriv p.2 * r, 0, 0) := by
  simp [cubeDeriv, cubeMapDeriv]

end Skein.SLnCounit

end
