/-
The stereographic coordinates of the two hemispheres.
-/
import Canon.Lemmas.TopologicalFour.Lasagna.SphereHomology
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The coordinates of the hemispheres

The two stereographic coordinates of the 2-sphere are smooth with injective differential where
they are defined, because `TopologicalFour.stereoPoint` is a left inverse.

## Main results

* `TopologicalFour.smooth_injective_of_leftInverse`.
* `TopologicalFour.upperCoord_facts`, `TopologicalFour.lowerCoord_facts`.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace TopologicalFour

/-- The stereographic coordinate from the north pole. -/
def lowerCoord (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ((1 - x 2)⁻¹ : ℝ) • (⟨x 0, x 1⟩ : ℂ)

/-- The inverse projection from the pole `(0, 0, -s)`. -/
def stereoPoint (s : ℝ) (w : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  (1 + ‖w‖ ^ 2)⁻¹ • !₂[2 * w.re, 2 * w.im, s * (1 - ‖w‖ ^ 2)]

/-- The inverse projection is smooth. -/
theorem contDiff_stereoPoint (s : ℝ) : ContDiff ℝ ∞ (stereoPoint s) := by
  have h := contDiff_norm_sq ℝ (E := ℂ) (n := ∞)
  refine ((contDiff_const.add h).inv fun w => by positivity).smul
    ((contDiff_piLp (p := 2)).2 fun i => ?_)
  fin_cases i
  · exact contDiff_const.mul Complex.reCLM.contDiff
  · exact contDiff_const.mul Complex.imCLM.contDiff
  · exact contDiff_const.mul (contDiff_const.sub h)

/-- The squares of the coordinates of a point of the sphere add up to one. -/
theorem sum_sq_eq_one (x : S2) :
    (x : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 +
      (x : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := by
  have h := mem_sphere_zero_iff_norm.1 x.2
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at h
  simpa [sq_abs] using h

/-- A coordinate, its squared norm and its inverse. -/
theorem coord_facts (x : S2) {s : ℝ} (hs : s * s = 1)
    (h : 0 < 1 + s * (x : EuclideanSpace ℝ (Fin 3)) 2) :
    ‖(1 + s * (x : EuclideanSpace ℝ (Fin 3)) 2)⁻¹ • (⟨(x : EuclideanSpace ℝ (Fin 3)) 0,
        (x : EuclideanSpace ℝ (Fin 3)) 1⟩ : ℂ)‖ ^ 2 =
      (1 - s * (x : EuclideanSpace ℝ (Fin 3)) 2) / (1 + s * (x : EuclideanSpace ℝ (Fin 3)) 2) ∧
    stereoPoint s ((1 + s * (x : EuclideanSpace ℝ (Fin 3)) 2)⁻¹ •
      (⟨(x : EuclideanSpace ℝ (Fin 3)) 0, (x : EuclideanSpace ℝ (Fin 3)) 1⟩ : ℂ)) = x := by
  set a := (x : EuclideanSpace ℝ (Fin 3)) 0
  set b := (x : EuclideanSpace ℝ (Fin 3)) 1
  set c := (x : EuclideanSpace ℝ (Fin 3)) 2
  have h1 : a ^ 2 + b ^ 2 + c ^ 2 = 1 := sum_sq_eq_one x
  have hn : ‖(1 + s * c)⁻¹ • (⟨a, b⟩ : ℂ)‖ ^ 2 = (1 - s * c) / (1 + s * c) := by
    have e : ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = (1 - s * c) * (1 + s * c) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
      linear_combination h1 + c ^ 2 * hs
    rw [norm_smul, mul_pow, e, Real.norm_eq_abs, sq_abs]
    field_simp
  refine ⟨hn, ?_⟩
  have hre : ((1 + s * c)⁻¹ • (⟨a, b⟩ : ℂ)).re = (1 + s * c)⁻¹ * a := by
    rw [Complex.real_smul, Complex.re_ofReal_mul]
  have him : ((1 + s * c)⁻¹ • (⟨a, b⟩ : ℂ)).im = (1 + s * c)⁻¹ * b := by
    rw [Complex.real_smul, Complex.im_ofReal_mul]
  rw [stereoPoint, hn, hre, him]
  ext i
  fin_cases i
  · simp
    show _ = a
    field_simp
    ring
  · simp
    show _ = b
    field_simp
    ring
  · simp
    show _ = c
    field_simp
    linear_combination (2 * c) * hs

/-- The upper coordinate: squared norm and inverse. -/
theorem upperCoord_facts (x : S2) (h : 0 < 1 + (x : EuclideanSpace ℝ (Fin 3)) 2) :
    ‖upperCoord x‖ ^ 2 =
      (1 - (x : EuclideanSpace ℝ (Fin 3)) 2) / (1 + (x : EuclideanSpace ℝ (Fin 3)) 2) ∧
    stereoPoint 1 (upperCoord x) = x := by
  simpa [upperCoord] using coord_facts x (s := 1) (one_mul 1) (by simpa using h)

/-- The lower coordinate: squared norm and inverse. -/
theorem lowerCoord_facts (x : S2) (h : 0 < 1 - (x : EuclideanSpace ℝ (Fin 3)) 2) :
    ‖lowerCoord x‖ ^ 2 =
      (1 + (x : EuclideanSpace ℝ (Fin 3)) 2) / (1 - (x : EuclideanSpace ℝ (Fin 3)) 2) ∧
    stereoPoint (-1) (lowerCoord x) = x := by
  simpa [lowerCoord, sub_eq_add_neg] using coord_facts x (s := -1) (by norm_num)
    (by simpa [sub_eq_add_neg] using h)

/-- Where it is defined the coordinate is smooth. -/
theorem contDiffAt_upperCoord {x : EuclideanSpace ℝ (Fin 3)} (h : 1 + x 2 ≠ 0) :
    ContDiffAt ℝ ∞ upperCoord x := by
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) => y i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  exact ((contDiffAt_const.add (hp 2).contDiffAt).inv h).smul
    (Complex.equivRealProdCLM.symm.contDiff.comp ((hp 0).prodMk (hp 1))).contDiffAt

/-- Where it is defined the coordinate is smooth. -/
theorem contDiffAt_lowerCoord {x : EuclideanSpace ℝ (Fin 3)} (h : 1 - x 2 ≠ 0) :
    ContDiffAt ℝ ∞ lowerCoord x := by
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) => y i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  exact ((contDiffAt_const.sub (hp 2).contDiffAt).inv h).smul
    (Complex.equivRealProdCLM.symm.contDiff.comp ((hp 0).prodMk (hp 1))).contDiffAt

/-- A smooth function on space with a smooth left inverse on the sphere is smooth on the sphere
with injective differential. -/
theorem smooth_injective_of_leftInverse {u : EuclideanSpace ℝ (Fin 3) → ℂ}
    {σ : ℂ → EuclideanSpace ℝ (Fin 3)} {x : S2} (hu : ContDiffAt ℝ ∞ u x)
    (hσ : ContDiff ℝ ∞ σ) (h : ∀ᶠ y : S2 in 𝓝 x, σ (u y) = y) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun y : S2 => u y) x ∧
      Injective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun y : S2 => u y) x) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hs : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun y : S2 => u y) x :=
    hu.contMDiffAt.comp x (contMDiff_coe_sphere (n := 2)).contMDiffAt
  refine ⟨hs, ?_⟩
  have hev : σ ∘ (fun y : S2 => u y) =ᶠ[𝓝 x] ((↑) : S2 → EuclideanSpace ℝ (Fin 3)) := h
  have h1 := mfderiv_comp x (hσ.contMDiff.mdifferentiableAt (by simp)
    (x := u x)) (hs.mdifferentiableAt (by simp))
  rw [hev.mfderiv_eq] at h1
  intro v w e
  refine injective_mvfderiv_subtypeVal_sphere x ?_
  simp only [mvfderiv, h1]
  exact congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) σ (u x)) e

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W] [ChartedSpace H W]

/-- A composite of smooth maps with injective differentials, up to equality near the point. -/
theorem smooth_injective_comp {e : S2 → W} {g : ℂ → W} {u : S2 → ℂ} {x : S2}
    (hu : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ u x ∧ Injective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) u x))
    (hg : ContMDiffAt 𝓘(ℝ, ℂ) I ∞ g (u x) ∧ Injective (mfderiv 𝓘(ℝ, ℂ) I g (u x)))
    (he : e =ᶠ[𝓝 x] g ∘ u) :
    ContMDiffAt (𝓡 2) I ∞ e x ∧ Injective (mfderiv (𝓡 2) I e x) := by
  refine ⟨(hg.1.comp x hu.1).congr_of_eventuallyEq he, ?_⟩
  rw [he.mfderiv_eq, mfderiv_comp x (hg.1.mdifferentiableAt (by simp))
    (hu.1.mdifferentiableAt (by simp))]
  exact hg.2.comp hu.2

end TopologicalFour
