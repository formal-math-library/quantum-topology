/-
Maps of the Whitney model that are not immersions or not injective near the bigon.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.TopologicalFour.Immersion.WhitneyModel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Two maps of the Whitney model

* `TopologicalFour.Whitney.cubeNormal`: cubes the normal coordinate of the plane; a smooth
  injection which is singular along `v = 0`.
* `TopologicalFour.Whitney.wrap`: bends the coordinate `t` round a circle; a local diffeomorphism
  which sends the two corners of the bigon to one point.
-/

open scoped Manifold ContDiff
open Function Real

noncomputable section

namespace TopologicalFour.Whitney

/-- The map cubing the normal coordinate `v` of the plane. -/
def cubeNormal (z : Space) : Space := ((z.1.1, z.1.2.1, z.1.2.2 ^ 3), z.2)

theorem contDiff_cubeNormal : ContDiff ℝ ∞ cubeNormal :=
  ((contDiff_fst.comp contDiff_fst).prodMk (((contDiff_fst.comp (contDiff_snd.comp
    contDiff_fst))).prodMk ((contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).pow 3))).prodMk
    contDiff_snd

theorem injective_cubeNormal : Injective cubeNormal := fun z w h => by
  simp only [cubeNormal, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  exact Prod.ext (Prod.ext h1 (Prod.ext h2
    ((Odd.strictMono_pow (by decide : Odd 3)).injective h3))) h4

theorem cubeNormal_sheet (a : ℝ × ℝ) : cubeNormal (sheet a) = sheet a := by
  simp [cubeNormal, sheet]

/-- The map bending the coordinate `t` round a circle of radius `exp u`. -/
def wrap (z : Space) : Space :=
  ((exp z.1.2.1 * cos (π * z.1.1), exp z.1.2.1 * sin (π * z.1.1), z.1.2.2), z.2)

theorem wrap_corner : wrap (sheet (1, 0)) = wrap (sheet (-1, 0)) := by
  simp [wrap, sheet]

theorem contDiff_wrap : ContDiff ℝ ∞ wrap := by
  have hx : ContDiff ℝ ∞ fun z : Space => π * z.1.1 :=
    contDiff_const.mul (contDiff_fst.comp contDiff_fst)
  have hu : ContDiff ℝ ∞ fun z : Space => exp z.1.2.1 :=
    contDiff_exp.comp (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))
  exact ((hu.mul (contDiff_cos.comp hx)).prodMk ((hu.mul (contDiff_sin.comp hx)).prodMk
    (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)))).prodMk contDiff_snd

theorem injective_fderiv_wrap (z : Space) : Injective (fderiv ℝ wrap z) := by
  set ρ := exp z.1.2.1
  set c := cos (π * z.1.1)
  set s := sin (π * z.1.1)
  have hx : HasFDerivAt (fun z : Space => π * z.1.1)
      (π • (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) ℝ)) z :=
    ((hasFDerivAt_fst (p := z.1)).comp z hasFDerivAt_fst).const_mul π
  have hu : HasFDerivAt (fun z : Space => z.1.2.1)
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) ℝ)) z :=
    (((hasFDerivAt_fst (p := z.1.2)).comp z.1 hasFDerivAt_snd)).comp z hasFDerivAt_fst
  have hv : HasFDerivAt (fun z : Space => z.1.2.2)
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) ℝ)) z :=
    (((hasFDerivAt_snd (p := z.1.2)).comp z.1 hasFDerivAt_snd)).comp z hasFDerivAt_fst
  have h : HasFDerivAt wrap _ z :=
    ((hu.exp.mul hx.cos).prodMk ((hu.exp.mul hx.sin).prodMk hv)).prodMk hasFDerivAt_snd
  rw [h.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  simp [Prod.ext_iff] at hw
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hw
  change -(ρ * (s * (π * w.1.1))) + c * (ρ * w.1.2.1) = 0 at h1
  change ρ * (c * (π * w.1.1)) + s * (ρ * w.1.2.1) = 0 at h2
  have hcs : c ^ 2 + s ^ 2 = 1 := cos_sq_add_sin_sq _
  have hρ : ρ ≠ 0 := exp_ne_zero _
  have hU : ρ * w.1.2.1 = 0 := by linear_combination c * h1 + s * h2 - ρ * w.1.2.1 * hcs
  have hX : ρ * (π * w.1.1) = 0 := by
    linear_combination -s * h1 + c * h2 - ρ * (π * w.1.1) * hcs
  exact Prod.ext (Prod.ext (by simpa [hρ, pi_ne_zero] using hX)
    (Prod.ext (by simpa [hρ] using hU) h3)) h4

theorem isLocalDiffeomorphAt_wrap (z : Space) :
    IsLocalDiffeomorphAt 𝓘(ℝ, Space) 𝓘(ℝ, Space) ∞ wrap z := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Filter.Eventually.of_forall fun y => contDiff_wrap.contMDiff y) ?_
  rw [mfderiv_eq_fderiv]
  exact ⟨injective_fderiv_wrap z,
    (LinearMap.injective_iff_surjective (f := (fderiv ℝ wrap z).toLinearMap)).1
      (injective_fderiv_wrap z)⟩

end TopologicalFour.Whitney
