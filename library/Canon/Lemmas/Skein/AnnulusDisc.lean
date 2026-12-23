/-
A curve of the annulus which bounds a disc.
-/
import Canon.Lemmas.Skein.AnnulusPowerBasis
import Canon.Lemmas.Skein.ChartCircle
import Canon.Lemmas.Manifold.CircleVelocity

/-!
# A curve of the annulus which bounds a disc

The map `(x, y) ↦ (e^{ix}, y)` wraps the plane around the annulus `S¹ × ℝ` and is injective on
the square `|x|, |y| ≤ 3`, whose side is less than `2π`.  The image of the unit circle of the
plane is a simple closed curve of the annulus which bounds a disc, and its class in the skein
algebra of the annulus is `-(A² + A⁻²)` times the unit.

## Main definitions and results

* `Skein.annulusSquare`: the map `(x, y) ↦ (e^{ix}, y)`.
* `Skein.curveClass_annulus_disc`: the class of the image of the unit circle.
-/

open Set Function
open scoped Manifold ContDiff Real

noncomputable section

namespace Skein

/-- The map `(x, y) ↦ (e^{ix}, y)` of the plane onto the annulus `S¹ × ℝ`. -/
def annulusSquare (p : EuclideanSpace ℝ (Fin 2)) : Circle × ℝ :=
  (Circle.exp (p 0), p 1)

/-- The map `(x, y) ↦ (e^{ix}, y)` is smooth. -/
theorem contMDiff_annulusSquare : ContMDiff (𝓡 2) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ annulusSquare :=
  (contMDiff_circleExp.comp
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.contMDiff).prodMk
    (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.contMDiff

/-- The differential of the map `(x, y) ↦ (e^{ix}, y)`: the vector `(v₀, v₁)` at the point
`(x, y)` goes to `v₀` times the velocity of `t ↦ e^{it}` at `x` together with `v₁`. -/
theorem mfderiv_annulusSquare_apply (p v : EuclideanSpace ℝ (Fin 2)) :
    (mfderiv (𝓡 2) ((𝓡 1).prod 𝓘(ℝ, ℝ)) annulusSquare p v : EuclideanSpace ℝ (Fin 1) × ℝ) =
      (v 0 • Manifold.circleExpVelocity (p 0), v 1) := by
  have h0 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) (fun q : EuclideanSpace ℝ (Fin 2) => q 0) p :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt.mdifferentiableAt
  have h1 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) (fun q : EuclideanSpace ℝ (Fin 2) => q 1) p :=
    (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt.mdifferentiableAt
  have hc : MDifferentiableAt (𝓡 2) (𝓡 1)
      (Circle.exp ∘ fun q : EuclideanSpace ℝ (Fin 2) => q 0) p :=
    (Manifold.mdifferentiableAt_circleExp _).comp p h0
  have hprod : mfderiv (𝓡 2) ((𝓡 1).prod 𝓘(ℝ, ℝ)) annulusSquare p =
      (mfderiv (𝓡 2) (𝓡 1) (Circle.exp ∘ fun q : EuclideanSpace ℝ (Fin 2) => q 0) p).prod
        (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun q : EuclideanSpace ℝ (Fin 2) => q 1) p) :=
    mfderiv_prodMk hc h1
  have e0 : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun q : EuclideanSpace ℝ (Fin 2) => q 0) p =
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
    rw [mfderiv_eq_fderiv]
    exact (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).fderiv
  have e1 : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun q : EuclideanSpace ℝ (Fin 2) => q 1) p =
      (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
    rw [mfderiv_eq_fderiv]
    exact (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).fderiv
  have ec : mfderiv (𝓡 2) (𝓡 1) (Circle.exp ∘ fun q : EuclideanSpace ℝ (Fin 2) => q 0) p =
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (p 0)).comp
        (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun q : EuclideanSpace ℝ (Fin 2) => q 0) p) :=
    mfderiv_comp p (Manifold.mdifferentiableAt_circleExp _) h0
  rw [hprod, ec, e0, e1]
  exact Prod.ext (Manifold.mfderiv_circleExp_apply _ _) rfl

/-- The differential of the map `(x, y) ↦ (e^{ix}, y)` is bijective at every point. -/
theorem bijective_mfderiv_annulusSquare (p : EuclideanSpace ℝ (Fin 2)) :
    Bijective (mfderiv (𝓡 2) ((𝓡 1).prod 𝓘(ℝ, ℝ)) annulusSquare p) := by
  have hinj : Injective (mfderiv (𝓡 2) ((𝓡 1).prod 𝓘(ℝ, ℝ)) annulusSquare p) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    set w : EuclideanSpace ℝ (Fin 2) := v
    have h : (w 0 • Manifold.circleExpVelocity (p 0), w 1) =
        (0 : EuclideanSpace ℝ (Fin 1) × ℝ) := (mfderiv_annulusSquare_apply p w).symm.trans hv
    have h0 : w 0 = 0 :=
      (smul_eq_zero.1 (congrArg Prod.fst h)).resolve_right (Manifold.circleExpVelocity_ne_zero _)
    have h1 : w 1 = 0 := congrArg Prod.snd h
    change w = 0
    ext k
    fin_cases k
    · exact h0
    · exact h1
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℝ) := by
    rw [finrank_annulusModel, finrank_euclideanSpace_fin]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f :=
    (mfderiv (𝓡 2) ((𝓡 1).prod 𝓘(ℝ, ℝ)) annulusSquare p).toLinearMap) hfin).1 hinj⟩

/-- The map `(x, y) ↦ (e^{ix}, y)` is injective on the square `|x|, |y| ≤ 3`. -/
theorem injOn_annulusSquare : InjOn annulusSquare {x | ∀ k, |x k| ≤ 3} := by
  intro x hx y hy h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h)
  have h1 : x 1 = y 1 := congrArg Prod.snd h
  have hx0 := abs_le.1 (hx 0)
  have hy0 := abs_le.1 (hy 0)
  have hpi := Real.pi_gt_three
  have hm0 : m = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith
    · have : (1 : ℝ) ≤ m := by exact_mod_cast Int.add_one_le_of_lt hgt
      nlinarith
  have h0 : x 0 = y 0 := by
    rw [hm, hm0]
    simp
  ext k
  fin_cases k
  · exact h0
  · exact h1

/-- **A curve of the annulus which bounds a disc.**  The class in the skein algebra of the
annulus of the image of the unit circle of the plane under `(x, y) ↦ (e^{ix}, y)`, a simple
closed curve which bounds a disc, is `-(A² + A⁻²)` times the unit. -/
theorem curveClass_annulus_disc (R : Type*) [CommRing R] (A : Rˣ) :
    curveClass annulusOrientation R A
        (range (chartCircle annulusSquare contMDiff_annulusSquare.continuous)) =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        (1 : SkeinModule (thickenedOrientation annulusOrientation) R A)) :=
  curveClass_range_chartCircle annulusOrientation R A contMDiff_annulusSquare
    bijective_mfderiv_annulusSquare injOn_annulusSquare

end Skein
