/-
The chart of the complement of the great circle of the 3-sphere by the open solid torus.
-/
import Canon.Lemmas.Kirby.HopfTube
import Canon.Lemmas.Manifold3.UnknotSurgery

/-!
# The solid torus chart of the complement of the great circle

The 3-sphere is the unit sphere of `ℝ⁴ = ℂ²`, with coordinates `(z, w)`, and the great circle
`Knot.SphereTube.greatCircle` is the circle `w = 0`.  Its complement is an open solid torus: the
map `Skein.UnknotComplement.solidChart` sends the point `(φ, x)` of `ℝ × ℂ` to the point
`(x, e^{iφ}) / √(1 + |x|²)`.  It has period `2π` in `φ`, it is a local diffeomorphism onto the
complement, and two points have the same image only if they have the same `x` and their `φ`
differ by a multiple of `2π`.  The line `x = 0` goes to the core circle `z = 0`.

Maps into the complement are built by composing maps into `ℝ × ℂ` with this chart; the file
gives their smoothness and the injectivity of their differentials.

## Main definitions and results

* `Skein.UnknotComplement.solidChart`: the chart.
* `Skein.UnknotComplement.contMDiff_solidChart_comp`,
  `Skein.UnknotComplement.injective_mfderiv_solidChart_comp`: smoothness and injective
  differentials of composites.
* `Skein.UnknotComplement.solidChart_eq`, `Skein.UnknotComplement.solidChart_add_two_pi`: the
  fibres of the chart.
* `Skein.UnknotComplement.tubeFun_arg_eq_coTubeFun`: the point `(b, e^{-t} a) / √(1 + e^{-2t})`
  of the standard tube of the great circle is the point of the chart over `(arg a, e^t b)`.
-/

open Metric Set Function
open scoped Manifold ContDiff Real

noncomputable section

namespace Skein.UnknotComplement

open Knot.SphereTube (greatCircle zCoord wCoord tubeFun rho)
open Kirby (coTubeFun)
open Manifold3.UnknotSurgery (S3 mem_complement_greatCircle)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- The points `(x, e^{iφ}) / √(1 + |x|²)` lie off the great circle. -/
theorem coTubeFun_mem_complement (p : ℝ × ℂ) :
    (⟨coTubeFun p, Kirby.coTubeFun_mem_sphere p⟩ : S3) ∈ greatCircle.complement := by
  rw [mem_complement_greatCircle]
  change wCoord (coTubeFun p) ≠ 0
  rw [Kirby.wCoord_coTubeFun]
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 (inv_pos.2 (Knot.SphereTube.rho_pos p)).ne')
    (Complex.exp_ne_zero _)

/-- **The solid torus chart** of the complement of the great circle: the point `(φ, x)` of
`ℝ × ℂ` goes to the point `(z, w) = (x, e^{iφ}) / √(1 + |x|²)`. -/
def solidChart (p : ℝ × ℂ) : greatCircle.complement :=
  ⟨⟨coTubeFun p, Kirby.coTubeFun_mem_sphere p⟩, coTubeFun_mem_complement p⟩

/-- The chart in the coordinates of `ℝ⁴`. -/
theorem coe_solidChart (p : ℝ × ℂ) :
    (((solidChart p : greatCircle.complement) : S3) : EuclideanSpace ℝ (Fin 4)) = coTubeFun p :=
  rfl

/-- A point of the complement is a point of the chart as soon as its coordinates in `ℝ⁴` are. -/
theorem eq_solidChart {x : greatCircle.complement} {p : ℝ × ℂ}
    (h : ((x : S3) : EuclideanSpace ℝ (Fin 4)) = coTubeFun p) : x = solidChart p :=
  Subtype.ext (Subtype.ext h)

/-- The chart has period `2π` in the circle variable. -/
theorem solidChart_add_two_pi (φ : ℝ) (x : ℂ) : solidChart (φ + 2 * π, x) = solidChart (φ, x) :=
  eq_solidChart (Kirby.coTubeFun_add_two_pi φ x)

/-- Two points with the same image under the chart have the same disc coordinate, and their
circle coordinates differ by a multiple of `2π`. -/
theorem solidChart_eq {p q : ℝ × ℂ} (h : solidChart p = solidChart q) :
    p.2 = q.2 ∧ ∃ m : ℤ, p.1 - q.1 = m * (2 * π) :=
  Kirby.coTubeFun_injective (congrArg (fun x : greatCircle.complement =>
    ((x : S3) : EuclideanSpace ℝ (Fin 4))) h)

/-- A smooth map into `ℝ × ℂ` composed with the chart is a smooth map into the complement. -/
theorem contMDiff_solidChart_comp {g : E' → ℝ × ℂ} (hg : ContDiff ℝ ∞ g) :
    ContMDiff 𝓘(ℝ, E') (𝓡 3) ∞ fun y => solidChart (g y) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  rw [← ContMDiff.subtypeVal_comp_iff]
  have h1 : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ fun y => coTubeFun (g y) :=
    (Kirby.contDiff_coTubeFun.comp hg).contMDiff
  exact h1.codRestrict_sphere fun y => Kirby.coTubeFun_mem_sphere (g y)

/-- The coordinates in `ℝ⁴` are a smooth function on the complement. -/
theorem contMDiff_coe :
    ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      fun x : greatCircle.complement => ((x : S3) : EuclideanSpace ℝ (Fin 4)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact (contMDiff_coe_sphere (m := ∞)).comp contMDiff_subtype_val

/-- The differential of a smooth map into the complement is injective at a point where the
differential of its coordinates in `ℝ⁴` is injective. -/
theorem injective_mfderiv_of_coe {f : E' → greatCircle.complement}
    (hf : ContMDiff 𝓘(ℝ, E') (𝓡 3) ∞ f) (y : E')
    (hinj : Injective (fderiv ℝ (fun y => ((f y : S3) : EuclideanSpace ℝ (Fin 4))) y)) :
    Injective (mfderiv 𝓘(ℝ, E') (𝓡 3) f y) := by
  have hfd : MDifferentiableAt 𝓘(ℝ, E') (𝓡 3) f y := hf.mdifferentiableAt (by simp)
  have hcd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (fun x : greatCircle.complement => ((x : S3) : EuclideanSpace ℝ (Fin 4))) (f y) :=
    contMDiff_coe.mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp y hcd hfd
  have hmf : mfderiv 𝓘(ℝ, E') 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      ((fun x : greatCircle.complement => ((x : S3) : EuclideanSpace ℝ (Fin 4))) ∘ f) y =
      fderiv ℝ (fun y => ((f y : S3) : EuclideanSpace ℝ (Fin 4))) y := mfderiv_eq_fderiv
  rw [hmf] at hcomp
  intro v₁ v₂ hv
  apply hinj
  rw [hcomp]
  change (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) _ (f y))
    (mfderiv 𝓘(ℝ, E') (𝓡 3) f y v₁) = (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) _ (f y))
    (mfderiv 𝓘(ℝ, E') (𝓡 3) f y v₂)
  rw [hv]

/-- The differential of a map with a differentiable left inverse is injective. -/
theorem injective_fderiv_of_leftInverse {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {g : E' → F'} {H : F' → E'} {y : E'} (hg : DifferentiableAt ℝ g y)
    (hH : DifferentiableAt ℝ H (g y)) (hHg : ∀ y, H (g y) = y) : Injective (fderiv ℝ g y) := by
  have hc : fderiv ℝ (H ∘ g) y = (fderiv ℝ H (g y)).comp (fderiv ℝ g y) := fderiv_comp y hH hg
  have hid : H ∘ g = id := funext hHg
  rw [hid, fderiv_id] at hc
  intro v₁ v₂ hv
  have h1 := DFunLike.congr_fun hc v₁
  have h2 := DFunLike.congr_fun hc v₂
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
  rw [h1, h2, hv]

/-- The differential of a smooth map into `ℝ × ℂ` composed with the chart is injective at a
point where the differential of the map is. -/
theorem injective_mfderiv_solidChart_comp {g : E' → ℝ × ℂ} (hg : ContDiff ℝ ∞ g) (y : E')
    (hinj : Injective (fderiv ℝ g y)) :
    Injective (mfderiv 𝓘(ℝ, E') (𝓡 3) (fun y => solidChart (g y)) y) := by
  refine injective_mfderiv_of_coe (contMDiff_solidChart_comp hg) y ?_
  have hgd : DifferentiableAt ℝ g y := hg.differentiable (by simp) y
  have hcd : DifferentiableAt ℝ coTubeFun (g y) :=
    Kirby.contDiff_coTubeFun.differentiable (by simp) (g y)
  have hc : fderiv ℝ (fun y => ((solidChart (g y) : S3) : EuclideanSpace ℝ (Fin 4))) y =
      (fderiv ℝ coTubeFun (g y)).comp (fderiv ℝ g y) := fderiv_comp y hcd hgd
  rw [hc]
  exact (Kirby.fderiv_coTubeFun_injective (g y)).comp hinj

/-- The norm of the disc coordinate over the point `(φ, x)` is `√(1 + |x|²)`. -/
theorem rho_mk (φ : ℝ) (x : ℂ) : rho (φ, x) = Real.sqrt (1 + ‖x‖ ^ 2) := rfl

/-- **The standard tube and the solid torus chart.**  For `a`, `b` on the unit circle the point
`(b, e^{-t} a) / √(1 + e^{-2t})` of the standard tube of the great circle, with circle coordinate
`arg b` and disc coordinate `e^{-t} a`, is the point of the solid torus chart with circle
coordinate `arg a` and disc coordinate `e^t b`. -/
theorem tubeFun_arg_eq_coTubeFun (a b : Circle) (t : ℝ) :
    tubeFun 0 (Complex.arg (b : ℂ), (Real.exp (-t) : ℂ) * (a : ℂ)) =
      coTubeFun (Complex.arg (a : ℂ), (Real.exp t : ℂ) * (b : ℂ)) := by
  have hexp : ∀ c : Circle, Complex.exp ((Complex.arg (c : ℂ) : ℂ) * Complex.I) = (c : ℂ) := by
    intro c
    have h := Complex.norm_mul_exp_arg_mul_I (c : ℂ)
    rwa [Circle.norm_coe, Complex.ofReal_one, one_mul] at h
  have hn1 : ‖(Real.exp (-t) : ℂ) * (a : ℂ)‖ = Real.exp (-t) := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have hn2 : ‖(Real.exp t : ℂ) * (b : ℂ)‖ = Real.exp t := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have het : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  -- the two norms are proportional
  have hρ : rho (Complex.arg (a : ℂ), (Real.exp t : ℂ) * (b : ℂ)) =
      Real.exp t * rho (Complex.arg (b : ℂ), (Real.exp (-t) : ℂ) * (a : ℂ)) := by
    rw [rho_mk, rho_mk, hn1, hn2, ← Real.sqrt_sq (Real.exp_pos t).le, ← Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (Real.exp_pos t).le]
    congr 1
    have h2 : Real.exp t ^ 2 * Real.exp (-t) ^ 2 = 1 := by
      rw [← mul_pow, mul_comm, het, one_pow]
    linear_combination -h2
  have hpos := Knot.SphereTube.rho_pos (Complex.arg (b : ℂ), (Real.exp (-t) : ℂ) * (a : ℂ))
  have hinv : (rho (Complex.arg (a : ℂ), (Real.exp t : ℂ) * (b : ℂ)))⁻¹ =
      Real.exp (-t) * (rho (Complex.arg (b : ℂ), (Real.exp (-t) : ℂ) * (a : ℂ)))⁻¹ := by
    rw [hρ, mul_inv, Real.exp_neg]
  refine Kirby.ext_zCoord_wCoord ?_ ?_
  · rw [Knot.SphereTube.zCoord_tubeFun, Kirby.zCoord_coTubeFun, hinv, hexp, Complex.ofReal_mul]
    have hc : (Real.exp (-t) : ℂ) * (Real.exp t : ℂ) = 1 := by exact_mod_cast het
    linear_combination (-(((rho (Complex.arg (b : ℂ), (Real.exp (-t) : ℂ) * (a : ℂ)))⁻¹ : ℝ) : ℂ) *
      (b : ℂ)) * hc
  · rw [Knot.SphereTube.wCoord_tubeFun, Kirby.wCoord_coTubeFun, hinv, hexp,
      Manifold3.UnknotSurgery.twist_zero, Complex.ofReal_mul]
    ring

end Skein.UnknotComplement
