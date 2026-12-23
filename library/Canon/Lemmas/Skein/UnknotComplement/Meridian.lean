/-
A parallel of the great circle bounds a disc of its complement: the class of the curve of slope
`(0, 1)` of the collar torus is a multiple of the class of the empty link.
-/
import Canon.Lemmas.Skein.ProjectiveSpace.Meridian
import Canon.Lemmas.Skein.UnknotComplement.SolidChart

/-!
# The curve of slope `(0, 1)` in the complement of the great circle

Let `e` be the collar of the standard tube of the great circle `w = 0` of the 3-sphere: it sends
the point `((a, b), t)` of the thickened torus to the point `(z, w) = (b, e^{-t} a) / √(1 +
e^{-2t})` of the complement.  The curve of slope `(0, 1)` of the torus, the circle `a = 1`, goes
at the level `t` to the circle `b ↦ (e^t b, 1) / √(1 + e^{2t})`, which bounds the flat disc
`x ↦ (x, 1) / √(1 + |x|²)`, `|x| ≤ e^t`.  The vertical band over it between the levels `0` and
`log 2` is the annulus `1 ≤ |x| ≤ 2` of this disc: the image of the standard flat annulus under
the chart `p ↦ (p₀ + i p₁, e^{i p₂}) / √(1 + p₀² + p₁²)`, which is injective on the standard
cube.  So the image of the band is a trivial framed knot, and the homomorphism of skein modules
induced by `e` sends `(0, 1)_T` to `-(A² + A⁻²)` times the class of the empty link.

The collar enters only through its coordinates: `e` is any smooth injective
orientation-preserving map with `e p = tubeFun 0 (arg p.1.2, e^{-p.2} p.1.1)` in `ℝ⁴`.

## Main results

* `Skein.UnknotComplement.eq_solidChart_of_tubeFun`: the collar in the solid torus chart.
* `Skein.UnknotComplement.discChart`, `Skein.UnknotComplement.image_torusCurve_zero_one`: the disc
  chart, and the band over the curve of slope `(0, 1)` as the image of the standard flat annulus.
* `Skein.UnknotComplement.map_torusThreaded_zero_one`: the class of the image of `(0, 1)_T`.
-/

open Metric Set Function
open scoped Manifold ContDiff Real

noncomputable section

namespace Skein.UnknotComplement

open Knot.SphereTube (greatCircle zCoord wCoord tubeFun rho)
open Kirby (coTubeFun)
open Manifold3.UnknotSurgery (S3 mem_complement_greatCircle)

/-- **The collar in the solid torus chart.**  A map into the complement of the great circle
with the coordinates of the collar of the standard tube sends `((a, b), t)` to the point of the
solid torus chart with circle coordinate `arg a` and disc coordinate `e^t b`. -/
theorem eq_solidChart_of_tubeFun {e : (Circle × Circle) × ℝ → greatCircle.complement}
    (he : ∀ p, ((e p : S3) : EuclideanSpace ℝ (Fin 4)) =
      tubeFun 0 (Complex.arg (p.1.2 : ℂ), (Real.exp (-p.2) : ℂ) * (p.1.1 : ℂ)))
    (p : (Circle × Circle) × ℝ) :
    e p = solidChart (Complex.arg (p.1.1 : ℂ), (Real.exp p.2 : ℂ) * (p.1.2 : ℂ)) :=
  eq_solidChart ((he p).trans (tubeFun_arg_eq_coTubeFun _ _ _))

/-! ### The disc chart -/

/-- The coordinates `(p₂, p₀ + i p₁)` of the disc chart. -/
def discCoord (p : EuclideanSpace ℝ (Fin 3)) : ℝ × ℂ :=
  (p 2, (⟨p 0, p 1⟩ : ℂ))

/-- The inverse of the coordinates of the disc chart. -/
def discCoordInv (q : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q.2.re, q.2.im, q.1]

theorem discCoordInv_discCoord (p : EuclideanSpace ℝ (Fin 3)) : discCoordInv (discCoord p) = p := by
  ext i
  fin_cases i <;> rfl

theorem contDiff_discCoord : ContDiff ℝ ∞ discCoord := by
  have hp : ∀ k : Fin 3, ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => v k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have h2 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => (⟨v 0, v 1⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.contDiff.comp ((hp 0).prodMk (hp 1))
  exact (hp 2).prodMk h2

theorem contDiff_discCoordInv : ContDiff ℝ ∞ discCoordInv := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Complex.reCLM.contDiff.comp contDiff_snd
  · exact Complex.imCLM.contDiff.comp contDiff_snd
  · exact contDiff_fst

/-- **The disc chart** of the complement of the great circle: the point `p` of `ℝ³` goes to
`(z, w) = (p₀ + i p₁, e^{i p₂}) / √(1 + p₀² + p₁²)`. -/
def discChart (p : EuclideanSpace ℝ (Fin 3)) : greatCircle.complement :=
  solidChart (discCoord p)

/-- The disc chart is smooth. -/
theorem contMDiff_discChart :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ discChart :=
  contMDiff_solidChart_comp contDiff_discCoord

/-- The differential of the disc chart is invertible at every point. -/
theorem bijective_mfderiv_discChart (p : EuclideanSpace ℝ (Fin 3)) :
    Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) discChart p) := by
  have hi : Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) discChart p) :=
    injective_mfderiv_solidChart_comp contDiff_discCoord p
      (injective_fderiv_of_leftInverse (contDiff_discCoord.differentiable (by simp) p)
        (contDiff_discCoordInv.differentiable (by simp) _) discCoordInv_discCoord)
  exact ⟨hi, (LinearMap.injective_iff_surjective
    (f := ((show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) from
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) discChart p) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)))).1 hi⟩

/-- The disc chart is injective on the standard cube. -/
theorem injOn_discChart : InjOn discChart standardBall := by
  intro p hp q hq hpq
  obtain ⟨h2, m, hm⟩ := solidChart_eq hpq
  have hp2 := abs_le.1 (hp 2)
  have hq2 := abs_le.1 (hq 2)
  have hπ := Real.pi_gt_three
  have hm0 : m = 0 := by
    have hd : p 2 - q 2 = m * (2 * π) := hm
    have h1 : |(m : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> nlinarith
    have h2 : |m| < 1 := by exact_mod_cast h1
    exact Int.abs_lt_one_iff.1 h2
  have e2 : p 2 = q 2 := by
    have hd : p 2 - q 2 = m * (2 * π) := hm
    rw [hm0, Int.cast_zero, zero_mul] at hd
    linarith
  have e0 : p 0 = q 0 := congrArg Complex.re h2
  have e1 : p 1 = q 1 := congrArg Complex.im h2
  ext i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2

/-- **The band over the curve of slope `(0, 1)` is a flat annulus of the disc chart.**  The image
under the collar of the vertical band over the circle `a = 1`, between the levels `0` and
`log 2`, is the image of the standard flat annulus under the disc chart. -/
theorem image_torusCurve_zero_one {e : (Circle × Circle) × ℝ → greatCircle.complement}
    (he : ∀ p, ((e p : S3) : EuclideanSpace ℝ (Fin 4)) =
      tubeFun 0 (Complex.arg (p.1.2 : ℂ), (Real.exp (-p.2) : ℂ) * (p.1.1 : ℂ))) :
    e '' (torusCurve 0 1 ×ˢ Icc 0 (Real.log 2)) = discChart '' standardAnnulus := by
  have harg : Complex.arg ((1 : Circle) : ℂ) = 0 := by rw [Circle.coe_one, Complex.arg_one]
  apply Subset.antisymm
  · rintro _ ⟨⟨⟨l, m⟩, t⟩, ⟨⟨z, hz⟩, ht⟩, rfl⟩
    have hl : l = 1 := by
      have := congrArg Prod.fst hz
      simpa using this.symm
    subst hl
    have hmn : (m : ℂ).re ^ 2 + (m : ℂ).im ^ 2 = 1 := by
      have h := Circle.normSq_coe m
      rw [Complex.normSq_apply] at h
      linarith
    have ht0 : (0 : ℝ) ≤ t := ht.1
    have ht1 : t ≤ Real.log 2 := ht.2
    have h1 : 1 ≤ Real.exp t := Real.one_le_exp ht0
    have h2 : Real.exp t ≤ 2 := by
      have := Real.exp_le_exp.2 ht1
      rwa [Real.exp_log two_pos] at this
    have hsq : Real.exp t * (m : ℂ).re * (Real.exp t * (m : ℂ).re) +
        Real.exp t * (m : ℂ).im * (Real.exp t * (m : ℂ).im) = Real.exp t ^ 2 := by
      linear_combination Real.exp t ^ 2 * hmn
    refine ⟨!₂[Real.exp t * (m : ℂ).re, Real.exp t * (m : ℂ).im, 0], ⟨rfl, ?_, ?_⟩, ?_⟩
    · change 1 ≤ Real.exp t * (m : ℂ).re * (Real.exp t * (m : ℂ).re) +
        Real.exp t * (m : ℂ).im * (Real.exp t * (m : ℂ).im)
      rw [hsq]
      nlinarith
    · change Real.exp t * (m : ℂ).re * (Real.exp t * (m : ℂ).re) +
        Real.exp t * (m : ℂ).im * (Real.exp t * (m : ℂ).im) ≤ 4
      rw [hsq]
      nlinarith
    · rw [eq_solidChart_of_tubeFun he, discChart]
      congr 1
      refine Prod.ext harg.symm (Complex.ext ?_ ?_)
      · change Real.exp t * (m : ℂ).re = ((Real.exp t : ℂ) * (m : ℂ)).re
        rw [Complex.re_ofReal_mul]
      · change Real.exp t * (m : ℂ).im = ((Real.exp t : ℂ) * (m : ℂ)).im
        rw [Complex.im_ofReal_mul]
  · rintro _ ⟨p, ⟨hp2, hp1, hp4⟩, rfl⟩
    set x : ℂ := ⟨p 0, p 1⟩ with hx
    have hsq : ‖x‖ ^ 2 = p 0 * p 0 + p 1 * p 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
    have hn1 : 1 ≤ ‖x‖ := by nlinarith [norm_nonneg x]
    have hn2 : ‖x‖ ≤ 2 := by nlinarith [norm_nonneg x]
    have hn0 : 0 < ‖x‖ := by linarith
    have hxm : ((Real.exp (Real.log ‖x‖) : ℝ) : ℂ) * (Circle.exp (Complex.arg x) : ℂ) = x := by
      rw [Real.exp_log hn0, Circle.coe_exp]
      exact Complex.norm_mul_exp_arg_mul_I x
    refine ⟨((1, Circle.exp (Complex.arg x)), Real.log ‖x‖), ⟨⟨Circle.exp (Complex.arg x), by simp⟩,
      Real.log_nonneg hn1, Real.log_le_log hn0 hn2⟩, ?_⟩
    rw [eq_solidChart_of_tubeFun he, discChart]
    congr 1
    exact Prod.ext (harg.trans hp2.symm) hxm

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- **The curve of slope `(0, 1)` bounds a disc.**  The homomorphism of skein modules induced by
the collar of the standard tube of the great circle sends `(0, 1)_T` to `-(A² + A⁻²)` times the
class of the empty link. -/
theorem map_torusThreaded_zero_one {o : Manifold.Orientation (𝓡 3) greatCircle.complement}
    {e : (Circle × Circle) × ℝ → greatCircle.complement}
    (hj : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e) (hinj : Injective e)
    (ho : (thickenedOrientation Surface.torusOrientation).Preserves o e)
    (he : ∀ p, ((e p : S3) : EuclideanSpace ℝ (Fin 4)) =
      tubeFun 0 (Complex.arg (p.1.2 : ℂ), (Real.exp (-p.2) : ℂ) * (p.1.1 : ℂ))) :
    SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A e
        (torusThreaded R A (0, 1)) =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • SkeinModule.mk o R A ∅) := by
  have hcop : IsCoprime (0 : ℤ) 1 := isCoprime_one_right
  have hab : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  set Bd : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ) :=
    FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (torusCurve 0 1 ×ˢ Icc 0 (Real.log 2)) with hBddef
  have hBd : (Bd : Set ((Circle × Circle) × ℝ)) = torusCurve 0 1 ×ˢ Icc 0 (Real.log 2) :=
    coe_ofSet_torusCurve_prod_Icc hcop hab
  have hT : torusThreaded R A (0, 1) =
      SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A Bd := by
    rw [torusThreaded_of_isCoprime R A hcop]
    exact curveClass_torusCurve_eq_mk R A hcop hab hBd
  have hK' : ((Bd.map e : FramedLink (𝓡 3) greatCircle.complement) : Set greatCircle.complement) =
      ((∅ : FramedLink (𝓡 3) greatCircle.complement) : Set greatCircle.complement) ∪
        discChart '' standardAnnulus := by
    rw [FramedLink.coe_map hj hinj ho Bd, hBd, image_torusCurve_zero_one he, FramedLink.coe_empty,
      empty_union]
  have htriv : IsTrivialUnion o (∅ : FramedLink (𝓡 3) greatCircle.complement) (Bd.map e) :=
    isTrivialUnion_of_bijective_mfderiv contMDiff_discChart bijective_mfderiv_discChart
      injOn_discChart (by rw [FramedLink.coe_empty]; exact disjoint_empty _) hK'
  rw [hT, SkeinModule.map_mk hj hinj ho, SkeinModule.mk_trivialUnion o R A htriv]

end Skein.UnknotComplement
