/-
Orientation-preserving charts at the boundary of the closed half-plane, of the strip and of the
half-plane without the origin, and the order of the ends of the U-turn, of the arc across the
strip and of the arc around the origin.
-/
import Canon.Skein.ReducedStated
import Canon.Surface.RelMulticurve
import Canon.Lemmas.Skein.MarkedHalfPlane
import Canon.Lemmas.Skein.PuncturedHalfPlane
import Canon.Lemmas.Surface.PlaneMaps
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The direction of the boundary of the closed half-plane and of the strip

The boundary of the closed half-plane `{x₀ ≥ 0}` is the line `x₀ = 0`.  An orientation-preserving
chart of the half-plane at its boundary (`Skein.IsOrientedHalfDisc`) maps this line to itself.
Its differential at a boundary point has positive determinant and maps the inward direction to a
direction which does not point outward, so it maps the direction of increasing `x₁` along the
line to the same direction: the second coordinate of the image of the boundary point `(0, u)`
is a strictly increasing function of `u`.  Conversely every increasing affine map of the line is
induced by such a chart.

The boundary of the strip `[0, 1] × ℝ` consists of two lines, and a chart of the strip at its
boundary maps the boundary line of the half-plane into one of them.  In the same way the boundary
of the half-plane without the origin consists of two half-lines, and a chart at its boundary maps
the boundary line into one of them.

## Main definitions and statements

* `Skein.HalfPlaneBoundary.bpt u`: the boundary point `(0, u)`.
* `Skein.HalfPlaneBoundary.strictMono_of_isOrientedHalfDisc`: the image of `(0, u)` under an
  orientation-preserving chart at the boundary moves up the boundary line as `u` grows.
* `Skein.HalfPlaneBoundary.stretch a b`: the chart `(x₀, x₁) ↦ (x₀, a x₁ + b)`;
  `Skein.HalfPlaneBoundary.isOrientedHalfDisc_stretch`: it is orientation-preserving for `a > 0`.
* `Skein.HalfPlaneBoundary.parabola`: the arc of parabola `x₀ = x₁ (1 - x₁)`, over which the
  U-turn tangle stands; it is a properly embedded arc, the image of the standard curve
  `4 x₀ = 1 - x₁²` under an affine chart, and the heights of the two ends of the U-turn are
  compared.
* `Skein.StripBoundary.fst_eq_of_boundary_iff`: a chart of the strip at its boundary, smooth or
  not, maps the boundary line of the half-plane into one boundary line of the strip.
* `Skein.StripBoundary.crossSegment`: the segment `[0, 1] × {0}`, over which the arc across the
  strip stands; it is a properly embedded arc and does not cut off a half-disc.
* `Skein.PuncturedBoundary.val_one_mul_pos`: a chart of the half-plane without the origin at its
  boundary maps the boundary line into one of the two boundary half-lines;
  `Skein.PuncturedBoundary.exists_isRelMulticurve_image_cornerCurve`: the arc of parabola around
  the origin is a properly embedded arc; the points, the ends and the projection of the arc
  around the origin.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.HalfPlaneBoundary

/-- The determinant of an endomorphism of the plane, in terms of its values on the standard
basis. -/
theorem det_eq (D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    LinearMap.det (D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      D (EuclideanSpace.single 0 1) 0 * D (EuclideanSpace.single 1 1) 1 -
        D (EuclideanSpace.single 1 1) 0 * D (EuclideanSpace.single 0 1) 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

/-- The boundary point `(0, u)` of the closed half-plane. -/
def bpt (u : ℝ) : EuclideanHalfSpace 2 :=
  ⟨!₂[0, u], by simp⟩

/-- The first coordinate of the boundary point `(0, u)`. -/
theorem bpt_val_zero (u : ℝ) : (bpt u).1 0 = 0 := by
  simp [bpt]

/-- The second coordinate of the boundary point `(0, u)`. -/
theorem bpt_val_one (u : ℝ) : (bpt u).1 1 = u := by
  simp [bpt]

/-- The standard half-disc is a neighbourhood of the origin of the half-plane. -/
theorem standardHalfDisc_mem_nhds_zero : standardHalfDisc ∈ 𝓝 (0 : EuclideanHalfSpace 2) := by
  have hopen : IsOpen {x : EuclideanHalfSpace 2 | ∀ k, |x.1 k| < 3} := by
    have h : {x : EuclideanHalfSpace 2 | ∀ k, |x.1 k| < 3} =
        ⋂ k : Fin 2, {x : EuclideanHalfSpace 2 | |x.1 k| < 3} := by
      ext x
      simp
    rw [h]
    refine isOpen_iInter_of_finite fun k => ?_
    have hc : Continuous fun x : EuclideanHalfSpace 2 => |x.1 k| :=
      continuous_abs.comp ((EuclideanSpace.proj k).continuous.comp continuous_subtype_val)
    exact isOpen_lt hc continuous_const
  refine Filter.mem_of_superset (hopen.mem_nhds ?_) fun x hx k => (hx k).le
  intro k
  change |(0 : EuclideanSpace ℝ (Fin 2)) k| < 3
  simp

/-- The boundary point `(0, u)` with `|u| ≤ 3` lies in the standard half-disc. -/
theorem bpt_mem_standardHalfDisc {u : ℝ} (hu : |u| ≤ 3) : bpt u ∈ standardHalfDisc := by
  intro k
  fin_cases k
  · change |(bpt u).1 0| ≤ 3
    rw [bpt_val_zero]
    norm_num
  · change |(bpt u).1 1| ≤ 3
    rw [bpt_val_one]
    exact hu

/-- A point of the half-plane whose first coordinate vanishes is a point `(0, u)`. -/
theorem eq_bpt {x : EuclideanHalfSpace 2} (hx : x.1 0 = 0) : x = bpt (x.1 1) := by
  apply Subtype.ext
  ext i
  fin_cases i
  · simpa [bpt] using hx
  · simp [bpt]

/-- A smooth self-map of the closed half-plane, read through the model, is differentiable within
the half-plane of the model vector space. -/
theorem hasFDerivWithinAt_model {ψ : EuclideanHalfSpace 2 → EuclideanHalfSpace 2}
    (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ) (x : EuclideanHalfSpace 2) :
    HasFDerivWithinAt ((𝓡∂ 2) ∘ ψ ∘ (𝓡∂ 2).symm)
      (fderivWithin ℝ ((𝓡∂ 2) ∘ ψ ∘ (𝓡∂ 2).symm) (range (𝓡∂ 2)) ((𝓡∂ 2) x))
      (range (𝓡∂ 2)) ((𝓡∂ 2) x) := by
  have hmd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) ψ x := hψ.mdifferentiableAt (by simp)
  have h := ((mdifferentiableAt_iff ψ x).1 hmd).2
  rw [Manifold.writtenInExtChartAt_modelSpace, extChartAt_self_apply ℝ] at h
  exact h.hasFDerivWithinAt

/-- The points of the model plane with non-negative first coordinate are the range of the
model. -/
theorem mem_range_model {z : EuclideanSpace ℝ (Fin 2)} (hz : 0 ≤ z 0) : z ∈ range (𝓡∂ 2) :=
  ⟨⟨z, hz⟩, rfl⟩

/-- The first coordinate of a point of the range of the model is non-negative. -/
theorem nonneg_of_mem_range_model {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ range (𝓡∂ 2)) :
    0 ≤ z 0 := by
  obtain ⟨x, rfl⟩ := hz
  exact x.2

/-- Let `ψ` be a smooth map of the closed half-plane to itself that sends exactly the boundary
line to the boundary line, and `D` its differential at the boundary point `(0, u)`, read through
the model.  Then `D` maps the direction of the boundary line into the boundary line, and the
inward direction to the inner side or into the boundary line: the first coordinate of `D e₁`
vanishes, and the first coordinate of `D e₀` is non-negative. -/
theorem fderivWithin_boundary_fst {ψ : EuclideanHalfSpace 2 → EuclideanHalfSpace 2}
    (hsm : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ)
    (hbd : ∀ x, ψ x ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ x.1 0 = 0) (u : ℝ) :
    fderivWithin ℝ ((𝓡∂ 2) ∘ ψ ∘ (𝓡∂ 2).symm) (range (𝓡∂ 2)) ((𝓡∂ 2) (bpt u))
        (EuclideanSpace.single 1 1) 0 = 0 ∧
      0 ≤ fderivWithin ℝ ((𝓡∂ 2) ∘ ψ ∘ (𝓡∂ 2).symm) (range (𝓡∂ 2)) ((𝓡∂ 2) (bpt u))
        (EuclideanSpace.single 0 1) 0 := by
  set F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := (𝓡∂ 2) ∘ ψ ∘ (𝓡∂ 2).symm
    with hF
  set a : EuclideanSpace ℝ (Fin 2) := (𝓡∂ 2) (bpt u) with ha
  set D := fderivWithin ℝ F (range (𝓡∂ 2)) a with hDdef
  have hD : HasFDerivWithinAt F D (range (𝓡∂ 2)) a := hasFDerivWithinAt_model hsm (bpt u)
  -- the first coordinate of `F` is non-negative, and vanishes on the boundary line
  have hF0 : ∀ z, 0 ≤ F z 0 := fun z => (ψ ((𝓡∂ 2).symm z)).2
  have ha0 : a 0 = 0 := bpt_val_zero u
  have hFa : F a 0 = 0 := by
    have h1 : (𝓡∂ 2).symm a = bpt u := (𝓡∂ 2).left_inv (bpt u)
    have h2 : ψ (bpt u) ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := (hbd (bpt u)).2 (bpt_val_zero u)
    have h3 := (Surface.HalfSpace.mem_boundary_iff (ψ (bpt u))).1 h2
    change (ψ ((𝓡∂ 2).symm a)).1 0 = 0
    rw [h1]
    exact h3
  have hmin : IsLocalMinOn (fun z => F z 0) (range (𝓡∂ 2)) a :=
    Filter.Eventually.of_forall fun z => by
      change F a 0 ≤ F z 0
      rw [hFa]
      exact hF0 z
  have hD0 : HasFDerivWithinAt (fun z => F z 0)
      ((EuclideanSpace.proj (0 : Fin 2)).comp D) (range (𝓡∂ 2)) a :=
    ((EuclideanSpace.proj (0 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := F a)).comp_hasFDerivWithinAt a hD
  have hcone : ∀ y : EuclideanSpace ℝ (Fin 2), 0 ≤ y 0 →
      y ∈ posTangentConeAt (range (𝓡∂ 2)) a := by
    intro y hy
    refine mem_posTangentConeAt_of_segment_subset ?_
    intro z hz
    rw [segment_eq_image'] at hz
    obtain ⟨θ, hθ, rfl⟩ := hz
    refine mem_range_model ?_
    have : (a + θ • (a + y - a)) 0 = a 0 + θ * y 0 := by simp
    rw [this, ha0]
    have := mul_nonneg hθ.1 hy
    linarith
  have h00 : 0 ≤ D (EuclideanSpace.single 0 1) 0 :=
    hmin.hasFDerivWithinAt_nonneg hD0 (hcone _ (by simp))
  have h10 : 0 ≤ D (EuclideanSpace.single 1 1) 0 :=
    hmin.hasFDerivWithinAt_nonneg hD0 (hcone _ (by simp))
  have h10' : 0 ≤ D (-EuclideanSpace.single 1 1) 0 :=
    hmin.hasFDerivWithinAt_nonneg hD0 (hcone _ (by simp))
  refine ⟨?_, h00⟩
  rw [map_neg] at h10'
  have : (-(D (EuclideanSpace.single 1 1))) 0 = -(D (EuclideanSpace.single 1 1) 0) := rfl
  rw [this] at h10'
  linarith

/-- Let `ψ` be an orientation-preserving chart of the closed half-plane at its boundary, and `D`
its differential at the boundary point `(0, u)`, read through the model.  Then `D` maps the
direction of the boundary line to itself, without reversing it: the vector `D e₁` has vanishing
first coordinate and positive second coordinate. -/
theorem fderivWithin_boundary {ψ : EuclideanHalfSpace 2 → EuclideanHalfSpace 2}
    (hψ : IsOrientedHalfDisc halfPlaneOrientation ψ) (u : ℝ) :
    fderivWithin ℝ ((𝓡∂ 2) ∘ ψ ∘ (𝓡∂ 2).symm) (range (𝓡∂ 2)) ((𝓡∂ 2) (bpt u))
        (EuclideanSpace.single 1 1) 0 = 0 ∧
      0 < fderivWithin ℝ ((𝓡∂ 2) ∘ ψ ∘ (𝓡∂ 2).symm) (range (𝓡∂ 2)) ((𝓡∂ 2) (bpt u))
        (EuclideanSpace.single 1 1) 1 := by
  obtain ⟨hsm, hpres, -, hbd⟩ := hψ
  obtain ⟨h10, h00⟩ := fderivWithin_boundary_fst hsm hbd u
  have hdet : 0 < LinearMap.det
      (fderivWithin ℝ ((𝓡∂ 2) ∘ ψ ∘ (𝓡∂ 2).symm) (range (𝓡∂ 2)) ((𝓡∂ 2) (bpt u)) :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    (Manifold.Orientation.preserves_ofModel_iff_det_fderivWithin _
      (hsm.mdifferentiable (by simp))).1 hpres (bpt u)
  refine ⟨h10, ?_⟩
  rw [det_eq, h10, zero_mul, sub_zero] at hdet
  by_contra hneg
  exact absurd hdet (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos h00 (not_lt.mp hneg)))

/-- The boundary line of the closed half-plane, read in the model plane, is the line through
the origin in the direction of the second basis vector. -/
theorem model_bpt (t : ℝ) :
    ((𝓡∂ 2) (bpt t) : EuclideanSpace ℝ (Fin 2)) = t • EuclideanSpace.single 1 (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [bpt]

/-- The image of the boundary point `(0, u)` under an orientation-preserving chart of the closed
half-plane at its boundary moves up the boundary line as `u` grows. -/
theorem strictMono_of_isOrientedHalfDisc {ψ : EuclideanHalfSpace 2 → EuclideanHalfSpace 2}
    (hψ : IsOrientedHalfDisc halfPlaneOrientation ψ) :
    StrictMono fun u : ℝ => (ψ (bpt u)).1 1 := by
  apply strictMono_of_deriv_pos
  intro u
  have hD := hasFDerivWithinAt_model hψ.1 (bpt u)
  have hc : HasDerivAt (fun t : ℝ => ((𝓡∂ 2) (bpt t) : EuclideanSpace ℝ (Fin 2)))
      (EuclideanSpace.single 1 1) u := by
    have h1 : (fun t : ℝ => ((𝓡∂ 2) (bpt t) : EuclideanSpace ℝ (Fin 2))) =
        fun t => t • EuclideanSpace.single 1 (1 : ℝ) := funext model_bpt
    rw [h1]
    simpa using (hasDerivAt_id u).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have hcomp := hasDerivWithinAt_univ.1
    (hD.comp_hasDerivWithinAt u hc.hasDerivWithinAt (s := univ) fun t _ => mem_range_self _)
  have hF : (((𝓡∂ 2) ∘ ψ ∘ (𝓡∂ 2).symm) ∘ fun t : ℝ => ((𝓡∂ 2) (bpt t))) =
      fun t => (ψ (bpt t)).1 := by
    funext t
    change (𝓡∂ 2) (ψ ((𝓡∂ 2).symm ((𝓡∂ 2) (bpt t)))) = _
    rw [(𝓡∂ 2).left_inv]
    rfl
  rw [hF] at hcomp
  have hp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) => z 1)
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (ψ (bpt u)).1 :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasDerivAt (fun t => (ψ (bpt t)).1 1)
      (fderivWithin ℝ ((𝓡∂ 2) ∘ ψ ∘ (𝓡∂ 2).symm) (range (𝓡∂ 2)) ((𝓡∂ 2) (bpt u))
        (EuclideanSpace.single 1 1) 1) u :=
    HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (ψ (bpt t)).1) u hp hcomp
  rw [h1.deriv]
  exact (fderivWithin_boundary hψ u).2

/-- The boundary point `(0, u)` depends continuously on `u`. -/
theorem continuous_bpt : Continuous bpt := by
  refine Continuous.subtype_mk ?_ _
  have h1 : (fun t : ℝ => (!₂[0, t] : EuclideanSpace ℝ (Fin 2))) =
      fun t => t • EuclideanSpace.single 1 (1 : ℝ) := funext model_bpt
  rw [h1]
  fun_prop

/-- An orientation-preserving chart of the closed half-plane at its boundary keeps the order of
the points of the boundary line. -/
theorem snd_lt_snd_of_isOrientedHalfDisc {ψ : EuclideanHalfSpace 2 → EuclideanHalfSpace 2}
    (hψ : IsOrientedHalfDisc halfPlaneOrientation ψ) {x y : EuclideanHalfSpace 2}
    (hx : x.1 0 = 0) (hy : y.1 0 = 0) (hyx : y.1 1 < x.1 1) : (ψ y).1 1 < (ψ x).1 1 := by
  have h : (ψ (bpt (y.1 1))).1 1 < (ψ (bpt (x.1 1))).1 1 :=
    strictMono_of_isOrientedHalfDisc hψ hyx
  rwa [← eq_bpt hx, ← eq_bpt hy] at h

/-! ### Affine charts -/

/-- The linear map `(x₀, x₁) ↦ (x₀, a x₁)` of the plane. -/
def stretchLin (a : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
    (a - 1) • (EuclideanSpace.proj (1 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

/-- The first coordinate of `(x₀, a x₁)`. -/
theorem stretchLin_apply_zero (a : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    stretchLin a z 0 = z 0 := by
  simp [stretchLin]

/-- The second coordinate of `(x₀, a x₁)`. -/
theorem stretchLin_apply_one (a : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    stretchLin a z 1 = a * z 1 := by
  simp [stretchLin]
  ring

/-- The determinant of `(x₀, x₁) ↦ (x₀, a x₁)` is `a`. -/
theorem det_stretchLin (a : ℝ) :
    LinearMap.det (stretchLin a : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      a := by
  rw [det_eq, stretchLin_apply_zero, stretchLin_apply_one, stretchLin_apply_zero,
    stretchLin_apply_one]
  simp

/-- The affine map `(x₀, x₁) ↦ (x₀, a x₁ + b)` of the plane. -/
def stretchPlane (a b : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  stretchLin a z + b • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-- The first coordinate of `(x₀, a x₁ + b)`. -/
theorem stretchPlane_apply_zero (a b : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    stretchPlane a b z 0 = z 0 := by
  simp [stretchPlane, stretchLin_apply_zero]

/-- The second coordinate of `(x₀, a x₁ + b)`. -/
theorem stretchPlane_apply_one (a b : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    stretchPlane a b z 1 = a * z 1 + b := by
  simp [stretchPlane, stretchLin_apply_one]

/-- The derivative of the affine map `(x₀, x₁) ↦ (x₀, a x₁ + b)`. -/
theorem hasFDerivAt_stretchPlane (a b : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (stretchPlane a b) (stretchLin a) z :=
  (stretchLin a).hasFDerivAt.add_const _

/-- The chart `(x₀, x₁) ↦ (x₀, a x₁ + b)` of the closed half-plane. -/
def stretch (a b : ℝ) (x : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  ⟨stretchPlane a b x.1, by rw [stretchPlane_apply_zero]; exact x.2⟩

/-- The first coordinate of the image of a point under the chart `(x₀, x₁) ↦ (x₀, a x₁ + b)`. -/
theorem stretch_val_zero (a b : ℝ) (x : EuclideanHalfSpace 2) : (stretch a b x).1 0 = x.1 0 :=
  stretchPlane_apply_zero a b x.1

/-- The second coordinate of the image of a point under the chart
`(x₀, x₁) ↦ (x₀, a x₁ + b)`. -/
theorem stretch_val_one (a b : ℝ) (x : EuclideanHalfSpace 2) :
    (stretch a b x).1 1 = a * x.1 1 + b :=
  stretchPlane_apply_one a b x.1

/-- The chart `(x₀, x₁) ↦ (x₀, a x₁ + b)` carries the boundary point `(0, u)` to
`(0, a u + b)`. -/
theorem stretch_bpt (a b u : ℝ) : stretch a b (bpt u) = bpt (a * u + b) := by
  have h := eq_bpt (x := stretch a b (bpt u)) (by rw [stretch_val_zero, bpt_val_zero])
  rwa [stretch_val_one, bpt_val_one] at h

/-- Read through the model, the chart `(x₀, x₁) ↦ (x₀, a x₁ + b)` is the affine map of the
plane. -/
theorem model_stretch (a b : ℝ) {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ range (𝓡∂ 2)) :
    (𝓡∂ 2) (stretch a b ((𝓡∂ 2).symm y)) = stretchPlane a b y := by
  obtain ⟨x, rfl⟩ := hy
  rw [(𝓡∂ 2).left_inv]
  rfl

/-- For `a > 0` the map `(x₀, x₁) ↦ (x₀, a x₁ + b)` is an orientation-preserving chart of the
closed half-plane at its boundary. -/
theorem isOrientedHalfDisc_stretch {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IsOrientedHalfDisc halfPlaneOrientation (stretch a b) := by
  have hdiff : ContDiff ℝ ∞ (stretchPlane a b) :=
    (stretchLin a).contDiff.add contDiff_const
  have hcont : Continuous (stretch a b) :=
    (hdiff.continuous.comp continuous_subtype_val).subtype_mk _
  refine ⟨?_, ?_, ?_, fun x => ?_⟩
  · rw [Manifold.contMDiff_modelSpace_iff]
    exact hdiff.contDiffOn.congr fun y hy => model_stretch a b hy
  · refine (Manifold.Orientation.preserves_ofModel_iff _ hcont
      (hdiff.differentiable (by simp)) fun y hy => model_stretch a b hy).2 fun x => ?_
    rw [(hasFDerivAt_stretchPlane a b _).fderiv, det_stretchLin]
    exact ha
  · intro x _ y _ h
    have h0 : x.1 0 = y.1 0 := by
      rw [← stretch_val_zero a b x, ← stretch_val_zero a b y, h]
    have h1 : a * x.1 1 + b = a * y.1 1 + b := by
      rw [← stretch_val_one a b x, ← stretch_val_one a b y, h]
    have h1' : x.1 1 = y.1 1 := mul_left_cancel₀ ha.ne' (add_right_cancel h1)
    apply Subtype.ext
    ext i
    fin_cases i
    · exact h0
    · exact h1'
  · rw [Surface.HalfSpace.mem_boundary_iff, stretch_val_zero]

/-! ### The U-turn -/

/-- The arc of parabola `x₀ = x₁ (1 - x₁)` of the closed half-plane, which runs from the boundary
point `(0, 0)` to the boundary point `(0, 1)`. -/
def parabola : Set (EuclideanHalfSpace 2) :=
  {y | y.1 0 = y.1 1 * (1 - y.1 1)}

/-- The second coordinate of a point of the arc of parabola lies in `[0, 1]`. -/
theorem snd_mem_Icc_of_mem_parabola {y : EuclideanHalfSpace 2} (hy : y ∈ parabola) :
    y.1 1 ∈ Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ y.1 1 * (1 - y.1 1) := by
    rw [← show y.1 0 = y.1 1 * (1 - y.1 1) from hy]
    exact y.2
  constructor <;> nlinarith

/-- The arc of parabola is the image of the U-turn `t ↦ (t (1 - t), t)`, `0 ≤ t ≤ 1`. -/
theorem arch_image_eq_parabola : arch id '' Icc (0 : ℝ) 1 = parabola := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    change (arch id t).1 0 = (arch id t).1 1 * (1 - (arch id t).1 1)
    rw [arch_val_zero, arch_val_one, max_eq_left (mul_nonneg ht.1 (by linarith [ht.2]))]
    rfl
  · intro hy
    have ht := snd_mem_Icc_of_mem_parabola hy
    refine ⟨y.1 1, ht, ?_⟩
    apply Subtype.ext
    ext i
    fin_cases i
    · change (arch id (y.1 1)).1 0 = y.1 0
      rw [arch_val_zero, max_eq_left (mul_nonneg ht.1 (by linarith [ht.2]))]
      exact hy.symm
    · rfl

/-- The arc of parabola is connected. -/
theorem isPreconnected_parabola : IsPreconnected parabola := by
  rw [← arch_image_eq_parabola]
  exact isPreconnected_Icc.image _ (contMDiffOn_arch contDiff_id).continuousOn

/-- The boundary point `(0, 0)` lies on the arc of parabola. -/
theorem bpt_zero_mem_parabola : bpt 0 ∈ parabola := by
  change (bpt 0).1 0 = (bpt 0).1 1 * (1 - (bpt 0).1 1)
  rw [bpt_val_zero, bpt_val_one]
  ring

/-- The arc of parabola is a properly embedded arc of the closed half-plane. -/
theorem exists_isRelMulticurve_parabola :
    ∃ P : Set (EuclideanHalfSpace 2), Surface.IsRelMulticurve (𝓡∂ 2) P parabola := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  set γ : unitInterval → EuclideanHalfSpace 2 := fun t => arch id (t : ℝ) with hγdef
  have hcont : Continuous γ :=
    (contMDiffOn_arch contDiff_id).continuousOn.comp_continuous continuous_subtype_val
      fun t => t.2
  have hinj : Function.Injective γ := fun t t' h => Subtype.ext (injective_arch_id h)
  have hemb : Topology.IsEmbedding γ := (hcont.isClosedEmbedding hinj).isEmbedding
  have hb : ∀ t, γ t ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ t = 0 ∨ t = 1 := fun t => by
    rw [hγdef, arch_mem_boundary_iff id t.2]
    exact or_congr (Subtype.ext_iff (a1 := t) (a2 := 0)).symm
      (Subtype.ext_iff (a1 := t) (a2 := 1)).symm
  have hrange : range γ = parabola := by
    rw [← arch_image_eq_parabola, hγdef]
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, t.2, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, rfl⟩
  refine ⟨{x | ∃ _ : Fin 1, γ 0 = x ∨ γ 1 = x}, 0, 1, Fin.elim0, fun _ => γ, fun i => i.elim0,
    fun _ => ⟨hemb, hb⟩, fun i => i.elim0, fun i j hij => absurd (Subsingleton.elim i j) hij,
    fun i => i.elim0, ?_, rfl⟩
  rw [iUnion_of_empty, empty_union, iUnion_const, hrange]

/-- The chart `(x₀, x₁) ↦ (x₀, (x₁ + 1) / 2)` carries the standard curve `4 x₀ = 1 - x₁²` onto
the arc of parabola `x₀ = x₁ (1 - x₁)`: this arc cuts off a half-disc. -/
theorem stretch_image_cornerCurve : stretch (1 / 2) (1 / 2) '' cornerCurve = parabola := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : 4 * x.1 0 = 1 - x.1 1 ^ 2 := hx
    change (stretch (1 / 2) (1 / 2) x).1 0 =
      (stretch (1 / 2) (1 / 2) x).1 1 * (1 - (stretch (1 / 2) (1 / 2) x).1 1)
    rw [stretch_val_zero, stretch_val_one]
    linear_combination (1 / 4) * hx'
  · intro hy
    have hy' : y.1 0 = y.1 1 * (1 - y.1 1) := hy
    have hx0 : (!₂[y.1 0, 2 * y.1 1 - 1] : EuclideanSpace ℝ (Fin 2)) 0 = y.1 0 := rfl
    have hx1 : (!₂[y.1 0, 2 * y.1 1 - 1] : EuclideanSpace ℝ (Fin 2)) 1 = 2 * y.1 1 - 1 := rfl
    have hz : (0 : ℝ) ≤ (!₂[y.1 0, 2 * y.1 1 - 1] : EuclideanSpace ℝ (Fin 2)) 0 := by
      rw [hx0]
      exact y.2
    refine ⟨⟨!₂[y.1 0, 2 * y.1 1 - 1], hz⟩, ?_, ?_⟩
    · change 4 * (!₂[y.1 0, 2 * y.1 1 - 1] : EuclideanSpace ℝ (Fin 2)) 0 =
        1 - (!₂[y.1 0, 2 * y.1 1 - 1] : EuclideanSpace ℝ (Fin 2)) 1 ^ 2
      rw [hx0, hx1]
      linear_combination 4 * hy'
    · apply Subtype.ext
      ext i
      fin_cases i
      · change (stretch (1 / 2) (1 / 2) ⟨!₂[y.1 0, 2 * y.1 1 - 1], hz⟩).1 0 = y.1 0
        rw [stretch_val_zero]
        exact hx0
      · change (stretch (1 / 2) (1 / 2) ⟨!₂[y.1 0, 2 * y.1 1 - 1], hz⟩).1 1 = y.1 1
        rw [stretch_val_one]
        change 1 / 2 * (!₂[y.1 0, 2 * y.1 1 - 1] : EuclideanSpace ℝ (Fin 2)) 1 + 1 / 2 = y.1 1
        rw [hx1]
        ring

section UTurn

variable {L : Type*} {h₀ h₁ : ℝ} (hh : 1 < |h₀ - h₁|) (ε₀ ε₁ : L)

/-- The points of the U-turn tangle: those over the point `(t (1 - t), t)` of the half-plane,
`0 ≤ t ≤ 1`, whose height differs from `h₀ + (h₁ - h₀) t` by at most `1 / 2`. -/
theorem mem_uTurnTangle_iff (p : EuclideanHalfSpace 2 × ℝ) :
    p ∈ (uTurnTangle h₀ h₁ hh ε₀ ε₁).1.1 ↔
      ∃ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (-1 : ℝ) 1, p.1.val 0 = t * (1 - t) ∧ p.1.val 1 = t ∧
        p.2 = h₀ + (h₁ - h₀) * t + 1 / 2 * s := by
  rw [uTurnTangle, MarkedHalfPlane.arcTangle_arch_fst]
  rfl

/-- The U-turn tangle stands over the arc of parabola `x₀ = x₁ (1 - x₁)`. -/
theorem fst_image_uTurnTangle : Prod.fst '' (uTurnTangle h₀ h₁ hh ε₀ ε₁).1.1 = parabola := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨t, -, s, -, e0, e1, -⟩ := (mem_uTurnTangle_iff hh ε₀ ε₁ p).1 hp
    change p.1.1 0 = p.1.1 1 * (1 - p.1.1 1)
    rw [e0, e1]
  · intro hy
    have ht := snd_mem_Icc_of_mem_parabola hy
    exact ⟨(y, h₀ + (h₁ - h₀) * y.1 1), (mem_uTurnTangle_iff hh ε₀ ε₁ _).2
      ⟨y.1 1, ht, 0, ⟨by norm_num, by norm_num⟩, hy, rfl, by ring⟩, rfl⟩

/-- The points of the U-turn tangle over one point of the half-plane form an interval of the
vertical line. -/
theorem ordConnected_uTurnTangle (z : EuclideanHalfSpace 2) :
    {h : ℝ | (z, h) ∈ (uTurnTangle h₀ h₁ hh ε₀ ε₁).1.1}.OrdConnected := by
  refine ⟨fun a ha b hb c hc => ?_⟩
  obtain ⟨t, ht, s, hs, e0, e1, e2⟩ := (mem_uTurnTangle_iff hh ε₀ ε₁ _).1 ha
  obtain ⟨t', -, s', hs', -, e1', e2'⟩ := (mem_uTurnTangle_iff hh ε₀ ε₁ _).1 hb
  have htt : t' = t := e1'.symm.trans e1
  subst htt
  have e2a : a = h₀ + (h₁ - h₀) * t' + 1 / 2 * s := e2
  have e2b : b = h₀ + (h₁ - h₀) * t' + 1 / 2 * s' := e2'
  refine (mem_uTurnTangle_iff hh ε₀ ε₁ _).2
    ⟨t', ht, 2 * (c - (h₀ + (h₁ - h₀) * t')), ⟨?_, ?_⟩, e0, e1, ?_⟩
  · linarith [hc.1, hs.1]
  · linarith [hc.2, hs'.2]
  · change c = h₀ + (h₁ - h₀) * t' + 1 / 2 * (2 * (c - (h₀ + (h₁ - h₀) * t')))
    ring

/-- When `h₁ < h₀`, the end of the U-turn tangle over the boundary point `(0, 1)` lies below its
end over `(0, 0)`: of two of its points over boundary points, the one over the higher point of
the boundary line is the lower one. -/
theorem snd_lt_snd_of_mem_uTurnTangle (hlt : h₁ < h₀) {p q : EuclideanHalfSpace 2 × ℝ}
    (hp : p ∈ (uTurnTangle h₀ h₁ hh ε₀ ε₁).1.1) (hq : q ∈ (uTurnTangle h₀ h₁ hh ε₀ ε₁).1.1)
    (hp0 : p.1.1 0 = 0) (hq0 : q.1.1 0 = 0) (hqp : q.1.1 1 < p.1.1 1) : p.2 < q.2 := by
  obtain ⟨t, ht, s, hs, e0, e1, e2⟩ := (mem_uTurnTangle_iff hh ε₀ ε₁ p).1 hp
  obtain ⟨t', ht', s', hs', e0', e1', e2'⟩ := (mem_uTurnTangle_iff hh ε₀ ε₁ q).1 hq
  have e0a : t * (1 - t) = 0 := e0.symm.trans hp0
  have e0b : t' * (1 - t') = 0 := e0'.symm.trans hq0
  have hlt' : t' < t := by
    have h := hqp
    rwa [show q.1.1 1 = t' from e1', show p.1.1 1 = t from e1] at h
  have ht1 : t = 1 := by
    rcases mul_eq_zero.1 e0a with h | h
    · rw [h] at hlt'
      linarith [ht'.1]
    · linarith
  have ht0 : t' = 0 := by
    rcases mul_eq_zero.1 e0b with h | h
    · exact h
    · rw [ht1] at hlt'
      linarith
  have hd : 1 < h₀ - h₁ := by
    rw [abs_of_pos (by linarith)] at hh
    exact hh
  rw [e2, e2', ht1, ht0]
  linarith [hs.2, hs'.1]

/-- The end of the U-turn tangle over the boundary point `(0, 0)`, at the height `h₀`. -/
theorem bpt_zero_mem_uTurnTangle : (bpt 0, h₀) ∈ (uTurnTangle h₀ h₁ hh ε₀ ε₁).1.1 :=
  (mem_uTurnTangle_iff hh ε₀ ε₁ _).2 ⟨0, ⟨le_rfl, zero_le_one⟩, 0, ⟨by norm_num, by norm_num⟩,
    by rw [bpt_val_zero]; ring, bpt_val_one 0, by ring⟩

/-- The end of the U-turn tangle over the boundary point `(0, 1)`, at the height `h₁`. -/
theorem bpt_one_mem_uTurnTangle : (bpt 1, h₁) ∈ (uTurnTangle h₀ h₁ hh ε₀ ε₁).1.1 :=
  (mem_uTurnTangle_iff hh ε₀ ε₁ _).2 ⟨1, ⟨zero_le_one, le_rfl⟩, 0, ⟨by norm_num, by norm_num⟩,
    by rw [bpt_val_zero]; ring, bpt_val_one 1, by ring⟩

/-- An end of the U-turn tangle whose two ends carry the same label has this label. -/
theorem eq_of_mem_uTurnTangle_ends (ε : L) {l : L} {p : EuclideanHalfSpace 2 × ℝ}
    (hp : p ∈ (uTurnTangle h₀ h₁ hh ε ε).1.2 l) : l = ε := by
  obtain ⟨s, -, h | h⟩ := (mem_arcTangle_ends (isTangleParam_uTurn hh) ε ε l p).1 hp
  · exact h.1.symm
  · exact h.1.symm

end UTurn

end Skein.HalfPlaneBoundary

namespace Skein.StripBoundary

open Skein.HalfPlaneBoundary

section Chart

variable {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ}

/-- A continuous map from the half-plane to the strip `[0, 1] × ℝ` that sends the boundary line
to boundary points maps it into one of the two boundary lines of the strip: the first coordinate
of the image of a boundary point does not depend on the point.  This holds for every chart of
the strip at its boundary, smooth or not. -/
theorem fst_eq_of_boundary_iff (hc : Continuous ψ)
    (hb : ∀ x, ψ x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) ↔ x.1 0 = 0)
    {x y : EuclideanHalfSpace 2} (hx : x.1 0 = 0) (hy : y.1 0 = 0) :
    ((ψ x).1 : ℝ) = ((ψ y).1 : ℝ) := by
  have hf : Continuous fun u : ℝ => ((ψ (bpt u)).1 : ℝ) :=
    continuous_subtype_val.comp (continuous_fst.comp (hc.comp continuous_bpt))
  have hv : ∀ u : ℝ, ((ψ (bpt u)).1 : ℝ) = 0 ∨ ((ψ (bpt u)).1 : ℝ) = 1 := fun u =>
    (mem_boundary_strip_iff _).1 ((hb (bpt u)).2 (bpt_val_zero u))
  have key : ∀ u u' : ℝ, ((ψ (bpt u)).1 : ℝ) = 0 → ((ψ (bpt u')).1 : ℝ) = 1 → False := by
    intro u u' h0 h1
    have hpre := isPreconnected_range hf
    obtain ⟨c, hc⟩ := hpre.Icc_subset ⟨u, h0⟩ ⟨u', h1⟩
      (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1)
    have hc' : ((ψ (bpt c)).1 : ℝ) = 1 / 2 := hc
    rcases hv c with h | h <;> rw [hc'] at h <;> norm_num at h
  rw [eq_bpt hx, eq_bpt hy]
  rcases hv (x.1 1) with h | h <;> rcases hv (y.1 1) with h' | h'
  · rw [h, h']
  · exact (key _ _ h h').elim
  · exact (key _ _ h' h).elim
  · rw [h, h']

end Chart

/-- The segment `[0, 1] × {0}` of the strip, which joins its two boundary lines. -/
def crossSegment : Set (Icc (0 : ℝ) 1 × ℝ) :=
  {z | z.2 = 0}

/-- The segment across the strip is connected. -/
theorem isPreconnected_crossSegment : IsPreconnected crossSegment := by
  have h : crossSegment = (univ : Set (Icc (0 : ℝ) 1)) ×ˢ ({0} : Set ℝ) := by
    ext z
    simp [crossSegment]
  rw [h]
  exact isPreconnected_univ.prod isPreconnected_singleton

/-- The segment across the strip is a properly embedded arc. -/
theorem exists_isRelMulticurve_crossSegment :
    ∃ P : Set (Icc (0 : ℝ) 1 × ℝ),
      Surface.IsRelMulticurve ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) P crossSegment := by
  set γ : unitInterval → Icc (0 : ℝ) 1 × ℝ := fun t => (t, 0) with hγdef
  have hcont : Continuous γ := continuous_id.prodMk continuous_const
  have hinj : Function.Injective γ := fun t t' h => congrArg Prod.fst h
  have hemb : Topology.IsEmbedding γ := (hcont.isClosedEmbedding hinj).isEmbedding
  have hb : ∀ t, γ t ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) ↔ t = 0 ∨ t = 1 :=
    fun t => by
      rw [mem_boundary_strip_iff]
      exact or_congr (Subtype.ext_iff (a1 := t) (a2 := 0)).symm
        (Subtype.ext_iff (a1 := t) (a2 := 1)).symm
  have hrange : range γ = crossSegment := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      rfl
    · intro hz
      exact ⟨z.1, Prod.ext rfl (show (0 : ℝ) = z.2 from hz.symm)⟩
  refine ⟨{x | ∃ _ : Fin 1, γ 0 = x ∨ γ 1 = x}, 0, 1, Fin.elim0, fun _ => γ, fun i => i.elim0,
    fun _ => ⟨hemb, hb⟩, fun i => i.elim0, fun i j hij => absurd (Subsingleton.elim i j) hij,
    fun i => i.elim0, ?_, rfl⟩
  rw [iUnion_of_empty, empty_union, iUnion_const, hrange]

/-- The segment across the strip does not cut off a half-disc: it is not the image of the
standard curve under a chart of the strip at its boundary, smooth or not, because its two end
points lie on different boundary lines. -/
theorem image_cornerCurve_ne_crossSegment
    {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ} (hψ : Continuous ψ)
    (hinj : InjOn ψ standardHalfDisc)
    (hbd : ∀ x, ψ x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) ↔ x.1 0 = 0) :
    ψ '' cornerCurve ≠ crossSegment := by
  intro h
  have hc : ∀ u : ℝ, u ^ 2 = 1 → bpt u ∈ cornerCurve := fun u hu => by
    change 4 * (bpt u).1 0 = 1 - (bpt u).1 1 ^ 2
    rw [bpt_val_zero, bpt_val_one, hu]
    ring
  have ha : (ψ (bpt (-1))).2 = 0 := by
    have h1 : ψ (bpt (-1)) ∈ ψ '' cornerCurve := mem_image_of_mem ψ (hc (-1) (by norm_num))
    rw [h] at h1
    exact h1
  have hb : (ψ (bpt 1)).2 = 0 := by
    have h1 : ψ (bpt 1) ∈ ψ '' cornerCurve := mem_image_of_mem ψ (hc 1 (by norm_num))
    rw [h] at h1
    exact h1
  have hfst := fst_eq_of_boundary_iff hψ hbd (bpt_val_zero (-1)) (bpt_val_zero 1)
  have heq : ψ (bpt (-1)) = ψ (bpt 1) := Prod.ext (Subtype.ext hfst) (ha.trans hb.symm)
  have h2 := hinj (bpt_mem_standardHalfDisc (by norm_num))
    (bpt_mem_standardHalfDisc (by norm_num)) heq
  have h3 := congrArg (fun z : EuclideanHalfSpace 2 => z.1 1) h2
  simp only [bpt_val_one] at h3
  norm_num at h3

section StripTangle

variable {L : Type*} {h₀ h₁ r : ℝ} (hr : 0 < r) (ε₀ ε₁ : L)

/-- The strip tangle stands over the segment across the strip. -/
theorem fst_image_stripTangle :
    Prod.fst '' (stripTangle h₀ h₁ r hr ε₀ ε₁).1.1 = crossSegment := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ((mem_stripTangle_bands hr ε₀ ε₁ p).1 hp).1
  · intro hz
    refine ⟨(z, h₀ + (h₁ - h₀) * (z.1 : ℝ)), (mem_stripTangle_bands hr ε₀ ε₁ _).2 ⟨hz, ?_⟩, rfl⟩
    rw [sub_self, abs_zero]
    exact hr.le

/-- The points of the strip tangle over one point of the strip form an interval of the vertical
line. -/
theorem ordConnected_stripTangle (z : Icc (0 : ℝ) 1 × ℝ) :
    {h : ℝ | (z, h) ∈ (stripTangle h₀ h₁ r hr ε₀ ε₁).1.1}.OrdConnected := by
  refine ⟨fun a ha b hb c hc => ?_⟩
  obtain ⟨hz, ha'⟩ := (mem_stripTangle_bands hr ε₀ ε₁ _).1 ha
  obtain ⟨-, hb'⟩ := (mem_stripTangle_bands hr ε₀ ε₁ _).1 hb
  refine (mem_stripTangle_bands hr ε₀ ε₁ _).2 ⟨hz, ?_⟩
  rw [abs_le] at ha' hb' ⊢
  exact ⟨by linarith [ha'.1, hc.1], by linarith [hb'.2, hc.2]⟩

/-- Two points of the strip tangle whose first coordinates in the strip agree lie over the same
point of the strip. -/
theorem fst_eq_of_mem_stripTangle {p q : (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hp : p ∈ (stripTangle h₀ h₁ r hr ε₀ ε₁).1.1) (hq : q ∈ (stripTangle h₀ h₁ r hr ε₀ ε₁).1.1)
    (h : (p.1.1 : ℝ) = (q.1.1 : ℝ)) : p.1 = q.1 :=
  Prod.ext (Subtype.ext h) (((mem_stripTangle_bands hr ε₀ ε₁ p).1 hp).1.trans
    ((mem_stripTangle_bands hr ε₀ ε₁ q).1 hq).1.symm)

/-- The point at the height `h₀` over the point `(0, 0)` of the strip lies on the strip
tangle. -/
theorem left_mem_stripTangle :
    (((⟨0, left_mem_Icc.2 zero_le_one⟩, 0), h₀) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) ∈
      (stripTangle h₀ h₁ r hr ε₀ ε₁).1.1 :=
  (mem_stripTangle_bands hr ε₀ ε₁ _).2 ⟨rfl, by
    change |h₀ - (h₀ + (h₁ - h₀) * 0)| ≤ r
    rw [mul_zero, add_zero, sub_self, abs_zero]
    exact hr.le⟩

/-- The point at the height `h₁` over the point `(1, 0)` of the strip lies on the strip
tangle. -/
theorem right_mem_stripTangle :
    (((⟨1, right_mem_Icc.2 zero_le_one⟩, 0), h₁) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) ∈
      (stripTangle h₀ h₁ r hr ε₀ ε₁).1.1 :=
  (mem_stripTangle_bands hr ε₀ ε₁ _).2 ⟨rfl, by
    change |h₁ - (h₀ + (h₁ - h₀) * 1)| ≤ r
    rw [mul_one, add_sub_cancel, sub_self, abs_zero]
    exact hr.le⟩

/-- An end of the strip tangle whose two ends carry the same label has this label. -/
theorem eq_of_mem_stripTangle_ends (ε : L) {l : L} {p : (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hp : p ∈ (stripTangle h₀ h₁ r hr ε ε).1.2 l) : l = ε := by
  obtain ⟨-, h | h⟩ := (mem_stripTangle_ends hr ε ε l p).1 hp
  · exact h.1.symm
  · exact h.1.symm

/-- The end of the strip tangle over the point `(0, 0)` of the strip, at the height `h₀`, with
the label `ε₀`. -/
theorem left_mem_stripTangle_ends :
    (((⟨0, left_mem_Icc.2 zero_le_one⟩, 0), h₀) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) ∈
      (stripTangle h₀ h₁ r hr ε₀ ε₁).1.2 ε₀ :=
  (mem_stripTangle_ends hr ε₀ ε₁ ε₀ _).2 ⟨rfl, Or.inl ⟨rfl, rfl, by
    rw [sub_self, abs_zero]
    exact hr.le⟩⟩

/-- The end of the strip tangle over the point `(1, 0)` of the strip, at the height `h₁`, with
the label `ε₁`. -/
theorem right_mem_stripTangle_ends :
    (((⟨1, right_mem_Icc.2 zero_le_one⟩, 0), h₁) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) ∈
      (stripTangle h₀ h₁ r hr ε₀ ε₁).1.2 ε₁ :=
  (mem_stripTangle_ends hr ε₀ ε₁ ε₁ _).2 ⟨rfl, Or.inr ⟨rfl, rfl, by
    rw [sub_self, abs_zero]
    exact hr.le⟩⟩

end StripTangle

end Skein.StripBoundary

namespace Skein.PuncturedBoundary

open Skein.PuncturedHalfPlane

section Chart

variable {ψ : EuclideanHalfSpace 2 → puncturedHalfPlane}

/-- A continuous map of the half-plane to the half-plane without the origin which sends exactly
the boundary line to the boundary maps the boundary line into one of the two half-lines of the
boundary: the second coordinates of the images of two boundary points have the same sign. -/
theorem val_one_mul_pos (hc : Continuous ψ)
    (hb : ∀ x, ψ x ∈ (𝓡∂ 2).boundary puncturedHalfPlane ↔ x.val 0 = 0) (s s' : ℝ) :
    0 < (ψ (bd s) : EuclideanHalfSpace 2).val 1 * (ψ (bd s') : EuclideanHalfSpace 2).val 1 := by
  have hg : Continuous fun s : ℝ => (ψ (bd s) : EuclideanHalfSpace 2).val 1 :=
    continuous_val_one.comp (continuous_subtype_val.comp (hc.comp continuous_bd))
  have hne : ∀ s : ℝ, (ψ (bd s) : EuclideanHalfSpace 2).val 1 ≠ 0 := by
    intro s h1
    have h0 : (ψ (bd s) : EuclideanHalfSpace 2).val 0 = 0 :=
      (mem_boundary_iff _).1 ((hb (bd s)).2 (by simp [bd]))
    exact (ψ (bd s)).2 (ext_val h0 h1)
  have hpre := isPreconnected_range hg
  by_contra hneg
  have hlt : (ψ (bd s) : EuclideanHalfSpace 2).val 1 *
      (ψ (bd s') : EuclideanHalfSpace 2).val 1 < 0 :=
    lt_of_le_of_ne (not_lt.1 hneg) (mul_ne_zero (hne s) (hne s'))
  rcases mul_neg_iff.1 hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨u, hu⟩ := hpre.Icc_subset ⟨s', rfl⟩ ⟨s, rfl⟩ ⟨h2.le, h1.le⟩
    exact hne u hu
  · obtain ⟨u, hu⟩ := hpre.Icc_subset ⟨s, rfl⟩ ⟨s', rfl⟩ ⟨h1.le, h2.le⟩
    exact hne u hu

end Chart

/-- A point of the arc of parabola `4 x₀ = 1 - x₁²` is not the origin. -/
theorem ne_zero_of_mem_cornerCurve {x : EuclideanHalfSpace 2} (hx : x ∈ cornerCurve) : x ≠ 0 := by
  rintro rfl
  have h : 4 * (0 : EuclideanHalfSpace 2).val 0 = 1 - (0 : EuclideanHalfSpace 2).val 1 ^ 2 := hx
  have h0 : (0 : EuclideanHalfSpace 2).val 0 = 0 := rfl
  have h1 : (0 : EuclideanHalfSpace 2).val 1 = 0 := rfl
  rw [h0, h1] at h
  norm_num at h

/-- The image of the arc of parabola `4 x₀ = 1 - x₁²` in the half-plane without the origin is
the curve around the origin, run through on `[0, 1]`. -/
theorem image_cornerCurve_eq : incl '' cornerCurve = curve '' Icc (0 : ℝ) 1 := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h1 : 4 * x.val 0 = 1 - x.val 1 ^ 2 := hx
    have hx0 : 0 ≤ x.val 0 := x.2
    have hb := abs_le_one_iff_mul_self_le_one.2 (by nlinarith : x.val 1 * x.val 1 ≤ 1)
    rw [abs_le] at hb
    have ht : (x.val 1 + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have h0 : 0 ≤ (x.val 1 + 1) / 2 * (1 - (x.val 1 + 1) / 2) :=
      mul_nonneg ht.1 (by linarith [ht.2])
    have hq : x = arch (fun t => 2 * t - 1) ((x.val 1 + 1) / 2) := by
      refine ext_val ?_ ?_
      · rw [arch_val_zero, max_eq_left h0]
        linarith
      · rw [arch_val_one]
        ring
    refine ⟨(x.val 1 + 1) / 2, ht, ?_⟩
    rw [curve_eq, ← hq]
  · rintro ⟨t, ht, rfl⟩
    have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
    refine ⟨arch (fun t => 2 * t - 1) t, ?_, (curve_eq t).symm⟩
    change 4 * (arch (fun t => 2 * t - 1) t).val 0 = 1 - (arch (fun t => 2 * t - 1) t).val 1 ^ 2
    rw [arch_val_zero, arch_val_one, max_eq_left h0]
    ring

/-- The curve around the origin is continuous on `[0, 1]`. -/
theorem continuousOn_curve : ContinuousOn curve (Icc 0 1) := by
  have hg : ContDiff ℝ ∞ fun t : ℝ => 2 * t - 1 := by fun_prop
  have h : ContinuousOn (fun t => (curve t : EuclideanHalfSpace 2)) (Icc 0 1) :=
    (contMDiffOn_arch hg).continuousOn
  exact Topology.IsInducing.subtypeVal.continuousOn_iff.2 h

/-- The curve around the origin is injective. -/
theorem injective_curve : Function.Injective curve := by
  intro t t' e
  have := congrArg (fun y : puncturedHalfPlane => (y : EuclideanHalfSpace 2).val 1) e
  simp only [curve, arch_val_one] at this
  linarith

/-- The curve around the origin meets the boundary exactly at its two ends. -/
theorem curve_mem_boundary_iff {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    curve t ∈ (𝓡∂ 2).boundary puncturedHalfPlane ↔ t = 0 ∨ t = 1 := by
  rw [mem_boundary_iff, ← Manifold.mem_boundary_euclideanHalfSpace_iff]
  exact arch_mem_boundary_iff _ ht

/-- The arc around the origin is connected. -/
theorem isPreconnected_image_cornerCurve : IsPreconnected (incl '' cornerCurve) := by
  rw [image_cornerCurve_eq]
  exact isPreconnected_Icc.image _ continuousOn_curve

/-- The arc around the origin is a properly embedded arc of the half-plane without the origin. -/
theorem exists_isRelMulticurve_image_cornerCurve :
    ∃ P : Set puncturedHalfPlane, Surface.IsRelMulticurve (𝓡∂ 2) P (incl '' cornerCurve) := by
  set γ : unitInterval → puncturedHalfPlane := fun t => curve t with hγdef
  have hcont : Continuous γ := continuousOn_iff_continuous_domRestrict.1 continuousOn_curve
  have hinj : Function.Injective γ := fun t t' h => Subtype.ext (injective_curve h)
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have hemb : Topology.IsEmbedding γ := (hcont.isClosedEmbedding hinj).isEmbedding
  have hb : ∀ t, γ t ∈ (𝓡∂ 2).boundary puncturedHalfPlane ↔ t = 0 ∨ t = 1 := fun t => by
    rw [hγdef, curve_mem_boundary_iff t.2]
    exact or_congr (Subtype.ext_iff (a1 := t) (a2 := 0)).symm
      (Subtype.ext_iff (a1 := t) (a2 := 1)).symm
  have hrange : range γ = incl '' cornerCurve := by
    rw [image_cornerCurve_eq]
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, t.2, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, rfl⟩
  refine ⟨{x | ∃ _ : Fin 1, γ 0 = x ∨ γ 1 = x}, 0, 1, Fin.elim0, fun _ => γ, fun i => i.elim0,
    fun _ => ⟨hemb, hb⟩, fun i => i.elim0, fun i j hij => absurd (Subsingleton.elim i j) hij,
    fun i => i.elim0, ?_, rfl⟩
  rw [iUnion_of_empty, empty_union, iUnion_const, hrange]

section CornerTangle

variable {L : Type*} (μ ν : L)

/-- The points of the arc around the origin: those over a point of the arc of parabola
`4 x₀ = 1 - x₁²` whose height differs from `(1 + x₁) / 2` by at most `1/4`. -/
theorem mem_cornerTangle_bands (p : puncturedHalfPlane × ℝ) :
    p ∈ (cornerTangle μ ν).1.1 ↔ (p.1 : EuclideanHalfSpace 2) ∈ cornerCurve ∧
      |p.2 - (1 + (p.1 : EuclideanHalfSpace 2).val 1) / 2| ≤ 1 / 4 := by
  rw [cornerTangle_bands]
  constructor
  · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
    have hq : (incl q.1 : EuclideanHalfSpace 2) = q.1 :=
      coe_incl (ne_zero_of_mem_cornerCurve h1)
    change (incl q.1 : EuclideanHalfSpace 2) ∈ cornerCurve ∧
      |q.2 - (1 + (incl q.1 : EuclideanHalfSpace 2).val 1) / 2| ≤ 1 / 4
    rw [hq]
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨((p.1 : EuclideanHalfSpace 2), p.2), ⟨h1, h2⟩, Prod.ext (incl_coe p.1) rfl⟩

/-- The ends of the arc around the origin with the label `l`: the vertical segment of heights
`[-1/4, 1/4]` over the boundary point `(0, -1)` if `μ = l`, and the vertical segment of heights
`[3/4, 5/4]` over the boundary point `(0, 1)` if `ν = l`. -/
theorem mem_cornerTangle_ends (l : L) (p : puncturedHalfPlane × ℝ) :
    p ∈ (cornerTangle μ ν).1.2 l ↔
      (μ = l ∧ (p.1 : EuclideanHalfSpace 2).val 0 = 0 ∧
        (p.1 : EuclideanHalfSpace 2).val 1 = -1 ∧ |p.2| ≤ 1 / 4) ∨
      (ν = l ∧ (p.1 : EuclideanHalfSpace 2).val 0 = 0 ∧
        (p.1 : EuclideanHalfSpace 2).val 1 = 1 ∧ |p.2 - 1| ≤ 1 / 4) := by
  rw [cornerTangle_ends]
  have hne : ∀ q : EuclideanHalfSpace 2, (q.val 1 = -1 ∨ q.val 1 = 1) → q ≠ 0 := by
    intro q hq
    refine ne_zero_of_val (Or.inr ?_)
    rcases hq with h | h <;> rw [h] <;> norm_num
  constructor
  · rintro ((h | ⟨⟨q, ⟨h0, h1, h2⟩, rfl⟩, hl⟩) | ⟨⟨q, ⟨h0, h1, h2⟩, rfl⟩, hl⟩)
    · exact absurd h (notMem_empty _)
    · have hq : (incl q.1 : EuclideanHalfSpace 2) = q.1 := coe_incl (hne _ (Or.inl h1))
      refine Or.inl ⟨hl, ?_, ?_, h2⟩
      · change (incl q.1 : EuclideanHalfSpace 2).val 0 = 0
        rw [hq]
        exact h0
      · change (incl q.1 : EuclideanHalfSpace 2).val 1 = -1
        rw [hq]
        exact h1
    · have hq : (incl q.1 : EuclideanHalfSpace 2) = q.1 := coe_incl (hne _ (Or.inr h1))
      refine Or.inr ⟨hl, ?_, ?_, h2⟩
      · change (incl q.1 : EuclideanHalfSpace 2).val 0 = 0
        rw [hq]
        exact h0
      · change (incl q.1 : EuclideanHalfSpace 2).val 1 = 1
        rw [hq]
        exact h1
  · rintro (⟨hl, h0, h1, h2⟩ | ⟨hl, h0, h1, h2⟩)
    · exact Or.inl (Or.inr ⟨⟨((p.1 : EuclideanHalfSpace 2), p.2), ⟨h0, h1, h2⟩,
        Prod.ext (incl_coe p.1) rfl⟩, hl⟩)
    · exact Or.inr ⟨⟨((p.1 : EuclideanHalfSpace 2), p.2), ⟨h0, h1, h2⟩,
        Prod.ext (incl_coe p.1) rfl⟩, hl⟩

/-- The arc around the origin stands over the image of the arc of parabola. -/
theorem fst_image_cornerTangle :
    Prod.fst '' (cornerTangle μ ν).1.1 = incl '' cornerCurve := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p.1 : EuclideanHalfSpace 2), ((mem_cornerTangle_bands μ ν p).1 hp).1, incl_coe p.1⟩
  · rintro ⟨x, hx, rfl⟩
    have hx' : (incl x : EuclideanHalfSpace 2) = x := coe_incl (ne_zero_of_mem_cornerCurve hx)
    refine ⟨(incl x, (1 + x.val 1) / 2), (mem_cornerTangle_bands μ ν _).2 ⟨?_, ?_⟩, rfl⟩
    · change (incl x : EuclideanHalfSpace 2) ∈ cornerCurve
      rw [hx']
      exact hx
    · change |(1 + x.val 1) / 2 - (1 + (incl x : EuclideanHalfSpace 2).val 1) / 2| ≤ 1 / 4
      rw [hx', sub_self, abs_zero]
      norm_num

/-- The points of the arc around the origin over one point of the surface form an interval of
the vertical line. -/
theorem ordConnected_cornerTangle (z : puncturedHalfPlane) :
    {h : ℝ | (z, h) ∈ (cornerTangle μ ν).1.1}.OrdConnected := by
  refine ⟨fun a ha b hb c hc => ?_⟩
  obtain ⟨hz, ha'⟩ := (mem_cornerTangle_bands μ ν _).1 ha
  obtain ⟨-, hb'⟩ := (mem_cornerTangle_bands μ ν _).1 hb
  refine (mem_cornerTangle_bands μ ν _).2 ⟨hz, ?_⟩
  rw [abs_le] at ha' hb' ⊢
  exact ⟨by linarith [ha'.1, hc.1], by linarith [hb'.2, hc.2]⟩

/-- Two points of the arc around the origin over boundary points whose second coordinates have
the same sign lie over the same point. -/
theorem fst_eq_of_mem_cornerTangle {p q : puncturedHalfPlane × ℝ}
    (hp : p ∈ (cornerTangle μ ν).1.1) (hq : q ∈ (cornerTangle μ ν).1.1)
    (hp0 : (p.1 : EuclideanHalfSpace 2).val 0 = 0) (hq0 : (q.1 : EuclideanHalfSpace 2).val 0 = 0)
    (h : 0 < (p.1 : EuclideanHalfSpace 2).val 1 * (q.1 : EuclideanHalfSpace 2).val 1) :
    p.1 = q.1 := by
  have hp1 : 4 * (p.1 : EuclideanHalfSpace 2).val 0 = 1 - (p.1 : EuclideanHalfSpace 2).val 1 ^ 2 :=
    ((mem_cornerTangle_bands μ ν p).1 hp).1
  have hq1 : 4 * (q.1 : EuclideanHalfSpace 2).val 0 = 1 - (q.1 : EuclideanHalfSpace 2).val 1 ^ 2 :=
    ((mem_cornerTangle_bands μ ν q).1 hq).1
  rw [hp0] at hp1
  rw [hq0] at hq1
  refine Subtype.ext (ext_val (hp0.trans hq0.symm) ?_)
  have ha : (p.1 : EuclideanHalfSpace 2).val 1 ^ 2 = 1 := by linarith
  have hb : (q.1 : EuclideanHalfSpace 2).val 1 ^ 2 = 1 := by linarith
  have hab : (p.1 : EuclideanHalfSpace 2).val 1 * (q.1 : EuclideanHalfSpace 2).val 1 = 1 := by
    have h2 : ((p.1 : EuclideanHalfSpace 2).val 1 * (q.1 : EuclideanHalfSpace 2).val 1 - 1) *
        ((p.1 : EuclideanHalfSpace 2).val 1 * (q.1 : EuclideanHalfSpace 2).val 1 + 1) = 0 := by
      linear_combination (q.1 : EuclideanHalfSpace 2).val 1 ^ 2 * ha + hb
    rcases mul_eq_zero.1 h2 with h3 | h3
    · linarith
    · linarith
  have hsq : ((p.1 : EuclideanHalfSpace 2).val 1 - (q.1 : EuclideanHalfSpace 2).val 1) ^ 2 = 0 := by
    linear_combination ha + hb - 2 * hab
  exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hsq)

/-- The boundary point `(0, b)` with `b² = 1` lies on the arc of parabola, and its image lies
on the arc around the origin. -/
theorem incl_bd_mem_image_cornerCurve {b : ℝ} (hb : b ^ 2 = 1) :
    incl (bd b) ∈ incl '' cornerCurve := by
  refine mem_image_of_mem incl ?_
  change 4 * (bd b).val 0 = 1 - (bd b).val 1 ^ 2
  simp only [bd, pt_val_zero, pt_val_one, hb]
  norm_num

/-- The coordinates of the image of a boundary point `(0, b)` with `b ≠ 0`. -/
theorem coe_incl_bd {b : ℝ} (hb : b ≠ 0) : (incl (bd b) : EuclideanHalfSpace 2) = bd b :=
  coe_incl (ne_zero_of_val (Or.inr (by simpa [bd] using hb)))

/-- The end of the arc around the origin over the boundary point `(0, -1)`, at the height `0`,
has the label `μ`. -/
theorem low_mem_cornerTangle_ends :
    ((incl (bd (-1)), (0 : ℝ)) : puncturedHalfPlane × ℝ) ∈ (cornerTangle μ ν).1.2 μ := by
  refine (mem_cornerTangle_ends μ ν μ _).2 (Or.inl ⟨rfl, ?_, ?_, ?_⟩)
  · change (incl (bd (-1)) : EuclideanHalfSpace 2).val 0 = 0
    rw [coe_incl_bd (by norm_num)]
    simp [bd]
  · change (incl (bd (-1)) : EuclideanHalfSpace 2).val 1 = -1
    rw [coe_incl_bd (by norm_num)]
    simp [bd]
  · change |(0 : ℝ)| ≤ 1 / 4
    rw [abs_zero]
    norm_num

/-- The end of the arc around the origin over the boundary point `(0, 1)`, at the height `1`,
has the label `ν`. -/
theorem high_mem_cornerTangle_ends :
    ((incl (bd 1), (1 : ℝ)) : puncturedHalfPlane × ℝ) ∈ (cornerTangle μ ν).1.2 ν := by
  refine (mem_cornerTangle_ends μ ν ν _).2 (Or.inr ⟨rfl, ?_, ?_, ?_⟩)
  · change (incl (bd 1) : EuclideanHalfSpace 2).val 0 = 0
    rw [coe_incl_bd one_ne_zero]
    simp [bd]
  · change (incl (bd 1) : EuclideanHalfSpace 2).val 1 = 1
    rw [coe_incl_bd one_ne_zero]
    simp [bd]
  · change |(1 : ℝ) - 1| ≤ 1 / 4
    rw [sub_self, abs_zero]
    norm_num

/-- An end of the arc around the origin whose two ends carry the same label has this label. -/
theorem eq_of_mem_cornerTangle_ends (ε : L) {l : L} {p : puncturedHalfPlane × ℝ}
    (hp : p ∈ (cornerTangle ε ε).1.2 l) : l = ε := by
  rcases (mem_cornerTangle_ends ε ε l p).1 hp with h | h
  · exact h.1.symm
  · exact h.1.symm

end CornerTangle

end Skein.PuncturedBoundary
