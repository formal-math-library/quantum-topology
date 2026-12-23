/-
Arcs and a self-crossing loop in the closed half-plane, and the half-plane as a marked surface.
-/
import Canon.Lemmas.Manifold.IccCurve
import Canon.Lemmas.MarkedSurface.HalfPlaneRoundCircle
import Canon.Skein.MarkedSurface
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Arcs in the closed half-plane

Model curves in the closed half-plane `EuclideanHalfSpace 2 = {(x₀, x₁) | 0 ≤ x₀}`, a surface
whose boundary is the line `x₀ = 0`, for tests about curves in marked surfaces.

## Main definitions

* `Manifold.HalfPlane.arc γ hγ`: the map of the interval `[0, 1]` into the half-plane along a
  plane path `γ` which stays in the half-plane. It is smooth when `γ` is, and its differential
  is injective where the velocity of `γ` is not zero.
* `Manifold.HalfPlane.south`, `origin`, `north`: the points `(0, -1)`, `(0, 0)`, `(0, 1)` of the
  boundary line.
* `Manifold.HalfPlane.semicircle`: the half circle from `south` through `(1, 0)` to `north`;
  only its two ends are on the boundary line.
* `Manifold.HalfPlane.boundarySegment`: the segment of the boundary line from `south` through
  `origin` to `north`.
* `Manifold.HalfPlane.doubleCircle a ha`: the circle of radius one about `(a, 0)` run twice, a
  map of the circle which is an immersion and is not injective.
* `Skein.MarkedSurface.halfPlane`: the closed half-plane, with its standard orientation, as a
  marked surface for a finite set of points of the boundary line.
-/

open Set
open scoped Manifold ContDiff Real

namespace Manifold.HalfPlane

/-- The map of the interval `[0, 1]` into the closed half-plane along a plane path which stays
in the half-plane for parameters between `0` and `1`. -/
def arc (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (hγ : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ γ t 0)
    (t : Icc (0 : ℝ) 1) : EuclideanHalfSpace 2 :=
  ⟨γ t, hγ t t.2⟩

/-- The point of the plane under a point of the arc is the point of the path. -/
theorem val_arc (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (hγ : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ γ t 0)
    (t : Icc (0 : ℝ) 1) : (arc γ hγ t).val = γ t :=
  rfl

/-- The arc along a smooth plane path is a smooth map of the interval into the half-plane. -/
theorem contMDiff_arc {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ γ t 0) (hsm : ContDiff ℝ ∞ γ) :
    ContMDiff (𝓡∂ 1) (𝓡∂ 2) ∞ (arc γ hγ) := by
  rw [← contMDiffOn_univ]
  exact contMDiffOn_of_model_comp (contMDiff_comp_subtypeVal_Icc hsm).contMDiffOn

/-- The differential of the arc along a smooth plane path is injective at every point where the
velocity of the path is not zero, end points included. -/
theorem injective_mfderiv_arc {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ γ t 0) (hsm : ContDiff ℝ ∞ γ) (t : Icc (0 : ℝ) 1)
    (hd : deriv γ t ≠ 0) : Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 2) (arc γ hγ) t) :=
  injective_mfderiv_of_model_comp ((contMDiff_arc hγ hsm t).mdifferentiableAt (by simp))
    (injective_mfderiv_comp_subtypeVal_Icc t ((hsm.differentiable (by simp)).differentiableAt) hd)

/-- The point `(0, -1)` of the boundary line. -/
noncomputable def south : EuclideanHalfSpace 2 :=
  ⟨-EuclideanSpace.single 1 1, by simp⟩

/-- The point `(0, 0)` of the boundary line. -/
def origin : EuclideanHalfSpace 2 :=
  ⟨0, by simp⟩

/-- The point `(0, 1)` of the boundary line. -/
noncomputable def north : EuclideanHalfSpace 2 :=
  ⟨EuclideanSpace.single 1 1, by simp⟩

/-- The point `south` is on the boundary line. -/
theorem val_south_zero : south.val 0 = 0 := by simp [south]

/-- The point `origin` is on the boundary line. -/
theorem val_origin_zero : origin.val 0 = 0 := by simp [origin]

/-- The point `north` is on the boundary line. -/
theorem val_north_zero : north.val 0 = 0 := by simp [north]

/-- The points `south` and `north` are different. -/
theorem south_ne_north : south ≠ north := by
  intro h
  have h1 := congrArg (fun p : EuclideanHalfSpace 2 => p.val 1) h
  simp [south, north] at h1
  linarith

/-- The path `t ↦ (sin (π t), -cos (π t))` along the right half of the unit circle. -/
noncomputable def semicirclePath (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Real.sin (π * t) • EuclideanSpace.single 0 1 - Real.cos (π * t) • EuclideanSpace.single 1 1

/-- The first coordinate of the half circle path. -/
theorem semicirclePath_apply_zero (t : ℝ) : semicirclePath t 0 = Real.sin (π * t) := by
  simp [semicirclePath]

/-- The second coordinate of the half circle path. -/
theorem semicirclePath_apply_one (t : ℝ) : semicirclePath t 1 = -Real.cos (π * t) := by
  simp [semicirclePath]

/-- For parameters between `0` and `1` the half circle path stays in the closed half-plane. -/
theorem semicirclePath_apply_zero_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ semicirclePath t 0 :=
  fun t ht => by
    rw [semicirclePath_apply_zero]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht.1)
      (by nlinarith [Real.pi_pos, ht.2])

/-- The velocity of the half circle path. -/
theorem hasDerivAt_semicirclePath (t : ℝ) :
    HasDerivAt semicirclePath ((Real.cos (π * t) * π) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
      (-Real.sin (π * t) * π) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) t := by
  have h1 : HasDerivAt (fun s : ℝ => π * s) π t := by
    simpa using (hasDerivAt_id t).const_mul π
  exact (((Real.hasDerivAt_sin _).comp t h1).smul_const _).sub
    (((Real.hasDerivAt_cos _).comp t h1).smul_const _)

/-- The half circle path is smooth. -/
theorem contDiff_semicirclePath : ContDiff ℝ ∞ semicirclePath :=
  ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).smul contDiff_const).sub
    ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).smul contDiff_const)

/-- The velocity of the half circle path is never zero. -/
theorem deriv_semicirclePath_ne_zero (t : ℝ) : deriv semicirclePath t ≠ 0 := fun h => by
  rw [(hasDerivAt_semicirclePath t).deriv] at h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  simp [Real.pi_ne_zero] at h0 h1
  have h2 := Real.cos_sq_add_sin_sq (π * t)
  rw [h0, h1] at h2
  norm_num at h2

/-- The half circle of radius one about the origin in the closed half-plane, from `south`
through `(1, 0)` to `north`. -/
noncomputable def semicircle : Icc (0 : ℝ) 1 → EuclideanHalfSpace 2 :=
  arc semicirclePath semicirclePath_apply_zero_nonneg

/-- The half circle starts at `south`. -/
theorem semicircle_bot : semicircle ⊥ = south := by
  refine Subtype.ext ?_
  change semicirclePath 0 = -EuclideanSpace.single 1 1
  simp [semicirclePath]

/-- The half circle ends at `north`. -/
theorem semicircle_top : semicircle ⊤ = north := by
  refine Subtype.ext ?_
  change semicirclePath 1 = EuclideanSpace.single 1 1
  simp [semicirclePath]

/-- The half circle is a smooth map of the interval into the half-plane. -/
theorem contMDiff_semicircle : ContMDiff (𝓡∂ 1) (𝓡∂ 2) ∞ semicircle :=
  contMDiff_arc _ contDiff_semicirclePath

/-- The differential of the half circle is injective at every point, end points included. -/
theorem injective_mfderiv_semicircle (t : Icc (0 : ℝ) 1) :
    Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 2) semicircle t) :=
  injective_mfderiv_arc _ contDiff_semicirclePath t (deriv_semicirclePath_ne_zero t)

/-- The points of the half circle other than its two ends are not on the boundary line. -/
theorem semicircle_notMem_boundary (t : Icc (0 : ℝ) 1) (h0 : (0 : ℝ) < t) (h1 : (t : ℝ) < 1) :
    semicircle t ∉ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
  rw [mem_boundary_euclideanHalfSpace_iff]
  change semicirclePath t 0 ≠ 0
  rw [semicirclePath_apply_zero]
  exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne'

/-- The path `t ↦ (0, 2 t - 1)` along the boundary line. -/
noncomputable def boundaryPath (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (2 * t - 1) • EuclideanSpace.single 1 1

/-- The path along the boundary line has first coordinate zero. -/
theorem boundaryPath_apply_zero (t : ℝ) : boundaryPath t 0 = 0 := by
  simp [boundaryPath]

/-- The velocity of the path along the boundary line. -/
theorem hasDerivAt_boundaryPath (t : ℝ) :
    HasDerivAt boundaryPath ((2 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) t := by
  have h1 : HasDerivAt (fun s : ℝ => 2 * s - 1) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul 2).sub_const 1
  exact h1.smul_const _

/-- The path along the boundary line is smooth. -/
theorem contDiff_boundaryPath : ContDiff ℝ ∞ boundaryPath :=
  ((contDiff_const.mul contDiff_id).sub contDiff_const).smul contDiff_const

/-- The velocity of the path along the boundary line is never zero. -/
theorem deriv_boundaryPath_ne_zero (t : ℝ) : deriv boundaryPath t ≠ 0 := by
  rw [(hasDerivAt_boundaryPath t).deriv]
  simp

/-- The segment of the boundary line of the closed half-plane from `south` through `origin` to
`north`. -/
noncomputable def boundarySegment : Icc (0 : ℝ) 1 → EuclideanHalfSpace 2 :=
  arc boundaryPath fun t _ => (boundaryPath_apply_zero t).ge

/-- The boundary segment starts at `south`. -/
theorem boundarySegment_bot : boundarySegment ⊥ = south := by
  refine Subtype.ext ?_
  change boundaryPath 0 = -EuclideanSpace.single 1 1
  simp [boundaryPath]

/-- The boundary segment ends at `north`. -/
theorem boundarySegment_top : boundarySegment ⊤ = north := by
  refine Subtype.ext ?_
  change boundaryPath 1 = EuclideanSpace.single 1 1
  simp [boundaryPath]
  norm_num

/-- The middle point of the boundary segment is `origin`. -/
theorem boundarySegment_half : boundarySegment ⟨1 / 2, by norm_num, by norm_num⟩ = origin := by
  refine Subtype.ext ?_
  change boundaryPath (1 / 2) = 0
  simp [boundaryPath]

/-- The boundary segment is a smooth map of the interval into the half-plane. -/
theorem contMDiff_boundarySegment : ContMDiff (𝓡∂ 1) (𝓡∂ 2) ∞ boundarySegment :=
  contMDiff_arc _ contDiff_boundaryPath

/-- The differential of the boundary segment is injective at every point, end points included. -/
theorem injective_mfderiv_boundarySegment (t : Icc (0 : ℝ) 1) :
    Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 2) boundarySegment t) :=
  injective_mfderiv_arc _ contDiff_boundaryPath t (deriv_boundaryPath_ne_zero t)

/-- The points of the boundary segment other than its two ends are neither `south` nor
`north`. -/
theorem boundarySegment_notMem_pair (t : Icc (0 : ℝ) 1) (h0 : (0 : ℝ) < t) (h1 : (t : ℝ) < 1) :
    boundarySegment t ∉ ({south, north} : Set (EuclideanHalfSpace 2)) := by
  have hval : (boundarySegment t).val 1 = 2 * (t : ℝ) - 1 := by
    change boundaryPath t 1 = _
    simp [boundaryPath]
  rintro (h | h)
  · rw [h] at hval
    simp [south] at hval
    linarith
  · rw [h] at hval
    simp [north] at hval
    linarith

/-- The squaring map of the circle is smooth. -/
theorem contMDiff_circle_sq : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun z : Circle => z * z) :=
  contMDiff_id.mul contMDiff_id

/-- The differential of the squaring map of the circle is injective at every point. -/
theorem injective_mfderiv_circle_sq (z : Circle) :
    Function.Injective (mfderiv (𝓡 1) (𝓡 1) (fun z : Circle => z * z) z) := by
  have hcoe : ∀ w : Circle, MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) w :=
    fun w => (contMDiff_circle_coe w).mdifferentiableAt (by simp)
  have hsq : MDifferentiableAt (𝓡 1) (𝓡 1) (fun z : Circle => z * z) z :=
    (contMDiff_circle_sq z).mdifferentiableAt (by simp)
  have hd : HasDerivAt (fun w : ℂ => w * w) ((z : ℂ) + (z : ℂ)) (z : ℂ) := by
    simpa using (hasDerivAt_id' (z : ℂ)).fun_mul (hasDerivAt_id' (z : ℂ))
  have hf := hd.hasFDerivAt.restrictScalars ℝ
  have h1 : mfderiv (𝓡 1) 𝓘(ℝ, ℂ) ((fun z : Circle => (z : ℂ)) ∘ fun z : Circle => z * z) z =
      (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) (z * z)).comp
        (mfderiv (𝓡 1) (𝓡 1) (fun z : Circle => z * z) z) :=
    mfderiv_comp z (hcoe _) hsq
  have h2 : mfderiv (𝓡 1) 𝓘(ℝ, ℂ) ((fun w : ℂ => w * w) ∘ fun z : Circle => (z : ℂ)) z =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => w * w) (z : ℂ)).comp
        (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) z) :=
    mfderiv_comp z hf.differentiableAt.mdifferentiableAt (hcoe z)
  have h3 : ((fun z : Circle => (z : ℂ)) ∘ fun z : Circle => z * z) =
      ((fun w : ℂ => w * w) ∘ fun z : Circle => (z : ℂ)) := funext fun z => by simp
  rw [h3, h2, mfderiv_eq_fderiv, hf.fderiv] at h1
  have hz : (z : ℂ) + (z : ℂ) ≠ 0 := by
    rw [← two_mul]
    exact mul_ne_zero two_ne_zero z.coe_ne_zero
  have key : ∀ a b : ℂ, a * ((z : ℂ) + (z : ℂ)) = b * ((z : ℂ) + (z : ℂ)) → a = b :=
    fun a b hab => mul_right_cancel₀ hz hab
  intro v w hvw
  refine injective_mfderiv_circle_coe z ?_
  have h4 := congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ => L v) h1
  have h5 := congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ => L w) h1
  exact key _ _ (h4.trans ((congrArg _ hvw).trans h5.symm))

/-- The squaring map of the circle takes the same value at `1` and at `-1`. -/
theorem circle_exp_pi_mul_self : Circle.exp π * Circle.exp π = 1 * 1 := by
  rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi, mul_one]

/-- The point `-1` of the circle is not the point `1`. -/
theorem circle_exp_pi_ne_one : Circle.exp π ≠ 1 := by
  intro h
  have h2 := congrArg (fun z : Circle => (z : ℂ)) h
  simp only [Circle.coe_exp, Circle.coe_one] at h2
  rw [Complex.exp_pi_mul_I] at h2
  norm_num at h2

/-- The circle of radius one about `(a, 0)`, `1 ≤ a`, in the closed half-plane, run twice:
`z ↦ z² + a`. -/
noncomputable def doubleCircle (a : ℝ) (ha : 1 ≤ a) (z : Circle) : EuclideanHalfSpace 2 :=
  roundCircle a ha (z * z)

/-- The doubled circle is a smooth map of the circle into the half-plane. -/
theorem contMDiff_doubleCircle (a : ℝ) (ha : 1 ≤ a) :
    ContMDiff (𝓡 1) (𝓡∂ 2) ∞ (doubleCircle a ha) :=
  (contMDiff_roundCircle a ha).comp contMDiff_circle_sq

/-- The differential of the doubled circle is injective at every point. -/
theorem injective_mfderiv_doubleCircle (a : ℝ) (ha : 1 ≤ a) (z : Circle) :
    Function.Injective (mfderiv (𝓡 1) (𝓡∂ 2) (doubleCircle a ha) z) := by
  have hsq : MDifferentiableAt (𝓡 1) (𝓡 1) (fun z : Circle => z * z) z :=
    (contMDiff_circle_sq z).mdifferentiableAt (by simp)
  have hrc : MDifferentiableAt (𝓡 1) (𝓡∂ 2) (roundCircle a ha) (z * z) :=
    (contMDiff_roundCircle a ha (z * z)).mdifferentiableAt (by simp)
  have h1 : mfderiv (𝓡 1) (𝓡∂ 2) (roundCircle a ha ∘ fun z : Circle => z * z) z =
      (mfderiv (𝓡 1) (𝓡∂ 2) (roundCircle a ha) (z * z)).comp
        (mfderiv (𝓡 1) (𝓡 1) (fun z : Circle => z * z) z) :=
    mfderiv_comp z hrc hsq
  have h2 : doubleCircle a ha = roundCircle a ha ∘ fun z : Circle => z * z := rfl
  rw [h2, h1]
  exact (injective_mfderiv_roundCircle a ha (z * z)).comp (injective_mfderiv_circle_sq z)

/-- For `1 < a` the doubled circle does not meet the boundary line of the half-plane. -/
theorem doubleCircle_notMem_boundary {a : ℝ} (ha : 1 < a) (z : Circle) :
    doubleCircle a ha.le z ∉ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) :=
  roundCircle_notMem_boundary ha (z * z)

/-- The doubled circle is not injective: it takes the same value at `1` and at `-1`. -/
theorem not_injective_doubleCircle (a : ℝ) (ha : 1 ≤ a) :
    ¬ Function.Injective (doubleCircle a ha) := fun h =>
  circle_exp_pi_ne_one (h (by rw [doubleCircle, doubleCircle, circle_exp_pi_mul_self]))

end Manifold.HalfPlane

namespace Skein.MarkedSurface

open Manifold Manifold.HalfPlane

attribute [local instance] HalfPlane.t2Space HalfPlane.secondCountableTopology

/-- The closed half-plane with its standard orientation, as a marked surface for a finite set of
points of the boundary line. -/
noncomputable def halfPlane {B : Set (EuclideanHalfSpace 2)} (hfin : B.Finite)
    (hB : ∀ p ∈ B, p.val 0 = 0) : MarkedSurface (EuclideanHalfSpace 2) B :=
  ⟨Manifold.Orientation.ofModel (𝓡∂ 2)
      (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation, hfin,
    fun p hp => (mem_boundary_euclideanHalfSpace_iff p).2 (hB p hp)⟩

end Skein.MarkedSurface
