/-
The standard thickened disc in the four-dimensional half-space.
-/
import Canon.Lemmas.Manifold.HalfSpaceModelMap
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The standard disc in the half-space and its thickening

The graph of `1 - |u|²` over the unit disc is a disc in the half-space of `ℝ⁴`, transverse to
the boundary along the unit circle.  Rescaling it by positive factors and translating it in the
last coordinate fills an open set: `(u, v) ↦ (e^{v₀}(1 - |u|²), e^{v₀}u₀, e^{v₀}u₁, v₁)`.
An explicit inverse shows that this map is injective with bijective differential on the product
of the disc and the plane.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.HalfSpace.DiscModel

/-- The thickened standard disc, in coordinates. -/
def thickCoord (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![Real.exp (p.2 0) * (1 - (p.1 0 ^ 2 + p.1 1 ^ 2)), Real.exp (p.2 0) * p.1 0,
    Real.exp (p.2 0) * p.1 1, p.2 1]

@[simp] theorem thickCoord_zero (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    thickCoord p 0 = Real.exp (p.2 0) * (1 - (p.1 0 ^ 2 + p.1 1 ^ 2)) := rfl

@[simp] theorem thickCoord_one (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    thickCoord p 1 = Real.exp (p.2 0) * p.1 0 := rfl

@[simp] theorem thickCoord_two (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    thickCoord p 2 = Real.exp (p.2 0) * p.1 1 := rfl

@[simp] theorem thickCoord_three (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    thickCoord p 3 = p.2 1 := rfl

/-- The squared norm of a point of the plane in coordinates. -/
theorem norm_sq_eq (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]

/-- The thickened disc is smooth. -/
theorem contDiff_thickCoord : ContDiff ℝ ∞ thickCoord := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, thickCoord_zero, thickCoord_one,
      thickCoord_two, thickCoord_three] <;> fun_prop

/-- The common scale of a point: the positive root `r` of `r² - y₀ r = y₁² + y₂²`. -/
def scale (y : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (y 0 + Real.sqrt (y 0 ^ 2 + 4 * (y 1 ^ 2 + y 2 ^ 2))) / 2

/-- The inverse of the thickened disc. -/
def thickInv (y : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (WithLp.toLp 2 ![y 1 / scale y, y 2 / scale y], WithLp.toLp 2 ![Real.log (scale y), y 3])

/-- The scale is positive on the points where the root is not zero. -/
theorem scale_pos {y : EuclideanSpace ℝ (Fin 4)} (h0 : 0 ≤ y 0)
    (h : 0 < y 0 ^ 2 + 4 * (y 1 ^ 2 + y 2 ^ 2)) : 0 < scale y := by
  have := Real.sqrt_pos.2 h
  unfold scale
  linarith

/-- The inverse is smooth near the image of the product of the disc and the plane. -/
theorem contDiffAt_thickInv {y : EuclideanSpace ℝ (Fin 4)} (h0 : 0 ≤ y 0)
    (h : 0 < y 0 ^ 2 + 4 * (y 1 ^ 2 + y 2 ^ 2)) : ContDiffAt ℝ ∞ thickInv y := by
  have hne := (scale_pos h0 h).ne'
  have hc : ∀ i : Fin 4, ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 4) => z i) y := fun i => by
    fun_prop
  have hs : ContDiffAt ℝ ∞ scale y := by
    unfold scale
    refine ((hc 0).add ?_).div_const 2
    exact ((((hc 0).pow 2).add (contDiffAt_const.mul (((hc 1).pow 2).add ((hc 2).pow 2))))).sqrt
      h.ne'
  refine ContDiffAt.prodMk ?_ ?_
  · rw [contDiffAt_euclidean]
    intro i
    fin_cases i
    · exact (hc 1).div hs hne
    · exact (hc 2).div hs hne
  · rw [contDiffAt_euclidean]
    intro i
    fin_cases i
    · exact hs.log hne
    · exact hc 3

/-- The image of the product of the disc and the plane avoids the singular points. -/
theorem discriminant_pos {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} :
    0 < thickCoord p 0 ^ 2 + 4 * (thickCoord p 1 ^ 2 + thickCoord p 2 ^ 2) := by
  simp only [thickCoord_zero, thickCoord_one, thickCoord_two]
  have hk : Real.exp (p.2 0) ^ 2 * (1 + (p.1 0 ^ 2 + p.1 1 ^ 2)) ^ 2 =
      (Real.exp (p.2 0) * (1 - (p.1 0 ^ 2 + p.1 1 ^ 2))) ^ 2 +
        4 * ((Real.exp (p.2 0) * p.1 0) ^ 2 + (Real.exp (p.2 0) * p.1 1) ^ 2) := by ring
  rw [← hk]
  positivity

/-- On the product of the disc and the plane the coordinate `0` is nonnegative. -/
theorem thickCoord_zero_nonneg {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    (hp : ‖p.1‖ ≤ 1) : 0 ≤ thickCoord p 0 := by
  rw [thickCoord_zero, ← norm_sq_eq]
  have := norm_nonneg p.1
  exact mul_nonneg (Real.exp_pos _).le (by nlinarith)

/-- The coordinate `0` vanishes exactly over the circle. -/
theorem thickCoord_zero_eq_zero_iff {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} :
    thickCoord p 0 = 0 ↔ ‖p.1‖ = 1 := by
  rw [thickCoord_zero, ← norm_sq_eq, mul_eq_zero, or_iff_right (Real.exp_pos _).ne', sub_eq_zero,
    eq_comm, sq_eq_one_iff]
  exact or_iff_left (by linarith [norm_nonneg p.1])

/-- The inverse recovers the point. -/
theorem thickInv_thickCoord (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    thickInv (thickCoord p) = p := by
  have hs : scale (thickCoord p) = Real.exp (p.2 0) := by
    unfold scale
    have hk : thickCoord p 0 ^ 2 + 4 * (thickCoord p 1 ^ 2 + thickCoord p 2 ^ 2) =
        (Real.exp (p.2 0) * (1 + (p.1 0 ^ 2 + p.1 1 ^ 2))) ^ 2 := by
      simp only [thickCoord_zero, thickCoord_one, thickCoord_two]
      ring
    rw [hk, Real.sqrt_sq (by positivity), thickCoord_zero]
    ring
  refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;>
    simp [thickInv, hs, (Real.exp_pos _).ne']

/-- The thickened disc is injective. -/
theorem injective_thickCoord : Injective thickCoord :=
  LeftInverse.injective thickInv_thickCoord

/-- The differential of the thickened disc over the closed disc is injective. -/
theorem injective_fderiv_thickCoord {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    (hp : ‖p.1‖ ≤ 1) : Injective (fderiv ℝ thickCoord p) := by
  have h1 : DifferentiableAt ℝ thickInv (thickCoord p) :=
    (contDiffAt_thickInv (thickCoord_zero_nonneg hp) discriminant_pos).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ thickCoord p :=
    (contDiff_thickCoord.differentiable (by simp)) p
  have hid : thickInv ∘ thickCoord = id := funext thickInv_thickCoord
  have h3 := fderiv_comp p h1 h2
  rw [hid, fderiv_id] at h3
  intro v w hvw
  have hv := congrArg (fun L : _ →L[ℝ] EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => L v)
    h3
  have hw := congrArg (fun L : _ →L[ℝ] EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => L w)
    h3
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] at hv hw
  rw [hv, hw, hvw]

/-- The differential of the thickened disc over the closed disc is bijective. -/
theorem bijective_fderiv_thickCoord {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    (hp : ‖p.1‖ ≤ 1) : Bijective (fderiv ℝ thickCoord p) :=
  ⟨injective_fderiv_thickCoord hp, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ thickCoord p).toLinearMap) (by simp)).1 (injective_fderiv_thickCoord hp)⟩

/-- The thickened standard disc in the half-space. -/
def thick (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : EuclideanHalfSpace 4 :=
  (𝓡∂ 4).symm (thickCoord p)

/-- The standard disc in the half-space. -/
def disc (u : EuclideanSpace ℝ (Fin 2)) : EuclideanHalfSpace 4 :=
  (𝓡∂ 4).symm (thickCoord (u, 0))

/-- Over the closed disc the thickened disc has the given coordinates. -/
theorem val_thick {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} (hp : ‖p.1‖ ≤ 1) :
    (thick p).1 = thickCoord p :=
  val_symm (thickCoord_zero_nonneg hp)

end Manifold.HalfSpace.DiscModel
