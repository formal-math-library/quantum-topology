/-
A disc with a pinched boundary curve and two spoilt thickenings of the standard disc.
-/
import Canon.Lemmas.Manifold.HalfSpaceDiscModel
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Variants of the standard disc in the half-space

* `figureEightCoord`: the disc `(h, u₀, u₀ u₁, h u₁)` with `h = 1 - |u|²`, an immersion which is
  injective on the open disc and sends `(0, 1)` and `(0, -1)` to one point of the boundary.
* `tiltedCoord`: the thickened standard disc with the square of the second fibre coordinate added
  to the height, a local diffeomorphism which over the circle leaves the boundary.
* `shiftedCoord`: the thickened standard disc moved by one unit in the last coordinate, a
  thickening of a parallel disc.
-/

open Set Function
open scoped ContDiff

noncomputable section

namespace Manifold.HalfSpace.DiscVariants

open DiscModel

/-- The disc with a pinched boundary curve. -/
def figureEightCoord (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2
    ![1 - (u 0 ^ 2 + u 1 ^ 2), u 0, u 0 * u 1, (1 - (u 0 ^ 2 + u 1 ^ 2)) * u 1]

theorem contDiff_figureEightCoord : ContDiff ℝ ∞ figureEightCoord := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [figureEightCoord] <;> fun_prop

theorem hasFDerivAt_figureEightCoord (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt figureEightCoord (fderiv ℝ figureEightCoord x) x :=
  ((contDiff_figureEightCoord.differentiable (by simp)) x).hasFDerivAt

theorem figureEightCoord_zero (u : EuclideanSpace ℝ (Fin 2)) :
    figureEightCoord u 0 = 1 - ‖u‖ ^ 2 := by
  rw [norm_sq_eq]
  rfl

theorem figureEightCoord_zero_nonneg {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    0 ≤ figureEightCoord u 0 := by
  rw [figureEightCoord_zero]
  nlinarith [norm_nonneg u, mem_closedBall_zero_iff.1 hu]

/-- The differential of the pinched disc is injective everywhere. -/
theorem injective_fderiv_figureEightCoord (x : EuclideanSpace ℝ (Fin 2)) :
    Injective (fderiv ℝ figureEightCoord x) := by
  have hp : ∀ j : Fin 2, HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) => u j)
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have hc : ∀ (i : Fin 4) (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ),
      HasFDerivAt (fun u => figureEightCoord u i) L x →
        ∀ v, fderiv ℝ figureEightCoord x v i = L v := fun i L hL v =>
    congrArg (fun K : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => K v)
      (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt.comp x
        (hasFDerivAt_figureEightCoord x)).unique hL)
  have hh := (((hp 0).pow 2).add ((hp 1).pow 2)).const_sub 1
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hz : ∀ i, fderiv ℝ figureEightCoord x v i = 0 := fun i => by rw [hv]; rfl
  have e0 := (hc 0 _ hh v).symm.trans (hz 0)
  have e1 := (hc 1 _ (hp 0) v).symm.trans (hz 1)
  have e2 := (hc 2 _ ((hp 0).mul (hp 1)) v).symm.trans (hz 2)
  have e3 := (hc 3 _ (hh.mul (hp 1)) v).symm.trans (hz 3)
  simp at e0 e1 e2 e3
  have hv1 : v 1 = 0 := by
    by_contra hne
    have hx0 : x 0 = 0 := by
      rcases mul_eq_zero.1 (show x 0 * v 1 = 0 by rw [e1] at e2; linarith) with h | h
      · exact h
      · exact absurd h hne
    have hx1 : x 1 = 0 := by
      rcases mul_eq_zero.1 (show x 1 * v 1 = 0 by rw [e1, hx0] at e0; linarith) with h | h
      · exact h
      · exact absurd h hne
    rw [hx0, hx1, e1] at e3
    exact hne (by linarith)
  ext i
  fin_cases i
  · exact e1
  · exact hv1

/-- The pinched disc is injective on the open disc. -/
theorem injOn_figureEightCoord :
    InjOn figureEightCoord (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  intro a ha b hb h
  have h0 : 1 - ‖a‖ ^ 2 = 1 - ‖b‖ ^ 2 := by
    rw [← figureEightCoord_zero, ← figureEightCoord_zero, h]
  have h1 : a 0 = b 0 := congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 1) h
  have h3 : (1 - (a 0 ^ 2 + a 1 ^ 2)) * a 1 = (1 - (b 0 ^ 2 + b 1 ^ 2)) * b 1 :=
    congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 3) h
  rw [← norm_sq_eq, ← norm_sq_eq, ← h0] at h3
  have hpos : 1 - ‖a‖ ^ 2 ≠ 0 := by
    have := mem_ball_zero_iff.1 ha
    nlinarith [norm_nonneg a]
  ext i
  fin_cases i
  · exact h1
  · exact mul_left_cancel₀ hpos h3

/-- Two points of the circle have one image. -/
theorem figureEightCoord_pinch :
    figureEightCoord (EuclideanSpace.single 1 1) = figureEightCoord (EuclideanSpace.single 1 (-1)) := by
  ext i
  fin_cases i <;> simp [figureEightCoord]

/-- The vector of the height axis. -/
abbrev axis : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1

/-- The thickened disc tilted off the boundary. -/
def tiltedCoord (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 4) :=
  thickCoord p + (thickCoord p 3 ^ 2) • axis

/-- The inverse of the tilted disc. -/
def tiltedInv (y : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  thickInv (y - (y 3 ^ 2) • axis)

theorem contDiff_tiltedCoord : ContDiff ℝ ∞ tiltedCoord := by
  have h3 : ContDiff ℝ ∞ fun p => thickCoord p 3 := contDiff_euclidean.1 contDiff_thickCoord 3
  exact contDiff_thickCoord.add ((h3.pow 2).smul contDiff_const)

theorem tiltedCoord_zero (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    tiltedCoord p 0 = thickCoord p 0 + p.2 1 ^ 2 := by
  simp [tiltedCoord]

theorem tiltedInv_tiltedCoord (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    tiltedInv (tiltedCoord p) = p := by
  have h : tiltedCoord p 3 = thickCoord p 3 := by simp [tiltedCoord]
  rw [tiltedInv, h, tiltedCoord, add_sub_cancel_right, thickInv_thickCoord]

theorem tiltedCoord_zero_nonneg {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    (hp : ‖p.1‖ ≤ 1) : 0 ≤ tiltedCoord p 0 := by
  rw [tiltedCoord_zero]
  exact add_nonneg (thickCoord_zero_nonneg hp) (sq_nonneg _)

/-- The differential of the tilted disc over the closed disc is bijective. -/
theorem bijective_fderiv_tiltedCoord {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    (hp : ‖p.1‖ ≤ 1) : Bijective (fderiv ℝ tiltedCoord p) := by
  have hi : DifferentiableAt ℝ tiltedInv (tiltedCoord p) := by
    have h : DifferentiableAt ℝ thickInv (thickCoord p) :=
      (contDiffAt_thickInv (thickCoord_zero_nonneg hp) discriminant_pos).differentiableAt (by simp)
    have he : tiltedCoord p - (tiltedCoord p 3 ^ 2) • axis = thickCoord p := by
      simp [tiltedCoord]
    exact DifferentiableAt.comp (f := fun y : EuclideanSpace ℝ (Fin 4) => y - (y 3 ^ 2) • axis)
      (tiltedCoord p) (by rw [he]; exact h) (by fun_prop)
  have h3 := fderiv_comp p hi ((contDiff_tiltedCoord.differentiable (by simp)) p)
  rw [show tiltedInv ∘ tiltedCoord = id from funext tiltedInv_tiltedCoord, fderiv_id] at h3
  have hinj : Injective (fderiv ℝ tiltedCoord p) :=
    LeftInverse.injective (g := fderiv ℝ tiltedInv (tiltedCoord p)) fun v =>
      (congrArg (fun L : _ →L[ℝ] EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => L v)
        h3).symm
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ tiltedCoord p).toLinearMap) (by simp)).1 hinj⟩

/-- The thickened disc moved by one unit in the last coordinate. -/
def shiftedCoord (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 4) :=
  thickCoord p + EuclideanSpace.single 3 1

theorem contDiff_shiftedCoord : ContDiff ℝ ∞ shiftedCoord :=
  contDiff_thickCoord.add contDiff_const

theorem shiftedCoord_zero (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    shiftedCoord p 0 = thickCoord p 0 := by
  simp [shiftedCoord]

theorem shiftedCoord_three (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    shiftedCoord p 3 = p.2 1 + 1 := by
  simp [shiftedCoord]

theorem fderiv_shiftedCoord (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ shiftedCoord p = fderiv ℝ thickCoord p :=
  fderiv_add_const _

end Manifold.HalfSpace.DiscVariants
