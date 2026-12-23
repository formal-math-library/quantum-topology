/-
Arcs and a self-crossing loop in the closed unit disc, and the disc as a marked surface.
-/
import Canon.Lemmas.MarkedSurface.HalfPlaneArcs
import Canon.Manifold.Models.ClosedBallOrientation
import Canon.Manifold.Models.ClosedBallRoundCircle

/-!
# Arcs in the closed unit disc

Model curves in the closed unit disc `Manifold.ClosedBall 2`, a compact surface with boundary,
for tests about curves in marked surfaces.

## Main definitions

* `Manifold.ClosedBall.arc γ hγ`: the map of the interval `[0, 1]` into the disc along a plane
  path `γ` which stays in the disc. It is smooth when `γ` is, and its differential is injective
  where the velocity of `γ` is not zero.
* `Manifold.ClosedBall.east`, `west`, `north`: the points `(1, 0)`, `(-1, 0)`, `(0, 1)` of the
  boundary circle.
* `Manifold.ClosedBall.diameter`: the straight arc from `west` to `east`.
* `Manifold.ClosedBall.upperArc`: the upper half of the boundary circle, from `east` through
  `north` to `west`.
* `Manifold.ClosedBall.doubleCircle r hr`: the round circle of radius `|r|` run twice, a map of
  the circle which is an immersion for `r ≠ 0` and is not injective.
* `Skein.MarkedSurface.closedDisc`: the closed unit disc, with its standard orientation, as a
  marked surface for a finite set of points of the boundary circle;
  `Skein.MarkedSurface.discBigon`: the disc with the marked points `west` and `east`.
-/

open Set
open scoped Manifold ContDiff Real

namespace Manifold.ClosedBall

section Mk

variable {n : ℕ} [NeZero n] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H' M]

/-- A smooth map into Euclidean space with values in the closed unit ball has, as a map into
the closed ball, injective differential at every point where its differential as a map into
Euclidean space is injective. -/
theorem injective_mfderiv_mk {f : M → EuclideanSpace ℝ (Fin n)}
    (hf : ContMDiff I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ f) (hf' : ∀ p, ‖f p‖ ≤ 1) (p : M)
    (hp : Function.Injective (mfderiv I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f p)) :
    Function.Injective (mfderiv I' (𝓡∂ n) (fun q => mk (f q) (hf' q)) p) := by
  have hval : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (val : ClosedBall n → EuclideanSpace ℝ (Fin n)) (mk (f p) (hf' p)) :=
    (contMDiff_val _).mdifferentiableAt (by simp)
  have hx : MDifferentiableAt I' (𝓡∂ n) (fun q => mk (f q) (hf' q)) p :=
    (contMDiff_mk (m := ⊤) hf hf' p).mdifferentiableAt (by simp)
  have hcomp : mfderiv I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (val ∘ fun q => mk (f q) (hf' q)) p =
      (mfderiv (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) val (mk (f p) (hf' p))).comp
        (mfderiv I' (𝓡∂ n) (fun q => mk (f q) (hf' q)) p) :=
    mfderiv_comp p hval hx
  have hfun : (val ∘ fun q => mk (f q) (hf' q)) = f := rfl
  rw [hfun] at hcomp
  intro v w hvw
  refine hp ?_
  rw [hcomp]
  exact congrArg (mfderiv (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) val (mk (f p) (hf' p))) hvw

end Mk

/-- The map of the interval `[0, 1]` into the closed unit disc along a plane path which stays in
the disc for parameters between `0` and `1`. -/
noncomputable def arc (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (hγ : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ 1)
    (t : Icc (0 : ℝ) 1) : ClosedBall 2 :=
  mk (γ t) (hγ t t.2)

/-- The point of the plane under a point of the arc is the point of the path. -/
theorem val_arc (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (hγ : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ 1)
    (t : Icc (0 : ℝ) 1) : (arc γ hγ t).val = γ t :=
  rfl

/-- The arc along a smooth plane path is a smooth map of the interval into the disc. -/
theorem contMDiff_arc {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ 1)
    (hsm : ContDiff ℝ ∞ γ) : ContMDiff (𝓡∂ 1) (𝓡∂ 2) ∞ (arc γ hγ) :=
  contMDiff_mk (m := ⊤) (contMDiff_comp_subtypeVal_Icc hsm) fun t => hγ t t.2

/-- The differential of the arc along a smooth plane path is injective at every point where the
velocity of the path is not zero, end points included. -/
theorem injective_mfderiv_arc {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ 1) (hsm : ContDiff ℝ ∞ γ) (t : Icc (0 : ℝ) 1)
    (hd : deriv γ t ≠ 0) : Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 2) (arc γ hγ) t) :=
  injective_mfderiv_mk (contMDiff_comp_subtypeVal_Icc hsm) (fun t => hγ t t.2) t
    (injective_mfderiv_comp_subtypeVal_Icc t ((hsm.differentiable (by simp)).differentiableAt) hd)

/-- The point `(1, 0)` of the boundary circle. -/
noncomputable def east : ClosedBall 2 :=
  mk (EuclideanSpace.single 0 1) (by simp)

/-- The point `(-1, 0)` of the boundary circle. -/
noncomputable def west : ClosedBall 2 :=
  mk (-EuclideanSpace.single 0 1) (by simp)

/-- The point `(0, 1)` of the boundary circle. -/
noncomputable def north : ClosedBall 2 :=
  mk (EuclideanSpace.single 1 1) (by simp)

/-- The point `east` is on the boundary circle. -/
theorem norm_val_east : ‖east.val‖ = 1 := by simp [east]

/-- The point `west` is on the boundary circle. -/
theorem norm_val_west : ‖west.val‖ = 1 := by simp [west]

/-- The point `north` is on the boundary circle. -/
theorem norm_val_north : ‖north.val‖ = 1 := by simp [north]

/-- The points `west` and `east` are different. -/
theorem west_ne_east : west ≠ east := by
  intro h
  have h1 := congrArg (fun p : ClosedBall 2 => p.val 0) h
  simp [west, east] at h1
  linarith

/-- The straight path `t ↦ (2 t - 1, 0)` of the plane. -/
noncomputable def diameterPath (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (2 * t - 1) • EuclideanSpace.single 0 1

/-- For parameters between `0` and `1` the straight path stays in the closed unit disc. -/
theorem norm_diameterPath_le : ∀ t ∈ Icc (0 : ℝ) 1, ‖diameterPath t‖ ≤ 1 := fun t ht => by
  rw [diameterPath, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [ht.1, ht.2]

/-- The velocity of the straight path. -/
theorem hasDerivAt_diameterPath (t : ℝ) :
    HasDerivAt diameterPath ((2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) t := by
  have h1 : HasDerivAt (fun s : ℝ => 2 * s - 1) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul 2).sub_const 1
  exact h1.smul_const _

/-- The straight path is smooth. -/
theorem contDiff_diameterPath : ContDiff ℝ ∞ diameterPath :=
  ((contDiff_const.mul contDiff_id).sub contDiff_const).smul contDiff_const

/-- The velocity of the straight path is never zero. -/
theorem deriv_diameterPath_ne_zero (t : ℝ) : deriv diameterPath t ≠ 0 := by
  rw [(hasDerivAt_diameterPath t).deriv]
  simp

/-- The diameter of the closed unit disc from `west` to `east`. -/
noncomputable def diameter : Icc (0 : ℝ) 1 → ClosedBall 2 :=
  arc diameterPath norm_diameterPath_le

/-- The diameter starts at `west`. -/
theorem diameter_bot : diameter ⊥ = west := by
  refine ext ?_
  change diameterPath 0 = -EuclideanSpace.single 0 1
  simp [diameterPath]

/-- The diameter ends at `east`. -/
theorem diameter_top : diameter ⊤ = east := by
  refine ext ?_
  change diameterPath 1 = EuclideanSpace.single 0 1
  simp [diameterPath]
  norm_num

/-- The diameter is a smooth map of the interval into the disc. -/
theorem contMDiff_diameter : ContMDiff (𝓡∂ 1) (𝓡∂ 2) ∞ diameter :=
  contMDiff_arc norm_diameterPath_le contDiff_diameterPath

/-- The differential of the diameter is injective at every point, end points included. -/
theorem injective_mfderiv_diameter (t : Icc (0 : ℝ) 1) :
    Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 2) diameter t) :=
  injective_mfderiv_arc norm_diameterPath_le contDiff_diameterPath t
    (deriv_diameterPath_ne_zero t)

/-- The points of the diameter other than its two ends are interior points of the disc. -/
theorem norm_val_diameter_lt (t : Icc (0 : ℝ) 1) (h0 : (0 : ℝ) < t) (h1 : (t : ℝ) < 1) :
    ‖(diameter t).val‖ < 1 := by
  change ‖diameterPath t‖ < 1
  rw [diameterPath, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_lt]
  constructor <;> linarith

/-- The path `t ↦ (cos (π t), sin (π t))` along the upper half of the unit circle. -/
noncomputable def upperPath (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Real.cos (π * t) • EuclideanSpace.single 0 1 + Real.sin (π * t) • EuclideanSpace.single 1 1

/-- The first coordinate of the path along the upper half circle. -/
theorem upperPath_apply_zero (t : ℝ) : upperPath t 0 = Real.cos (π * t) := by
  simp [upperPath]

/-- The second coordinate of the path along the upper half circle. -/
theorem upperPath_apply_one (t : ℝ) : upperPath t 1 = Real.sin (π * t) := by
  simp [upperPath]

/-- The path along the upper half circle stays on the unit circle. -/
theorem norm_upperPath (t : ℝ) : ‖upperPath t‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, upperPath_apply_zero, upperPath_apply_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.cos_sq_add_sin_sq, Real.sqrt_one]

/-- The velocity of the path along the upper half circle. -/
theorem hasDerivAt_upperPath (t : ℝ) :
    HasDerivAt upperPath ((-Real.sin (π * t) * π) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (Real.cos (π * t) * π) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) t := by
  have h1 : HasDerivAt (fun s : ℝ => π * s) π t := by
    simpa using (hasDerivAt_id t).const_mul π
  exact (((Real.hasDerivAt_cos _).comp t h1).smul_const _).add
    (((Real.hasDerivAt_sin _).comp t h1).smul_const _)

/-- The path along the upper half circle is smooth. -/
theorem contDiff_upperPath : ContDiff ℝ ∞ upperPath :=
  ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).smul contDiff_const).add
    ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).smul contDiff_const)

/-- The velocity of the path along the upper half circle is never zero. -/
theorem deriv_upperPath_ne_zero (t : ℝ) : deriv upperPath t ≠ 0 := fun h => by
  rw [(hasDerivAt_upperPath t).deriv] at h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  simp [Real.pi_ne_zero] at h0 h1
  have h2 := Real.cos_sq_add_sin_sq (π * t)
  rw [h0, h1] at h2
  norm_num at h2

/-- The upper half of the boundary circle of the disc, from `east` through `north` to `west`. -/
noncomputable def upperArc : Icc (0 : ℝ) 1 → ClosedBall 2 :=
  arc upperPath fun t _ => (norm_upperPath t).le

/-- The upper half circle starts at `east`. -/
theorem upperArc_bot : upperArc ⊥ = east := by
  refine ext ?_
  change upperPath 0 = EuclideanSpace.single 0 1
  simp [upperPath]

/-- The upper half circle ends at `west`. -/
theorem upperArc_top : upperArc ⊤ = west := by
  refine ext ?_
  change upperPath 1 = -EuclideanSpace.single 0 1
  simp [upperPath]

/-- The middle point of the upper half circle is `north`. -/
theorem upperArc_half : upperArc ⟨1 / 2, by norm_num, by norm_num⟩ = north := by
  refine ext ?_
  change upperPath (1 / 2) = EuclideanSpace.single 1 1
  rw [upperPath, show π * (1 / 2) = π / 2 by ring, Real.cos_pi_div_two, Real.sin_pi_div_two,
    zero_smul, one_smul, zero_add]

/-- The upper half circle is a smooth map of the interval into the disc. -/
theorem contMDiff_upperArc : ContMDiff (𝓡∂ 1) (𝓡∂ 2) ∞ upperArc :=
  contMDiff_arc _ contDiff_upperPath

/-- The differential of the upper half circle is injective at every point, end points included. -/
theorem injective_mfderiv_upperArc (t : Icc (0 : ℝ) 1) :
    Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 2) upperArc t) :=
  injective_mfderiv_arc _ contDiff_upperPath t (deriv_upperPath_ne_zero t)

/-- The points of the upper half circle other than its two ends lie above the horizontal
axis. -/
theorem val_upperArc_apply_one_pos (t : Icc (0 : ℝ) 1) (h0 : (0 : ℝ) < t) (h1 : (t : ℝ) < 1) :
    0 < (upperArc t).val 1 := by
  change 0 < upperPath t 1
  rw [upperPath_apply_one]
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])

/-- The points of the upper half circle other than its two ends are neither `west` nor
`east`. -/
theorem upperArc_notMem_pair (t : Icc (0 : ℝ) 1) (h0 : (0 : ℝ) < t) (h1 : (t : ℝ) < 1) :
    upperArc t ∉ ({west, east} : Set (ClosedBall 2)) := by
  intro ht
  have hpos := val_upperArc_apply_one_pos t h0 h1
  rcases ht with h | h
  · rw [h] at hpos
    simp [west] at hpos
  · rw [h] at hpos
    simp [east] at hpos

/-- The round circle of radius `|r|` about the centre of the disc, run twice: `z ↦ r z²`. -/
noncomputable def doubleCircle (r : ℝ) (hr : |r| ≤ 1) (z : Circle) : ClosedBall 2 :=
  roundCircle r hr (z * z)

/-- The doubled circle is a smooth map of the circle into the disc. -/
theorem contMDiff_doubleCircle (r : ℝ) (hr : |r| ≤ 1) :
    ContMDiff (𝓡 1) (𝓡∂ 2) ∞ (doubleCircle r hr) :=
  (contMDiff_roundCircle r hr).comp HalfPlane.contMDiff_circle_sq

/-- The differential of the doubled circle of non-zero radius is injective at every point. -/
theorem injective_mfderiv_doubleCircle {r : ℝ} (hr : |r| ≤ 1) (hr0 : r ≠ 0) (z : Circle) :
    Function.Injective (mfderiv (𝓡 1) (𝓡∂ 2) (doubleCircle r hr) z) := by
  have hsq : MDifferentiableAt (𝓡 1) (𝓡 1) (fun z : Circle => z * z) z :=
    (HalfPlane.contMDiff_circle_sq z).mdifferentiableAt (by simp)
  have hrc : MDifferentiableAt (𝓡 1) (𝓡∂ 2) (roundCircle r hr) (z * z) :=
    (contMDiff_roundCircle r hr (z * z)).mdifferentiableAt (by simp)
  have h1 : mfderiv (𝓡 1) (𝓡∂ 2) (roundCircle r hr ∘ fun z : Circle => z * z) z =
      (mfderiv (𝓡 1) (𝓡∂ 2) (roundCircle r hr) (z * z)).comp
        (mfderiv (𝓡 1) (𝓡 1) (fun z : Circle => z * z) z) :=
    mfderiv_comp z hrc hsq
  have h2 : doubleCircle r hr = roundCircle r hr ∘ fun z : Circle => z * z := rfl
  rw [h2, h1]
  exact (injective_mfderiv_roundCircle hr hr0 (z * z)).comp (HalfPlane.injective_mfderiv_circle_sq z)

/-- The points of the doubled circle of radius `|r|` are at distance `|r|` from the centre. -/
theorem norm_val_doubleCircle (r : ℝ) (hr : |r| ≤ 1) (z : Circle) :
    ‖(doubleCircle r hr z).val‖ = |r| :=
  norm_val_roundCircle r hr (z * z)

/-- The doubled circle is not injective: it takes the same value at `1` and at `-1`. -/
theorem not_injective_doubleCircle (r : ℝ) (hr : |r| ≤ 1) :
    ¬ Function.Injective (doubleCircle r hr) := fun h =>
  HalfPlane.circle_exp_pi_ne_one
    (h (by rw [doubleCircle, doubleCircle, HalfPlane.circle_exp_pi_mul_self]))

end Manifold.ClosedBall

namespace Skein.MarkedSurface

open Manifold Manifold.ClosedBall

/-- The closed unit disc with its standard orientation, as a marked surface for a finite set of
points of the boundary circle. -/
noncomputable def closedDisc {B : Set (ClosedBall 2)} (hfin : B.Finite)
    (hB : ∀ p ∈ B, ‖p.val‖ = 1) : MarkedSurface (ClosedBall 2) B :=
  ⟨ClosedBall.orientation 2, hfin, fun p hp => (isBoundaryPoint_iff p).2 (hB p hp)⟩

/-- The bigon: the closed unit disc with the two marked points `west` and `east`. -/
noncomputable def discBigon : MarkedSurface (ClosedBall 2) {west, east} :=
  closedDisc (by simp) fun p hp => by
    rcases hp with rfl | rfl
    exacts [norm_val_west, norm_val_east]

end Skein.MarkedSurface
