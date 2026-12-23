/-
Profiles of twist-spun trefoils.
-/
import Canon.Lemmas.SurfaceKnot.TwistSpun.BallArc

/-!
# Profiles

A profile of an arc for twist spinning runs over `[0, π]`: outside the middle third along the legs
of the arc, vertical with height `sin v` near its ends, and on the middle third along the model
trefoil in the ball, at constant speed in the parameter of the model.

## Main definitions

* `SurfaceKnot.TwistSpun.IsProfile`: the profiles of an arc with the sign of their trefoil.
* `SurfaceKnot.TwistSpun.flipY`: the reflection in the plane `y = 0`.
-/

noncomputable section

open Real Set Metric
open scoped ContDiff Topology

namespace SurfaceKnot.TwistSpun

/-- The parameter of the model arc at the polar angle `v`. -/
def windowParam (v : ℝ) : ℝ := 6 * v / π - 3

/-- The middle third of `[0, π]`, without its ends. -/
abbrev window : Set ℝ := Ioo (π / 3) (2 * π / 3)

/-- A profile of the arc `c` with the trefoil of sign `σ`. -/
structure IsProfile (c : TwistSpinArc) (σ : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The sign is one or minus one. -/
  sign : σ ^ 2 = 1
  /-- It is smooth. -/
  contDiff : ContDiff ℝ ∞ γ
  /-- It is regular on the interval. -/
  deriv_ne_zero : ∀ v ∈ Icc 0 π, deriv γ v ≠ 0
  /-- It is injective on the interval. -/
  injOn : InjOn γ (Icc 0 π)
  /-- Outside the middle third it runs over the legs of the arc. -/
  image_legs : γ '' (Icc 0 π \ window) = c.knot 0 '' (Icc 0 π \ window)
  /-- Near the middle third it is the model arc. -/
  eq_ballArc : ∀ᶠ v in 𝓝ˢ (Icc (π / 3) (2 * π / 3)), γ v = ballArc σ (windowParam v)
  /-- Near its ends it is vertical, with height `sin v`. -/
  vertical : ∀ e ∈ ({0, π} : Set ℝ), ∀ᶠ v in 𝓝 e, γ v = !₂[c.knot 0 e 0, 0, sin v]
  /-- It is above the plane except at its ends. -/
  pos : ∀ v ∈ Ioo 0 π, 0 < γ v 2
  /-- The legs lie in the plane `y = 0`. -/
  planar : ∀ v ∈ Icc 0 π \ window, γ v 1 = 0
  /-- It is in the open ball exactly over the middle third. -/
  mem_ball_iff : ∀ v ∈ Icc 0 π, γ v ∈ ball twistCentre 1 ↔ v ∈ window

/-- The reflection of `ℝ³` in the plane `y = 0`. -/
def flipY (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := !₂[p 0, -p 1, p 2]

theorem windowParam_mem_Icc {v : ℝ} :
    windowParam v ∈ Icc (-1) 1 ↔ v ∈ Icc (π / 3) (2 * π / 3) := by
  simp only [windowParam, mem_Icc, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ pi_pos,
    div_le_iff₀ pi_pos]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem abs_windowParam_lt_one {v : ℝ} (hv : v ∈ window) : |windowParam v| < 1 := by
  rw [abs_lt, windowParam, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ pi_pos,
    div_lt_iff₀ pi_pos]
  constructor <;> linarith [hv.1, hv.2]

theorem windowParam_pole {e : ℝ} (he : e = π / 3 ∨ e = 2 * π / 3) : |windowParam e| = 1 := by
  rcases he with rfl | rfl <;> simp only [windowParam] <;> field_simp <;> norm_num

/-- The model arcs run along the axis for `|u| ≥ 27/64`. -/
theorem ballArc_eq_axis {σ u : ℝ} (hu : 27 / 64 ≤ |u|) : ballArc σ u = !₂[u, 0, 2] := by
  rw [ballArc, trefoilArc_eq_axis hu]
  ext i
  fin_cases i <;> simp [twistCentre]

theorem image_windowParam : windowParam '' Icc (π / 3) (2 * π / 3) = Icc (-1) 1 := by
  refine Subset.antisymm (image_subset_iff.2 fun v hv => windowParam_mem_Icc.2 hv) fun u hu => ?_
  refine ⟨(u + 3) * π / 6, windowParam_mem_Icc.1 ?_, ?_⟩ <;>
    rw [windowParam, show 6 * ((u + 3) * π / 6) / π - 3 = u by field_simp; ring]
  exact hu

theorem flipY_flipY (p : EuclideanSpace ℝ (Fin 3)) : flipY (flipY p) = p := by
  ext i
  fin_cases i <;> simp [flipY]

theorem contDiff_flipY : ContDiff ℝ ∞ flipY :=
  (contDiff_euclidean (𝕜 := ℝ)).2 fun i => by
    fin_cases i
    · exact contDiff_euclidean.1 contDiff_id 0
    · exact (contDiff_euclidean.1 contDiff_id 1).neg
    · exact contDiff_euclidean.1 contDiff_id 2

theorem flipY_eq_self {p : EuclideanSpace ℝ (Fin 3)} (hp : p 1 = 0) : flipY p = p := by
  ext i
  fin_cases i <;> simp [flipY, hp]

theorem flipY_mem_ball {p : EuclideanSpace ℝ (Fin 3)} :
    flipY p ∈ ball twistCentre 1 ↔ p ∈ ball twistCentre 1 := by
  simp [flipY, twistCentre, EuclideanSpace.dist_eq, Fin.sum_univ_three]

theorem flipY_ballArc (σ v : ℝ) : flipY (ballArc σ v) = ballArc (-σ) v := by
  ext i
  fin_cases i <;> simp [flipY, ballArc, twistCentre]

namespace IsProfile

variable {c : TwistSpinArc} {σ : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- Over the closed middle third a profile runs over the model arc. -/
theorem image_window (h : IsProfile c σ γ) :
    γ '' Icc (π / 3) (2 * π / 3) = ballArc σ '' Icc (-1) 1 := by
  rw [← image_windowParam, image_image]
  exact image_congr fun v hv => h.eq_ballArc.self_of_nhdsSet v hv

/-- The image of a profile. -/
theorem image_eq (h : IsProfile c σ γ) :
    γ '' Icc 0 π = c.knot 0 '' (Icc 0 π \ window) ∪ ballArc σ '' Icc (-1) 1 := by
  have hI : Icc 0 π = (Icc 0 π \ window) ∪ Icc (π / 3) (2 * π / 3) := by
    refine Subset.antisymm (fun v hv => ?_) (union_subset sdiff_subset ?_)
    · by_cases hw : v ∈ window
      · exact Or.inr (Ioo_subset_Icc_self hw)
      · exact Or.inl ⟨hv, hw⟩
    · exact Icc_subset_Icc (by positivity) (by linarith [pi_pos])
  conv_lhs => rw [hI, image_union, h.image_legs, h.image_window]

/-- The reflection of a profile is the profile with the other sign; the legs stay. -/
theorem flipY_comp (h : IsProfile c σ γ) : IsProfile c (-σ) (fun v => flipY (γ v)) where
  sign := by rw [neg_sq, h.sign]
  contDiff := contDiff_flipY.comp h.contDiff
  deriv_ne_zero v hv e := by
    have hg := ((contDiff_flipY.comp h.contDiff).differentiable (by simp) v).hasDerivAt
    simp only [Function.comp_def] at hg
    rw [e] at hg
    have := ((contDiff_flipY.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt v hg
    simp only [map_zero, Function.comp_def, flipY_flipY] at this
    exact h.deriv_ne_zero v hv this.deriv
  injOn := fun v hv w hw e => h.injOn hv hw (by simpa [flipY_flipY] using congrArg flipY e)
  image_legs := by
    rw [← h.image_legs]
    exact image_congr fun v hv => flipY_eq_self (h.planar v hv)
  eq_ballArc := h.eq_ballArc.mono fun v hv => by rw [hv, flipY_ballArc]
  vertical e he := (h.vertical e he).mono fun v hv => by rw [hv]; exact flipY_eq_self (by simp)
  pos v hv := by simpa [flipY] using h.pos v hv
  planar v hv := by rw [flipY_eq_self (h.planar v hv)]; exact h.planar v hv
  mem_ball_iff v hv := flipY_mem_ball.trans (h.mem_ball_iff v hv)

end IsProfile

end SurfaceKnot.TwistSpun
