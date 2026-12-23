import Canon.Lemmas.PLAlexander.Move
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Planar twists of 3-space

A planar twist turns 3-space about a vertical line by an angle that depends on the horizontal
distance from the line.  It is an orientation-preserving diffeomorphism that commutes with the
vertical translations and keeps the heights, so it carries a family of curves with one vertical
projection to such a family.  Twists at finitely many points, after a horizontal translation, put
finitely many crossings of a projection into a normal form with respect to the vertical axis: both
branches at every crossing run counterclockwise about the axis, and the crossings are seen from
the axis in pairwise different directions.

## Main definitions and results

* `PolyLink.twist p g`: the twist about the vertical line through `p` with the angle function `g`.
* `PolyLink.twistDiffeo`: a twist with a smooth angle function as a diffeomorphism.
* `PolyLink.det_fderiv_twist_pos`: a twist keeps the orientation.
* `PolyLink.exists_rotZ_pos`: two independent directions are turned to the positive side.
* `PolyLink.exists_generic_center`: a generic position of the axis.
* `PolyLink.cross2_fderiv`: the differential of a map that commutes with the vertical translations
  and keeps the heights multiplies the signed areas of horizontal projections by its determinant.
* `PolyLink.exists_twists`: twists at finitely many points.
* `PolyLink.exists_diffeo_crossings_pos`: the normal form of finitely many crossings.
-/

open scoped Manifold ContDiff Topology

namespace PolyLink

/-- The square of the horizontal distance of the points `p` and `x`. -/
def hdist2 (p x : R3) : ℝ := (x 0 - p 0) ^ 2 + (x 1 - p 1) ^ 2

/-- The square of the horizontal distance is not negative. -/
theorem hdist2_nonneg (p x : R3) : 0 ≤ hdist2 p x := by
  unfold hdist2; positivity

/-- The horizontal distance of two points vanishes exactly if they are on one vertical line. -/
theorem hdist2_eq_zero_iff {p x : R3} : hdist2 p x = 0 ↔ SameProj x p := by
  unfold hdist2 SameProj
  constructor
  · intro h
    have h0 : (x 0 - p 0) ^ 2 = 0 := by nlinarith [sq_nonneg (x 0 - p 0), sq_nonneg (x 1 - p 1)]
    have h1 : (x 1 - p 1) ^ 2 = 0 := by nlinarith [sq_nonneg (x 0 - p 0), sq_nonneg (x 1 - p 1)]
    exact ⟨by nlinarith [pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0],
      by nlinarith [pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1]⟩
  · rintro ⟨h0, h1⟩
    rw [h0, h1]; ring

/-- The coordinates of `ℝ³` are smooth. -/
theorem contDiff_coord (i : Fin 3) : ContDiff ℝ ∞ fun x : R3 => x i :=
  contDiff_piLp_apply 2

/-- The square of the horizontal distance from a point is smooth. -/
theorem contDiff_hdist2 (p : R3) : ContDiff ℝ ∞ (hdist2 p) := by
  unfold hdist2
  exact (((contDiff_coord 0).sub contDiff_const).pow 2).add
    (((contDiff_coord 1).sub contDiff_const).pow 2)

/-- The rotation of 3-space about the vertical axis by the angle `θ`. -/
noncomputable def rotZ (θ : ℝ) (v : R3) : R3 :=
  !₂[Real.cos θ * v 0 - Real.sin θ * v 1, Real.sin θ * v 0 + Real.cos θ * v 1, v 2]

/-- The planar twist about the vertical line through `p` with the angle function `g`: the point
`x` is turned about this line by the angle `g s`, where `s` is the square of the horizontal
distance of `x` from the line. -/
noncomputable def twist (p : R3) (g : ℝ → ℝ) (x : R3) : R3 :=
  !₂[p 0 + (Real.cos (g (hdist2 p x)) * (x 0 - p 0) - Real.sin (g (hdist2 p x)) * (x 1 - p 1)),
    p 1 + (Real.sin (g (hdist2 p x)) * (x 0 - p 0) + Real.cos (g (hdist2 p x)) * (x 1 - p 1)),
    x 2]

/-- The first coordinate of a twisted point. -/
@[simp] theorem twist_zero (p : R3) (g : ℝ → ℝ) (x : R3) : twist p g x 0 =
    p 0 + (Real.cos (g (hdist2 p x)) * (x 0 - p 0) - Real.sin (g (hdist2 p x)) * (x 1 - p 1)) := by
  simp [twist]

/-- The second coordinate of a twisted point. -/
@[simp] theorem twist_one (p : R3) (g : ℝ → ℝ) (x : R3) : twist p g x 1 =
    p 1 + (Real.sin (g (hdist2 p x)) * (x 0 - p 0) + Real.cos (g (hdist2 p x)) * (x 1 - p 1)) := by
  simp [twist]

/-- A twist keeps the height. -/
@[simp] theorem twist_two (p : R3) (g : ℝ → ℝ) (x : R3) : twist p g x 2 = x 2 := by
  simp [twist]

/-- A twist keeps the horizontal distance from its axis. -/
theorem hdist2_twist (p : R3) (g : ℝ → ℝ) (x : R3) : hdist2 p (twist p g x) = hdist2 p x := by
  simp only [hdist2, twist_zero, twist_one]
  have h := Real.sin_sq_add_cos_sq (g ((x 0 - p 0) ^ 2 + (x 1 - p 1) ^ 2))
  set c := Real.cos (g ((x 0 - p 0) ^ 2 + (x 1 - p 1) ^ 2))
  set s := Real.sin (g ((x 0 - p 0) ^ 2 + (x 1 - p 1) ^ 2))
  have : (p 0 + (c * (x 0 - p 0) - s * (x 1 - p 1)) - p 0) ^ 2 +
      (p 1 + (s * (x 0 - p 0) + c * (x 1 - p 1)) - p 1) ^ 2 =
      (s ^ 2 + c ^ 2) * ((x 0 - p 0) ^ 2 + (x 1 - p 1) ^ 2) := by ring
  rw [this, h, one_mul]

/-- The twist with the opposite angles undoes a twist. -/
theorem twist_neg_twist (p : R3) (g : ℝ → ℝ) (x : R3) :
    twist p (fun s => -g s) (twist p g x) = x := by
  have h := Real.sin_sq_add_cos_sq (g (hdist2 p x))
  apply ext3
  · rw [twist_zero, hdist2_twist, twist_zero, twist_one, Real.cos_neg, Real.sin_neg]
    set c := Real.cos (g (hdist2 p x))
    set s := Real.sin (g (hdist2 p x))
    have : p 0 + (c * (p 0 + (c * (x 0 - p 0) - s * (x 1 - p 1)) - p 0) -
        -s * (p 1 + (s * (x 0 - p 0) + c * (x 1 - p 1)) - p 1)) =
        p 0 + (s ^ 2 + c ^ 2) * (x 0 - p 0) := by ring
    rw [this, h]; ring
  · rw [twist_one, hdist2_twist, twist_zero, twist_one, Real.cos_neg, Real.sin_neg]
    set c := Real.cos (g (hdist2 p x))
    set s := Real.sin (g (hdist2 p x))
    have : p 1 + (-s * (p 0 + (c * (x 0 - p 0) - s * (x 1 - p 1)) - p 0) +
        c * (p 1 + (s * (x 0 - p 0) + c * (x 1 - p 1)) - p 1)) =
        p 1 + (s ^ 2 + c ^ 2) * (x 1 - p 1) := by ring
    rw [this, h]; ring
  · rw [twist_two, twist_two]

/-- A map to `ℝ³` with smooth coordinates is smooth. -/
theorem contDiff_mk3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f₀ f₁ f₂ : E → ℝ}
    (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁) (h₂ : ContDiff ℝ ∞ f₂) :
    ContDiff ℝ ∞ fun x => (!₂[f₀ x, f₁ x, f₂ x] : R3) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa using h₀
  · simpa using h₁
  · simpa using h₂

/-- A twist with a smooth angle function is smooth. -/
theorem contDiff_twist (p : R3) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (twist p g) := by
  have hs : ContDiff ℝ ∞ fun x : R3 => g (hdist2 p x) := hg.comp (contDiff_hdist2 p)
  have hc : ContDiff ℝ ∞ fun x : R3 => Real.cos (g (hdist2 p x)) := Real.contDiff_cos.comp hs
  have hn : ContDiff ℝ ∞ fun x : R3 => Real.sin (g (hdist2 p x)) := Real.contDiff_sin.comp hs
  have h0 : ContDiff ℝ ∞ fun x : R3 => x 0 - p 0 := (contDiff_coord 0).sub contDiff_const
  have h1 : ContDiff ℝ ∞ fun x : R3 => x 1 - p 1 := (contDiff_coord 1).sub contDiff_const
  exact contDiff_mk3 (contDiff_const.add ((hc.mul h0).sub (hn.mul h1)))
    (contDiff_const.add ((hn.mul h0).add (hc.mul h1))) (contDiff_coord 2)

/-- A twist only depends on the angle at the horizontal distance of the point. -/
theorem twist_congr (p : R3) {g g' : ℝ → ℝ} {x : R3} (h : g (hdist2 p x) = g' (hdist2 p x)) :
    twist p g x = twist p g' x := by
  simp only [twist, h]

/-- A twist does not move the points at which its angle vanishes. -/
theorem twist_of_angle_eq_zero (p : R3) {g : ℝ → ℝ} {x : R3} (h : g (hdist2 p x) = 0) :
    twist p g x = x := by
  apply ext3
  · rw [twist_zero, h, Real.cos_zero, Real.sin_zero]; ring
  · rw [twist_one, h, Real.cos_zero, Real.sin_zero]; ring
  · rw [twist_two]

/-- A twist does not move the points of its axis. -/
theorem twist_of_sameProj (p : R3) (g : ℝ → ℝ) {x : R3} (h : SameProj x p) : twist p g x = x := by
  apply ext3
  · rw [twist_zero, h.1, h.2]; ring
  · rw [twist_one, h.1, h.2]; ring
  · rw [twist_two]

/-- A twist commutes with the vertical translations. -/
theorem twist_add_smul (p : R3) (g : ℝ → ℝ) (x : R3) {v : R3} (h0 : v 0 = 0) (h1 : v 1 = 0)
    (h : ℝ) : twist p g (x + h • v) = twist p g x + h • v := by
  have hd : hdist2 p (x + h • v) = hdist2 p x := by
    simp [hdist2, h0, h1]
  apply ext3
  · rw [twist_zero, hd]; simp [h0, h1]
  · rw [twist_one, hd]; simp [h0, h1]
  · rw [twist_two]; simp

/-- A twist undoes the twist with the opposite angles. -/
theorem twist_twist_neg (p : R3) (g : ℝ → ℝ) (x : R3) :
    twist p g (twist p (fun s => -g s) x) = x := by
  have h := twist_neg_twist p (fun s => -g s) x
  have hg : (fun s => - -g s) = g := funext fun s => neg_neg (g s)
  rwa [hg] at h

/-- The twist about the vertical line through `p` with a smooth angle function, as a
diffeomorphism of 3-space. -/
noncomputable def twistDiffeo (p : R3) (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) :
    R3 ≃ₘ^∞⟮𝓘(ℝ, R3), 𝓘(ℝ, R3)⟯ R3 where
  toFun := twist p g
  invFun := twist p fun s => -g s
  left_inv := twist_neg_twist p g
  right_inv := twist_twist_neg p g
  contMDiff_toFun := contMDiff_iff_contDiff.2 (contDiff_twist p hg)
  contMDiff_invFun := by
    have h : ContDiff ℝ ∞ (twist p fun s => -g s) := contDiff_twist p (g := fun s => -g s) hg.neg
    exact contMDiff_iff_contDiff.2 h

/-- Where the angle vanishes nearby, the differential of a twist is the identity. -/
theorem fderiv_twist_of_eventually_zero (p : R3) {g : ℝ → ℝ} {q : R3}
    (h : ∀ᶠ s in 𝓝 (hdist2 p q), g s = 0) :
    fderiv ℝ (twist p g) q = ContinuousLinearMap.id ℝ R3 := by
  have hev : ∀ᶠ x in 𝓝 q, twist p g x = id x := by
    have hc : ContinuousAt (hdist2 p) q := (contDiff_hdist2 p).continuous.continuousAt
    filter_upwards [hc.eventually h] with x hx
    exact twist_of_angle_eq_zero p hx
  rw [Filter.EventuallyEq.fderiv_eq hev]
  exact fderiv_id

/-- On its axis, the differential of a twist whose angle is `θ` near the axis is the rotation by
`θ`. -/
theorem fderiv_twist_of_eventually_const (p : R3) {g : ℝ → ℝ} {θ : ℝ} {q : R3}
    (hq : SameProj q p) (h : ∀ᶠ s in 𝓝 (0 : ℝ), g s = θ) (v : R3) :
    fderiv ℝ (twist p g) q v = rotZ θ v := by
  have hq0 : hdist2 p q = 0 := hdist2_eq_zero_iff.2 hq
  have hev : ∀ᶠ x in 𝓝 q, twist p g x = twist p (fun _ => θ) x := by
    have hc : ContinuousAt (hdist2 p) q := (contDiff_hdist2 p).continuous.continuousAt
    rw [← hq0] at h
    filter_upwards [hc.eventually h] with x hx
    exact twist_congr p hx
  rw [Filter.EventuallyEq.fderiv_eq hev]
  have hd : DifferentiableAt ℝ (twist p fun _ => θ) q :=
    ((contDiff_twist p contDiff_const).differentiable (by simp)) q
  rw [← hd.lineDeriv_eq_fderiv]
  have hline : ∀ t : ℝ, twist p (fun _ => θ) (q + t • v) =
      twist p (fun _ => θ) q + t • rotZ θ v := by
    intro t
    apply ext3
    · simp [rotZ]; ring
    · simp [rotZ]; ring
    · simp [rotZ]
  unfold lineDeriv
  simp only [hline]
  have : HasDerivAt (fun t : ℝ => twist p (fun _ => θ) q + t • rotZ θ v) (rotZ θ v) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (rotZ θ v)).const_add
      (twist p (fun _ => θ) q)
  exact this.deriv

/-- **A twist keeps the orientation**: the Jacobian determinant of a twist whose angle vanishes
far from the axis is positive everywhere. -/
theorem det_fderiv_twist_pos (p : R3) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {r : ℝ}
    (hr : ∀ s, r ≤ s → g s = 0) (x : R3) : 0 < (fderiv ℝ (twist p g) x).det := by
  have hT : ContDiff ℝ ∞ (twist p g) := contDiff_twist p hg
  have hT' : ContDiff ℝ ∞ (twist p fun s => -g s) :=
    contDiff_twist p (g := fun s => -g s) hg.neg
  -- the determinant does not vanish
  have hne : ∀ y, (fderiv ℝ (twist p g) y).det ≠ 0 := by
    intro y
    have hcomp : (twist p fun s => -g s) ∘ twist p g = id := funext (twist_neg_twist p g)
    have h1 : fderiv ℝ ((twist p fun s => -g s) ∘ twist p g) y =
        (fderiv ℝ (twist p fun s => -g s) (twist p g y)).comp (fderiv ℝ (twist p g) y) :=
      fderiv_comp y ((hT'.differentiable (by simp)) _) ((hT.differentiable (by simp)) y)
    rw [hcomp, fderiv_id] at h1
    have h2 := congrArg ContinuousLinearMap.det h1
    intro h0
    have h3 : (ContinuousLinearMap.id ℝ R3).det = 1 := by
      simp [ContinuousLinearMap.det]
    have h4 : ((fderiv ℝ (twist p fun s => -g s) (twist p g y)).comp
        (fderiv ℝ (twist p g) y)).det = 0 := by
      simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp] at h0 ⊢
      rw [LinearMap.det_comp, h0, mul_zero]
    rw [h3, h4] at h2
    exact one_ne_zero h2
  -- it is continuous
  have hcont : Continuous fun y => (fderiv ℝ (twist p g) y).det :=
    ContinuousLinearMap.continuous_det.comp (hT.continuous_fderiv (by simp))
  -- it is `1` far from the axis
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : R3, (fderiv ℝ (twist p g) x₀).det = 1 := by
    refine ⟨!₂[p 0 + (|r| + 1), p 1, 0], ?_⟩
    have hd : r < hdist2 p !₂[p 0 + (|r| + 1), p 1, 0] := by
      simp only [hdist2]
      simp
      nlinarith [abs_nonneg r, le_abs_self r]
    rw [fderiv_twist_of_eventually_zero p
      (Filter.eventually_of_mem (Ioi_mem_nhds hd) fun s hs => hr s (le_of_lt hs))]
    simp [ContinuousLinearMap.det]
  by_contra hx
  have hx' : (fderiv ℝ (twist p g) x).det < 0 := lt_of_le_of_ne (not_lt.1 hx) (hne x)
  have hmem : (0 : ℝ) ∈ Set.Icc ((fderiv ℝ (twist p g) x).det) ((fderiv ℝ (twist p g) x₀).det) := by
    rw [hx₀]
    exact ⟨hx'.le, zero_le_one⟩
  obtain ⟨y, hy⟩ := intermediate_value_univ x x₀ hcont hmem
  exact hne y hy

/-- The translation of 3-space by `-c`, as a diffeomorphism. -/
noncomputable def translateDiffeo (c : R3) : R3 ≃ₘ^∞⟮𝓘(ℝ, R3), 𝓘(ℝ, R3)⟯ R3 where
  toFun x := x - c
  invFun x := x + c
  left_inv x := sub_add_cancel x c
  right_inv x := add_sub_cancel_right x c
  contMDiff_toFun := contMDiff_iff_contDiff.2 (contDiff_id.sub contDiff_const)
  contMDiff_invFun := contMDiff_iff_contDiff.2 (contDiff_id.add contDiff_const)

/-- The horizontal cross product with a vector turned about the vertical axis. -/
theorem cross2_rotZ (P a : R3) (θ : ℝ) :
    cross2 P (rotZ θ a) =
      Real.cos θ * cross2 P a + Real.sin θ * (P 0 * a 0 + P 1 * a 1) := by
  simp only [cross2, rotZ]
  simp
  ring

/-- **Turning two independent directions to the positive side.** Let `P` be a point off the
vertical axis and let `a`, `b` be vectors with linearly independent horizontal projections.  Then
some rotation about the vertical axis turns both `a` and `b` into vectors that point
counterclockwise about the axis at `P`. -/
theorem exists_rotZ_pos {P a b : R3} (hP : P 0 ^ 2 + P 1 ^ 2 ≠ 0)
    (hab : a 0 * b 1 - a 1 * b 0 ≠ 0) :
    ∃ θ : ℝ, 0 < cross2 P (rotZ θ a) ∧ 0 < cross2 P (rotZ θ b) := by
  set Ac := cross2 P a with hAc
  set As := P 0 * a 0 + P 1 * a 1 with hAs
  set Bc := cross2 P b with hBc
  set Bs := P 0 * b 0 + P 1 * b 1 with hBs
  have hD : Ac * Bs - As * Bc ≠ 0 := by
    have : Ac * Bs - As * Bc = -((P 0 ^ 2 + P 1 ^ 2) * (a 0 * b 1 - a 1 * b 0)) := by
      simp only [hAc, hAs, hBc, hBs, cross2]; ring
    rw [this]
    exact neg_ne_zero.2 (mul_ne_zero hP hab)
  set D := Ac * Bs - As * Bc with hDdef
  set z : ℂ := ⟨(Bs - As) / D, (Ac - Bc) / D⟩ with hz
  have h1 : Ac * z.re + As * z.im = 1 := by
    simp only [hz]
    field_simp
    rw [hDdef]; ring
  have h2 : Bc * z.re + Bs * z.im = 1 := by
    simp only [hz]
    field_simp
    rw [hDdef]; ring
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0] at h1
    simp at h1
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  refine ⟨Complex.arg z, ?_, ?_⟩
  · rw [cross2_rotZ, Complex.cos_arg hz0, Complex.sin_arg]
    have : z.re / ‖z‖ * Ac + z.im / ‖z‖ * As = (Ac * z.re + As * z.im) / ‖z‖ := by ring
    rw [this, h1]
    positivity
  · rw [cross2_rotZ, Complex.cos_arg hz0, Complex.sin_arg]
    have : z.re / ‖z‖ * Bc + z.im / ‖z‖ * Bs = (Bc * z.re + Bs * z.im) / ‖z‖ := by ring
    rw [this, h2]
    positivity

/-- **A generic position of the axis.** For finitely many points with pairwise different vertical
projections there is a horizontal vector `c` such that, seen from `c`, the points have pairwise
different directions, none opposite to another, and none of them is above or below `c`. -/
theorem exists_generic_center {k : ℕ} (p : Fin k → R3)
    (hp : ∀ j j', j ≠ j' → ¬ SameProj (p j) (p j')) :
    ∃ c : R3, c 2 = 0 ∧ (∀ j, (p j - c) 0 ^ 2 + (p j - c) 1 ^ 2 ≠ 0) ∧
      ∀ j j', j ≠ j' → cross2 (p j - c) (p j' - c) ≠ 0 := by
  have hfin1 : ∀ j j', j ≠ j' → {τ : ℝ | area2 (p j) (p j') (parabolaPt 0 τ) = 0}.Finite :=
    fun j j' h => finite_setOf_area2_parabolaPt (hp j j' h) 0
  have hfin2 : ∀ j, {τ : ℝ | τ = p j 0}.Finite := fun j => Set.finite_singleton _
  have hfin : ((⋃ j : Fin k, ⋃ j' : Fin k, ⋃ _ : j ≠ j',
      {τ : ℝ | area2 (p j) (p j') (parabolaPt 0 τ) = 0}) ∪
        ⋃ j : Fin k, {τ : ℝ | τ = p j 0}).Finite :=
    (Set.finite_iUnion fun j => Set.finite_iUnion fun j' => Set.finite_iUnion fun h =>
      hfin1 j j' h).union (Set.finite_iUnion hfin2)
  obtain ⟨τ, hτ⟩ := hfin.infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or,
    not_exists] at hτ
  refine ⟨parabolaPt 0 τ, by simp [parabolaPt], fun j h0 => ?_, fun j j' hjj' h0 => ?_⟩
  · apply hτ.2 j
    have h1 : ((p j - parabolaPt 0 τ) 0) ^ 2 = 0 := by
      nlinarith [sq_nonneg ((p j - parabolaPt 0 τ) 0), sq_nonneg ((p j - parabolaPt 0 τ) 1)]
    have h2 : (p j - parabolaPt 0 τ) 0 = 0 := by
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1
    simp [parabolaPt] at h2
    linarith
  · apply hτ.1 j j' hjj'
    have : area2 (p j) (p j') (parabolaPt 0 τ) =
        cross2 (p j - parabolaPt 0 τ) (p j' - parabolaPt 0 τ) := by
      simp only [area2, cross2]
      simp
      ring
    rw [this, h0]

/-- The differential of a map that keeps the heights keeps the vertical component. -/
theorem fderiv_apply_two {Ψ : R3 → R3} {x : R3} (hd : DifferentiableAt ℝ Ψ x)
    (h5 : ∀ y, Ψ y 2 = y 2) (u : R3) : (fderiv ℝ Ψ x u) 2 = u 2 := by
  have h1 : (fun y => (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ) (Ψ y)) =
      fun y => (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ) y := by
    funext y
    exact h5 y
  have h2 : fderiv ℝ (fun y => (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ) (Ψ y)) x =
      (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).comp (fderiv ℝ Ψ x) :=
    ((EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  rw [h1] at h2
  have h3 : fderiv ℝ (fun y => (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ) y) x =
      (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ) :=
    (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).fderiv
  rw [h3] at h2
  have h4 := congrArg (fun f : R3 →L[ℝ] ℝ => f u) h2
  simpa using h4.symm

/-- The differential of a map that commutes with the vertical translations fixes the vertical
vectors. -/
theorem fderiv_vertical {Ψ : R3 → R3} {x : R3} (hd : DifferentiableAt ℝ Ψ x)
    (h2 : ∀ (y v : R3) (h : ℝ), v 0 = 0 → v 1 = 0 → Ψ (y + h • v) = Ψ y + h • v) {v : R3}
    (hv0 : v 0 = 0) (hv1 : v 1 = 0) : fderiv ℝ Ψ x v = v := by
  rw [← hd.lineDeriv_eq_fderiv]
  unfold lineDeriv
  simp only [h2 x v _ hv0 hv1]
  have : HasDerivAt (fun t : ℝ => Ψ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (Ψ x)
  exact this.deriv

/-- A vector of `ℝ³` is the combination of the unit vectors with its coordinates. -/
theorem eq_sum_single (u : R3) :
    u = u 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + u 1 • EuclideanSpace.single 1 1 +
      u 2 • EuclideanSpace.single 2 1 := by
  apply ext3 <;> simp

/-- **The differential of a map of the form `ψ × id`.** The differential of a map of 3-space that
commutes with the vertical translations and keeps the heights multiplies the signed areas of
horizontal projections by its determinant. -/
theorem cross2_fderiv {Ψ : R3 → R3} {x : R3} (hd : DifferentiableAt ℝ Ψ x)
    (h2 : ∀ (y v : R3) (h : ℝ), v 0 = 0 → v 1 = 0 → Ψ (y + h • v) = Ψ y + h • v)
    (h5 : ∀ y, Ψ y 2 = y 2) (u v : R3) :
    cross2 (fderiv ℝ Ψ x u) (fderiv ℝ Ψ x v) = (fderiv ℝ Ψ x).det * cross2 u v := by
  set D := fderiv ℝ Ψ x with hD
  set e0 : R3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ) with he0
  set e1 : R3 := EuclideanSpace.single (1 : Fin 3) (1 : ℝ) with he1
  set e2 : R3 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ) with he2
  have hDe2 : D e2 = e2 := fderiv_vertical hd h2 (by simp [he2]) (by simp [he2])
  have hD2 : ∀ w, (D w) 2 = w 2 := fderiv_apply_two hd h5
  have hlin : ∀ w : R3, D w = w 0 • D e0 + w 1 • D e1 + w 2 • e2 := by
    intro w
    conv_lhs => rw [eq_sum_single w]
    rw [map_add, map_add, map_smul, map_smul, map_smul, hDe2]
  have hdet : D.det = (D e0) 0 * (D e1) 1 - (D e1) 0 * (D e0) 1 := by
    unfold ContinuousLinearMap.det
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe]
    rw [← he0, ← he1, ← he2, hDe2, hD2 e0, hD2 e1]
    simp [he0, he1, he2]
  have h0 : ∀ w : R3, (D w) 0 = w 0 * (D e0) 0 + w 1 * (D e1) 0 := by
    intro w
    rw [hlin w]
    simp [he2]
  have h1 : ∀ w : R3, (D w) 1 = w 0 * (D e0) 1 + w 1 * (D e1) 1 := by
    intro w
    rw [hlin w]
    simp [he2]
  rw [hdet]
  simp only [cross2, h0 u, h0 v, h1 u, h1 v]
  ring

/-- A bijection of 3-space that commutes with the vertical translations and keeps the heights
carries vertical lines to vertical lines, and only these. -/
theorem sameProj_map_iff {Ψ : R3 → R3}
    (h2 : ∀ (y v : R3) (h : ℝ), v 0 = 0 → v 1 = 0 → Ψ (y + h • v) = Ψ y + h • v)
    (h5 : ∀ y, Ψ y 2 = y 2) (q q' : R3) (hinj : Function.Injective Ψ) :
    SameProj (Ψ q) (Ψ q') ↔ SameProj q q' := by
  have hvert : ∀ a b : R3, SameProj a b →
      b = a + (b 2 - a 2) • (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : R3) := by
    intro a b hab
    apply ext3
    · simp [hab.1]
    · simp [hab.2]
    · simp
  constructor
  · intro h
    have h1 := hvert _ _ h
    rw [h5, h5, ← h2 q _ _ (by simp) (by simp)] at h1
    have h3 := hinj h1
    rw [h3]
    exact ⟨by simp, by simp⟩
  · intro h
    have h1 := hvert _ _ h
    rw [h1, h2 q _ _ (by simp) (by simp)]
    exact ⟨by simp, by simp⟩

/-- The angle function of a local twist: the angle `θ` up to the squared distance `δ / 4`, and
`0` from the squared distance `δ / 2` on. -/
noncomputable def twistAngle (θ δ : ℝ) (s : ℝ) : ℝ := θ * Real.smoothTransition (2 - 4 * s / δ)

/-- The angle function of a twist is smooth. -/
theorem contDiff_twistAngle (θ δ : ℝ) : ContDiff ℝ ∞ (twistAngle θ δ) := by
  unfold twistAngle
  exact contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_const.mul contDiff_id).div_const δ)))

/-- The angle function is constant near the axis. -/
theorem twistAngle_of_le {θ δ s : ℝ} (hδ : 0 < δ) (hs : s ≤ δ / 4) : twistAngle θ δ s = θ := by
  unfold twistAngle
  rw [Real.smoothTransition.one_of_one_le, mul_one]
  have : 4 * s / δ ≤ 1 := by
    rw [div_le_one hδ]; linarith
  linarith

/-- The angle function vanishes far from the axis. -/
theorem twistAngle_of_ge {θ δ s : ℝ} (hδ : 0 < δ) (hs : δ / 2 ≤ s) : twistAngle θ δ s = 0 := by
  unfold twistAngle
  rw [Real.smoothTransition.zero_of_nonpos, mul_zero]
  have : 2 ≤ 4 * s / δ := by
    rw [le_div_iff₀ hδ]; linarith
  linarith

/-- **Twists at finitely many points.** Let `p j` be finitely many points with pairwise different
vertical projections, and let `θ j` be angles.  Then some orientation-preserving diffeomorphism of
3-space that commutes with the vertical translations and keeps the heights fixes every `p j`, and
its differential at `p j` is the rotation about the vertical axis by the angle `θ j`. -/
theorem exists_twists {k : ℕ} (p : Fin k → R3) (hp : ∀ j j', j ≠ j' → ¬ SameProj (p j) (p j'))
    (θ : Fin k → ℝ) :
    ∃ Ψ : R3 ≃ₘ^∞⟮𝓘(ℝ, R3), 𝓘(ℝ, R3)⟯ R3, (∀ x, 0 < (fderiv ℝ Ψ x).det) ∧
      (∀ (x v : R3) (h : ℝ), v 0 = 0 → v 1 = 0 → Ψ (x + h • v) = Ψ x + h • v) ∧
      (∀ x, Ψ x 2 = x 2) ∧ (∀ j, Ψ (p j) = p j) ∧
      ∀ j v, fderiv ℝ Ψ (p j) v = rotZ (θ j) v := by
  classical
  have key : ∀ s : Finset (Fin k), ∃ Ψ : R3 ≃ₘ^∞⟮𝓘(ℝ, R3), 𝓘(ℝ, R3)⟯ R3,
      (∀ x, 0 < (fderiv ℝ Ψ x).det) ∧
      (∀ (x v : R3) (h : ℝ), v 0 = 0 → v 1 = 0 → Ψ (x + h • v) = Ψ x + h • v) ∧
      (∀ x, Ψ x 2 = x 2) ∧ (∀ j, Ψ (p j) = p j) ∧
      (∀ j ∈ s, ∀ v, fderiv ℝ Ψ (p j) v = rotZ (θ j) v) ∧
      ∀ j ∉ s, ∀ v, fderiv ℝ Ψ (p j) v = v := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨Diffeomorph.refl 𝓘(ℝ, R3) R3 ∞, fun x => ?_, fun x v h _ _ => rfl, fun x => rfl,
        fun j => rfl, fun j hj => absurd hj (Finset.notMem_empty j), fun j _ v => ?_⟩
      · have : fderiv ℝ (Diffeomorph.refl 𝓘(ℝ, R3) R3 ∞) x = ContinuousLinearMap.id ℝ R3 :=
          fderiv_id
        rw [this]
        simp [ContinuousLinearMap.det]
      · have : fderiv ℝ (Diffeomorph.refl 𝓘(ℝ, R3) R3 ∞) (p j) = ContinuousLinearMap.id ℝ R3 :=
          fderiv_id
        rw [this]
        rfl
    | insert i s hi ih =>
      obtain ⟨Ψ, h1, h2, h3, h4, h5, h6⟩ := ih
      -- the radius of the twist at `p i`
      obtain ⟨δ, hδ, hδle⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ j, j ≠ i → δ ≤ hdist2 (p i) (p j) := by
        have hpos : ∀ j, j ≠ i → 0 < hdist2 (p i) (p j) := fun j hj =>
          lt_of_le_of_ne (hdist2_nonneg _ _)
            fun h0 => hp j i hj (hdist2_eq_zero_iff.1 h0.symm)
        rcases (Finset.univ.erase i).eq_empty_or_nonempty with h | h
        · refine ⟨1, one_pos, fun j hj => ?_⟩
          have : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩
          rw [h] at this
          exact absurd this (Finset.notMem_empty j)
        · obtain ⟨j₀, hj₀, hmin⟩ :=
            Finset.exists_min_image _ (fun j => hdist2 (p i) (p j)) h
          exact ⟨hdist2 (p i) (p j₀), hpos j₀ (Finset.mem_erase.1 hj₀).1,
            fun j hj => hmin j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)⟩
      set g := twistAngle (θ i) δ with hg
      have hgs : ContDiff ℝ ∞ g := contDiff_twistAngle (θ i) δ
      have hg0 : ∀ s, δ / 2 ≤ s → g s = 0 := fun s hs => twistAngle_of_ge hδ hs
      have hΨs : ContDiff ℝ ∞ Ψ := contMDiff_iff_contDiff.1 Ψ.contMDiff
      have hτs : ContDiff ℝ ∞ (twist (p i) g) := contDiff_twist (p i) hgs
      have hcomp : ∀ x, fderiv ℝ (Ψ.trans (twistDiffeo (p i) g hgs)) x =
          (fderiv ℝ (twist (p i) g) (Ψ x)).comp (fderiv ℝ Ψ x) := by
        intro x
        have : ⇑(Ψ.trans (twistDiffeo (p i) g hgs)) = twist (p i) g ∘ Ψ := rfl
        rw [this]
        exact fderiv_comp x ((hτs.differentiable (by simp)) _) ((hΨs.differentiable (by simp)) x)
      -- the twist away from `p i`
      have hfar : ∀ j, j ≠ i → ∀ᶠ s in 𝓝 (hdist2 (p i) (p j)), g s = 0 := by
        intro j hj
        have hlt : δ / 2 < hdist2 (p i) (p j) := by linarith [hδle j hj]
        exact Filter.eventually_of_mem (Ioi_mem_nhds hlt) fun s hs => hg0 s (le_of_lt hs)
      have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), g s = θ i :=
        Filter.eventually_of_mem (Iio_mem_nhds (by positivity : (0 : ℝ) < δ / 4))
          fun s hs => twistAngle_of_le hδ (le_of_lt hs)
      refine ⟨Ψ.trans (twistDiffeo (p i) g hgs), fun x => ?_, fun x v h hv0 hv1 => ?_,
        fun x => ?_, fun j => ?_, fun j hj v => ?_, fun j hj v => ?_⟩
      · rw [hcomp]
        simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp]
        rw [LinearMap.det_comp]
        exact mul_pos (det_fderiv_twist_pos (p i) hgs hg0 _) (h1 x)
      · change twist (p i) g (Ψ (x + h • v)) = twist (p i) g (Ψ x) + h • v
        rw [h2 x v h hv0 hv1, twist_add_smul _ _ _ hv0 hv1]
      · change twist (p i) g (Ψ x) 2 = x 2
        rw [twist_two, h3]
      · change twist (p i) g (Ψ (p j)) = p j
        rw [h4]
        by_cases hji : j = i
        · rw [hji]
          exact twist_of_sameProj _ _ (SameProj.refl _)
        · exact twist_of_angle_eq_zero _ (hfar j hji).self_of_nhds
      · rw [hcomp, h4, ContinuousLinearMap.comp_apply]
        rcases Finset.mem_insert.1 hj with rfl | hjs
        · rw [h6 j hi, fderiv_twist_of_eventually_const (p j) (SameProj.refl _) hnear]
        · have hji : j ≠ i := fun h => hi (h ▸ hjs)
          rw [fderiv_twist_of_eventually_zero (p i) (hfar j hji), h5 j hjs]
          rfl
      · rw [hcomp, h4, ContinuousLinearMap.comp_apply]
        have hji : j ≠ i := fun h => hj (h ▸ Finset.mem_insert_self i s)
        have hjs : j ∉ s := fun h => hj (Finset.mem_insert_of_mem h)
        rw [fderiv_twist_of_eventually_zero (p i) (hfar j hji), h6 j hjs]
        rfl
  obtain ⟨Ψ, h1, h2, h3, h4, h5, -⟩ := key Finset.univ
  exact ⟨Ψ, h1, h2, h3, h4, fun j v => h5 j (Finset.mem_univ j) v⟩

/-- **Normal form of finitely many crossings with respect to the axis.** Let `p j` be finitely
many points of 3-space with pairwise different vertical projections, and at each of them let
`a j`, `b j` be two vectors with linearly independent horizontal projections.  Then some
orientation-preserving diffeomorphism `Ψ` of 3-space that commutes with the vertical translations
and keeps the heights carries the points to points off the vertical axis whose directions seen
from the axis are pairwise different and not opposite, and carries both vectors at every point to
vectors that point counterclockwise about the axis.  Its differential keeps the sense in which
two vectors turn in the horizontal projection, and it carries vertical lines to vertical lines,
and only these. -/
theorem exists_diffeo_crossings_pos {k : ℕ} (p a b : Fin k → R3)
    (hp : ∀ j j', j ≠ j' → ¬ SameProj (p j) (p j'))
    (hab : ∀ j, a j 0 * b j 1 - a j 1 * b j 0 ≠ 0) :
    ∃ Ψ : R3 ≃ₘ^∞⟮𝓘(ℝ, R3), 𝓘(ℝ, R3)⟯ R3, (∀ x, 0 < (fderiv ℝ Ψ x).det) ∧
      (∀ (x v : R3) (h : ℝ), v 0 = 0 → v 1 = 0 → Ψ (x + h • v) = Ψ x + h • v) ∧
      (∀ x, Ψ x 2 = x 2) ∧
      (∀ j, 0 < cross2 (Ψ (p j)) (fderiv ℝ Ψ (p j) (a j)) ∧
        0 < cross2 (Ψ (p j)) (fderiv ℝ Ψ (p j) (b j))) ∧
      (∀ j, Ψ (p j) 0 ^ 2 + Ψ (p j) 1 ^ 2 ≠ 0) ∧
      (∀ j j', j ≠ j' → cross2 (Ψ (p j)) (Ψ (p j')) ≠ 0) ∧
      (∀ x u v, 0 < cross2 (fderiv ℝ Ψ x u) (fderiv ℝ Ψ x v) ↔ 0 < cross2 u v) ∧
      ∀ q q', SameProj (Ψ q) (Ψ q') ↔ SameProj q q' := by
  obtain ⟨c, hc2, hc0, hcc⟩ := exists_generic_center p hp
  have hp' : ∀ j j', j ≠ j' → ¬ SameProj (p j - c) (p j' - c) := by
    intro j j' hjj' h
    apply hp j j' hjj'
    obtain ⟨h0, h1⟩ := h
    simp only [PiLp.sub_apply] at h0 h1
    exact ⟨by linarith, by linarith⟩
  have hθ : ∀ j, ∃ θ : ℝ, 0 < cross2 (p j - c) (rotZ θ (a j)) ∧
      0 < cross2 (p j - c) (rotZ θ (b j)) := fun j => exists_rotZ_pos (hc0 j) (hab j)
  choose θ hθa hθb using hθ
  obtain ⟨Φ, h1, h2, h3, h4, h5⟩ := exists_twists (fun j => p j - c) hp' θ
  have hΦs : ContDiff ℝ ∞ Φ := contMDiff_iff_contDiff.1 Φ.contMDiff
  have hcomp : ∀ x, fderiv ℝ ((translateDiffeo c).trans Φ) x = fderiv ℝ Φ (x - c) := by
    intro x
    have h6 : ⇑((translateDiffeo c).trans Φ) = Φ ∘ fun y => y - c := rfl
    rw [h6, fderiv_comp x ((hΦs.differentiable (by simp)) _) (by fun_prop)]
    have h7 : fderiv ℝ (fun y : R3 => y - c) x = ContinuousLinearMap.id ℝ R3 := by
      rw [fderiv_sub_const]
      exact fderiv_id
    rw [h7, ContinuousLinearMap.comp_id]
  have hval : ∀ j, (translateDiffeo c).trans Φ (p j) = p j - c := fun j => h4 j
  have hdet : ∀ x, 0 < (fderiv ℝ ((translateDiffeo c).trans Φ) x).det := fun x => by
    rw [hcomp]
    exact h1 _
  have hvert : ∀ (x v : R3) (h : ℝ), v 0 = 0 → v 1 = 0 →
      (translateDiffeo c).trans Φ (x + h • v) = (translateDiffeo c).trans Φ x + h • v := by
    intro x v h hv0 hv1
    change Φ (x + h • v - c) = Φ (x - c) + h • v
    rw [← h2 (x - c) v h hv0 hv1]
    congr 1
    abel
  have hheight : ∀ x, (translateDiffeo c).trans Φ x 2 = x 2 := by
    intro x
    change Φ (x - c) 2 = x 2
    rw [h3]
    simp [hc2]
  have hΨs : ContDiff ℝ ∞ ((translateDiffeo c).trans Φ) :=
    contMDiff_iff_contDiff.1 ((translateDiffeo c).trans Φ).contMDiff
  refine ⟨(translateDiffeo c).trans Φ, hdet, hvert, hheight, fun j => ?_, fun j => ?_,
    fun j j' hjj' => ?_, fun x u v => ?_, fun q q' => ?_⟩
  · rw [hval, hcomp, h5, h5]
    exact ⟨hθa j, hθb j⟩
  · rw [hval]
    exact hc0 j
  · rw [hval, hval]
    exact hcc j j' hjj'
  · rw [cross2_fderiv ((hΨs.differentiable (by simp)) x) hvert hheight]
    exact mul_pos_iff_of_pos_left (hdet x)
  · exact sameProj_map_iff hvert hheight q q' ((translateDiffeo c).trans Φ).injective

end PolyLink
