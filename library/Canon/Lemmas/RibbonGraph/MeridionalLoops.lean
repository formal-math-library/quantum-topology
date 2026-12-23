/-
Circles in vertical half-planes around the round circle of the cube, and their shrinking to
meridians.
-/
import Canon.Lemmas.RibbonDiagram.UnknotLoop.Meridians
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Meridional circles of the round circle

A circle in the vertical half-plane at an angle around the axis of the round circle of the cube,
which encloses the point of the round circle in that half-plane, links it once.  Such circles in
different half-planes, with the round circle, are a system of framed closed curves whenever their
framings lie in the half-planes and are nowhere tangent; shrinking the circles, undoing the
Möbius change of their parameter and turning the framings to the horizontal tangents of the round
circle deforms the system into the round circle with round meridians.

## Main definitions

* `RibbonGraphB.meridionalPoint θ A B`: the point at distance `A` from the axis and height `B`
  over the centre, in the half-plane of parameter `θ`.
* `RibbonGraphB.meridionalLoop θ a b β σ c`: the circle of centre `(a, 0)` and radius `b` in that
  half-plane, with the parameter changed by the Möbius map of parameter `β`.
* `RibbonGraphB.MeridionalLoops n`: `n` such circles in different half-planes, framed in them.
* `RibbonGraphB.MeridionalLoops.ofSlopes`: those which are preimages of great circles, framed
  normally.

## Main results

* `RibbonGraphB.MeridionalLoops.isLoopSystem`: with the round circle they form a loop system.
* `RibbonGraphB.MeridionalLoops.isLoopSystem_meridians`,
  `RibbonGraphB.MeridionalLoops.isDeformableTo_meridians`: so do the small meridians, and the two
  diagrams are deformable into each other.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

/-- The point at distance `A` from the axis and height `B` over the centre of the cube, in the
half-plane of parameter `θ`. -/
def meridionalPoint (θ A B : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + A * Real.cos (2 * Real.pi * θ), 1 / 2 + A * Real.sin (2 * Real.pi * θ), 1 / 2 + B)

/-- The first coordinate of the Möbius change of parameter of the unit circle. -/
def mobiusCos (β u : ℝ) : ℝ :=
  (Real.sin u - β) / (1 - β * Real.sin u)

/-- The second coordinate of the Möbius change of parameter of the unit circle. -/
def mobiusSin (β u : ℝ) : ℝ :=
  Real.sqrt (1 - β ^ 2) * Real.cos u / (1 - β * Real.sin u)

/-- The circle of centre at distance `a` from the axis and radius `b` in the half-plane of
parameter `θ`, with the parameter `u = 2π (σ s + c)` changed by the Möbius map of parameter
`β`. -/
def meridionalLoop (θ a b β σ c s : ℝ) : ℝ × ℝ × ℝ :=
  meridionalPoint θ (a + b * mobiusCos β (2 * Real.pi * (σ * s + c)))
    (b * mobiusSin β (2 * Real.pi * (σ * s + c)))

variable {β : ℝ}

theorem mobius_denominator_pos (hβ : |β| < 1) (u : ℝ) : 0 < 1 - β * Real.sin u := by
  have h : |β * Real.sin u| < 1 := by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one u)) hβ
  linarith [(abs_lt.1 h).2]

theorem mobius_one_sub_sq_pos (hβ : |β| < 1) : 0 < 1 - β ^ 2 := by
  nlinarith [sq_abs β, abs_nonneg β]

theorem mobiusCos_sq_add_mobiusSin_sq (hβ : |β| < 1) (u : ℝ) :
    mobiusCos β u ^ 2 + mobiusSin β u ^ 2 = 1 := by
  have hd := (mobius_denominator_pos hβ u).ne'
  rw [mobiusCos, mobiusSin, div_pow, div_pow, ← add_div, mul_pow,
    Real.sq_sqrt (mobius_one_sub_sq_pos hβ).le, div_eq_one_iff_eq (pow_ne_zero 2 hd)]
  linear_combination (1 - β ^ 2) * Real.sin_sq_add_cos_sq u

theorem sin_eq_and_cos_eq_of_mobius_eq (hβ : |β| < 1) {u u' : ℝ}
    (hc : mobiusCos β u = mobiusCos β u') (hs : mobiusSin β u = mobiusSin β u') :
    Real.sin u = Real.sin u' ∧ Real.cos u = Real.cos u' := by
  have hd := (mobius_denominator_pos hβ u).ne'
  have hd' := (mobius_denominator_pos hβ u').ne'
  have hq := mobius_one_sub_sq_pos hβ
  rw [mobiusCos, mobiusCos, div_eq_div_iff hd hd'] at hc
  have e : (Real.sin u - Real.sin u') * (1 - β ^ 2) = 0 := by linear_combination hc
  have he : Real.sin u = Real.sin u' := by
    rcases mul_eq_zero.1 e with h | h
    · linarith
    · linarith
  refine ⟨he, ?_⟩
  rw [mobiusSin, mobiusSin, he, div_left_inj' hd'] at hs
  exact mul_left_cancel₀ (Real.sqrt_ne_zero'.2 hq) hs

theorem hasDerivAt_mobiusCos (hβ : |β| < 1) (u : ℝ) :
    HasDerivAt (mobiusCos β)
      ((1 - β ^ 2) * Real.cos u / (1 - β * Real.sin u) ^ 2) u := by
  have h := ((Real.hasDerivAt_sin u).sub_const β).div
    (((Real.hasDerivAt_sin u).const_mul β).const_sub 1) (mobius_denominator_pos hβ u).ne'
  refine h.congr_deriv ?_
  ring

theorem hasDerivAt_mobiusSin (hβ : |β| < 1) (u : ℝ) :
    HasDerivAt (mobiusSin β)
      (Real.sqrt (1 - β ^ 2) * (β - Real.sin u) / (1 - β * Real.sin u) ^ 2) u := by
  have h := ((Real.hasDerivAt_cos u).const_mul (Real.sqrt (1 - β ^ 2))).div
    (((Real.hasDerivAt_sin u).const_mul β).const_sub 1) (mobius_denominator_pos hβ u).ne'
  refine h.congr_deriv ?_
  congr 1
  linear_combination (Real.sqrt (1 - β ^ 2) * β) * Real.sin_sq_add_cos_sq u

theorem mobius_deriv_ne_zero (hβ : |β| < 1) (u : ℝ) :
    (1 - β ^ 2) * Real.cos u / (1 - β * Real.sin u) ^ 2 ≠ 0 ∨
      Real.sqrt (1 - β ^ 2) * (β - Real.sin u) / (1 - β * Real.sin u) ^ 2 ≠ 0 := by
  have hq := mobius_one_sub_sq_pos hβ
  have hd : (1 - β * Real.sin u) ^ 2 ≠ 0 := pow_ne_zero 2 (mobius_denominator_pos hβ u).ne'
  by_contra h
  simp only [not_or, not_not, div_eq_zero_iff, hd, or_false, mul_eq_zero, hq.ne',
    Real.sqrt_ne_zero'.2 hq, false_or, sub_eq_zero] at h
  have := Real.sin_sq_add_cos_sq u
  rw [h.1, ← h.2] at this
  nlinarith

/-- The preimage of a great circle: for `ρ > 0` and `R = √(1 + ρ²)`, the meridional loop of centre
`R / (4ρ)`, radius `1 / (4ρ)` and Möbius parameter `1 / R` is the curve
`u ↦ (ρ, cos u) / (4 (R - sin u))`. -/
theorem meridionalLoop_eq_div {ρ : ℝ} (hρ : 0 < ρ) (θ σ c s : ℝ) :
    meridionalLoop θ (Real.sqrt (1 + ρ ^ 2) / (4 * ρ)) (1 / (4 * ρ)) (1 / Real.sqrt (1 + ρ ^ 2))
        σ c s =
      meridionalPoint θ
        (ρ / (4 * (Real.sqrt (1 + ρ ^ 2) - Real.sin (2 * Real.pi * (σ * s + c)))))
        (Real.cos (2 * Real.pi * (σ * s + c)) /
          (4 * (Real.sqrt (1 + ρ ^ 2) - Real.sin (2 * Real.pi * (σ * s + c))))) := by
  rw [meridionalLoop]
  generalize 2 * Real.pi * (σ * s + c) = u
  set R := Real.sqrt (1 + ρ ^ 2)
  have hR : R ^ 2 = 1 + ρ ^ 2 := Real.sq_sqrt (by positivity)
  have hR1 : 1 < R := by
    rw [Real.lt_sqrt zero_le_one]
    nlinarith
  have hR0 : R ≠ 0 := by linarith
  have hd : R - Real.sin u ≠ 0 := by linarith [Real.sin_le_one u]
  have hq : Real.sqrt (1 - (1 / R) ^ 2) = ρ / R := by
    rw [Real.sqrt_eq_iff_eq_sq (sub_nonneg.2 ?_) (by positivity)]
    · field_simp
      linear_combination hR
    · rw [div_pow, one_pow, div_le_one (by positivity)]
      nlinarith
  rw [mobiusCos, mobiusSin, hq]
  refine congrArg₂ (meridionalPoint θ) ?_ ?_ <;> field_simp
  linear_combination hR

/-- Two points of half-planes at positive distances from the axis agree only if the half-planes
and the coordinates do. -/
theorem meridionalPoint_inj {θ θ' A A' B B' : ℝ} (hA : 0 < A) (hA' : 0 < A')
    (h : meridionalPoint θ A B = meridionalPoint θ' A' B') :
    (∃ k : ℤ, θ - θ' = k) ∧ A = A' ∧ B = B' := by
  simp only [meridionalPoint, Prod.mk.injEq, add_right_inj] at h
  obtain ⟨h1, h2, h3⟩ := h
  have e : A = A' := by
    refine (sq_eq_sq₀ hA.le hA'.le).1 ?_
    have h5 : (A * Real.cos (2 * Real.pi * θ)) ^ 2 + (A * Real.sin (2 * Real.pi * θ)) ^ 2 =
        (A' * Real.cos (2 * Real.pi * θ')) ^ 2 + (A' * Real.sin (2 * Real.pi * θ')) ^ 2 := by
      rw [h1, h2]
    linear_combination h5 - A ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * θ) +
      A' ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * θ')
  subst e
  refine ⟨roundStrand_eq_iff.1 ?_, rfl, h3⟩
  rw [roundStrand, roundStrand, mul_left_cancel₀ hA.ne' h1, mul_left_cancel₀ hA.ne' h2]

theorem roundStrand_eq_meridionalPoint (s : ℝ) : roundStrand s = meridionalPoint s (1 / 4) 0 := by
  simp [roundStrand, meridionalPoint]

theorem meridionalPoint_mem_openCube {θ A B : ℝ} (hA : |A| < 1 / 2) (hB : |B| < 1 / 2) :
    meridionalPoint θ A B ∈ openCube := by
  have h1 : |A * Real.cos (2 * Real.pi * θ)| < 1 / 2 := by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) hA
  have h2 : |A * Real.sin (2 * Real.pi * θ)| < 1 / 2 := by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)) hA
  rw [abs_lt] at h1 h2 hB
  simp only [meridionalPoint, openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo]
  exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, by linarith, by linarith⟩

/-- `n` circles in pairwise different vertical half-planes, each enclosing the point of the
round circle in its half-plane and framed in its half-plane. -/
structure MeridionalLoops (n : ℕ) where
  /-- The parameters of the half-planes. -/
  angle : Fin n → ℝ
  /-- The distances of the centres from the axis. -/
  dist : Fin n → ℝ
  /-- The radii. -/
  radius : Fin n → ℝ
  /-- The Möbius parameters. -/
  twist : Fin n → ℝ
  /-- The senses. -/
  sense : Fin n → ℝ
  /-- The phases. -/
  phase : Fin n → ℝ
  /-- The radial components of the framings. -/
  radialPart : Fin n → ℝ → ℝ
  /-- The vertical components of the framings. -/
  verticalPart : Fin n → ℝ → ℝ
  angle_injective : ∀ i j, ∀ k : ℤ, angle i - angle j = k → i = j
  abs_twist : ∀ j, |twist j| < 1
  encloses : ∀ j, |dist j - 1 / 4| < radius j
  radius_lt : ∀ j, radius j < dist j
  dist_add_radius : ∀ j, dist j + radius j < 1 / 2
  sense_eq : ∀ j, sense j = 1 ∨ sense j = -1
  contDiff_radialPart : ∀ j, ContDiff ℝ ∞ (radialPart j)
  contDiff_verticalPart : ∀ j, ContDiff ℝ ∞ (verticalPart j)
  periodic_radialPart : ∀ j, Function.Periodic (radialPart j) 1
  periodic_verticalPart : ∀ j, Function.Periodic (verticalPart j) 1
  independent : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
    ![deriv (meridionalLoop (angle j) (dist j) (radius j) (twist j) (sense j) (phase j)) s,
      radialPart j s • roundRadial (angle j) + verticalPart j s • ((0 : ℝ), (0 : ℝ), (1 : ℝ))]

namespace MeridionalLoops

variable {n : ℕ} (D : MeridionalLoops n)

/-- The circles that are preimages of great circles at the slopes `ρ j`, in pairwise different
half-planes, framed by a nowhere vanishing multiple `κ j` of the derivative in `ρ`, which is
normal to them. -/
def ofSlopes (θ ρ σ c : Fin n → ℝ) (κ : Fin n → ℝ → ℝ)
    (hθ : ∀ i j, ∀ k : ℤ, θ i - θ j = k → i = j) (hρ : ∀ j, 4 / 3 < ρ j)
    (hσ : ∀ j, σ j = 1 ∨ σ j = -1) (hκ : ∀ j, ContDiff ℝ ∞ (κ j))
    (hκ₁ : ∀ j, Function.Periodic (κ j) 1) (hκ₀ : ∀ j s, κ j s ≠ 0) : MeridionalLoops n where
  angle := θ
  dist j := Real.sqrt (1 + ρ j ^ 2) / (4 * ρ j)
  radius j := 1 / (4 * ρ j)
  twist j := 1 / Real.sqrt (1 + ρ j ^ 2)
  sense := σ
  phase := c
  radialPart j s := κ j s *
    (1 - Real.sqrt (1 + ρ j ^ 2) * Real.sin (2 * Real.pi * (σ j * s + c j)))
  verticalPart j s := -(κ j s * (ρ j * Real.cos (2 * Real.pi * (σ j * s + c j))))
  angle_injective := hθ
  abs_twist j := by
    rw [abs_of_pos (by positivity), div_lt_one (by positivity), Real.lt_sqrt zero_le_one]
    nlinarith [hρ j]
  encloses j := by
    have h0 : 0 < ρ j := by linarith [hρ j]
    have hR : Real.sqrt (1 + ρ j ^ 2) < 1 + ρ j :=
      (Real.sqrt_lt' (by linarith)).2 (by nlinarith)
    have hR' : ρ j < Real.sqrt (1 + ρ j ^ 2) := (Real.lt_sqrt h0.le).2 (by linarith)
    rw [show Real.sqrt (1 + ρ j ^ 2) / (4 * ρ j) - 1 / 4 =
      (Real.sqrt (1 + ρ j ^ 2) - ρ j) / (4 * ρ j) by field_simp,
      abs_of_pos (div_pos (by linarith) (by linarith)),
      div_lt_div_iff_of_pos_right (by linarith)]
    linarith
  radius_lt j := by
    have h0 : 0 < ρ j := by linarith [hρ j]
    refine div_lt_div_of_pos_right ((Real.lt_sqrt zero_le_one).2 ?_) (by linarith)
    nlinarith
  dist_add_radius j := by
    have h0 : 0 < ρ j := by linarith [hρ j]
    rw [← add_div, div_lt_iff₀ (by linarith)]
    have : Real.sqrt (1 + ρ j ^ 2) < 2 * ρ j - 1 :=
      (Real.sqrt_lt' (by linarith [hρ j])).2 (by nlinarith [hρ j])
    linarith
  sense_eq := hσ
  contDiff_radialPart j := by
    have := hκ j
    fun_prop
  contDiff_verticalPart j := by
    have := hκ j
    fun_prop
  periodic_radialPart j s := by
    rcases hσ j with h | h <;> simp only [h, hκ₁ j s]
    · rw [show 2 * Real.pi * (1 * (s + 1) + c j) = 2 * Real.pi * (1 * s + c j) + 2 * Real.pi by
        ring, Real.sin_add_two_pi]
    · rw [show 2 * Real.pi * (-1 * (s + 1) + c j) = 2 * Real.pi * (-1 * s + c j) - 2 * Real.pi by
        ring, Real.sin_sub_two_pi]
  periodic_verticalPart j s := by
    rcases hσ j with h | h <;> simp only [h, hκ₁ j s]
    · rw [show 2 * Real.pi * (1 * (s + 1) + c j) = 2 * Real.pi * (1 * s + c j) + 2 * Real.pi by
        ring, Real.cos_add_two_pi]
    · rw [show 2 * Real.pi * (-1 * (s + 1) + c j) = 2 * Real.pi * (-1 * s + c j) - 2 * Real.pi by
        ring, Real.cos_sub_two_pi]
  independent j s _ := by
    have h0 : 0 < ρ j := by linarith [hρ j]
    set R := Real.sqrt (1 + ρ j ^ 2)
    have hR : R ^ 2 = 1 + ρ j ^ 2 := Real.sq_sqrt (by positivity)
    have hR1 : 1 < R := (Real.lt_sqrt zero_le_one).2 (by nlinarith)
    have hσ0 : σ j ≠ 0 := by rcases hσ j with h | h <;> rw [h] <;> norm_num
    have hu : HasDerivAt (fun s => 2 * Real.pi * (σ j * s + c j)) (2 * Real.pi * σ j) s := by
      simpa using (((hasDerivAt_id s).const_mul (σ j)).add_const (c j)).const_mul (2 * Real.pi)
    set u := 2 * Real.pi * (σ j * s + c j) with hu'
    have hd : R - Real.sin u ≠ 0 := by linarith [Real.sin_le_one u]
    set k := 2 * Real.pi * σ j / (4 * (R - Real.sin u) ^ 2) with hk
    have hk0 : k ≠ 0 :=
      div_ne_zero (mul_ne_zero (by positivity) hσ0) (mul_ne_zero four_ne_zero (pow_ne_zero 2 hd))
    have hden := (hu.sin.const_sub R).const_mul (4 : ℝ)
    have hA : HasDerivAt (fun s => ρ j / (4 * (R - Real.sin (2 * Real.pi * (σ j * s + c j)))))
        (k * (ρ j * Real.cos u)) s := by
      refine ((hasDerivAt_const s (ρ j)).div hden (mul_ne_zero four_ne_zero hd)).congr_deriv ?_
      rw [hk]
      simp only [← hu']
      field_simp
      ring
    have hB : HasDerivAt (fun s => Real.cos (2 * Real.pi * (σ j * s + c j)) /
        (4 * (R - Real.sin (2 * Real.pi * (σ j * s + c j))))) (k * (1 - R * Real.sin u)) s := by
      refine (hu.cos.div hden
        (mul_ne_zero four_ne_zero hd)).congr_deriv ?_
      rw [hk]
      simp only [← hu']
      field_simp
      linear_combination Real.sin_sq_add_cos_sq u
    have hL : HasDerivAt (meridionalLoop (θ j) (R / (4 * ρ j)) (1 / (4 * ρ j)) (1 / R) (σ j) (c j))
        ((k * (ρ j * Real.cos u)) • roundRadial (θ j) +
          (k * (1 - R * Real.sin u)) • ((0 : ℝ), (0 : ℝ), (1 : ℝ))) s := by
      rw [funext fun t => meridionalLoop_eq_div h0 (θ j) (σ j) (c j) t]
      refine (((hA.mul_const (Real.cos (2 * Real.pi * θ j))).const_add (1 / 2)).prodMk
        (((hA.mul_const (Real.sin (2 * Real.pi * θ j))).const_add (1 / 2)).prodMk
          (hB.const_add (1 / 2)))).congr_deriv ?_
      simp [roundRadial]
    rw [hL.deriv, LinearIndependent.pair_iff]
    intro x y h
    simp only [roundRadial, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk_eq_zero, mul_zero,
      add_zero, zero_add, mul_one] at h
    obtain ⟨h1, h2, h3⟩ := h
    set p := ρ j * Real.cos u
    set q := 1 - R * Real.sin u
    have hcs := Real.sin_sq_add_cos_sq (2 * Real.pi * θ j)
    have e1 : x * (k * p) + y * (κ j s * q) = 0 := by
      linear_combination Real.cos (2 * Real.pi * θ j) * h1 +
        Real.sin (2 * Real.pi * θ j) * h2 - (x * (k * p) + y * (κ j s * q)) * hcs
    have e2 : x * (k * q) - y * (κ j s * p) = 0 := by linear_combination h3
    have hpq : p ^ 2 + q ^ 2 ≠ 0 := by
      have : p ^ 2 + q ^ 2 = (R - Real.sin u) ^ 2 := by
        simp only [p, q]
        linear_combination ρ j ^ 2 * Real.sin_sq_add_cos_sq u + (Real.sin u ^ 2 - 1) * hR
      rw [this]
      exact pow_ne_zero 2 hd
    have hx : x * k * (p ^ 2 + q ^ 2) = 0 := by linear_combination p * e1 + q * e2
    have hy : y * κ j s * (p ^ 2 + q ^ 2) = 0 := by linear_combination q * e1 - p * e2
    exact ⟨by simpa [hk0, hpq] using hx, by simpa [hκ₀ j s, hpq] using hy⟩

/-- The curves: the round circle and the circles. -/
def curve : Fin (n + 1) → ℝ → ℝ × ℝ × ℝ :=
  Fin.cons roundStrand fun j =>
    meridionalLoop (D.angle j) (D.dist j) (D.radius j) (D.twist j) (D.sense j) (D.phase j)

/-- The framings: vertical on the round circle, in the half-planes on the circles. -/
def normal : Fin (n + 1) → ℝ → ℝ × ℝ × ℝ :=
  Fin.cons (fun _ => (0, 0, 1)) fun j s =>
    D.radialPart j s • roundRadial (D.angle j) + D.verticalPart j s • ((0 : ℝ), (0 : ℝ), (1 : ℝ))

/-- The stage `ψ` of the shrinking circle `j`. -/
def stageLoop (δ : ℝ) (j : Fin n) (ψ s : ℝ) : ℝ × ℝ × ℝ :=
  meridionalLoop (D.angle j) ((1 - ψ) * D.dist j + ψ * (1 / 4)) ((1 - ψ) * D.radius j + ψ * δ)
    ((1 - ψ) * D.twist j) (D.sense j) ((1 - ψ) * D.phase j) s

/-- The stage `ψ` of the turning framing of the circle `j`. -/
def stageNormal (μ : Fin n → ℝ) (j : Fin n) (ψ s : ℝ) : ℝ × ℝ × ℝ :=
  (1 - ψ) • (D.radialPart j s • roundRadial (D.angle j) +
      D.verticalPart j s • ((0 : ℝ), (0 : ℝ), (1 : ℝ))) +
    (ψ * μ j) • roundStrandTangent (D.angle j)

variable {δ : ℝ} {ψ : ℝ} (j : Fin n)

theorem abs_stageTwist (hψ : ψ ∈ Icc (0 : ℝ) 1) : |(1 - ψ) * D.twist j| < 1 := by
  rw [abs_mul, abs_of_nonneg (by linarith [hψ.2] : (0 : ℝ) ≤ 1 - ψ)]
  nlinarith [D.abs_twist j, hψ.1, hψ.2, abs_nonneg (D.twist j)]

theorem stage_bounds (hδ : 0 < δ) (hδ' : δ < 1 / 4) (hψ : ψ ∈ Icc (0 : ℝ) 1) :
    0 < (1 - ψ) * D.radius j + ψ * δ ∧
      (1 - ψ) * D.radius j + ψ * δ < (1 - ψ) * D.dist j + ψ * (1 / 4) ∧
      (1 - ψ) * D.dist j + ψ * (1 / 4) + ((1 - ψ) * D.radius j + ψ * δ) < 1 / 2 ∧
      |(1 - ψ) * D.dist j + ψ * (1 / 4) - 1 / 4| < (1 - ψ) * D.radius j + ψ * δ := by
  have h0 := abs_lt.1 (D.encloses j)
  have h1 := D.radius_lt j
  have h2 := D.dist_add_radius j
  rcases eq_or_lt_of_le hψ.2 with h | h
  · subst h
    simp only [sub_self, zero_mul, one_mul, zero_add, abs_zero]
    exact ⟨hδ, hδ', by linarith, hδ⟩
  · have h3 : 0 < 1 - ψ := by linarith
    refine ⟨?_, ?_, ?_, abs_lt.2 ⟨?_, ?_⟩⟩ <;>
      nlinarith [hψ.1, mul_pos h3 (show 0 < D.radius j by linarith)]

/-- A stage of a circle stays at positive distance from the axis, inside the cube and away from
the round circle. -/
theorem stage_coordinates (hδ : 0 < δ) (hδ' : δ < 1 / 4) (hψ : ψ ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    ∃ A B : ℝ, D.stageLoop δ j ψ s = meridionalPoint (D.angle j) A B ∧
      0 < A ∧ A < 1 / 2 ∧ |B| < 1 / 2 ∧ (A ≠ 1 / 4 ∨ B ≠ 0) := by
  obtain ⟨hb, hba, hsum, henc⟩ := D.stage_bounds j hδ hδ' hψ
  set a := (1 - ψ) * D.dist j + ψ * (1 / 4)
  set b := (1 - ψ) * D.radius j + ψ * δ
  set β := (1 - ψ) * D.twist j
  set u := 2 * Real.pi * (D.sense j * s + (1 - ψ) * D.phase j)
  have hcs := mobiusCos_sq_add_mobiusSin_sq (D.abs_stageTwist j hψ) u
  have hC : |mobiusCos β u| ≤ 1 :=
    (sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg (mobiusSin β u)])
  have hS : |mobiusSin β u| ≤ 1 :=
    (sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg (mobiusCos β u)])
  rw [abs_le] at hC
  refine ⟨a + b * mobiusCos β u, b * mobiusSin β u, rfl, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · rw [abs_mul, abs_of_pos hb]
    nlinarith
  · rw [abs_lt] at henc
    by_contra h
    simp only [not_or, not_not] at h
    have hS0 : mobiusSin β u = 0 := by simpa [hb.ne'] using h.2
    rw [hS0] at hcs
    rcases (show mobiusCos β u = 1 ∨ mobiusCos β u = -1 by simpa using hcs) with h' | h' <;>
      rw [h'] at h <;> linarith [h.1]

theorem hasDerivAt_stageLoop (hψ : ψ ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    ∃ A B : ℝ, HasDerivAt (D.stageLoop δ j ψ)
        (A • roundRadial (D.angle j) + B • ((0 : ℝ), (0 : ℝ), (1 : ℝ))) s ∧
      ((1 - ψ) * D.radius j + ψ * δ ≠ 0 → A ≠ 0 ∨ B ≠ 0) := by
  have hβ := D.abs_stageTwist j hψ
  set b := (1 - ψ) * D.radius j + ψ * δ
  set a := (1 - ψ) * D.dist j + ψ * (1 / 4)
  set β := (1 - ψ) * D.twist j
  set c := (1 - ψ) * D.phase j
  have hu : HasDerivAt (fun s => 2 * Real.pi * (D.sense j * s + c))
      (2 * Real.pi * D.sense j) s := by
    simpa using (((hasDerivAt_id s).const_mul (D.sense j)).add_const c).const_mul (2 * Real.pi)
  set u := 2 * Real.pi * (D.sense j * s + c)
  set C' := (1 - β ^ 2) * Real.cos u / (1 - β * Real.sin u) ^ 2
  set S' := Real.sqrt (1 - β ^ 2) * (β - Real.sin u) / (1 - β * Real.sin u) ^ 2
  have hA : HasDerivAt (fun s => a + b * mobiusCos β (2 * Real.pi * (D.sense j * s + c)))
      (b * (C' * (2 * Real.pi * D.sense j))) s :=
    ((HasDerivAt.comp (h := fun s => 2 * Real.pi * (D.sense j * s + c)) s
      (hasDerivAt_mobiusCos hβ u) hu).const_mul b).const_add a
  have hB : HasDerivAt (fun s => b * mobiusSin β (2 * Real.pi * (D.sense j * s + c)))
      (b * (S' * (2 * Real.pi * D.sense j))) s :=
    (HasDerivAt.comp (h := fun s => 2 * Real.pi * (D.sense j * s + c)) s
      (hasDerivAt_mobiusSin hβ u) hu).const_mul b
  refine ⟨b * (C' * (2 * Real.pi * D.sense j)), b * (S' * (2 * Real.pi * D.sense j)), ?_,
    fun hb => ?_⟩
  · refine (((hA.mul_const (Real.cos (2 * Real.pi * D.angle j))).const_add (1 / 2)).prodMk
      (((hA.mul_const (Real.sin (2 * Real.pi * D.angle j))).const_add (1 / 2)).prodMk
        (hB.const_add (1 / 2)))).congr_deriv ?_
    simp [roundRadial]
  · have hσ : D.sense j ≠ 0 := by rcases D.sense_eq j with h | h <;> rw [h] <;> norm_num
    have hk : b * (2 * Real.pi * D.sense j) ≠ 0 :=
      mul_ne_zero hb (mul_ne_zero (by positivity) hσ)
    refine (mobius_deriv_ne_zero hβ u).imp (fun h => ?_) fun h => ?_ <;>
      · rw [← mul_assoc, mul_comm b, mul_assoc]
        exact mul_ne_zero h hk

theorem periodic_stageLoop : Function.Periodic (D.stageLoop δ j ψ) 1 := by
  intro s
  rcases D.sense_eq j with h | h <;>
    simp only [stageLoop, meridionalLoop, mobiusCos, mobiusSin, h]
  · rw [show 2 * Real.pi * (1 * (s + 1) + (1 - ψ) * D.phase j) =
      2 * Real.pi * (1 * s + (1 - ψ) * D.phase j) + 2 * Real.pi by ring, Real.sin_add_two_pi,
      Real.cos_add_two_pi]
  · rw [show 2 * Real.pi * (-1 * (s + 1) + (1 - ψ) * D.phase j) =
      2 * Real.pi * (-1 * s + (1 - ψ) * D.phase j) - 2 * Real.pi by ring, Real.sin_sub_two_pi,
      Real.cos_sub_two_pi]

/-- Equal points at parameters in the unit interval differing by an integer. -/
theorem eq_or_abs_sub_eq_one {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    {k : ℤ} (hk : s - s' = k) : s = s' ∨ |s - s'| = 1 := by
  have h1 : |s - s'| ≤ 1 := abs_le.2 ⟨by linarith [hs.1, hs'.2], by linarith [hs.2, hs'.1]⟩
  rw [hk] at h1
  have h3 := abs_le.1 (show |k| ≤ 1 by exact_mod_cast h1)
  have h4 : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases h4 with rfl | rfl | rfl
  · exact Or.inr (by rw [hk]; norm_num)
  · exact Or.inl (sub_eq_zero.1 (by simpa using hk))
  · exact Or.inr (by rw [hk]; norm_num)

theorem independent_stage (hδ : 0 < δ) (hδ' : δ < 1 / 4) (μ : Fin n → ℝ) (hμ : ∀ i, μ i ≠ 0)
    (hψ : ψ ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![deriv (D.stageLoop δ j ψ) s, D.stageNormal μ j ψ s] := by
  rcases eq_or_ne ψ 0 with rfl | hψ0
  · have e1 : D.stageLoop δ j 0 =
        meridionalLoop (D.angle j) (D.dist j) (D.radius j) (D.twist j) (D.sense j) (D.phase j) :=
      funext fun s => by simp [stageLoop]
    rw [e1]
    simpa [stageNormal] using D.independent j s hs
  · obtain ⟨A, B, hd, hne⟩ := D.hasDerivAt_stageLoop (δ := δ) j hψ s
    specialize hne (D.stage_bounds j hδ hδ' hψ).1.ne'
    rw [hd.deriv, LinearIndependent.pair_iff]
    intro x y h
    simp only [stageNormal, roundRadial, roundStrandTangent, Prod.smul_mk, smul_eq_mul,
      Prod.mk_add_mk, Prod.mk_eq_zero, mul_zero, add_zero, zero_add, mul_one] at h
    obtain ⟨h1, h2, h3⟩ := h
    set co := Real.cos (2 * Real.pi * D.angle j)
    set si := Real.sin (2 * Real.pi * D.angle j)
    have hcs : si ^ 2 + co ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    have hy : y = 0 := by
      have e : y * (ψ * μ j) = 0 := by
        linear_combination co * h2 - si * h1 - y * (ψ * μ j) * hcs
      simpa [hψ0, hμ j] using e
    subst hy
    refine ⟨?_, rfl⟩
    simp only [zero_mul, add_zero] at h1 h2 h3
    rcases hne with hA | hB
    · have e : x * A = 0 := by linear_combination co * h1 + si * h2 - x * A * hcs
      simpa [hA] using e
    · simpa [hB] using h3

/-- Every stage of the shrinking circles with the round circle is a loop system. -/
theorem isLoopSystem_stage (hδ : 0 < δ) (hδ' : δ < 1 / 4) (μ : Fin n → ℝ) (hμ : ∀ i, μ i ≠ 0)
    (hψ : ψ ∈ Icc (0 : ℝ) 1) :
    IsLoopSystem (Fin.cons roundStrand fun j => D.stageLoop δ j ψ)
      (Fin.cons (fun _ => (0, 0, 1)) fun j => D.stageNormal μ j ψ) where
  strand_contDiff := by
    refine Fin.cases ?_ fun j => ?_
    · simpa using contDiff_roundStrand
    · simp only [Fin.cons_succ]
      have hd := fun u => (mobius_denominator_pos (D.abs_stageTwist j hψ) u).ne'
      unfold stageLoop meridionalLoop meridionalPoint mobiusCos mobiusSin
      fun_prop (disch := intro x; exact hd _)
  framing_contDiff := by
    refine Fin.cases ?_ fun j => ?_
    · simpa using contDiff_const
    · simp only [Fin.cons_succ]
      have := D.contDiff_radialPart j
      have := D.contDiff_verticalPart j
      unfold stageNormal
      fun_prop
  periodic := by
    refine Fin.cases ?_ fun j => ?_
    · simp only [Fin.cons_zero]
      exact ⟨periodic_roundStrand, fun _ => rfl⟩
    · simp only [Fin.cons_succ]
      exact ⟨D.periodic_stageLoop j, fun s => by
        simp only [stageNormal, D.periodic_radialPart j s, D.periodic_verticalPart j s]⟩
  independent := by
    refine Fin.cases (fun s hs => ?_) fun j s hs => ?_
    · simpa using isLoopSystem_roundStrand.independent 0 s hs
    · simpa using D.independent_stage j hδ hδ' μ hμ hψ hs
  injective := by
    refine Fin.cases (Fin.cases (fun s hs s' hs' h => ?_) fun j s _ s' _ h => ?_)
      fun i => Fin.cases (fun s _ s' _ h => ?_) fun j s hs s' hs' h => ?_
    · obtain ⟨k, hk⟩ := roundStrand_eq_iff.1 (by simpa using h)
      exact ⟨rfl, eq_or_abs_sub_eq_one hs hs' hk⟩
    · obtain ⟨A, B, e, hA, -, -, hne⟩ := D.stage_coordinates j hδ hδ' hψ s'
      simp only [Fin.cons_zero, Fin.cons_succ, e, roundStrand_eq_meridionalPoint] at h
      obtain ⟨-, hA', hB'⟩ := meridionalPoint_inj (by norm_num) hA h
      exact absurd hne (by simp [← hA', ← hB'])
    · obtain ⟨A, B, e, hA, -, -, hne⟩ := D.stage_coordinates i hδ hδ' hψ s
      simp only [Fin.cons_zero, Fin.cons_succ, e, roundStrand_eq_meridionalPoint] at h
      obtain ⟨-, hA', hB'⟩ := meridionalPoint_inj hA (by norm_num) h
      exact absurd hne (by simp [hA', hB'])
    · simp only [Fin.cons_succ] at h
      obtain ⟨A, B, e, hA, -⟩ := D.stage_coordinates i hδ hδ' hψ s
      obtain ⟨A', B', e', hA', -⟩ := D.stage_coordinates j hδ hδ' hψ s'
      obtain ⟨⟨k, hk⟩, -, -⟩ := meridionalPoint_inj hA hA' (e.symm.trans (h.trans e'))
      obtain rfl := D.angle_injective i j k hk
      refine ⟨rfl, ?_⟩
      obtain ⟨hb, -⟩ := D.stage_bounds i hδ hδ' hψ
      have hpos : ∀ t : ℝ, 0 < (1 - ψ) * D.dist i + ψ * (1 / 4) +
          ((1 - ψ) * D.radius i + ψ * δ) * mobiusCos ((1 - ψ) * D.twist i) t := by
        intro t
        obtain ⟨-, hba, -, -⟩ := D.stage_bounds i hδ hδ' hψ
        have := mobiusCos_sq_add_mobiusSin_sq (D.abs_stageTwist i hψ) t
        have hC : |mobiusCos ((1 - ψ) * D.twist i) t| ≤ 1 :=
          (sq_le_one_iff_abs_le_one _).1
            (by nlinarith [sq_nonneg (mobiusSin ((1 - ψ) * D.twist i) t)])
        nlinarith [(abs_le.1 hC).1]
      obtain ⟨-, eA, eB⟩ := meridionalPoint_inj (hpos _) (hpos _) h
      obtain ⟨hsin, hcos⟩ := sin_eq_and_cos_eq_of_mobius_eq (D.abs_stageTwist i hψ)
        (mul_left_cancel₀ hb.ne' (add_left_cancel eA)) (mul_left_cancel₀ hb.ne' eB)
      obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
        (Real.Angle.cos_sin_inj hcos hsin)
      have hm' : D.sense i * (s - s') = m :=
        mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity) (by linarith)
      rcases D.sense_eq i with hσ | hσ <;> rw [hσ] at hm'
      · exact eq_or_abs_sub_eq_one hs hs' (k := m) (by linarith)
      · exact eq_or_abs_sub_eq_one hs hs' (k := -m) (by push_cast; linarith)
  mem_openCube := by
    refine Fin.cases (fun s _ => ?_) fun j s _ => ?_
    · simpa using roundStrand_mem_openCube s
    · obtain ⟨A, B, e, hA, hA', hB, -⟩ := D.stage_coordinates j hδ hδ' hψ s
      simp only [Fin.cons_succ, e]
      exact meridionalPoint_mem_openCube (by rwa [abs_of_pos hA]) hB

theorem stageLoop_zero (δ : ℝ) :
    (Fin.cons roundStrand fun j => D.stageLoop δ j 0 : Fin (n + 1) → ℝ → ℝ × ℝ × ℝ) =
      D.curve := by
  refine funext (Fin.cases rfl fun j => funext fun s => ?_)
  simp [curve, stageLoop]

theorem stageNormal_zero (μ : Fin n → ℝ) :
    (Fin.cons (fun _ => (0, 0, 1)) fun j => D.stageNormal μ j 0 :
      Fin (n + 1) → ℝ → ℝ × ℝ × ℝ) = D.normal := by
  refine funext (Fin.cases rfl fun j => funext fun s => ?_)
  simp [normal, stageNormal]

theorem stageLoop_one (δ : ℝ) :
    (Fin.cons roundStrand fun j => D.stageLoop δ j 1 : Fin (n + 1) → ℝ → ℝ × ℝ × ℝ) =
      roundMeridians D.angle D.sense δ := by
  refine funext (Fin.cases rfl fun j => funext fun s => ?_)
  rcases D.sense_eq j with h | h <;>
    simp [roundMeridians, withMeridians, stageLoop, meridionalLoop, meridionalPoint, meridianCircle,
      mobiusCos,
      mobiusSin, roundRadial, roundStrand, h] <;>
    refine ⟨by ring, by ring, ?_⟩ <;> ring

theorem stageNormal_one (μ : Fin n → ℝ) :
    (Fin.cons (fun _ => (0, 0, 1)) fun j => D.stageNormal μ j 1 :
      Fin (n + 1) → ℝ → ℝ × ℝ × ℝ) = roundMeridianNormals D.angle μ := by
  refine funext (Fin.cases rfl fun j => funext fun s => ?_)
  simp [roundMeridianNormals, withNormals, stageNormal]

/-- The circles with the round circle are a loop system. -/
theorem isLoopSystem : IsLoopSystem D.curve D.normal := by
  rw [← D.stageLoop_zero (1 / 8), ← D.stageNormal_zero fun _ => 1]
  exact D.isLoopSystem_stage (by norm_num) (by norm_num) _ (fun _ => one_ne_zero)
    (left_mem_Icc.2 zero_le_one)

variable {μ : Fin n → ℝ}

/-- The meridians with the round circle are a loop system. -/
theorem isLoopSystem_meridians (hδ : 0 < δ) (hδ' : δ < 1 / 4) (hμ : ∀ i, μ i ≠ 0) :
    IsLoopSystem (roundMeridians D.angle D.sense δ) (roundMeridianNormals D.angle μ) := by
  rw [← D.stageLoop_one δ, ← D.stageNormal_one μ]
  exact D.isLoopSystem_stage hδ hδ' μ hμ (right_mem_Icc.2 zero_le_one)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The diagram of the circles and the round circle is deformable into that of the meridians and
the round circle, `RibbonGraphB.roundMeridians`. -/
theorem isDeformableTo_meridians (hδ : 0 < δ) (hδ' : δ < 1 / 4) (hμ : ∀ i, μ i ≠ 0)
    (col : Fin (n + 1) → C) :
    (Diagram.ofLoops D.isLoopSystem col).IsDeformableTo
      (Diagram.ofLoops (D.isLoopSystem_meridians hδ hδ' hμ) col) := by
  let γ : Fin (n + 1) → ℝ × ℝ → ℝ × ℝ × ℝ := Fin.cons (fun q => roundStrand q.2)
    fun j q => D.stageLoop δ j (Real.smoothTransition q.1) q.2
  let ν : Fin (n + 1) → ℝ × ℝ → ℝ × ℝ × ℝ := Fin.cons (fun _ => (0, 0, 1))
    fun j q => D.stageNormal μ j (Real.smoothTransition q.1) q.2
  have hmem : ∀ t, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have eγ : ∀ t, (fun r s => γ r (t, s)) =
      (Fin.cons roundStrand fun j => D.stageLoop δ j (Real.smoothTransition t) :
        Fin (n + 1) → ℝ → ℝ × ℝ × ℝ) := fun t =>
    funext (Fin.cases rfl fun j => rfl)
  have eν : ∀ t, (fun r s => ν r (t, s)) =
      (Fin.cons (fun _ => (0, 0, 1)) fun j => D.stageNormal μ j (Real.smoothTransition t) :
        Fin (n + 1) → ℝ → ℝ × ℝ × ℝ) := fun t =>
    funext (Fin.cases rfl fun j => rfl)
  have h : ∀ t, IsLoopSystem (fun r s => γ r (t, s)) fun r s => ν r (t, s) := fun t => by
    rw [eγ, eν]
    exact D.isLoopSystem_stage hδ hδ' μ hμ (hmem t)
  have hψ := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
  have hγ : ∀ r, ContDiff ℝ ∞ (γ r) := by
    refine Fin.cases ?_ fun j => ?_
    · exact contDiff_roundStrand.comp contDiff_snd
    · simp only [γ, Fin.cons_succ]
      unfold stageLoop meridionalLoop meridionalPoint mobiusCos mobiusSin
      have hd := fun (q : ℝ × ℝ) u =>
        (mobius_denominator_pos (D.abs_stageTwist j (hmem q.1)) u).ne'
      have hq := fun (q : ℝ × ℝ) => (mobius_one_sub_sq_pos (D.abs_stageTwist j (hmem q.1))).ne'
      fun_prop (disch := intro q; first | exact hd q _ | exact hq q)
  have hν : ∀ r, ContDiff ℝ ∞ (ν r) := by
    refine Fin.cases ?_ fun j => ?_
    · exact contDiff_const
    · simp only [ν, Fin.cons_succ]
      have := D.contDiff_radialPart j
      have := D.contDiff_verticalPart j
      unfold stageNormal
      fun_prop
  have e0 : (fun r s => γ r (0, s)) = D.curve ∧ (fun r s => ν r (0, s)) = D.normal := by
    rw [eγ, eν, Real.smoothTransition.zero]
    exact ⟨D.stageLoop_zero δ, D.stageNormal_zero μ⟩
  have e1 : (fun r s => γ r (1, s)) = roundMeridians D.angle D.sense δ ∧
      (fun r s => ν r (1, s)) = roundMeridianNormals D.angle μ := by
    rw [eγ, eν, Real.smoothTransition.one]
    exact ⟨D.stageLoop_one δ, D.stageNormal_one μ⟩
  have key := Diagram.isDeformableTo_ofLoops hγ hν (fun t _ => h t) col
  convert key using 2
  · exact e0.1.symm
  · exact e0.2.symm
  · exact e1.1.symm
  · exact e1.2.symm

end MeridionalLoops

end RibbonGraphB

end
