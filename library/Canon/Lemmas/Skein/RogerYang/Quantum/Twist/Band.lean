/-
Standing bands given in polar coordinates around the axis, and when they are embedded.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.Local
import Canon.Lemmas.Skein.RogerYang.Quantum.Twist.Profile
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Bands in polar coordinates

A standing band is given in polar coordinates by its radius, its angle and the height of its
middle line.  With the radius `innerRadius`, two points of the band can only coincide over
opposite parameters at which the heights are close.  A band with an even radius and an odd angle
is embedded if one half of it is embedded in a half-plane.

## Main definitions and statements

* `Skein.RogerYang.Quantum.polarAt`, `polarBand`.
* `Skein.RogerYang.Quantum.isInnerBand_polar`, `isInnerBand_innerRadius`.
* `Skein.RogerYang.Quantum.IsArch`: an even radius and an odd angle with an embedded half.
* `Skein.RogerYang.Quantum.IsArch.isInnerBand`, `IsArch.isLoopBand`, `IsLoopBand.comp`.
-/

open scoped ContDiff Topology
open Set Function Real

noncomputable section

namespace Skein.RogerYang.Quantum

open Merge

/-- The point with the polar coordinates `r`, `a` and the height `z`. -/
def polarAt (r a z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[r * cos a, r * sin a, z]

@[simp]
theorem polarAt_apply_zero (r a z : ℝ) : polarAt r a z 0 = r * cos a := rfl

@[simp]
theorem polarAt_apply_one (r a z : ℝ) : polarAt r a z 1 = r * sin a := rfl

@[simp]
theorem polarAt_apply_two (r a z : ℝ) : polarAt r a z 2 = z := rfl

theorem polarAt_add_two_pi (r a z : ℝ) (k : ℤ) :
    polarAt r (a + k * (2 * π)) z = polarAt r a z := by
  simp [polarAt, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

theorem polarAt_sq (r a z : ℝ) :
    polarAt r a z 0 ^ 2 + polarAt r a z 1 ^ 2 = r ^ 2 := by
  simp only [polarAt_apply_zero, polarAt_apply_one]
  linear_combination r ^ 2 * sin_sq_add_cos_sq a

theorem polarAt_mem_standardBall {r z : ℝ} (hr : |r| ≤ 3) (hz : |z| ≤ 3) (a : ℝ) :
    polarAt r a z ∈ standardBall := by
  intro k
  fin_cases k
  · simpa [abs_mul] using (mul_le_of_le_one_right (abs_nonneg r) (abs_cos_le_one a)).trans hr
  · simpa [abs_mul] using (mul_le_of_le_one_right (abs_nonneg r) (abs_sin_le_one a)).trans hr
  · simpa using hz

theorem polarAt_ne_axis {r : ℝ} (hr : 0 < r) (a z : ℝ) :
    ¬(polarAt r a z 0 = 0 ∧ polarAt r a z 1 = 0) := by
  rintro ⟨e0, e1⟩
  have h := polarAt_sq r a z
  rw [e0, e1] at h
  nlinarith

theorem polarAt_eq_imp {r a z r' a' z' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h : polarAt r a z = polarAt r' a' z') :
    r = r' ∧ z = z' ∧ ∃ k : ℤ, a' = a + k * (2 * π) := by
  have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) h
  have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) h
  have h2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) h
  simp only [polarAt_apply_zero, polarAt_apply_one, polarAt_apply_two] at h0 h1 h2
  have hrr : r = r' := by
    have h3 := polarAt_sq r a z
    rw [h, polarAt_sq] at h3
    exact ((sq_eq_sq₀ hr'.le hr.le).1 h3).symm
  subst hrr
  have hang : (a' : Real.Angle) = a :=
    Real.Angle.cos_sin_inj (mul_left_cancel₀ hr.ne' h0).symm (mul_left_cancel₀ hr.ne' h1).symm
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
  exact ⟨rfl, h2, k, by linarith⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R A Z : E → ℝ}

theorem contDiff_polarAt (hR : ContDiff ℝ ∞ R) (hA : ContDiff ℝ ∞ A) (hZ : ContDiff ℝ ∞ Z) :
    ContDiff ℝ ∞ fun p => polarAt (R p) (A p) (Z p) := by
  refine (contDiff_piLp 2).2 fun k => ?_
  fin_cases k
  · simpa [polarAt] using hR.mul hA.cos
  · simpa [polarAt] using hR.mul hA.sin
  · simpa [polarAt] using hZ

/-- Polar coordinates are immersed where the radius is positive. -/
theorem injective_fderiv_polarAt (hR : ContDiff ℝ ∞ R) (hA : ContDiff ℝ ∞ A)
    (hZ : ContDiff ℝ ∞ Z) {p : E} (hp : 0 < R p)
    (h : ∀ w, fderiv ℝ R p w = 0 → fderiv ℝ A p w = 0 → fderiv ℝ Z p w = 0 → w = 0) :
    Injective (fderiv ℝ (fun p => polarAt (R p) (A p) (Z p)) p) := by
  have dR := (hR.differentiable (by simp) p).hasFDerivAt
  have dA := (hA.differentiable (by simp) p).hasFDerivAt
  have dZ := (hZ.differentiable (by simp) p).hasFDerivAt
  have dW := ((contDiff_polarAt hR hA hZ).differentiable (by simp) p).hasFDerivAt
  have g0 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp p dW).unique
    ((dR.mul dA.cos).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => by simp))
  have g1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp p dW).unique
    ((dR.mul dA.sin).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => by simp))
  have g2 := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp p dW).unique
    (dZ.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => by simp))
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have e0 := DFunLike.congr_fun g0 w
  have e1 := DFunLike.congr_fun g1 w
  have e2 := DFunLike.congr_fun g2 w
  simp [hw] at e0 e1 e2
  refine h w ?_ ?_ e2.symm
  · linear_combination -(cos (A p)) * e0 - sin (A p) * e1 -
      fderiv ℝ R p w * sin_sq_add_cos_sq (A p)
  · refine (mul_eq_zero.1 ?_).resolve_left hp.ne'
    linear_combination sin (A p) * e0 - cos (A p) * e1 -
      R p * fderiv ℝ A p w * sin_sq_add_cos_sq (A p)

/-- A band whose radius and height depend on the lengthwise variable only is immersed where its
radius or its angle moves. -/
theorem injective_fderiv_standing {ρ H : ℝ → ℝ} {A : ℝ × ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hA : ContDiff ℝ ∞ A) (hH : ContDiff ℝ ∞ H) {x s : ℝ} (hpos : 0 < ρ x)
    (h : deriv ρ x ≠ 0 ∨ fderiv ℝ A (x, s) (1, -(4 * deriv H x)) ≠ 0) :
    Injective (fderiv ℝ (fun p : ℝ × ℝ => polarAt (ρ p.1) (A p) (H p.1 + p.2 / 4)) (x, s)) := by
  refine injective_fderiv_polarAt (hρ.comp contDiff_fst) hA
    ((hH.comp contDiff_fst).add (contDiff_snd.div_const 4)) hpos fun w hR hA' hZ => ?_
  have d1 : HasFDerivAt (fun p : ℝ × ℝ => ρ p.1) (deriv ρ x • ContinuousLinearMap.fst ℝ ℝ ℝ)
      (x, s) :=
    (hρ.differentiable (by simp) x).hasDerivAt.comp_hasFDerivAt (f := Prod.fst) (x, s)
      hasFDerivAt_fst
  have d3 : HasFDerivAt (fun p : ℝ × ℝ => H p.1 + p.2 / 4)
      (deriv H x • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 / 4 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, s) := by
    refine HasFDerivAt.add
      ((hH.differentiable (by simp) x).hasDerivAt.comp_hasFDerivAt (f := Prod.fst) (x, s)
        hasFDerivAt_fst) ?_
    simpa [div_eq_inv_mul] using
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (x, s))).const_mul (4⁻¹ : ℝ)
  rw [Function.comp_def, d1.fderiv] at hR
  rw [Function.comp_def, d3.fderiv] at hZ
  simp at hR hZ
  have hx : w.1 = 0 := by
    rcases h with h | h
    · exact hR.resolve_left h
    · by_contra hne
      have e : w = w.1 • ((1, -(4 * deriv H x)) : ℝ × ℝ) :=
        Prod.ext (by simp) (by simp only [Prod.smul_snd, smul_eq_mul]; linarith)
      rw [e, map_smul, smul_eq_mul] at hA'
      exact (mul_ne_zero hne h) hA'
  refine Prod.ext hx ?_
  rw [hx] at hZ
  simpa using hZ

/-! ### Inner bands -/

/-- A standing band in polar coordinates which is straight at both sides is an inner band when it
is immersed and injective. -/
theorem isInnerBand_polar {ρ H : ℝ → ℝ} {A : ℝ × ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hA : ContDiff ℝ ∞ A) (hH : ContDiff ℝ ∞ H) (hpos : ∀ x, 0 < ρ x)
    (hout : ∀ x, 1 ≤ |x| → ρ x = |x|) (hle : ∀ x, |x| ≤ 3 → ρ x ≤ 3) (hH2 : ∀ x, |H x| ≤ 2)
    (hleft : ∀ x s, x ≤ -1 → H x = 1 ∧ cos (A (x, s)) = -1 ∧ sin (A (x, s)) = 0)
    (hright : ∀ x s, 1 ≤ x → H x = -1 ∧ cos (A (x, s)) = 1 ∧ sin (A (x, s)) = 0)
    (hinj : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ x' ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      ∀ s' ∈ Icc (-1 : ℝ) 1, ρ x = ρ x' → H x + s / 4 = H x' + s' / 4 →
        ∀ k : ℤ, A (x', s') = A (x, s) + k * (2 * π) → x = x')
    (himm : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      deriv ρ x ≠ 0 ∨ fderiv ℝ A (x, s) (1, -(4 * deriv H x)) ≠ 0) :
    IsInnerBand standardBall fun p : ℝ × ℝ =>
      polarAt (ρ p.1) (A p) (H p.1 + p.2 / 4) := by
  refine ⟨contDiff_polarAt (hρ.comp contDiff_fst) hA
      ((hH.comp contDiff_fst).add (contDiff_snd.div_const 4)), fun x s hx => ?_, fun x s hx => ?_,
    fun p hp => ?_, fun p hp p' hp' e => ?_,
    fun p hp => injective_fderiv_standing hρ hA hH (hpos _) (himm _ hp.1 _ hp.2),
    fun p _ => polarAt_ne_axis (hpos _) _ _⟩
  · obtain ⟨e1, e2, e3⟩ := hleft x s hx
    ext k
    fin_cases k <;> simp [e1, e2, e3, hout x (le_abs.2 (Or.inr (by linarith))),
      abs_of_nonpos (show x ≤ 0 by linarith)]
  · obtain ⟨e1, e2, e3⟩ := hright x s hx
    ext k
    fin_cases k <;> simp [e1, e2, e3, hout x (le_abs.2 (Or.inl hx)),
      abs_of_nonneg (show 0 ≤ x by linarith)]
  · have h := polarAt_mem_standardBall (r := ρ p.1) (z := H p.1 + p.2 / 4)
      (by rw [abs_of_pos (hpos _)]; exact hle _ (abs_le.2 hp.1))
      (abs_le.2 ⟨by linarith [(abs_le.1 (hH2 p.1)).1, hp.2.1],
        by linarith [(abs_le.1 (hH2 p.1)).2, hp.2.2]⟩) (A p)
    exact ⟨h, h⟩
  · obtain ⟨e1, e2, k, e3⟩ := polarAt_eq_imp (hpos _) (hpos _) e
    have hx := hinj _ hp.1 _ hp'.1 _ hp.2 _ hp'.2 e1 e2 k e3
    refine Prod.ext hx ?_
    rw [hx] at e2
    linarith

/-- With the radius `innerRadius` the band is an inner band as soon as opposite parameters with
close heights have different angles and the angle moves in the middle. -/
theorem isInnerBand_innerRadius {H : ℝ → ℝ} {A : ℝ × ℝ → ℝ} (hA : ContDiff ℝ ∞ A)
    (hH : ContDiff ℝ ∞ H) (hH2 : ∀ x, |H x| ≤ 2)
    (hleft : ∀ x s, x ≤ -1 → H x = 1 ∧ cos (A (x, s)) = -1 ∧ sin (A (x, s)) = 0)
    (hright : ∀ x s, 1 ≤ x → H x = -1 ∧ cos (A (x, s)) = 1 ∧ sin (A (x, s)) = 0)
    (hsep : ∀ x s s', x ≠ 0 → s ∈ Icc (-1 : ℝ) 1 → s' ∈ Icc (-1 : ℝ) 1 →
      H x + s / 4 = H (-x) + s' / 4 → ∀ k : ℤ, A (-x, s') ≠ A (x, s) + k * (2 * π))
    (hzero : ∀ s ∈ Icc (-1 : ℝ) 1, fderiv ℝ A (0, s) (1, -(4 * deriv H 0)) ≠ 0) :
    IsInnerBand standardBall fun p : ℝ × ℝ =>
      polarAt (innerRadius p.1) (A p) (H p.1 + p.2 / 4) := by
  refine isInnerBand_polar contDiff_innerRadius hA hH innerRadius_pos
    (fun x hx => innerRadius_of_le (le_trans (by norm_num) hx))
    (fun x hx => innerRadius_le (by norm_num) hx) hH2 hleft hright
    (fun x _ x' _ s hs s' hs' er eh k ea => ?_) fun x _ s hs => ?_
  · rcases abs_eq_abs.1 (innerRadius_eq_iff.1 er) with h | h
    · exact h
    · rcases eq_or_ne x 0 with h0 | h0
      · subst h0
        linarith
      · obtain rfl : x' = -x := by linarith
        exact absurd ea (hsep x s s' h0 hs hs' eh k)
  · rcases eq_or_ne x 0 with rfl | h0
    · exact Or.inr (hzero s hs)
    · exact Or.inl (deriv_innerRadius_ne_zero h0)

/-! ### Arches -/

/-- An even radius and an odd angle, measured from a half-axis, such that the parameters in
`[0, b]` give an embedded curve in the half-plane of the sign `κ`, which meets its boundary line
only at the parameters `0` and `b`. -/
structure IsArch (b κ : ℝ) (ρ Φ : ℝ → ℝ) : Prop where
  contDiff_radius : ContDiff ℝ ∞ ρ
  contDiff_angle : ContDiff ℝ ∞ Φ
  abs_sign : |κ| = 1
  pos : ∀ x, 0 < ρ x
  radius_neg : ∀ x, ρ (-x) = ρ x
  angle_neg : ∀ x, Φ (-x) = -Φ x
  mem_Icc : ∀ x ∈ Icc 0 b, κ * Φ x ∈ Icc 0 π
  mem_Ioo : ∀ x ∈ Ioo 0 b, κ * Φ x ∈ Ioo 0 π
  injOn : InjOn (fun x => (ρ x, Φ x)) (Icc 0 b)
  moves : ∀ x ∈ Icc 0 b, deriv ρ x ≠ 0 ∨ deriv Φ x ≠ 0

namespace IsArch

variable {b κ : ℝ} {ρ Φ : ℝ → ℝ} (h : IsArch b κ ρ Φ)
include h

/-- Two parameters over one point are equal, or are the two ends. -/
theorem eq_or_eq_ends {x x' : ℝ} (hx : x ∈ Icc (-b) b) (hx' : x' ∈ Icc (-b) b)
    (er : ρ x = ρ x') {k : ℤ} (ea : Φ x' = Φ x + k * (2 * π)) :
    x = x' ∨ |x| = b ∧ x' = -x := by
  have hκ : κ = 1 ∨ κ = -1 := abs_eq one_pos.le |>.1 h.abs_sign
  have hr : ∀ y, ρ |y| = ρ y := fun y => by
    rcases abs_cases y with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    exact h.radius_neg y
  have hint : ∀ {n : ℤ} {a : ℝ}, -(2 * π) < a → a < 2 * π → a = n * (2 * π) → n = 0 := by
    intro n a h1 h2 e
    have h3 : -1 < (n : ℝ) := by nlinarith [pi_pos]
    have h4 : (n : ℝ) < 1 := by nlinarith [pi_pos]
    have h5 : -1 < n := by exact_mod_cast h3
    have h6 : n < 1 := by exact_mod_cast h4
    omega
  have ha : |x| ∈ Icc 0 b := ⟨abs_nonneg _, abs_le.2 hx⟩
  have ha' : |x'| ∈ Icc 0 b := ⟨abs_nonneg _, abs_le.2 hx'⟩
  obtain ⟨l1, u1⟩ := h.mem_Icc _ ha
  obtain ⟨l2, u2⟩ := h.mem_Icc _ ha'
  have hr' : ρ |x| = ρ |x'| := by rw [hr, hr, er]
  have same : Φ |x| = Φ |x'| → |x| = |x'| := fun e => h.injOn ha ha' (Prod.ext hr' e)
  have hpi := pi_pos
  -- on one side the angles are equal
  have side : ∀ n : ℤ, Φ |x'| = Φ |x| + n * (2 * π) → |x| = |x'| := fun n e => by
    have hn : n = 0 := hint (a := Φ |x'| - Φ |x|) (by rcases hκ with rfl | rfl <;> linarith)
      (by rcases hκ with rfl | rfl <;> linarith) (by linarith)
    exact same (by rw [e, hn]; simp)
  -- on opposite sides both angles vanish or both are half turns
  have opp : ∀ n : ℤ, Φ |x| + Φ |x'| = n * (2 * π) → |x| = |x'| ∧ |x| ∉ Ioo 0 b := fun n e => by
    have hsum : κ * Φ |x| + κ * Φ |x'| = 0 ∨ κ * Φ |x| + κ * Φ |x'| = 2 * π := by
      by_contra hne
      obtain ⟨h1, h2⟩ := not_or.1 hne
      have h1' : 0 < κ * Φ |x| + κ * Φ |x'| := lt_of_le_of_ne (by linarith) (Ne.symm h1)
      have h2' : κ * Φ |x| + κ * Φ |x'| < 2 * π := lt_of_le_of_ne (by linarith) h2
      have hn : n = 0 := hint (a := Φ |x| + Φ |x'|) (by rcases hκ with rfl | rfl <;> linarith)
        (by rcases hκ with rfl | rfl <;> linarith) e
      rw [hn] at e
      rcases hκ with rfl | rfl <;> simp at e <;> linarith
    constructor
    · refine same ?_
      rcases hsum with h1 | h1 <;> rcases hκ with rfl | rfl <;> linarith
    · intro hm
      obtain ⟨h3, h4⟩ := h.mem_Ioo _ hm
      rcases hsum with h1 | h1 <;> linarith
  have fin : x' ≠ x → |x| = |x'| ∧ |x| ∉ Ioo 0 b → |x| = b ∧ x' = -x := by
    rintro hne ⟨e, hm⟩
    have e' : x' = -x := (abs_eq_abs.1 e.symm).resolve_left hne
    refine ⟨?_, e'⟩
    by_contra hb
    refine hm ⟨abs_pos.2 fun h0 => hne ?_, lt_of_le_of_ne ha.2 hb⟩
    simp [e', h0]
  by_cases hne : x' = x
  · exact Or.inl hne.symm
  refine Or.inr (fin hne ?_)
  rcases abs_cases x with ⟨e1, h1⟩ | ⟨e1, h1⟩ <;> rcases abs_cases x' with ⟨e2, h2⟩ | ⟨e2, h2⟩
  · have e := side k (by rw [e1, e2]; exact ea)
    rw [e1, e2] at e
    exact absurd e.symm hne
  · refine opp (-k) ?_
    rw [e1, e2, h.angle_neg, ea]
    push_cast
    ring
  · refine opp k ?_
    rw [e1, e2, h.angle_neg, ea]
    ring
  · have e := side (-k) (by rw [e1, e2, h.angle_neg, h.angle_neg, ea]; push_cast; ring)
    rw [e1, e2, neg_inj] at e
    exact absurd e.symm hne

/-- An arch over a half-axis reaching beyond the standard ball, flat on both sides, is an inner
band. -/
theorem isInnerBand (hb : 3 < b) {H : ℝ → ℝ} {c : ℝ} (hH : ContDiff ℝ ∞ H)
    (hH2 : ∀ x, |H x| ≤ 2) (hout : ∀ x, 1 ≤ |x| → ρ x = |x|) (hle : ∀ x, |x| ≤ 3 → ρ x ≤ 3)
    (hleft : ∀ x, x ≤ -1 → H x = 1 ∧ cos (c + Φ x) = -1 ∧ sin (c + Φ x) = 0)
    (hright : ∀ x, 1 ≤ x → H x = -1 ∧ cos (c + Φ x) = 1 ∧ sin (c + Φ x) = 0) :
    IsInnerBand standardBall fun p : ℝ × ℝ =>
      polarAt (ρ p.1) (c + Φ p.1) (H p.1 + p.2 / 4) := by
  refine isInnerBand_polar h.contDiff_radius
    (contDiff_const.add (h.contDiff_angle.comp contDiff_fst)) hH h.pos hout hle hH2
    (fun x _ hx => hleft x hx) (fun x _ hx => hright x hx)
    (fun x hx x' hx' _ _ _ _ er _ k ea => ?_) fun x hx s _ => ?_
  · have hm : ∀ {y}, y ∈ Icc (-3 : ℝ) 3 → y ∈ Icc (-b) b := fun hy =>
      ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rcases h.eq_or_eq_ends (hm hx) (hm hx') er (k := k) (by linarith) with e | ⟨e, -⟩
    · exact e
    · exact absurd (e ▸ abs_le.2 hx) (not_le.2 hb)
  · have hd : fderiv ℝ (fun p : ℝ × ℝ => c + Φ p.1) (x, s) (1, -(4 * deriv H x)) = deriv Φ x := by
      have := ((h.contDiff_angle.differentiable (by simp) x).hasDerivAt.comp_hasFDerivAt
        (f := Prod.fst) (x, s)
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (x, s)))).const_add c
      simp only [Function.comp_def] at this
      rw [this.fderiv]
      simp
    have habs : ∀ {f : ℝ → ℝ}, (∀ y, f (-y) = f y) ∨ (∀ y, f (-y) = -f y) →
        (deriv f (-x) = 0 ↔ deriv f x = 0) := by
      intro f hf
      have e := deriv_comp_neg f x
      rcases hf with hf | hf <;> rw [funext hf] at e
      · rw [e]; simp
      · rw [deriv.fun_neg, neg_inj] at e
        rw [e]
    rw [hd]
    rcases le_total 0 x with h0 | h0
    · exact h.moves x ⟨h0, by linarith [hx.2]⟩
    · exact (h.moves (-x) ⟨neg_nonneg.2 h0, by linarith [hx.1]⟩).imp
        (fun e e' => e ((habs (Or.inl h.radius_neg)).2 e'))
        fun e e' => e ((habs (Or.inr h.angle_neg)).2 e')

/-- A periodic arch over half a period is a loop band in a part of the ball which contains the
points with the same radius and height. -/
theorem isLoopBand (hb : b = 1 / 2) {H : ℝ → ℝ} {c : ℝ} (hH : ContDiff ℝ ∞ H)
    {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hmem : ∀ x z a, |z - H x| ≤ 1 / 4 → polarAt (ρ x) a z ∈ K ∩ standardBall)
    (hρ : Periodic ρ 1) (hΦ : ∃ m : ℤ, ∀ x, Φ (x + 1) = Φ x + m * (2 * π)) (hHp : Periodic H 1) :
    IsLoopBand K fun p : ℝ × ℝ => polarAt (ρ p.1) (c + Φ p.1) (H p.1 + p.2 / 4) := by
  obtain ⟨m, hm⟩ := hΦ
  have hint : ∀ (k : ℤ) (x : ℝ), Φ (x + k) = Φ x + (k * m : ℤ) * (2 * π) := fun k => by
    induction k using Int.induction_on with
    | zero => simp
    | succ i ih =>
      intro x
      rw [show x + ((i + 1 : ℤ) : ℝ) = (x + (i : ℤ)) + 1 by push_cast; ring, hm, ih]
      push_cast
      ring
    | pred i ih =>
      intro x
      have := hm (x + ((-i - 1 : ℤ) : ℝ))
      rw [show x + ((-i - 1 : ℤ) : ℝ) + 1 = x + ((-i : ℤ) : ℝ) by push_cast; ring, ih] at this
      push_cast at this ⊢
      linarith
  have hρk : ∀ (k : ℤ) (x : ℝ), ρ (x + k) = ρ x := fun k x => by
    simpa using hρ.int_mul k x
  have hcen : ∀ x : ℝ, x - ⌊x + 1 / 2⌋ ∈ Ico (-b) b := fun x => by
    have h1 := Int.floor_le (x + 1 / 2)
    have h2 := Int.lt_floor_add_one (x + 1 / 2)
    rw [hb]
    constructor <;> linarith
  refine ⟨contDiff_polarAt (h.contDiff_radius.comp contDiff_fst)
      (contDiff_const.add (h.contDiff_angle.comp contDiff_fst))
      ((hH.comp contDiff_fst).add (contDiff_snd.div_const 4)), fun x t => ?_, fun x t ht => ?_,
    fun x t x' t' _ _ e => ?_, fun x t _ => ?_, fun x t _ => polarAt_ne_axis (h.pos _) _ _⟩
  · simp only [hρ x, hHp x, hm x, ← add_assoc, polarAt_add_two_pi]
  · refine hmem _ _ _ ?_
    rw [add_sub_cancel_left, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  · obtain ⟨e1, e2, k, e3⟩ := polarAt_eq_imp (h.pos _) (h.pos _) e
    set n := ⌊x + 1 / 2⌋
    set n' := ⌊x' + 1 / 2⌋
    have er : ρ (x - n) = ρ (x' - n') := by
      have f1 := hρk n (x - n)
      have f2 := hρk n' (x' - n')
      rw [sub_add_cancel] at f1 f2
      rw [← f1, ← f2]
      exact e1
    have ea : Φ (x' - n') = Φ (x - n) + ((k + n * m - n' * m : ℤ) : ℝ) * (2 * π) := by
      have f1 := hint n (x - n)
      have f2 := hint n' (x' - n')
      rw [sub_add_cancel] at f1 f2
      push_cast at f1 f2 ⊢
      linarith
    have hxx : x - n = x' - n' := by
      rcases h.eq_or_eq_ends (Ico_subset_Icc_self (hcen x)) (Ico_subset_Icc_self (hcen x')) er ea
        with e | ⟨e, e'⟩
      · exact e
      · rcases abs_eq (show 0 ≤ b by rw [hb]; norm_num) |>.1 e with e'' | e''
        · linarith [(hcen x).2]
        · linarith [(hcen x').2]
    refine ⟨?_, n' - n, by push_cast; linarith⟩
    have hp : H x = H x' := by
      have := hHp.int_mul (n' - n) x
      simp only [mul_one] at this
      rw [← this]
      congr 1
      push_cast
      linarith
    dsimp only at e2
    linarith
  · refine injective_fderiv_standing h.contDiff_radius
      (contDiff_const.add (h.contDiff_angle.comp contDiff_fst)) hH (h.pos _) ?_
    have hd : fderiv ℝ (fun p : ℝ × ℝ => c + Φ p.1) (x, t) (1, -(4 * deriv H x)) = deriv Φ x := by
      have := ((h.contDiff_angle.differentiable (by simp) x).hasDerivAt.comp_hasFDerivAt
        (f := Prod.fst) (x, t)
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (x, t)))).const_add c
      simp only [Function.comp_def] at this
      rw [this.fderiv]
      simp
    obtain ⟨n, hy'⟩ : ∃ n : ℤ, x - n ∈ Ico (-b) b := ⟨_, hcen x⟩
    obtain ⟨y, rfl⟩ : ∃ y : ℝ, x = y + n := ⟨x - n, by ring⟩
    rw [add_sub_cancel_right] at hy'
    have d1 : deriv ρ (y + n) = deriv ρ y := by
      rw [← deriv_comp_add_const ρ, funext (hρk n)]
    have d2 : deriv Φ (y + n) = deriv Φ y := by
      rw [← deriv_comp_add_const Φ, funext (hint n)]
      simp
    simp only [Function.comp_def]
    rw [hd, d1, d2]
    rcases le_total 0 y with h0 | h0
    · exact h.moves y ⟨h0, hy'.2.le⟩
    · refine (h.moves (-y) ⟨neg_nonneg.2 h0, by linarith [hy'.1]⟩).imp (fun e e' => e ?_)
        fun e e' => e ?_
      · have := deriv_comp_neg ρ y
        rw [funext h.radius_neg, e'] at this
        linarith
      · have := deriv_comp_neg Φ y
        rw [funext h.angle_neg, deriv.fun_neg, e'] at this
        linarith

end IsArch

/-- A loop band carried along a map of space. -/
theorem IsLoopBand.comp {K K' : Set (EuclideanSpace ℝ (Fin 3))}
    {ℓ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {Ξ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hℓ : IsLoopBand K ℓ)
    (hΞ : ContDiff ℝ ∞ Ξ) (hd : ∀ q, Injective (fderiv ℝ Ξ q)) (hinj : InjOn Ξ standardBall)
    (hmem : ∀ q ∈ K ∩ standardBall, Ξ q ∈ K' ∩ standardBall)
    (hax : ∀ q ∈ standardBall, ¬(q 0 = 0 ∧ q 1 = 0) → ¬(Ξ q 0 = 0 ∧ Ξ q 1 = 0)) :
    IsLoopBand K' fun p => Ξ (ℓ p) := by
  refine ⟨hΞ.comp hℓ.contDiff, fun x t => congrArg Ξ (hℓ.periodic x t),
    fun x t ht => hmem _ (hℓ.mem x t ht),
    fun x t x' t' ht ht' e => hℓ.inj x t x' t' ht ht'
      (hinj (hℓ.mem x t ht).2 (hℓ.mem x' t' ht').2 e), fun x t ht => ?_,
    fun x t ht => hax _ (hℓ.mem x t ht).2 (hℓ.ne_axis x t ht)⟩
  rw [fderiv_fun_comp (x, t) (hΞ.differentiable (by simp) _) (hℓ.contDiff.differentiable (by simp) _)]
  exact (hd _).comp (hℓ.injective_fderiv x t ht)

/-- A half of a band is embedded if on a first part of it one of the two coordinates moves, on
the rest the other one, and the values of the first coordinate on the rest are beyond those on
the first part. -/
theorem injOn_prod_of_strictMonoOn {f g : ℝ → ℝ} {b p : ℝ} (hp : p ∈ Icc 0 b)
    (hf : StrictMonoOn f (Icc 0 p) ∧ InjOn g (Icc p b) ∧ ∀ x ∈ Icc p b, f p ≤ f x) :
    InjOn (fun x => (f x, g x)) (Icc 0 b) := by
  obtain ⟨h1, h2, h3⟩ := hf
  intro x hx y hy e
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
  dsimp only at e1 e2
  rcases le_or_gt x p with a | a <;> rcases le_or_gt y p with b' | b'
  · exact h1.injOn ⟨hx.1, a⟩ ⟨hy.1, b'⟩ e1
  · rcases a.eq_or_lt with rfl | a
    · exact h2 ⟨le_rfl, hp.2⟩ ⟨b'.le, hy.2⟩ e2
    · linarith [h1 ⟨hx.1, a.le⟩ (right_mem_Icc.2 hp.1) a, h3 y ⟨b'.le, hy.2⟩]
  · rcases b'.eq_or_lt with rfl | b'
    · exact h2 ⟨a.le, hx.2⟩ ⟨le_rfl, hp.2⟩ e2
    · linarith [h1 ⟨hy.1, b'.le⟩ (right_mem_Icc.2 hp.1) b', h3 x ⟨a.le, hx.2⟩]
  · exact h2 ⟨a.le, hx.2⟩ ⟨b'.le, hy.2⟩ e2


end Skein.RogerYang.Quantum
