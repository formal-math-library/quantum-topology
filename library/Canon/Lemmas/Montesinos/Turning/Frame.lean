/-
Angles on the projective line and reflections in an adapted frame.
-/
import Canon.Lemmas.Montesinos.Orientation.Lift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Module

/-!
# Angles on the projective line

The point of angle `θ` is the line of `(sin θ, cos θ)`, so the finite point `t` has the angle
`arctan t`.  On a grid of `2α` equally spaced angles the orientation is that of the numbers below
`2α`, and the averaged orientation of a point against two diameters is a difference of two odd
periodic functions and a constant; along the orbit of a rotation of the grid only the constant is
left.

## Main definitions

* `FibredBoundary.realPoint`, `FibredBoundary.angleLine`, `FibredBoundary.pairOrientation`

## Main results

* `FibredBoundary.sum_pairOrientation_grid`: the sum along an orbit on the grid.
* `FibredBoundary.smul_frame_eq`: a reflection in a frame adapted to its fixed points.
-/

noncomputable section

open CrossRatioCocycle (area)
open scoped LinearAlgebra.Projectivization
open Real

namespace FibredBoundary

/-- The orientation in terms of any vectors spanning the points. -/
theorem orientation_mk {u v w : ℝ × ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    orientation (.mk ℝ u hu) (.mk ℝ v hv) (.mk ℝ w hw) =
      sgn (area u v * area v w * area w u) := by
  obtain ⟨r, hr⟩ := Projectivization.exists_smul_eq_mk_rep ℝ u hu
  obtain ⟨s, hs⟩ := Projectivization.exists_smul_eq_mk_rep ℝ v hv
  obtain ⟨t, ht⟩ := Projectivization.exists_smul_eq_mk_rep ℝ w hw
  rw [orientation, ← hr, ← hs, ← ht]
  simp only [area, Units.smul_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have h : ∀ a : ℝ, a ≠ 0 → sgn (a * a) = 1 := fun a => sgn_mul_self
  rw [show (↑r * u.1 * (↑s * v.2) - ↑r * u.2 * (↑s * v.1)) *
      (↑s * v.1 * (↑t * w.2) - ↑s * v.2 * (↑t * w.1)) *
      (↑t * w.1 * (↑r * u.2) - ↑t * w.2 * (↑r * u.1)) =
      (r : ℝ) * r * ((s : ℝ) * s) * ((t : ℝ) * t) * ((u.1 * v.2 - u.2 * v.1) *
        (v.1 * w.2 - v.2 * w.1) * (w.1 * u.2 - w.2 * u.1)) by ring,
    sgn_mul, sgn_mul, sgn_mul, h _ r.ne_zero, h _ s.ne_zero, h _ t.ne_zero]
  ring

/-- A point of the real numbers as a point of the projective line. -/
def realPoint (t : ℝ) : Line :=
  .mk ℝ (t, 1) (by simp)

/-- The point at infinity. -/
def infinity : Line :=
  .mk ℝ ((1, 0) : ℝ × ℝ) (by simp)

/-- The orientation of three real points. -/
theorem orientation_realPoint (s t u : ℝ) :
    orientation (realPoint s) (realPoint t) (realPoint u) =
      sgn ((s - t) * (t - u) * (u - s)) := by
  rw [realPoint, realPoint, realPoint, orientation_mk]
  simp [area]

/-- The orientation of infinity and two real points. -/
theorem orientation_infinity (t u : ℝ) :
    orientation infinity (realPoint t) (realPoint u) = sgn (u - t) := by
  rw [infinity, realPoint, realPoint, orientation_mk]
  congr 1
  simp [area]

/-- The point of angle `θ`. -/
def angleLine (θ : ℝ) : Line :=
  .mk ℝ (sin θ, cos θ) fun h => by
    have h0 := sin_sq_add_cos_sq θ
    rw [show sin θ = 0 from congrArg Prod.fst h, show cos θ = 0 from congrArg Prod.snd h] at h0
    norm_num at h0

/-- The orientation of three angles. -/
theorem orientation_angleLine (x y z : ℝ) :
    orientation (angleLine x) (angleLine y) (angleLine z) =
      sgn (sin (x - y) * sin (y - z) * sin (z - x)) := by
  rw [angleLine, angleLine, angleLine, orientation_mk]
  simp only [area, sin_sub]

/-- The points of angle `θ` and `θ + π` agree. -/
theorem angleLine_add_int_mul_pi (θ : ℝ) (n : ℤ) : angleLine (θ + n * π) = angleLine θ := by
  rw [angleLine, angleLine, Projectivization.mk_eq_mk_iff']
  exact ⟨(-1) ^ n, by rw [sin_add_int_mul_pi, cos_add_int_mul_pi]; rfl⟩

/-- The orientation averaged over two pairs. -/
def pairOrientation (x : Line) (P Q : Line × Line) : ℝ :=
  (orientation x P.1 Q.1 + orientation x P.1 Q.2 + orientation x P.2 Q.1 +
    orientation x P.2 Q.2) / 4

/-- A transformation multiplies the averaged orientation by the sign of its factor. -/
theorem pairOrientation_smul (L : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ) (x : Line) (P Q : Line × Line) :
    pairOrientation (L • x) (L • P.1, L • P.2) (L • Q.1, L • Q.2) =
      sgn (areaFactor L) * pairOrientation x P Q := by
  simp only [pairOrientation, orientation_smul]
  ring

/-- A pair against itself averages to zero. -/
theorem pairOrientation_self (x : Line) (P : Line × Line) : pairOrientation x P P = 0 := by
  simp only [pairOrientation, orientation_self_right, orientation_swap12 x P.1 P.2]
  ring

/-! ### The grid -/

/-- The point number `m` on the grid of `2α` angles. -/
def grid (α : ℕ) (m : ℤ) : Line :=
  angleLine (m * (π / (2 * α)))

/-- The grid has period `2α`. -/
theorem grid_add_period {α : ℕ} (hα : 1 ≤ α) (m n : ℤ) : grid α (m + 2 * α * n) = grid α m := by
  have hα' : (α : ℝ) ≠ 0 := by positivity
  rw [grid, grid, ← angleLine_add_int_mul_pi (m * (π / (2 * α))) n]
  congr 1
  push_cast
  field_simp

/-- On representatives below `2α` the sine of a difference has the sign of the difference. -/
theorem sgn_sin_grid {α : ℕ} (hα : 1 ≤ α) {u v : ℤ} (hu : 0 ≤ u ∧ u < 2 * α)
    (hv : 0 ≤ v ∧ v < 2 * α) :
    sgn (sin (u * (π / (2 * α)) - v * (π / (2 * α)))) = sgn ((u : ℝ) - v) := by
  have hh : 0 < π / (2 * (α : ℝ)) := by positivity
  have hbound : |((u : ℝ) - v)| * (π / (2 * α)) < π := by
    have : |((u : ℝ) - v)| < 2 * α := by
      have h1 : (u : ℝ) < 2 * α := by exact_mod_cast hu.2
      have h2 : (v : ℝ) < 2 * α := by exact_mod_cast hv.2
      have h3 : (0 : ℝ) ≤ u := by exact_mod_cast hu.1
      have h4 : (0 : ℝ) ≤ v := by exact_mod_cast hv.1
      rw [abs_lt]
      constructor <;> linarith
    calc |((u : ℝ) - v)| * (π / (2 * α)) < 2 * α * (π / (2 * α)) :=
          mul_lt_mul_of_pos_right this hh
      _ = π := by field_simp
  rw [← sub_mul]
  rcases lt_trichotomy ((u : ℝ) - v) 0 with h | h | h
  · rw [abs_of_neg h] at hbound
    rw [sgn, sgn, sign_neg h,
      sign_neg (sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_neg_of_pos h hh) (by linarith))]
  · simp [h]
  · rw [abs_of_pos h] at hbound
    rw [sgn, sgn, sign_pos h, sign_pos (sin_pos_of_pos_of_lt_pi (mul_pos h hh) hbound)]

/-- The orientation on representatives below `2α`. -/
theorem orientation_grid {α : ℕ} (hα : 1 ≤ α) {u v w : ℤ} (hu : 0 ≤ u ∧ u < 2 * α)
    (hv : 0 ≤ v ∧ v < 2 * α) (hw : 0 ≤ w ∧ w < 2 * α) :
    orientation (grid α u) (grid α v) (grid α w) =
      ((-(Int.sign (u - v) + Int.sign (v - w) + Int.sign (w - u)) : ℤ) : ℝ) := by
  have key : ∀ a b : ℤ, sgn ((a : ℝ) - b) = ((Int.sign (a - b) : ℤ) : ℝ) := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · rw [sgn, sign_neg (sub_neg.2 (Int.cast_lt.2 h)), Int.sign_eq_neg_one_of_neg (by omega)]
      simp
    · simp [h, sgn]
    · rw [sgn, sign_pos (sub_pos.2 (Int.cast_lt.2 h)), Int.sign_eq_one_of_pos (by omega)]
      simp
  rw [grid, grid, grid, orientation_angleLine, sgn_mul, sgn_mul, sgn_sin_grid hα hu hv,
    sgn_sin_grid hα hv hw, sgn_sin_grid hα hw hu, ← sgn_mul, ← sgn_mul, sgn_cycle, key, key, key]
  push_cast
  ring

/-- The odd function with period `α` that is `2 (m mod α) - α` off the multiples of `α`. -/
def sawtooth (α : ℕ) (m : ℤ) : ℤ :=
  if m % α = 0 then 0 else 2 * (m % α) - α

/-- The sawtooth function is odd. -/
theorem sawtooth_neg (α : ℕ) (m : ℤ) : sawtooth α (-m) = -sawtooth α m := by
  rcases Nat.eq_zero_or_pos α with rfl | hα
  · simp [sawtooth]; split_ifs <;> omega
  have h : (m % α = 0 ∧ -m % (α : ℤ) = 0) ∨ (m % α ≠ 0 ∧ -m % (α : ℤ) = α - m % α) := by
    by_cases h0 : m % α = 0
    · exact Or.inl ⟨h0, Int.emod_eq_zero_of_dvd ((Int.dvd_neg).2 (Int.dvd_of_emod_eq_zero h0))⟩
    · refine Or.inr ⟨h0, ?_⟩
      have h1 := Int.emod_nonneg m (b := (α : ℤ)) (by omega)
      have h2 := Int.emod_lt_of_pos m (b := (α : ℤ)) (by omega)
      rw [show -m = (α - m % α) + α * (-(m / α) - 1) by
          have := Int.mul_ediv_add_emod m α; linarith,
        Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · simp [sawtooth, a, b]
  · have h2 := Int.emod_lt_of_pos m (b := (α : ℤ)) (by omega)
    rw [sawtooth, sawtooth, if_neg a, if_neg (by omega), b]
    ring

/-- The sawtooth function has period `α`. -/
theorem sawtooth_add_mul (α : ℕ) (m n : ℤ) : sawtooth α (m + α * n) = sawtooth α m := by
  simp [sawtooth, Int.add_mul_emod_self_left]

/-- Four times the averaged orientation of the point `m` against `{k, k + α}` and `{0, α}`. -/
theorem pairOrientation_grid {α : ℕ} {k : ℤ} (hk : 0 < k ∧ k < α) (m : ℤ) :
    pairOrientation (grid α m) (grid α k, grid α (k + α)) (grid α 0, grid α α) =
      ((sawtooth α (m - k) - sawtooth α m + (2 * k - α) : ℤ) : ℝ) / (2 * α) := by
  have hα : 1 ≤ α := by omega
  obtain ⟨u, n, hu, rfl⟩ : ∃ u n : ℤ, (0 ≤ u ∧ u < 2 * α) ∧ m = u + 2 * α * n :=
    ⟨m % (2 * α), m / (2 * α),
      ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩,
      (Int.emod_add_mul_ediv m (2 * α)).symm⟩
  rw [grid_add_period hα, show u + 2 * α * n - k = u - k + α * (2 * n) by ring,
    show u + 2 * α * n = u + α * (2 * n) by ring, sawtooth_add_mul, sawtooth_add_mul]
  have bk : 0 ≤ k ∧ k < 2 * α := by omega
  have bk' : 0 ≤ k + α ∧ k + α < 2 * α := by omega
  have b0 : 0 ≤ (0 : ℤ) ∧ (0 : ℤ) < 2 * α := by omega
  have ba : 0 ≤ (α : ℤ) ∧ (α : ℤ) < 2 * α := by omega
  simp only [pairOrientation, orientation_grid hα hu bk b0, orientation_grid hα hu bk ba,
    orientation_grid hα hu bk' b0, orientation_grid hα hu bk' ba]
  rw [div_eq_div_iff (by norm_num) (by positivity)]
  have hsaw : ∀ v : ℤ, -(α : ℤ) < v → v < 2 * α → sawtooth α v =
      if v < 0 then 2 * v + α else if v = 0 ∨ v = α then 0 else
        if v < α then 2 * v - α else 2 * v - 3 * α := by
    intro v h1 h2
    rw [sawtooth]
    rcases lt_or_ge v 0 with h | h
    · rw [if_pos h, show v = v + α + α * (-1) by ring, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (by omega) (by omega), if_neg (by omega)]
      omega
    · rw [if_neg h.not_gt]
      rcases lt_or_ge v α with h' | h'
      · rw [Int.emod_eq_of_lt h h']
        split_ifs <;> omega
      · rw [show v = v - α + α * 1 by ring, Int.add_mul_emod_self_left,
          Int.emod_eq_of_lt (by omega) (by omega)]
        split_ifs <;> omega
  rw [hsaw (u - k) (by omega) (by omega), hsaw u (by omega) (by omega)]
  norm_cast
  rcases lt_trichotomy u k with h1 | h1 | h1 <;> rcases lt_trichotomy u (k + α) with h2 | h2 | h2 <;>
    rcases lt_trichotomy u α with h3 | h3 | h3 <;> (try omega) <;>
    rcases eq_or_lt_of_le hu.1 with h4 | h4 <;> (try omega) <;>
    (try subst h1) <;> (try subst h2) <;> (try subst h3) <;> (try subst h4) <;>
    simp (disch := omega) only [Int.sign_eq_one_of_pos, Int.sign_eq_neg_one_of_neg, if_pos,
      if_neg, sub_self, Int.sign_zero] <;>
    simp <;> ring_nf

/-- A periodic function that is odd about a half integer sums to zero over a period. -/
theorem sum_eq_zero_of_odd {α : ℕ} (hα : 1 ≤ α) (f : ℤ → ℤ)
    (hper : ∀ i n : ℤ, f (i + α * n) = f i) (c : ℤ) (hodd : ∀ i, f (c - i) = -f i) :
    ∑ i ∈ Finset.range α, f i = 0 := by
  have : NeZero α := ⟨by omega⟩
  have hf : ∀ i : ℤ, f ((i : ZMod α).val : ℤ) = f i := fun i => by
    rw [ZMod.val_intCast, ← hper (i % α) (i / α), Int.emod_add_mul_ediv]
  have hsum : ∑ i ∈ Finset.range α, f i = ∑ x : ZMod α, f (x.val : ℤ) :=
    (Finset.sum_bij (fun (x : ZMod α) _ => x.val) (fun x _ => Finset.mem_range.2 (ZMod.val_lt x))
      (fun x _ y _ h => ZMod.val_injective α h)
      (fun i hi => ⟨(i : ZMod α), Finset.mem_univ _, by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.1 hi)]⟩)
      (fun _ _ => rfl)).symm
  have h2 : ∑ x : ZMod α, f (x.val : ℤ) = -∑ x : ZMod α, f (x.val : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.subLeft (c : ZMod α)) _ _ fun x => ?_
    rw [Equiv.subLeft_apply, show (c : ZMod α) - x = ((c - (x.val : ℤ) : ℤ) : ZMod α) by simp,
      hf, hodd, neg_neg]
  omega

/-- **The sum along an orbit on the grid.** -/
theorem sum_pairOrientation_grid {α : ℕ} {k : ℤ} (hk : 0 < k ∧ k < α) (c : ℤ)
    (hc : c = k ∨ c = k + α) :
    ∑ i ∈ Finset.range α, pairOrientation (grid α (c - 2 * k * i))
        (grid α k, grid α (k + α)) (grid α 0, grid α α) = k - α / 2 := by
  have hα : 1 ≤ α := by omega
  have hα0 : (α : ℝ) ≠ 0 := by positivity
  have hS : ∀ i : ℤ, sawtooth α (c - 2 * k * i - k) = sawtooth α (-(2 * k * i)) ∧
      sawtooth α (c - 2 * k * i) = sawtooth α (k - 2 * k * i) := by
    intro i
    rcases hc with rfl | rfl
    · exact ⟨by ring_nf, rfl⟩
    · refine ⟨?_, ?_⟩
      · rw [show k + α - 2 * k * i - k = -(2 * k * i) + α * 1 by ring, sawtooth_add_mul]
      · rw [show k + α - 2 * k * i = k - 2 * k * i + α * 1 by ring, sawtooth_add_mul]
  have hmain : ∑ i ∈ Finset.range α, (sawtooth α (c - 2 * k * i - k) -
      sawtooth α (c - 2 * k * i)) = 0 := by
    refine (Finset.sum_congr rfl fun i _ => by rw [(hS i).1, (hS i).2]).trans ?_
    rw [Finset.sum_sub_distrib]
    have h1 := sum_eq_zero_of_odd hα (fun i => sawtooth α (-(2 * k * i)))
      (fun i n => by
        rw [show -(2 * k * (i + α * n)) = -(2 * k * i) + α * (-(2 * k * n)) by ring,
          sawtooth_add_mul]) 0
      (fun i => by
        rw [show -(2 * k * (0 - i)) = -(-(2 * k * i)) by ring, sawtooth_neg])
    have h2 := sum_eq_zero_of_odd hα (fun i => sawtooth α (k - 2 * k * i))
      (fun i n => by
        rw [show k - 2 * k * (i + α * n) = k - 2 * k * i + α * (-(2 * k * n)) by ring,
          sawtooth_add_mul]) 1
      (fun i => by
        rw [show k - 2 * k * (1 - i) = -(k - 2 * k * i) by ring, sawtooth_neg])
    rw [h1, h2, sub_zero]
  have hmain' : ∑ i ∈ Finset.range α, ((sawtooth α (c - 2 * k * i - k) -
      sawtooth α (c - 2 * k * i) : ℤ) : ℝ) = 0 := by exact_mod_cast hmain
  simp only [pairOrientation_grid hk, Int.cast_add, ← Finset.sum_div, Finset.sum_add_distrib,
    hmain', Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-! ### Reflections -/

/-- **A reflection in an adapted frame**: a reversing involution of the line that fixes the images
of the angles `φ` and `φ + π/2` sends that of `θ` to that of `2φ - θ`. -/
theorem smul_frame_eq (L M : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ) (hd : areaFactor L < 0)
    (h2 : ∀ x : Line, L • L • x = x) (φ : ℝ)
    (h₁ : L • M • angleLine φ = M • angleLine φ)
    (h₂ : L • M • angleLine (φ + π / 2) = M • angleLine (φ + π / 2)) (θ : ℝ) :
    L • M • angleLine θ = M • angleLine (2 * φ - θ) := by
  set u : ℝ × ℝ := (sin φ, cos φ) with hu
  set v : ℝ × ℝ := (cos φ, -sin φ) with hv
  have hsc := sin_sq_add_cos_sq φ
  have hu0 : u ≠ 0 := fun h => by
    rw [show sin φ = 0 from congrArg Prod.fst h, show cos φ = 0 from congrArg Prod.snd h] at hsc
    norm_num at hsc
  have hv0 : v ≠ 0 := fun h => by
    rw [show cos φ = 0 from congrArg Prod.fst h,
      show sin φ = 0 from neg_eq_zero.1 (congrArg Prod.snd h)] at hsc
    norm_num at hsc
  have key : ∀ (w : ℝ × ℝ) (hw : w ≠ 0),
      L • M • Projectivization.mk ℝ w hw = M • Projectivization.mk ℝ w hw →
      ∃ μ : ℝ, L (M w) = μ • M w := by
    intro w hw h
    rw [Projectivization.smul_mk, Projectivization.smul_mk,
      Projectivization.mk_eq_mk_iff'] at h
    obtain ⟨μ, hμ⟩ := h
    exact ⟨μ, hμ.symm⟩
  obtain ⟨μ, hμ⟩ := key u hu0 h₁
  obtain ⟨ν, hν⟩ := key v hv0 (by
    have e : angleLine (φ + π / 2) = Projectivization.mk ℝ v hv0 := by
      rw [angleLine, Projectivization.mk_eq_mk_iff']
      exact ⟨1, by simp [hv, sin_add_pi_div_two, cos_add_pi_div_two]⟩
    rwa [e] at h₂)
  have hA : area (M u) (M v) ≠ 0 := by
    rw [area_apply]
    refine mul_ne_zero (areaFactor_ne_zero M) ?_
    simp only [hu, hv, area]
    nlinarith
  have hμν : areaFactor L = μ * ν := by
    refine mul_right_cancel₀ hA ?_
    rw [← area_apply, hμ, hν]
    simp only [area, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hsq : μ * μ = ν * ν := by
    have hw : M u + M v ≠ 0 := fun h => hA (by
      rw [eq_neg_of_add_eq_zero_right h]
      simp [area, mul_comm])
    have h := h2 (.mk ℝ (M u + M v) hw)
    rw [Projectivization.smul_mk, Projectivization.smul_mk,
      Projectivization.mk_eq_mk_iff'] at h
    obtain ⟨c, hc⟩ := h
    change c • (M u + M v) = L (L (M u + M v)) at hc
    simp only [map_add, map_smul, hμ, hν, smul_smul] at hc
    have e : ∀ w : ℝ × ℝ, area (c • (M u + M v)) w = c * area (M u) w + c * area (M v) w := by
      intro w; simp only [area, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_add,
        Prod.snd_add]; ring
    have e1 := congrArg (fun z => area z (M v)) hc
    have e2 := congrArg (fun z => area (M u) z) hc
    simp only [area, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.snd_add]
      at e1 e2 hA
    have : c = μ * μ := mul_right_cancel₀ hA (by linarith)
    have : c = ν * ν := mul_right_cancel₀ hA (by linarith)
    linarith
  have hνμ : ν = -μ := by
    have : μ * ν < 0 := hμν ▸ hd
    rcases mul_self_eq_mul_self_iff.1 hsq with h | h
    · subst h; nlinarith
    · linarith
  have hvec : ∀ x : ℝ, (sin x, cos x) = cos (x - φ) • u + sin (x - φ) • v := fun x => by
    refine Prod.ext ?_ ?_
    · simp only [hu, hv, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      conv_lhs => rw [show x = x - φ + φ by ring, sin_add]
      ring
    · simp only [hu, hv, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      conv_lhs => rw [show x = x - φ + φ by ring, cos_add]
      ring
  rw [angleLine, angleLine, Projectivization.smul_mk, Projectivization.smul_mk,
    Projectivization.smul_mk, Projectivization.mk_eq_mk_iff']
  refine ⟨μ, ?_⟩
  show μ • M (sin (2 * φ - θ), cos (2 * φ - θ)) = L (M (sin θ, cos θ))
  rw [hvec, hvec θ, show 2 * φ - θ - φ = -(θ - φ) by ring, cos_neg, sin_neg]
  simp only [map_add, map_neg, map_smul, hμ, hν, hνμ, neg_smul]
  module

end FibredBoundary

end
