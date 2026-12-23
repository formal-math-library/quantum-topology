import Canon.Lemmas.Skein.SLnCut.VertexRays
import Canon.Lemmas.Skein.SLnCut.VertexShape
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Paths from general position to standard position at a vertex

Rotations make the framing vertical.  Seen from above the velocities then have different angles in
`(-π, π]`, and scaling these angles by a factor going from `1` to `1/8` brings them to standard
position.

## Main definitions

* `Skein.SLnCut.planeRotation i j θ`: the rotation by `θ` in the coordinates `i`, `j`.

## Main results

* `Skein.SLnCut.IsVertexConfig.map`: injective linear maps keep general position.
* `Skein.SLnCut.IsVertexConfig.exists_path_standard`: the path in the horizontal directions.
-/

open scoped Topology
open Set Real

noncomputable section

namespace Skein.SLnCut

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ : Type*} {Y : Set κ}

/-- An injective linear map keeps general position. -/
theorem IsVertexConfig.map {F : X} {v : κ → X} (h : IsVertexConfig Y F v) (L : X →ₗ[ℝ] X)
    (hL : Function.Injective L) : IsVertexConfig Y (L F) fun y => L (v y) := by
  have key : ∀ u : X, LinearIndependent ℝ ![u, F] → LinearIndependent ℝ ![L u, L F] := fun u hu =>
    LinearIndependent.pair_iff.2 fun s t hst => LinearIndependent.pair_iff.1 hu s t
      (hL (by rw [map_add, map_smul, map_smul, hst, map_zero]))
  refine fun y hy => ⟨key _ (h y hy).1, fun z hz hzy θ hθ => ?_⟩
  have := key _ ((h y hy).2 z hz hzy θ hθ)
  rwa [map_sub, map_smul, map_smul] at this

/-- The rotation by `θ` in the coordinates `i` and `j`. -/
def planeRotation (i j : Fin 3) (θ : ℝ) : Coords →ₗ[ℝ] Coords where
  toFun q := WithLp.toLp 2 fun k =>
    if k = i then cos θ * q i - sin θ * q j else if k = j then sin θ * q i + cos θ * q j else q k
  map_add' q r := by
    ext k
    simp only [PiLp.add_apply]
    split_ifs <;> ring
  map_smul' a q := by
    ext k
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- The coordinates of a rotated vector. -/
theorem planeRotation_apply (i j : Fin 3) (θ : ℝ) (q : Coords) (k : Fin 3) :
    planeRotation i j θ q k = if k = i then cos θ * q i - sin θ * q j else
      if k = j then sin θ * q i + cos θ * q j else q k :=
  rfl

/-- The rotation by angle zero is the identity. -/
theorem planeRotation_zero (i j : Fin 3) (q : Coords) : planeRotation i j 0 q = q := by
  ext k
  rw [planeRotation_apply]
  split_ifs with h h' <;> simp [*]

/-- A rotation in two different coordinates is injective. -/
theorem injective_planeRotation {i j : Fin 3} (hij : i ≠ j) (θ : ℝ) :
    Function.Injective (planeRotation i j θ) := by
  refine Function.LeftInverse.injective (g := planeRotation i j (-θ)) fun q => ?_
  ext k
  simp only [planeRotation_apply, hij.symm, if_true, if_false, cos_neg, sin_neg]
  split_ifs with h h'
  · subst h
    linear_combination q k * sin_sq_add_cos_sq θ
  · subst h'
    linear_combination q k * sin_sq_add_cos_sq θ
  · rfl

/-- A rotated vector depends continuously on the angle. -/
theorem continuous_planeRotation (i j : Fin 3) (q : Coords) :
    Continuous fun θ => planeRotation i j θ q := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  split_ifs <;> fun_prop

/-- Turning `(F i, F j)` by minus its argument puts it on the nonnegative first axis. -/
theorem planeRotation_arg {i j : Fin 3} (hij : i ≠ j) (F : Coords) :
    planeRotation i j (-Complex.arg ⟨F i, F j⟩) F j = 0 ∧
      planeRotation i j (-Complex.arg ⟨F i, F j⟩) F i = ‖(⟨F i, F j⟩ : ℂ)‖ := by
  have h1 := Complex.norm_mul_cos_arg (⟨F i, F j⟩ : ℂ)
  have h2 := Complex.norm_mul_sin_arg (⟨F i, F j⟩ : ℂ)
  set α := Complex.arg (⟨F i, F j⟩ : ℂ)
  set m := ‖(⟨F i, F j⟩ : ℂ)‖
  simp only [planeRotation_apply, if_true, hij.symm, if_false, cos_neg, sin_neg]
  change m * cos α = F i at h1
  change m * sin α = F j at h2
  constructor
  · rw [← h1, ← h2]; ring
  · rw [← h1, ← h2]
    linear_combination m * sin_sq_add_cos_sq α

/-- The vector with the horizontal polar coordinates `r`, `θ` and the height `h`. -/
def polarVec (r θ h : ℝ) : Coords :=
  !₂[r * cos θ, r * sin θ, h]

/-- Velocities with different angles are in general position for a vertical framing. -/
theorem isVertexConfig_polarVec {a : ℝ} (ha : a ≠ 0) {r θ h : κ → ℝ} (hr : ∀ y ∈ Y, 0 < r y)
    (hθ : ∀ y ∈ Y, ∀ z ∈ Y, z ≠ y → θ z ≠ θ y ∧ |θ z - θ y| < 2 * π) :
    IsVertexConfig Y (a • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      fun y => polarVec (r y) (θ y) (h y) := by
  have key : ∀ u : Coords, (u 0 ≠ 0 ∨ u 1 ≠ 0) →
      LinearIndependent ℝ ![u, a • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)] := fun u hu =>
    LinearIndependent.pair_iff.2 fun s t hst => by
      have h0 := congrArg (fun q : Coords => q 0) hst
      have h1 := congrArg (fun q : Coords => q 1) hst
      have h2 := congrArg (fun q : Coords => q 2) hst
      simp at h0 h1 h2
      obtain rfl : s = 0 := hu.elim (h0.resolve_right ·) (h1.resolve_right ·)
      exact ⟨rfl, by simpa [ha] using h2⟩
  refine fun y hy => ⟨key _ ?_, fun z hz hzy l hl => key _ ?_⟩
  · by_contra hcon
    push Not at hcon
    simp only [polarVec, Matrix.cons_val_zero, Matrix.cons_val_one] at hcon
    nlinarith [sin_sq_add_cos_sq (θ y), hr y hy, hcon.1, hcon.2, mul_pos (hr y hy) (hr y hy)]
  · by_contra hcon
    push Not at hcon
    obtain ⟨c0, c1⟩ := hcon
    simp only [polarVec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one] at c0 c1
    obtain ⟨hne, hlt⟩ := hθ y hy z hz hzy
    set A := l * r z
    set B := (1 - l) * r y
    have hA : 0 ≤ A := mul_nonneg hl.1 (hr z hz).le
    have hB : 0 ≤ B := mul_nonneg (sub_nonneg.2 hl.2) (hr y hy).le
    have hcos : A * cos (θ z - θ y) = B := by
      rw [cos_sub]
      linear_combination cos (θ y) * c0 + sin (θ y) * c1 + B * sin_sq_add_cos_sq (θ y)
    have hsin : A * sin (θ z - θ y) = 0 := by
      rw [sin_sub]
      linear_combination cos (θ y) * c1 - sin (θ y) * c0
    have hA0 : A ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hcos
      have hB0 : (1 - l) * r y = 0 := hcos.symm
      obtain rfl : l = 0 := (mul_eq_zero.1 h0).resolve_right (hr z hz).ne'
      linarith [(mul_eq_zero.1 hB0).resolve_right (hr y hy).ne']
    have hs : sin (θ z - θ y) = 0 := (mul_eq_zero.1 hsin).resolve_left hA0
    have hc : 0 ≤ cos (θ z - θ y) :=
      nonneg_of_mul_nonneg_right (hcos ▸ hB) (lt_of_le_of_ne hA (Ne.symm hA0))
    rw [abs_lt] at hlt
    have hc1 : cos (θ z - θ y) = 1 := by nlinarith [sin_sq_add_cos_sq (θ z - θ y)]
    exact hne (sub_eq_zero.1 ((cos_eq_one_iff_of_lt_of_lt hlt.1 hlt.2).1 hc1))

/-- **From general to standard position.**  With a vertical framing pointing up, the velocities go
by a continuous path in general position to velocities in standard position. -/
theorem IsVertexConfig.exists_path_standard {a : ℝ} (ha : 0 < a) {v : κ → Coords}
    (h : IsVertexConfig Y (a • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) v) :
    ∃ p : ℝ → κ → Coords, Continuous p ∧ (∀ y ∈ Y, p 0 y = v y) ∧
      (∀ u ∈ Icc (0 : ℝ) 1,
        IsVertexConfig Y (a • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (p u)) ∧
      (∀ y ∈ Y, IsForward (p 1 y)) ∧
      ∀ y ∈ Y, ∀ z ∈ Y, z ≠ y → IsAscending (p 1 y) (p 1 z) := by
  set w : κ → ℂ := fun y => ⟨v y 0, v y 1⟩
  set θ : κ → ℝ := fun y => Complex.arg (w y)
  set m : κ → ℝ := fun y => ‖w y‖
  have hw : ∀ y, m y * cos (θ y) = v y 0 ∧ m y * sin (θ y) = v y 1 := fun y =>
    ⟨Complex.norm_mul_cos_arg (w y), Complex.norm_mul_sin_arg (w y)⟩
  have hm : ∀ y ∈ Y, 0 < m y := fun y hy => norm_pos_iff.2 fun h0 => by
    obtain ⟨h1, h2⟩ : v y 0 = 0 ∧ v y 1 = 0 :=
      ⟨congrArg Complex.re h0, congrArg Complex.im h0⟩
    refine one_ne_zero (LinearIndependent.pair_iff.1 (h y hy).1 1 (-(v y 2 / a)) ?_).1
    ext k
    fin_cases k <;> simp [h1, h2, ha.ne']
  have hne : ∀ y ∈ Y, ∀ z ∈ Y, z ≠ y → θ z ≠ θ y := fun y hy z hz hzy heq => by
    refine h.ne_smul_add hy hz hzy (a := m z / m y)
      (r := (v z 2 - m z / m y * v y 2) / a) (div_pos (hm z hz) (hm y hy)) ?_
    have hmy := (hm y hy).ne'
    obtain ⟨y0, y1⟩ := hw y
    obtain ⟨z0, z1⟩ := hw z
    rw [heq] at z0 z1
    ext k
    fin_cases k <;> simp [ha.ne'] <;> field_simp
    · linear_combination m z * y0 - m y * z0
    · linear_combination m z * y1 - m y * z1
  have hrange : ∀ y z, |θ z - θ y| < 2 * π := fun y z => by
    rw [abs_lt]
    constructor <;> linarith [Complex.neg_pi_lt_arg (w y), Complex.arg_le_pi (w y),
      Complex.neg_pi_lt_arg (w z), Complex.arg_le_pi (w z)]
  refine ⟨fun u y => polarVec ((1 - u) * m y + u) ((1 - 7 / 8 * u) * θ y)
    ((1 - u) * v y 2 + u * (2 * sin (θ y / 8))), ?_, fun y hy => ?_, fun u hu => ?_,
    fun y _ => ?_, fun y hy z hz hzy => ?_⟩
  · refine continuous_pi fun y => (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
    fin_cases k <;> simp <;> fun_prop
  · ext k
    fin_cases k <;> simp [polarVec, (hw y).1, (hw y).2]
  · refine isVertexConfig_polarVec ha.ne' (fun y hy => ?_) fun y hy z hz hzy => ⟨fun heq => ?_, ?_⟩
    · rcases eq_or_lt_of_le hu.1 with h0 | h0
      · rw [← h0]; simpa using hm y hy
      · nlinarith [hm y hy, hu.2]
    · exact hne y hy z hz hzy (mul_left_cancel₀ (by linarith [hu.2]) heq)
    · rw [← mul_sub, abs_mul, abs_of_pos (by linarith [hu.2] : (0 : ℝ) < 1 - 7 / 8 * u)]
      nlinarith [hrange y z, abs_nonneg (θ z - θ y), hu.1, hu.2]
  all_goals simp only [IsForward, IsAscending, planeDet, polarVec, sub_self, zero_mul, zero_add,
    one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, show (1 : ℝ) - 7 / 8 * 1 = 1 / 8 by norm_num]
  · rw [show 1 / 8 * θ y = θ y / 8 by ring]
    have h8 : |θ y / 8| ≤ π / 8 := by
      rw [abs_le]
      constructor <;> linarith [Complex.neg_pi_lt_arg (w y), Complex.arg_le_pi (w y)]
    have hs := (abs_sin_le_abs (x := θ y / 8)).trans h8
    have hc := one_sub_sq_div_two_le_cos (x := θ y / 8)
    have hsq := sq_abs (θ y / 8)
    have hπ := pi_lt_four
    refine ⟨by nlinarith [abs_nonneg (θ y / 8)], ?_⟩
    rw [abs_mul, abs_two]
    nlinarith [abs_nonneg (θ y / 8)]
  · rw [show 1 / 8 * θ y = θ y / 8 by ring, show 1 / 8 * θ z = θ z / 8 by ring]
    have hd : sin (θ z / 8 - θ y / 8) ≠ 0 := by
      have h1 := hrange y z
      rw [abs_lt] at h1
      rw [Ne, sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)]
      intro h0
      exact hne y hy z hz hzy (by linarith)
    rw [sin_sub] at hd
    rw [show ∀ c s c' s' : ℝ, (c * (2 * s') - 2 * s * c' - (c * s' - s * c')) *
      (3 * (c * s' - s * c') - (c * (2 * s') - 2 * s * c')) = (s' * c - c' * s) ^ 2 from
      fun c s c' s' => by ring]
    positivity

end Skein.SLnCut
