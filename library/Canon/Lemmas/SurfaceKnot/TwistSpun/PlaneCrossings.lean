/-
The double points of the plane trefoil.
-/
import Canon.Lemmas.SurfaceKnot.TwistSpun.Curve

/-!
# The double points of the long trefoil seen along its third coordinate

The first two coordinates of the long trefoil cross at six parameters, the `m`-th with the
`(m + 3)`-rd; at each crossing the third coordinates differ and the velocities turn one way.

## Main results

* `SurfaceKnot.TwistSpun.exists_crossingParam`: there are no other double points.
* `SurfaceKnot.TwistSpun.crossingParam_pair`: heights and turns at the three crossings.
-/

noncomputable section

open Real Set

namespace SurfaceKnot.TwistSpun

/-- The six parameters of the double points of the plane trefoil `(cubic, t⁴ - 4t²)`, in
order. -/
def crossingParam : ℕ → ℝ
  | 0 => -(√2 + √6) / 2
  | 1 => -√3
  | 2 => -(√6 - √2) / 2
  | 3 => (√6 - √2) / 2
  | 4 => √3
  | _ => (√2 + √6) / 2

/-- The parameters are in order between `-2` and `2`. -/
theorem crossingParam_order : crossingParam 0 < crossingParam 1 ∧
    crossingParam 1 < crossingParam 2 ∧ crossingParam 2 < crossingParam 3 ∧
    crossingParam 3 < crossingParam 4 ∧ crossingParam 4 < crossingParam 5 ∧
    -2 < crossingParam 0 ∧ crossingParam 5 < 2 := by
  have a : 1.41 < √2 ∧ √2 < 1.42 :=
    ⟨(lt_sqrt (by norm_num)).2 (by norm_num), (sqrt_lt' (by norm_num)).2 (by norm_num)⟩
  have b : 1.73 < √3 ∧ √3 < 1.74 :=
    ⟨(lt_sqrt (by norm_num)).2 (by norm_num), (sqrt_lt' (by norm_num)).2 (by norm_num)⟩
  have c : 2.44 < √6 ∧ √6 < 2.45 :=
    ⟨(lt_sqrt (by norm_num)).2 (by norm_num), (sqrt_lt' (by norm_num)).2 (by norm_num)⟩
  norm_num at a b c
  simp only [crossingParam]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The parameters increase with the index. -/
theorem crossingParam_lt {a b : ℕ} (h : a < b) (hb : b < 6) :
    crossingParam a < crossingParam b := by
  obtain ⟨h0, h1, h2, h3, h4, -, -⟩ := crossingParam_order
  interval_cases b <;> interval_cases a <;> linarith

/-- The parameters have absolute value below `2`. -/
theorem abs_crossingParam_lt {a : ℕ} (ha : a < 6) : |crossingParam a| < 2 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := crossingParam_order
  rw [abs_lt]
  interval_cases a <;> constructor <;> linarith

/-- The double points of the plane trefoil are at the six parameters, `m` with `m + 3`. -/
theorem exists_crossingParam {s t : ℝ} (hne : s ≠ t) (hX : trefoilX s = trefoilX t)
    (hY : trefoilY s = trefoilY t) : ∃ a : ℕ, a < 6 ∧ ∃ b : ℕ, b < 6 ∧
      ((a : ℤ) - b = 3 ∨ (a : ℤ) - b = -3) ∧ s = crossingParam a ∧ t = crossingParam b := by
  obtain ⟨hs, ht, hc⟩ := (eq_or_of_trefoilX_eq hX).resolve_left hne
  have hd : s - t ≠ 0 := sub_ne_zero.2 hne
  have hq : s ^ 2 + s * t + t ^ 2 = 3 := by
    have := cubic_sub s t
    rw [hc, sub_self] at this
    linarith [(mul_eq_zero.1 this.symm).resolve_left hd]
  rw [trefoilY_eq (by linarith), trefoilY_eq (by linarith)] at hY
  have h : (s + t) * (s ^ 2 + t ^ 2 - 4) = 0 :=
    (mul_eq_zero.1 (show (s - t) * ((s + t) * (s ^ 2 + t ^ 2 - 4)) = 0 by
      linear_combination hY)).resolve_left hd
  rcases mul_eq_zero.1 h with h | h
  · obtain rfl : t = -s := by linarith
    have : |s| = √3 := by rw [← sqrt_sq_eq_abs]; congr 1; linarith
    rcases (abs_eq (sqrt_nonneg 3)).1 this with e | e
    · exact ⟨4, by norm_num, 1, by norm_num, by norm_num, e, by simp [crossingParam, e]⟩
    · exact ⟨1, by norm_num, 4, by norm_num, by norm_num, e, by simp [crossingParam, e]⟩
  · have h₁ : |s + t| = √2 := by rw [← sqrt_sq_eq_abs]; congr 1; linarith
    have h₂ : |s - t| = √6 := by rw [← sqrt_sq_eq_abs]; congr 1; linarith
    rcases (abs_eq (sqrt_nonneg _)).1 h₁ with e | e <;>
      rcases (abs_eq (sqrt_nonneg _)).1 h₂ with e' | e'
    · exact ⟨5, by norm_num, 2, by norm_num, by norm_num, by simp [crossingParam]; linarith,
        by simp [crossingParam]; linarith⟩
    · exact ⟨2, by norm_num, 5, by norm_num, by norm_num, by simp [crossingParam]; linarith,
        by simp [crossingParam]; linarith⟩
    · exact ⟨3, by norm_num, 0, by norm_num, by norm_num, by simp [crossingParam]; linarith,
        by simp [crossingParam]; linarith⟩
    · exact ⟨0, by norm_num, 3, by norm_num, by norm_num, by simp [crossingParam]; linarith,
        by simp [crossingParam]; linarith⟩

/-- At a double point with `b` even the third coordinate is smaller at `b`, and the plane
velocities at `a` and `b` turn one way. -/
theorem crossingParam_pair {a b : ℕ} (ha : a < 6) (hb : b < 6)
    (hab : (a : ℤ) - b = 3 ∨ (a : ℤ) - b = -3) (he : Even b) :
    trefoilX (crossingParam a) = trefoilX (crossingParam b) ∧
      trefoilY (crossingParam a) = trefoilY (crossingParam b) ∧
      trefoilZ (crossingParam b) < trefoilZ (crossingParam a) ∧
      0 < deriv trefoilX (crossingParam a) * deriv trefoilY (crossingParam b) -
        deriv trefoilY (crossingParam a) * deriv trefoilX (crossingParam b) := by
  set s := crossingParam a with hs₀
  set t := crossingParam b with ht₀
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h6 : √6 ^ 2 = 6 := sq_sqrt (by norm_num)
  have key : (s + t = 0 ∧ s ^ 2 = 3 ∧ s < t) ∨ (s * t = -1 ∧ s ^ 2 + t ^ 2 = 4 ∧ t < s) := by
    rw [Nat.even_iff] at he
    rcases (show (a = 3 ∧ b = 0) ∨ (a = 5 ∧ b = 2) ∨ (a = 1 ∧ b = 4) by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hs₀, ht₀]
    · refine Or.inr ⟨?_, ?_, crossingParam_lt (by norm_num) ha⟩ <;> simp only [crossingParam] <;>
        linarith [h2, h6]
    · refine Or.inr ⟨?_, ?_, crossingParam_lt (by norm_num) ha⟩ <;> simp only [crossingParam] <;>
        linarith [h2, h6]
    · refine Or.inl ⟨?_, ?_, crossingParam_lt (by norm_num) hb⟩ <;> simp only [crossingParam] <;>
        linarith [h3]
  have hs : |s| < 9 / 4 := (abs_crossingParam_lt ha).trans (by norm_num)
  have ht : |t| < 9 / 4 := (abs_crossingParam_lt hb).trans (by norm_num)
  rw [trefoilX_eq hs.le, trefoilX_eq ht.le, trefoilY_eq hs.le, trefoilY_eq ht.le,
    trefoilZ_eq hs.le, trefoilZ_eq ht.le, (hasDerivAt_trefoilX hs).deriv,
    (hasDerivAt_trefoilX ht).deriv, (hasDerivAt_trefoilY hs).deriv,
    (hasDerivAt_trefoilY ht).deriv, cubic, cubic]
  rcases key with ⟨e, q, hlt⟩ | ⟨p, q, hlt⟩
  · obtain rfl' : t = -s := by linarith
    rw [rfl']
    refine ⟨by linear_combination 2 * s * q, by ring, ?_, ?_⟩
    · nlinarith [show s ^ 5 - 10 * s = -s by linear_combination s * (s ^ 2 + 3) * q]
    · nlinarith [show (3 * s ^ 2 - 3) * (4 * s ^ 3 - 8 * s) = 24 * s by
        linear_combination 12 * s * (s ^ 2) * q]
  · refine ⟨by linear_combination (s - t) * (q + p),
      by linear_combination (s - t) * (s + t) * q, ?_, ?_⟩
    · have : (s ^ 5 - 10 * s) - (t ^ 5 - 10 * t) = s - t := by
        linear_combination (s - t) * ((s ^ 2 + t ^ 2 + 4 + s * t) * q + (4 + 1 - s * t) * p)
      linarith
    · have : (3 * s ^ 2 - 3) * (4 * t ^ 3 - 8 * t) - (4 * s ^ 3 - 8 * s) * (3 * t ^ 2 - 3)
          = 24 * (s - t) := by
        linear_combination 12 * (s - t) * (q - s * t * p)
      linarith

end SurfaceKnot.TwistSpun
