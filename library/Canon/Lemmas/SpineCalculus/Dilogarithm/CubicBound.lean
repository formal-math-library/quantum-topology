/-
Bounds on the entries of the cubic matrix quantum dilogarithms at positive points.
-/
import Canon.Lemmas.SpineCalculus.Dilogarithm.ChargeGauge
import Mathlib.Analysis.Complex.Norm

/-!
# Entries of the cubic quantum dilogarithms

For `N = 3` and positive `x, y, z` with `x ³ + y ³ = z ³` the function `h` has the exact modulus
`‖h (z / x)‖² = (1 + u + u²) / 3`, `u = x / z`, so the entries of both matrix dilogarithms have
modulus at most `1` where `γ = α` and at most `v / √3`, `v = y / z`, elsewhere.

## Main results

* `SpineCalculus.Dilogarithm.norm_symDilog_three_le`: the bound for tetrahedra without charge on
  the first two edges, with roots on one real line and numerators `P` with `3 P₀ ≤ -P₂`.
-/

noncomputable section

open Finset QuantumHyperbolic Complex

namespace SpineCalculus.Dilogarithm

/-- A cube root of unity other than `1` has real part `-1/2`. -/
theorem cubeRoot_re_im {ξ : ℂ} (h : ξ ^ 3 = 1) (h1 : ξ ≠ 1) :
    ξ.re = -(1 / 2) ∧ ξ.im ^ 2 = 3 / 4 := by
  have h2 : ξ ^ 2 + ξ + 1 = 0 :=
    (mul_eq_zero.1 (show (ξ - 1) * (ξ ^ 2 + ξ + 1) = 0 by linear_combination h)).resolve_left
      (sub_ne_zero.2 h1)
  have hr := congrArg Complex.re h2
  have hi := congrArg Complex.im h2
  simp [pow_two] at hr hi
  have hi' : ξ.im * (2 * ξ.re + 1) = 0 := by linear_combination hi
  rcases mul_eq_zero.1 hi' with h0 | h0
  · exfalso; rw [h0] at hr; nlinarith [sq_nonneg (2 * ξ.re + 1)]
  · exact ⟨by linarith, by nlinarith⟩

/-- A real multiple of a cube root of unity other than `1` is at the distance `√(1 + r + r²)`
from `1`. -/
theorem norm_one_sub_mul_cubeRoot {ξ : ℂ} (h : ξ ^ 3 = 1) (h1 : ξ ≠ 1) (r : ℝ) :
    ‖1 - (r : ℂ) * ξ‖ = Real.sqrt (1 + r + r ^ 2) := by
  obtain ⟨hre, him⟩ := cubeRoot_re_im h h1
  rw [← Real.sqrt_sq (norm_nonneg (1 - (r : ℂ) * ξ)), Complex.sq_norm]
  congr 1
  simp [Complex.normSq_apply, hre]
  linear_combination r ^ 2 * him

/-- The characters of the two non-zero residues modulo `3`. -/
theorem chi_three_ne_one : chi 3 1 ≠ 1 ∧ chi 3 2 ≠ 1 :=
  have h := chi_isPrimitiveRoot (N := 3)
  ⟨h.ne_one (by norm_num), by
    rw [show (2 : ZMod 3) = ((2 : ℕ) : ZMod 3) from rfl, chi_natCast]
    exact h.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)⟩

/-- The modulus of `g` on the real line for `N = 3`. -/
theorem norm_dilogG_three (r : ℝ) : ‖dilogG 3 (r : ℂ)‖ = Real.sqrt (1 + r + r ^ 2) := by
  have hs : ∀ a : ZMod 3, chi 3 a ≠ 1 →
      ‖1 - (r : ℂ) * ZMod.stdAddChar a‖ = Real.sqrt (1 + r + r ^ 2) := fun a ha =>
    norm_one_sub_mul_cubeRoot (chi_pow_card a) ha r
  rw [dilogG, show Finset.Ico 1 3 = {1, 2} from by decide, Finset.prod_pair (by decide), norm_mul,
    show (((1 : ℕ) : ℂ) / ((3 : ℕ) : ℂ)) = ((1 / 3 : ℝ) : ℂ) by norm_num,
    show (((2 : ℕ) : ℂ) / ((3 : ℕ) : ℂ)) = ((2 / 3 : ℝ) : ℂ) by norm_num,
    Complex.norm_cpow_real, Complex.norm_cpow_real, hs _ (by simpa using chi_three_ne_one.1),
    hs _ (by simpa using chi_three_ne_one.2),
    ← Real.rpow_add' (Real.sqrt_nonneg _) (by norm_num),
    show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num, Real.rpow_one]

/-- The modulus of `h (1 / u)` for `N = 3`. -/
theorem norm_dilogH_three {u : ℝ} (hu : 0 < u) :
    ‖dilogH 3 (((u⁻¹ : ℝ) : ℂ))‖ = Real.sqrt (1 + u + u ^ 2) / Real.sqrt 3 := by
  have h1 : ‖dilogG 3 1‖ = Real.sqrt 3 := by
    have := norm_dilogG_three 1
    norm_num at this
    exact this
  rw [dilogH, norm_div, norm_mul, norm_zpow, norm_dilogG_three, h1, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.2 hu.le)]
  congr 1
  rw [show ((3 / 2 : ℕ) : ℤ) = 1 from rfl, zpow_neg_one, inv_inv,
    show 1 + u⁻¹ + u⁻¹ ^ 2 = (1 + u + u ^ 2) / u ^ 2 by field_simp; ring,
    Real.sqrt_div' _ (sq_nonneg u), Real.sqrt_sq hu.le]
  field_simp

/-- The bound of an entry in the residue `n = γ - α`. -/
def cubicBound (v : ℝ) (n : ZMod 3) : ℝ := if n = 0 then 1 else v / Real.sqrt 3

/-- The modulus bound for both matrix dilogarithms at positive points of the cubic curve. -/
theorem norm_matrixDilog_three_le {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hc : u ^ 3 + v ^ 3 = 1)
    {x y z : ℂ} (hx : x / z = u) (hy : y / z = v) (α β γ δ : ZMod 3) :
    ‖matrixDilog 3 x y z α β γ δ‖ ≤ (if γ + δ = β then cubicBound v (γ - α) else 0) ∧
      ‖matrixDilogInv 3 x y z α β γ δ‖ ≤ (if γ + δ = β then cubicBound v (γ - α) else 0) := by
  unfold matrixDilog matrixDilogInv
  split_ifs with hs
  swap
  · simp
  set s := Real.sqrt (1 + u + u ^ 2) with hs'
  set r := Real.sqrt 3 with hr'
  have hs2 : s ^ 2 = 1 + u + u ^ 2 := Real.sq_sqrt (by positivity)
  have hr : 0 < r := by positivity
  have hr2 : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < s := by positivity
  have hu1 : u < 1 := by
    by_contra h
    nlinarith [pow_pos hv 3, one_le_pow₀ (n := 3) (not_lt.1 h)]
  have hv1 : v < 1 := by
    by_contra h
    nlinarith [pow_pos hu 3, one_le_pow₀ (n := 3) (not_lt.1 h)]
  have hs1 : 1 ≤ s := by nlinarith
  have hcurve : (1 - u) * s ^ 2 = v ^ 3 := by rw [hs2]; linear_combination (-1) * hc
  have hH : ‖dilogH 3 (z / x)‖ = s / r := by
    rw [show z / x = ((u⁻¹ : ℝ) : ℂ) by rw [Complex.ofReal_inv, ← hx, inv_div],
      norm_dilogH_three hu]
  have hB : ‖(∑ k ∈ range 3, (x / z) ^ k) / ((3 : ℕ) : ℂ)‖ = s ^ 2 / r ^ 2 := by
    rw [hx, show (∑ k ∈ range 3, (u : ℂ) ^ k) / ((3 : ℕ) : ℂ) =
        (((1 + u + u ^ 2) / 3 : ℝ) : ℂ) by simp [Finset.sum_range_succ],
      Complex.norm_real, Real.norm_of_nonneg (by positivity), hs2, hr2]
  have hchi : ∀ a : ZMod 3, ‖(ZMod.stdAddChar a : ℂ)‖ = 1 := fun a =>
    Complex.norm_eq_one_of_pow_eq_one (chi_pow_card a) (by norm_num)
  have hξ1 : ‖1 - (u : ℂ) * ZMod.stdAddChar (1 : ZMod 3)‖ = s :=
    norm_one_sub_mul_cubeRoot (chi_pow_card _) chi_three_ne_one.1 u
  have hξ2 : ‖1 - (u : ℂ) * ZMod.stdAddChar (2 : ZMod 3)‖ = s :=
    norm_one_sub_mul_cubeRoot (chi_pow_card _) chi_three_ne_one.2 u
  have hy' : ‖y / z‖ = v := by rw [hy, Complex.norm_real, Real.norm_of_nonneg hv.le]
  have hxz : ∀ a : ZMod 3, x / ZMod.stdAddChar (1 : ZMod 3) / z * ZMod.stdAddChar a =
      (u : ℂ) * ZMod.stdAddChar (a - 1) := fun a => by
    rw [AddChar.map_sub_eq_div, ← hx]; ring
  have h1u : ‖1 - (u : ℂ) * ZMod.stdAddChar (0 : ZMod 3)‖ = 1 - u := by
    rw [AddChar.map_zero_eq_one, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  obtain hn | hn | hn : γ - α = 0 ∨ γ - α = 1 ∨ γ - α = 2 := by
    generalize γ - α = n; revert n; decide
  all_goals simp only [cubicBound, hn, if_pos, if_neg (show (1 : ZMod 3) ≠ 0 by decide),
    if_neg (show (2 : ZMod 3) ≠ 0 by decide)]
  all_goals simp only [omega, norm_mul, norm_div, hchi, hH, hB, mul_one,
    show (0 : ZMod 3).val = 0 from rfl, show (1 : ZMod 3).val = 1 from rfl,
    show (2 : ZMod 3).val = 2 from rfl, show Finset.Icc 1 0 = (∅ : Finset ℕ) from rfl,
    show Finset.Icc 1 1 = ({1} : Finset ℕ) from rfl,
    show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) from rfl, Finset.prod_empty, Finset.prod_singleton,
    Finset.prod_pair (show (1 : ℕ) ≠ 2 by decide), norm_one]
  all_goals try simp only [← hr', hy', hx, hxz, Nat.cast_one, Nat.cast_ofNat, sub_self,
    show (2 : ZMod 3) - 1 = 1 by decide, hξ1, hξ2, h1u, ← norm_div]
  · have : s ^ 2 ≤ 3 := by nlinarith
    have hsr : s ≤ r := by nlinarith
    constructor
    · rw [div_le_one hr]; exact hsr
    · rw [show s ^ 2 / r ^ 2 / (s / r) / 1 = s / r by field_simp, div_le_one hr]; exact hsr
  · constructor
    · rw [show s / r * (v / s) = v / r by field_simp]
    · rw [show s ^ 2 / r ^ 2 / (s / r) / (v / (1 - u)) = ((1 - u) * s ^ 2) / (r * (v * s)) by
          field_simp, hcurve, show v ^ 3 / (r * (v * s)) = v / r * (v / s) by field_simp]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one hs0).2 (hv1.le.trans hs1))
  · constructor
    · rw [show s / r * (v / s * (v / s)) = v / r * (v / s) by field_simp]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one hs0).2 (hv1.le.trans hs1))
    · rw [show s ^ 2 / r ^ 2 / (s / r) / (v / (1 - u) * (v / s)) =
          ((1 - u) * s ^ 2) / (r * v ^ 2) by field_simp, hcurve,
        show v ^ 3 / (r * v ^ 2) = v / r by field_simp]

/-- For `N = 3`, a tetrahedron without charge at `v₀v₁` and `v₁v₂`, whose roots lie on one real
line and whose numerators `P` have the signs `+, +, -` and `3 P₀ ≤ -P₂`, has entries of modulus
at most `1` for `γ = α` and `41/100` otherwise. -/
theorem norm_symDilog_three_le (D : ChargedTetrahedron) (r : D.Roots 3)
    (ε : Fin 3 → rootsOfUnity 3 ℂ) (hc0 : D.edgeCharge 0 = 0) (hc1 : D.edgeCharge 1 = 0) {l : ℂ}
    (hl : l ≠ 0) (hre : ∀ i, (l * r.turn ε i).im = 0) {P : Fin 3 → ℝ}
    (hP : ∀ i, r.turn ε i ^ 3 = (P i : ℂ))
    (h0 : 0 < P 0) (h1 : 0 < P 1) (hv : 3 * P 0 ≤ -P 2) (α β γ δ : ZMod 3) :
    ‖symDilog 3 D r α β γ δ ε‖ ≤
      if γ + δ = β then (if γ = α then 1 else 41 / 100) else 0 := by
  have h2 : P 2 < 0 := by linarith
  have key : ∀ i : Fin 3, ∃ w : ℝ, r.turn ε i / -r.turn ε 2 = (w : ℂ) ∧ w ^ 3 = P i / -P 2 :=
      fun i => by
    set w := (l * r.turn ε i).re / -(l * r.turn ε 2).re
    have hw : r.turn ε i / -r.turn ε 2 = (w : ℂ) := by
      rw [← mul_div_mul_left (r.turn ε i) (-r.turn ε 2) hl, mul_neg]
      simp only [w, Complex.ofReal_div, Complex.ofReal_neg]
      congr 1
      · exact Complex.ext (by simp) (by simp [hre i])
      · congr 1
        exact Complex.ext (by simp) (by simp [hre 2])
    refine ⟨w, hw, Complex.ofReal_inj.1 ?_⟩
    rw [Complex.ofReal_pow, ← hw, div_pow, show (-r.turn ε 2) ^ 3 = -(r.turn ε 2 ^ 3) by ring, hP,
      hP]
    push_cast; ring
  obtain ⟨v, hv', hv3⟩ := key 0
  obtain ⟨u, hu', hu3⟩ := key 1
  have hsum : P 0 + P 1 + P 2 = 0 := by
    have h := turn_pow_sum r ε
    rw [hP, hP, hP] at h
    exact_mod_cast h
  have pos : ∀ {a w : ℝ}, 0 < a → w ^ 3 = a / -P 2 → 0 < w := fun {a w} ha hw => by
    by_contra h
    have : w ^ 3 ≤ 0 := by nlinarith [mul_nonneg (sq_nonneg w) (neg_nonneg.2 (not_lt.1 h))]
    linarith [div_pos ha (neg_pos.2 h2)]
  have hvp := pos h0 hv3
  have hc : u ^ 3 + v ^ 3 = 1 := by
    rw [hu3, hv3, ← add_div, div_eq_one_iff_eq (by linarith)]; linarith
  have hbound : v / Real.sqrt 3 ≤ 41 / 100 := by
    rw [div_le_iff₀ (by positivity)]
    have h3 : (1.732 : ℝ) ≤ Real.sqrt 3 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have h71 : v ≤ 0.71 := le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by norm_num) (by
      rw [hv3, div_le_iff₀ (by linarith)]; nlinarith)
    nlinarith
  obtain ⟨hp, hn⟩ := norm_matrixDilog_three_le (pos h1 hu3) hvp hc hu' hv' α β γ δ
  have hle : (if γ + δ = β then cubicBound v (γ - α) else 0) ≤
      if γ + δ = β then (if γ = α then 1 else 41 / 100) else 0 := by
    simp only [cubicBound, sub_eq_zero]
    split_ifs <;> first | exact le_refl _ | exact hbound
  refine le_trans ?_ hle
  simp only [symDilog, hc0, hc1, Int.cast_zero, mul_zero, zero_mul, neg_zero, zpow_zero, one_pow,
    mul_one, one_mul, AddChar.map_zero_eq_one, sub_zero, add_zero]
  split_ifs with hI hs
  exacts [hp.trans_eq (if_pos hs), hp.trans_eq (if_neg hs), hn.trans_eq (if_pos ‹_›),
    hn.trans_eq (if_neg ‹_›)]

end SpineCalculus.Dilogarithm

end
