import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Ray

/-!
# The sides and the diagonals of a polygon in the unit disc

The vertices of the polygon with `n` vertices in the closed unit disc are the `n`-th roots of
unity `ζ ^ k`. Its sides are the arcs of the unit circle between neighbouring vertices, and its
diagonals from the vertex `1` are straight segments. Two of these paths meet at vertices only,
which they leave along different rays.
-/

noncomputable section

open Set Complex
open scoped Real ContDiff

namespace Skein.PolygonArcs

variable {n : ℕ}

/-- The side number `k` of the polygon, from the vertex `ζ ^ k` to the vertex `ζ ^ (k + 1)`
along the unit circle. -/
def sidePath (n k : ℕ) (t : ℝ) : ℂ := exp ((2 * π / n * (k + t) : ℝ) * I)

/-- The diagonal from the vertex `1` to the vertex `ζ ^ k`. -/
def diagonalPath (n k : ℕ) (t : ℝ) : ℂ := 1 + t * (sidePath n k 0 - 1)

theorem norm_sidePath (n k : ℕ) (t : ℝ) : ‖sidePath n k t‖ = 1 := norm_exp_ofReal_mul_I _

theorem sidePath_ne_zero (n k : ℕ) (t : ℝ) : sidePath n k t ≠ 0 := exp_ne_zero _

theorem contDiff_sidePath (n k : ℕ) : ContDiff ℝ ∞ (sidePath n k) := by
  exact ((ofRealCLM.contDiff.comp (contDiff_const.mul
    (contDiff_const.add contDiff_id))).mul contDiff_const).cexp

theorem deriv_sidePath (n k : ℕ) (t : ℝ) :
    deriv (sidePath n k) t = sidePath n k t * ((2 * π / n : ℝ) * I) := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * π / n * (k + t)) (2 * π / n) t := by
    simpa using ((hasDerivAt_id t).const_add (k : ℝ)).const_mul (2 * π / n)
  exact ((h1.ofReal_comp.mul_const I).cexp).deriv

theorem sidePath_pow (hn : n ≠ 0) (k : ℕ) (t : ℝ) :
    sidePath n k t ^ n = exp ((2 * π * t : ℝ) * I) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [sidePath, ← exp_nat_mul, exp_eq_exp_iff_exists_int]
  refine ⟨k, ?_⟩
  push_cast
  field_simp
  ring

theorem sidePath_eq_iff (hn : n ≠ 0) {k l : ℕ} {t u : ℝ} :
    sidePath n k t = sidePath n l u ↔ ∃ m : ℤ, k + t = l + u + m * n := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hπ := Real.pi_ne_zero
  rw [sidePath, sidePath, exp_eq_exp_iff_exists_int]
  refine exists_congr fun m => ?_
  have e : ((2 * π / n * (l + u) : ℝ) : ℂ) * I + m * (2 * π * I) =
      ((2 * π / n * (l + u) + m * (2 * π) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [e, mul_left_inj' I_ne_zero, ofReal_inj]
  constructor
  · intro h
    field_simp at h
    linarith
  · intro h
    rw [h]
    field_simp

/-- Two different sides meet at common vertices only. -/
theorem ends_of_sidePath_eq {k l : ℕ} (hk : k < n) (hl : l < n) (hkl : k ≠ l) {t u : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) (h : sidePath n k t = sidePath n l u) :
    (t = 0 ∧ u = 1) ∨ (t = 1 ∧ u = 0) := by
  obtain ⟨m, hm⟩ := (sidePath_eq_iff (by omega)).1 h
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = k - l - m * n := ⟨_, rfl⟩
  have hd' : (d : ℝ) = u - t := by rw [hd]; push_cast; linarith
  have h1 : d ≤ 1 := by exact_mod_cast (show (d : ℝ) ≤ 1 by linarith [hu.2, ht.1])
  have h2 : -1 ≤ d := by exact_mod_cast (show (-1 : ℝ) ≤ d by linarith [hu.1, ht.2])
  have h3 : d ≠ 0 := by
    rintro rfl
    have hm1 : m < 1 := by
      by_contra hm1
      nlinarith [show (n : ℤ) ≤ m * n by nlinarith [show (0 : ℤ) ≤ n by positivity]]
    have hm2 : -1 < m := by
      by_contra hm2
      nlinarith [show m * n ≤ -(n : ℤ) by nlinarith [show (0 : ℤ) ≤ n by positivity]]
    obtain rfl : m = 0 := by omega
    omega
  have h4 : d = 1 ∨ d = -1 := by omega
  rcases h4 with rfl | rfl
  · left
    push_cast at hd'
    constructor <;> linarith [hu.2, ht.1]
  · right
    push_cast at hd'
    constructor <;> linarith [hu.1, ht.2]

/-- A side does not meet itself. -/
theorem injOn_sidePath (hn : 2 ≤ n) (k : ℕ) : InjOn (sidePath n k) (Icc 0 1) := by
  intro t ht u hu h
  obtain ⟨m, hm⟩ := (sidePath_eq_iff (by omega)).1 h
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm1 : m < 1 := by
    by_contra hm1
    have : (1 : ℝ) ≤ m := by exact_mod_cast not_lt.1 hm1
    nlinarith [ht.2, hu.1]
  have hm2 : -1 < m := by
    by_contra hm2
    have : (m : ℝ) ≤ -1 := by exact_mod_cast not_lt.1 hm2
    nlinarith [ht.1, hu.2]
  obtain rfl : m = 0 := by omega
  push_cast at hm
  linarith

/-- The vertices `ζ ^ k` with `k < n` are different. -/
theorem sidePath_zero_ne {k l : ℕ} (hk : k < n) (hl : l < n) (hkl : k ≠ l) :
    sidePath n k 0 ≠ sidePath n l 0 := fun h => by
  rcases ends_of_sidePath_eq hk hl hkl (left_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one) h
    with h | h
  · exact zero_ne_one h.2
  · exact zero_ne_one h.1

theorem sidePath_zero_zero (n : ℕ) : sidePath n 0 0 = 1 := by simp [sidePath]

theorem contDiff_diagonalPath (n k : ℕ) : ContDiff ℝ ∞ (diagonalPath n k) :=
  contDiff_const.add (ofRealCLM.contDiff.mul contDiff_const)

theorem deriv_diagonalPath (n k : ℕ) (t : ℝ) :
    deriv (diagonalPath n k) t = sidePath n k 0 - 1 := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) ((1 : ℝ) : ℂ) t := (hasDerivAt_id t).ofReal_comp
  exact ((h.mul_const (sidePath n k 0 - 1)).const_add 1).deriv.trans (by simp)

theorem diagonalPath_zero (n k : ℕ) : diagonalPath n k 0 = 1 := by simp [diagonalPath]

theorem diagonalPath_one (n k : ℕ) : diagonalPath n k 1 = sidePath n k 0 := by
  simp [diagonalPath]

/-- The inner points of a diagonal are inner points of the disc. -/
theorem norm_diagonalPath_lt {k : ℕ} (hk : k < n) (hk0 : k ≠ 0) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ‖diagonalPath n k t‖ < 1 := by
  have hne : (1 : ℂ) ≠ sidePath n k 0 := by
    rw [← sidePath_zero_zero n]
    exact sidePath_zero_ne (by omega) hk (Ne.symm hk0)
  have h := norm_combo_lt_of_ne (x := (1 : ℂ)) (y := sidePath n k 0) (r := 1) (by simp)
    (norm_sidePath n k 0).le hne (sub_pos.2 ht.2) ht.1 (by ring)
  refine lt_of_eq_of_lt (congrArg norm ?_) h
  simp only [diagonalPath, real_smul]
  push_cast
  ring

theorem deriv_sidePath_ne_zero (hn : n ≠ 0) (k : ℕ) (t : ℝ) : deriv (sidePath n k) t ≠ 0 := by
  rw [deriv_sidePath]
  exact mul_ne_zero (sidePath_ne_zero n k t) (mul_ne_zero (ofReal_ne_zero.2
    (div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Nat.cast_ne_zero.2 hn))) I_ne_zero)

/-- The vertices on a side are its two ends. -/
theorem sidePath_pow_eq_one_iff (hn : n ≠ 0) (k : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    sidePath n k t ^ n = 1 ↔ t = 0 ∨ t = 1 := by
  rw [sidePath_pow hn]
  constructor
  · intro h
    obtain ⟨m, hm⟩ := exp_eq_one_iff.1 h
    have hm' : t = m := by
      have h2 := congrArg im hm
      simp at h2
      have : 2 * π * (t - m) = 0 := by linarith
      linarith [(mul_eq_zero.1 this).resolve_left (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
    have h0 : (0 : ℤ) ≤ m := by exact_mod_cast hm' ▸ ht.1
    have h1 : m ≤ (1 : ℤ) := by exact_mod_cast hm' ▸ ht.2
    have h3 : m = 0 ∨ m = 1 := by omega
    rcases h3 with rfl | rfl
    · exact Or.inl (by simpa using hm')
    · exact Or.inr (by simpa using hm')
  · rintro (rfl | rfl)
    · simp
    · rw [exp_eq_one_iff]
      exact ⟨1, by push_cast; ring⟩

theorem sidePath_zero_ne_one {k : ℕ} (hk : k < n) (hk0 : k ≠ 0) : sidePath n k 0 ≠ 1 := by
  rw [← sidePath_zero_zero n]
  exact sidePath_zero_ne hk (by omega) hk0

/-- A diagonal does not meet itself. -/
theorem diagonalPath_injective {k : ℕ} (hk : k < n) (hk0 : k ≠ 0) :
    Function.Injective (diagonalPath n k) := fun _ _ h =>
  ofReal_injective (mul_right_cancel₀ (sub_ne_zero.2 (sidePath_zero_ne_one hk hk0))
    (add_left_cancel h))

theorem norm_diagonalPath_le {k : ℕ} (hk : k < n) (hk0 : k ≠ 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖diagonalPath n k t‖ ≤ 1 := by
  rcases eq_or_ne t 0 with rfl | h0
  · rw [diagonalPath_zero, norm_one]
  rcases eq_or_ne t 1 with rfl | h1
  · rw [diagonalPath_one, norm_sidePath]
  exact (norm_diagonalPath_lt hk hk0 ⟨lt_of_le_of_ne ht.1 h0.symm, lt_of_le_of_ne ht.2 h1⟩).le

/-- The vertices on a diagonal are its two ends. -/
theorem diagonalPath_pow_eq_one_iff {k : ℕ} (hk : k < n) (hk0 : k ≠ 0) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : diagonalPath n k t ^ n = 1 ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro h
    by_contra hne
    rw [not_or] at hne
    exact (norm_diagonalPath_lt hk hk0 ⟨lt_of_le_of_ne ht.1 (Ne.symm hne.1),
      lt_of_le_of_ne ht.2 hne.2⟩).ne (norm_eq_one_of_pow_eq_one h (by omega))
  · rintro (rfl | rfl)
    · rw [diagonalPath_zero, one_pow]
    · rw [diagonalPath_one, sidePath_pow_eq_one_iff (by omega) k (left_mem_Icc.2 zero_le_one)]
      exact Or.inl rfl

/-- A ray from the point `1` meets the unit circle in at most one other point. -/
theorem eq_of_ray {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : (r : ℂ) * (a - 1) = s * (b - 1)) : a = b := by
  have ha' : a.re ^ 2 + a.im ^ 2 = 1 := by
    have := Complex.sq_norm a
    rw [ha, normSq_apply] at this
    linarith
  have hb' : b.re ^ 2 + b.im ^ 2 = 1 := by
    have := Complex.sq_norm b
    rw [hb, normSq_apply] at this
    linarith
  have h1 := congrArg re h
  have h2 := congrArg im h
  simp at h1 h2
  have h3 : r ^ 2 * (a.re - 1) = s ^ 2 * (b.re - 1) := by
    have e1 : (r * (a.re - 1)) ^ 2 + (r * a.im) ^ 2 = -2 * (r ^ 2 * (a.re - 1)) := by
      linear_combination r ^ 2 * ha'
    have e2 : (s * (b.re - 1)) ^ 2 + (s * b.im) ^ 2 = -2 * (s ^ 2 * (b.re - 1)) := by
      linear_combination s ^ 2 * hb'
    rw [h1, h2, e2] at e1
    linarith
  have h4 : s * (r - s) * (b.re - 1) = 0 := by linear_combination h3 - r * h1
  rcases mul_eq_zero.1 h4 with h5 | h5
  · obtain rfl : r = s := by
      rcases mul_eq_zero.1 h5 with h6 | h6
      · exact absurd h6 hs.ne'
      · linarith
    refine Complex.ext ?_ (mul_left_cancel₀ hr.ne' h2)
    have := mul_left_cancel₀ hr.ne' h1
    linarith
  · have h6 : b.im = 0 := by nlinarith
    rw [h5, mul_zero] at h1
    rw [h6, mul_zero] at h2
    refine Complex.ext ?_ ?_
    · have := (mul_eq_zero.1 h1).resolve_left hr.ne'
      linarith
    · rw [(mul_eq_zero.1 h2).resolve_left hr.ne', h6]

/-- At a point `p` of the unit circle the ray towards another point `q` of the circle is not
tangent to the circle. -/
theorem not_sameRay_chord_tangent {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hqp : q ≠ p) {c : ℝ}
    (hc : c ≠ 0) : ¬SameRay ℝ (q - p) (p * (c * I)) := by
  intro h
  have hp0 : p ≠ 0 := norm_ne_zero_iff.1 (by rw [hp]; exact one_ne_zero)
  obtain ⟨r, s, hr, hs, e⟩ := h.exists_pos (sub_ne_zero.2 hqp)
    (mul_ne_zero hp0 (mul_ne_zero (ofReal_ne_zero.2 hc) I_ne_zero))
  have hp' : p.re ^ 2 + p.im ^ 2 = 1 := by
    have := Complex.sq_norm p
    rw [hp, normSq_apply] at this
    linarith
  have hq' : q.re ^ 2 + q.im ^ 2 = 1 := by
    have := Complex.sq_norm q
    rw [hq, normSq_apply] at this
    linarith
  have h1 := congrArg re e
  have h2 := congrArg im e
  simp at h1 h2
  have h3 : r * (p.re * (q.re - p.re) + p.im * (q.im - p.im)) = 0 := by
    linear_combination p.re * h1 + p.im * h2
  have h4 := (mul_eq_zero.1 h3).resolve_left hr.ne'
  have h5 : (q.re - p.re) ^ 2 + (q.im - p.im) ^ 2 = 0 := by linear_combination hq' - hp' - 2 * h4
  refine hqp (Complex.ext ?_ ?_)
  · nlinarith [sq_nonneg (q.re - p.re), sq_nonneg (q.im - p.im)]
  · nlinarith [sq_nonneg (q.re - p.re), sq_nonneg (q.im - p.im)]

/-- The vector along which a path leaves its point of parameter `t`: its velocity, reversed at
the final end. -/
def leave (γ : ℝ → ℂ) (t : ℝ) : ℂ := if t = 1 then -deriv γ t else deriv γ t

/-- Two different sides leave a common vertex along opposite rays. -/
theorem not_sameRay_sidePath {k l : ℕ} (hk : k < n) (hl : l < n) (hkl : k ≠ l) {t u : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) (h : sidePath n k t = sidePath n l u) :
    ¬SameRay ℝ (leave (sidePath n k) t) (leave (sidePath n l) u) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hne : sidePath n l u * ((2 * π / n : ℝ) * I) ≠ 0 :=
    mul_ne_zero (sidePath_ne_zero n l u) (mul_ne_zero (ofReal_ne_zero.2
      (div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hn)) I_ne_zero)
  intro hs
  rw [leave, leave, deriv_sidePath, deriv_sidePath, h] at hs
  rcases ends_of_sidePath_eq hk hl hkl ht hu h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [if_neg zero_ne_one, if_pos rfl] at hs
    exact hne (eq_zero_of_sameRay_self_neg hs)
  · rw [if_pos rfl, if_neg zero_ne_one] at hs
    exact hne (eq_zero_of_sameRay_self_neg hs.symm)

/-- A diagonal and a side meet at vertices only, which they leave along different rays. -/
theorem not_sameRay_diagonalPath_sidePath {k l : ℕ} (hk : k < n) (hk0 : k ≠ 0) {t u : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (h : diagonalPath n k t = sidePath n l u) :
    (t = 0 ∨ t = 1) ∧ ¬SameRay ℝ (leave (diagonalPath n k) t) (leave (sidePath n l) u) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hc : 2 * π / n ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hn
  have hends : t = 0 ∨ t = 1 := by
    by_contra hne
    rw [not_or] at hne
    refine (norm_diagonalPath_lt hk hk0 ⟨lt_of_le_of_ne ht.1 (Ne.symm hne.1),
      lt_of_le_of_ne ht.2 hne.2⟩).ne ?_
    rw [h, norm_sidePath]
  have hne : sidePath n k 0 ≠ 1 := by
    rw [← sidePath_zero_zero n]
    exact sidePath_zero_ne hk (by omega) hk0
  have key : ∀ {p q : ℂ}, ‖p‖ = 1 → ‖q‖ = 1 → q ≠ p →
      ¬SameRay ℝ (q - p)
        (if u = 1 then -(p * ((2 * π / n : ℝ) * I)) else p * ((2 * π / n : ℝ) * I)) := by
    intro p q hp hq hqp
    split_ifs
    · have e : -(p * ((2 * π / n : ℝ) * I)) = p * ((-(2 * π / n) : ℝ) * I) := by push_cast; ring
      rw [e]
      exact not_sameRay_chord_tangent hp hq hqp (neg_ne_zero.2 hc)
    · exact not_sameRay_chord_tangent hp hq hqp hc
  refine ⟨hends, ?_⟩
  rw [leave, leave, deriv_diagonalPath, deriv_sidePath, ← h]
  rcases hends with rfl | rfl
  · rw [if_neg zero_ne_one, diagonalPath_zero]
    exact key norm_one (norm_sidePath n k 0) hne
  · rw [if_pos rfl, diagonalPath_one, neg_sub]
    exact key (norm_sidePath n k 0) norm_one hne.symm

/-- Two different diagonals meet at the vertex `1` only, which they leave along different
rays. -/
theorem not_sameRay_diagonalPath {k l : ℕ} (hk : k < n) (hl : l < n) (hk0 : k ≠ 0) (hl0 : l ≠ 0)
    (hkl : k ≠ l) {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (h : diagonalPath n k t = diagonalPath n l u) :
    t = 0 ∧ ¬SameRay ℝ (leave (diagonalPath n k) t) (leave (diagonalPath n l) u) := by
  have hne : ∀ {k : ℕ}, k < n → k ≠ 0 → sidePath n k 0 - 1 ≠ 0 := fun hk hk0 => by
    rw [sub_ne_zero, ← sidePath_zero_zero n]
    exact sidePath_zero_ne hk (by omega) hk0
  have hray : ∀ {r s : ℝ}, 0 < r → 0 < s →
      (r : ℂ) * (sidePath n k 0 - 1) ≠ s * (sidePath n l 0 - 1) := fun hr hs e =>
    sidePath_zero_ne hk hl hkl (eq_of_ray (norm_sidePath n k 0) (norm_sidePath n l 0) hr hs e)
  have h' : (t : ℂ) * (sidePath n k 0 - 1) = u * (sidePath n l 0 - 1) := add_left_cancel h
  obtain ⟨rfl, rfl⟩ : t = 0 ∧ u = 0 := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [ofReal_zero, zero_mul] at h'
      exact ⟨rfl, ofReal_eq_zero.1 ((mul_eq_zero.1 h'.symm).resolve_right (hne hl hl0))⟩
    · rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · rw [ofReal_zero, zero_mul] at h'
        exact ⟨ofReal_eq_zero.1 ((mul_eq_zero.1 h').resolve_right (hne hk hk0)), rfl⟩
      · exact absurd h' (hray ht0 hu0)
  refine ⟨rfl, fun hs => ?_⟩
  rw [leave, leave, if_neg zero_ne_one, if_neg zero_ne_one, deriv_diagonalPath,
    deriv_diagonalPath] at hs
  obtain ⟨r, s, hr, hs', e⟩ := hs.exists_pos (hne hk hk0) (hne hl hl0)
  exact hray hr hs' (by simpa only [real_smul] using e)

end Skein.PolygonArcs

end
