import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.Round
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Sort

/-!
# Signs that switch along a circle

On a circle of length one, `p` short intervals separate the parameters at which a sign is wanted
negative from the rest. A function that is positive apart from non-degenerate double zeros at the
`2 p` end points has then a smooth square root with that sign, with simple zeros at the switches.

## Main definitions

* `SwitchPattern p`: the intervals;
* `SwitchPattern.switch`: their end points in increasing order;
* `SwitchPattern.signedRoot`: the square root with that sign.

## Main results

* `exists_switchPattern`;
* `SwitchPattern.contDiff_signedRoot`, `SwitchPattern.deriv_signedRoot_ne_zero`.
-/

noncomputable section

open Set Function Filter Topology
open scoped ContDiff

namespace Canon

/-- The centres of `p` short intervals a period, in increasing order, and their half width. -/
structure SwitchPattern (p : ℕ) where
  /-- The centres. -/
  centre : ℤ → ℝ
  /-- The half width. -/
  width : ℝ
  width_pos : 0 < width
  centre_add : ∀ n, centre (n + p) = centre n + 1
  spread : ∀ n, centre n + 4 * width < centre (n + 1)

namespace SwitchPattern

variable {p : ℕ} (S : SwitchPattern p)

/-- The centres increase. -/
theorem strictMono_centre : StrictMono S.centre :=
  strictMono_int_of_lt_succ fun n => by linarith [S.spread n, S.width_pos]

/-- The centres of a later period. -/
theorem centre_add_mul (n k : ℤ) : S.centre (n + k * p) = S.centre n + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih => rw [add_mul, one_mul, ← add_assoc, S.centre_add, ih]; push_cast; ring
  | pred m ih =>
    have h := S.centre_add (n + (-(m : ℤ) - 1) * p)
    rw [show n + (-(m : ℤ) - 1) * p + p = n + -(m : ℤ) * p by ring, ih] at h
    push_cast at h ⊢
    linarith

/-- Two centres are apart. -/
theorem four_mul_width_lt {n k : ℤ} (h : n < k) : 4 * S.width < S.centre k - S.centre n := by
  linarith [S.spread n, S.strictMono_centre.monotone (show n + 1 ≤ k by omega)]

/-- A parameter is close to one centre at most. -/
theorem eq_of_abs_le {n k : ℤ} {t : ℝ} (hn : |t - S.centre n| ≤ 2 * S.width)
    (hk : |t - S.centre k| ≤ 2 * S.width) : n = k := by
  rw [abs_le] at hn hk
  rcases lt_trichotomy n k with h | h | h
  · linarith [S.four_mul_width_lt h]
  · exact h
  · linarith [S.four_mul_width_lt h]

/-- The parameters inside the intervals. -/
def IsNegative (t : ℝ) : Prop := ∃ n, |t - S.centre n| < S.width

/-- The end points of the intervals. -/
def IsSwitch (t : ℝ) : Prop := ∃ n, |t - S.centre n| = S.width

/-- No end point is inside. -/
theorem IsNegative.not_isSwitch {t : ℝ} (h : S.IsNegative t) : ¬S.IsSwitch t := by
  rintro ⟨k, hk⟩
  obtain ⟨n, hn⟩ := h
  obtain rfl := S.eq_of_abs_le (by linarith [S.width_pos] : |t - S.centre n| ≤ 2 * S.width)
    (by linarith [S.width_pos] : |t - S.centre k| ≤ 2 * S.width)
  linarith

/-- Being inside has period one. -/
theorem isNegative_add_int (t : ℝ) (m : ℤ) : S.IsNegative (t + m) ↔ S.IsNegative t := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n + -m * p, ?_⟩
    rw [S.centre_add_mul]
    push_cast
    rwa [show t - (S.centre n + -(m : ℝ)) = t + m - S.centre n by ring]
  · rintro ⟨n, hn⟩
    refine ⟨n + m * p, ?_⟩
    rwa [S.centre_add_mul, show t + m - (S.centre n + m) = t - S.centre n by ring]

/-- Being an end point has period one. -/
theorem isSwitch_add_int (t : ℝ) (m : ℤ) : S.IsSwitch (t + m) ↔ S.IsSwitch t := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n + -m * p, ?_⟩
    rw [S.centre_add_mul]
    push_cast
    rwa [show t - (S.centre n + -(m : ℝ)) = t + m - S.centre n by ring]
  · rintro ⟨n, hn⟩
    refine ⟨n + m * p, ?_⟩
    rwa [S.centre_add_mul, show t + m - (S.centre n + m) = t - S.centre n by ring]

/-- The end points in increasing order: at even places an interval ends, at odd places one
begins. -/
def switch (j : ℕ) : ℝ :=
  if Even j then S.centre (j / 2 : ℕ) + S.width else S.centre (j / 2 + 1 : ℕ) - S.width

/-- The end of an interval. -/
theorem switch_two_mul (k : ℕ) : S.switch (2 * k) = S.centre k + S.width := by
  simp [switch]

/-- The beginning of an interval. -/
theorem switch_two_mul_add_one (k : ℕ) : S.switch (2 * k + 1) = S.centre (k + 1) - S.width := by
  simp [switch, Nat.mul_add_div]

/-- The end points increase. -/
theorem strictMono_switch : StrictMono S.switch := strictMono_nat_of_lt_succ fun j => by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
  · rw [switch_two_mul, switch_two_mul_add_one]
    linarith [S.spread k, S.width_pos]
  · rw [switch_two_mul_add_one, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, switch_two_mul]
    push_cast
    linarith [S.width_pos]

/-- A period holds `2 p` end points. -/
theorem switch_two_mul_self : S.switch (2 * p) = S.switch 0 + 1 := by
  have h := S.centre_add 0
  rw [zero_add] at h
  rw [switch_two_mul, h, show (0 : ℕ) = 2 * 0 from rfl, switch_two_mul]
  push_cast
  ring

/-- The listed points are end points. -/
theorem isSwitch_switch (j : ℕ) : S.IsSwitch (S.switch j) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
  · exact ⟨k, by rw [switch_two_mul]; simp [abs_of_pos S.width_pos]⟩
  · exact ⟨k + 1, by rw [switch_two_mul_add_one]; simp [abs_of_pos S.width_pos]⟩

/-- The end points are the translates of the listed ones. -/
theorem isSwitch_iff (hp : 0 < p) (t : ℝ) :
    S.IsSwitch t ↔ ∃ j : Fin (2 * p), ∃ m : ℤ, t = S.switch j + m := by
  refine ⟨fun ⟨n, hn⟩ => ?_, fun ⟨j, m, h⟩ => h ▸ (S.isSwitch_add_int _ m).2 (S.isSwitch_switch j)⟩
  rcases abs_eq S.width_pos.le |>.1 hn with h | h
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = n % p :=
      ⟨(n % p).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))⟩
    have hlt : n % p < p := Int.emod_lt_of_pos _ (by omega)
    refine ⟨⟨2 * k, by omega⟩, n / p, ?_⟩
    have e := S.centre_add_mul (n % p) (n / p)
    rw [Int.emod_add_ediv_mul] at e
    rw [show ((⟨2 * k, by omega⟩ : Fin (2 * p)) : ℕ) = 2 * k from rfl, switch_two_mul, hk]
    linarith
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = (n - 1) % p :=
      ⟨((n - 1) % p).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))⟩
    have hlt : (n - 1) % p < p := Int.emod_lt_of_pos _ (by omega)
    refine ⟨⟨2 * k + 1, by omega⟩, (n - 1) / p, ?_⟩
    have e := S.centre_add_mul ((n - 1) % p + 1) ((n - 1) / p)
    rw [add_right_comm, Int.emod_add_ediv_mul, sub_add_cancel] at e
    rw [show ((⟨2 * k + 1, by omega⟩ : Fin (2 * p)) : ℕ) = 2 * k + 1 from rfl,
      switch_two_mul_add_one, hk]
    linarith

/-- After an even end point the sign is positive. -/
theorem not_isNegative_of_even {j : ℕ} (hj : Even j) {t : ℝ} (h₀ : S.switch j < t)
    (h₁ : t < S.switch (j + 1)) : ¬S.IsNegative t := by
  obtain ⟨k, rfl⟩ := even_iff_two_dvd.1 hj
  rw [switch_two_mul] at h₀
  rw [switch_two_mul_add_one] at h₁
  rintro ⟨n, hn⟩
  rw [abs_lt] at hn
  rcases le_or_gt n k with h | h
  · linarith [S.strictMono_centre.monotone h]
  · linarith [S.strictMono_centre.monotone (show (k : ℤ) + 1 ≤ n from h)]

/-- After an odd end point the sign is negative. -/
theorem isNegative_of_odd {j : ℕ} (hj : Odd j) {t : ℝ} (h₀ : S.switch j < t)
    (h₁ : t < S.switch (j + 1)) : S.IsNegative t := by
  obtain ⟨k, rfl⟩ := hj
  rw [switch_two_mul_add_one] at h₀
  rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, switch_two_mul] at h₁
  push_cast at h₁
  exact ⟨k + 1, abs_lt.2 ⟨by linarith, by linarith⟩⟩

open scoped Classical in
/-- The square root with the sign of the pattern. -/
def signedRoot (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if S.IsNegative t then -√(2 * f t) else √(2 * f t)

section signedRoot

variable {f : ℝ → ℝ}

/-- Twice the function is the square. -/
theorem signedRoot_sq (h0 : ∀ t, 0 ≤ f t) (t : ℝ) : S.signedRoot f t ^ 2 = 2 * f t := by
  rw [signedRoot]
  split_ifs <;> simp [mul_pow, Real.sq_sqrt, h0 t]

/-- The root has period one. -/
theorem periodic_signedRoot (hf : Periodic f 1) : Periodic (S.signedRoot f) 1 := fun t => by
  have h := S.isNegative_add_int t 1
  rw [Int.cast_one] at h
  rw [signedRoot, signedRoot, hf t]
  by_cases hn : S.IsNegative t <;> simp [hn, h]

/-- The root vanishes with the function. -/
theorem signedRoot_eq_zero_iff (h0 : ∀ t, 0 ≤ f t) (t : ℝ) :
    S.signedRoot f t = 0 ↔ f t = 0 := by
  rw [← sq_eq_zero_iff, S.signedRoot_sq h0]
  simp

/-- Outside the intervals the root is positive. -/
theorem signedRoot_pos {t : ℝ} (hn : ¬S.IsNegative t) (ht : 0 < f t) :
    0 < S.signedRoot f t := by
  rw [signedRoot, if_neg hn]
  positivity

/-- Inside the intervals the root is negative. -/
theorem signedRoot_neg {t : ℝ} (hn : S.IsNegative t) (ht : 0 < f t) :
    S.signedRoot f t < 0 := by
  rw [signedRoot, if_pos hn, neg_lt_zero]
  positivity

/-- Near an end point the root is the distance with a sign times a smooth positive function. -/
theorem eventuallyEq_signedRoot {b : ℝ} {n : ℤ} {ψ : ℝ → ℝ} {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hb : b = S.centre n + ε * S.width) (hψ : f =ᶠ[𝓝 b] fun t => (t - b) ^ 2 * ψ t) :
    S.signedRoot f =ᶠ[𝓝 b] fun t => ε * (t - b) * √(2 * ψ t) := by
  filter_upwards [hψ, Ioo_mem_nhds (sub_lt_self b S.width_pos) (lt_add_of_pos_right b S.width_pos)]
    with t ht hI
  have hroot : √(2 * f t) = |t - b| * √(2 * ψ t) := by
    rw [ht, show 2 * ((t - b) ^ 2 * ψ t) = (t - b) ^ 2 * (2 * ψ t) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have hiff : S.IsNegative t ↔ ε * (t - b) < 0 := by
    constructor
    · rintro ⟨k, hk⟩
      have hw := S.width_pos
      have h2 : |t - S.centre n| ≤ 2 * S.width := by
        rw [abs_le]
        rcases hε with rfl | rfl <;> constructor <;> linarith [hI.1, hI.2]
      obtain rfl := S.eq_of_abs_le (by linarith : |t - S.centre k| ≤ 2 * S.width) h2
      rw [abs_lt] at hk
      rcases hε with rfl | rfl <;> linarith
    · intro h
      refine ⟨n, abs_lt.2 ?_⟩
      rcases hε with rfl | rfl <;> constructor <;> linarith [hI.1, hI.2]
  rw [signedRoot]
  split_ifs with h
  · have := hiff.1 h
    rw [hroot]
    rcases hε with rfl | rfl
    · rw [abs_of_neg (by linarith)]; ring
    · rw [abs_of_pos (by linarith)]; ring
  · have := not_lt.1 (mt hiff.2 h)
    rw [hroot]
    rcases hε with rfl | rfl
    · rw [abs_of_nonneg (by linarith)]; ring
    · rw [abs_of_nonpos (by linarith)]; ring

/-- An end point lies on one of the two sides of its centre. -/
theorem IsSwitch.exists_eq {b : ℝ} (h : S.IsSwitch b) :
    ∃ n, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ b = S.centre n + ε * S.width := by
  obtain ⟨n, hn⟩ := h
  rcases abs_eq S.width_pos.le |>.1 hn with h | h
  · exact ⟨n, 1, .inl rfl, by linarith⟩
  · exact ⟨n, -1, .inr rfl, by linarith⟩

/-- Away from the end points the sign is locally constant. -/
theorem eventually_isNegative_iff {t₀ : ℝ} (h : ¬S.IsSwitch t₀) :
    ∀ᶠ t in 𝓝 t₀, S.IsNegative t ↔ S.IsNegative t₀ := by
  have hw := S.width_pos
  by_cases hc : ∃ n, |t₀ - S.centre n| < 2 * S.width
  · obtain ⟨n, hn⟩ := hc
    have hne : |t₀ - S.centre n| ≠ S.width := fun e => h ⟨n, e⟩
    have hcont : Continuous fun t => |t - S.centre n| := by fun_prop
    have honly : ∀ t, |t - S.centre n| < 2 * S.width →
        (S.IsNegative t ↔ |t - S.centre n| < S.width) := fun t ht =>
      ⟨fun ⟨k, hk⟩ => S.eq_of_abs_le (by linarith : |t - S.centre k| ≤ 2 * S.width) ht.le ▸ hk,
        fun h => ⟨n, h⟩⟩
    rcases hne.lt_or_gt with hlt | hgt
    · filter_upwards [hcont.continuousAt.eventually_lt_const hlt] with t ht
      rw [honly t₀ hn, honly t (by linarith)]
      exact iff_of_true ht hlt
    · filter_upwards [hcont.continuousAt.eventually_const_lt hgt,
        hcont.continuousAt.eventually_lt_const hn] with t ht ht'
      rw [honly t₀ hn, honly t ht']
      exact iff_of_false ht.le.not_gt hgt.le.not_gt
  · simp only [not_exists, not_lt] at hc
    filter_upwards [Ioo_mem_nhds (sub_lt_self t₀ hw) (lt_add_of_pos_right t₀ hw)] with t ht
    have key : ∀ n, S.width < |t - S.centre n| := fun n => by
      have := abs_lt.2 (⟨by linarith [ht.1], by linarith [ht.2]⟩ :
        -S.width < t - t₀ ∧ t - t₀ < S.width)
      have h3 := abs_sub_le t₀ t (S.centre n)
      rw [abs_sub_comm t₀ t] at h3
      linarith [hc n]
    refine iff_of_false (fun ⟨n, hn⟩ => (key n).not_gt hn) fun ⟨n, hn⟩ => ?_
    linarith [hc n]

variable (hf : ContDiff ℝ ∞ f) (hpos : ∀ t, ¬S.IsSwitch t → 0 < f t)
  (hloc : ∀ b, S.IsSwitch b →
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ 0 < ψ b ∧ f =ᶠ[𝓝 b] fun t => (t - b) ^ 2 * ψ t)
include hloc

/-- The root crosses zero at each end point with non-zero velocity. -/
theorem deriv_signedRoot_ne_zero {b : ℝ} (h : S.IsSwitch b) : deriv (S.signedRoot f) b ≠ 0 := by
  obtain ⟨n, ε, hε, hb⟩ := h.exists_eq S
  obtain ⟨ψ, hψ, hψb, hfψ⟩ := hloc b h
  rw [(S.eventuallyEq_signedRoot hε hb hfψ).deriv_eq]
  have h1 : HasDerivAt (fun t => ε * (t - b)) (ε * 1) b :=
    HasDerivAt.const_mul ε (HasDerivAt.sub_const b (hasDerivAt_id b))
  have hd : HasDerivAt (fun t => ε * (t - b) * √(2 * ψ t)) _ b :=
    h1.mul (((hψ.differentiable (by simp) b).hasDerivAt.const_mul 2).sqrt (by positivity))
  rw [hd.deriv]
  simp [Real.sqrt_eq_zero', hψb]
  rcases hε with rfl | rfl <;> norm_num

include hf hpos

/-- The root is smooth. -/
theorem contDiff_signedRoot : ContDiff ℝ ∞ (S.signedRoot f) := by
  refine contDiff_iff_contDiffAt.2 fun t₀ => ?_
  by_cases h : S.IsSwitch t₀
  · obtain ⟨n, ε, hε, hb⟩ := h.exists_eq S
    obtain ⟨ψ, hψ, hψb, hfψ⟩ := hloc t₀ h
    exact ((contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const)).mul
      ((contDiffAt_const.mul hψ.contDiffAt).sqrt (by positivity))).congr_of_eventuallyEq
        (S.eventuallyEq_signedRoot hε hb hfψ)
  · have hs : ContDiffAt ℝ ∞ (fun t => √(2 * f t)) t₀ :=
      (contDiffAt_const.mul hf.contDiffAt).sqrt (by linarith [hpos t₀ h])
    by_cases hn : S.IsNegative t₀
    · refine hs.neg.congr_of_eventuallyEq ?_
      filter_upwards [S.eventually_isNegative_iff h] with t ht
      rw [signedRoot, if_pos (ht.2 hn)]
    · refine hs.congr_of_eventuallyEq ?_
      filter_upwards [S.eventually_isNegative_iff h] with t ht
      rw [signedRoot, if_neg (mt ht.1 hn)]

end signedRoot

end SwitchPattern

/-- Finitely many parameters to be negative and finitely many to be positive are separated by
any sufficient number of intervals. -/
theorem exists_switchPattern {N O : Set ℝ} (hN : N.Finite) (hO : O.Finite)
    (hdis : Disjoint N O) (hN1 : N ⊆ Ico 0 1) (hO1 : O ⊆ Ico 0 1) {p : ℕ}
    (hp : N.ncard < p) :
    ∃ S : SwitchPattern p, (∀ t ∈ N, S.IsNegative t) ∧
      ∀ t ∈ O, ¬S.IsNegative t ∧ ¬S.IsSwitch t := by
  classical
  obtain ⟨M, hNM, hM1, hcard⟩ := Set.Infinite.exists_superset_ncard_eq
    (t := Ico (0 : ℝ) 1 \ O) ((Ico_infinite one_pos).sdiff hO)
    (fun t ht => ⟨hN1 ht, hdis.notMem_of_mem_left ht⟩) hN hp.le
  have hMfin : M.Finite := finite_of_ncard_pos (by omega)
  have hcard' : hMfin.toFinset.card = p := by rwa [← ncard_eq_toFinset_card M hMfin]
  set e : Fin p ↪o ℝ := hMfin.toFinset.orderEmbOfFin hcard' with he
  have hem : ∀ a, e a ∈ M := fun a => hMfin.mem_toFinset.1 (Finset.orderEmbOfFin_mem _ _ a)
  let idx : ℤ → Fin p := fun n => ⟨(n % p).toNat, by
    have := Int.emod_lt_of_pos n (show (0 : ℤ) < p by omega)
    omega⟩
  let c : ℤ → ℝ := fun n => e (idx n) + (n / p : ℤ)
  have hcper : ∀ n, c (n + p) = c n + 1 := fun n => by
    have h1 : idx (n + p) = idx n := Fin.ext (by simp [idx])
    simp only [c, h1, Int.add_ediv_of_dvd_right (dvd_refl _),
      Int.ediv_self (by omega : (p : ℤ) ≠ 0)]
    push_cast; ring
  have hclt : ∀ n, c n < c (n + 1) := fun n => by
    have h0 := Int.emod_nonneg n (show (p : ℤ) ≠ 0 by omega)
    have h1 := Int.emod_lt_of_pos n (show (0 : ℤ) < p by omega)
    rcases lt_or_eq_of_le (show n % p + 1 ≤ p by omega) with h | h
    · obtain ⟨hd, hm⟩ : (n + 1) / p = n / p ∧ (n + 1) % p = n % p + 1 :=
        (Int.ediv_emod_unique (by omega)).2
          ⟨by linarith [Int.emod_add_ediv_mul n p], by omega, h⟩
      simp only [c, hd, add_lt_add_iff_right, e.lt_iff_lt]
      simp only [idx, Fin.lt_def, hm]
      omega
    · obtain ⟨hd, hm⟩ : (n + 1) / p = n / p + 1 ∧ (n + 1) % p = 0 :=
        (Int.ediv_emod_unique (by omega)).2
          ⟨by linarith [Int.emod_add_ediv_mul n p], le_rfl, by omega⟩
      simp only [c, hd]
      push_cast
      linarith [(hM1 (hem (idx n))).1.2, (hM1 (hem (idx (n + 1)))).1.1]
  -- a width below all gaps
  let gap : ℝ → ℝ := fun x => if x - round x = 0 then 1 else |x - round x|
  have hgap0 : ∀ x, 0 < gap x := fun x => by
    simp only [gap]; split_ifs with h
    exacts [one_pos, abs_pos.2 h]
  have hgap : ∀ (x : ℝ) (k : ℤ), x ≠ k → gap x ≤ |x - k| := fun x k hk => by
    simp only [gap]; split_ifs with h
    · have hx : x = (round x : ℝ) := by linarith
      rw [hx, ← Int.cast_sub, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.2 fun e => hk (hx.trans (by rw [e])))
    · exact round_le x k
  obtain ⟨w, hw0, hw⟩ : ∃ w > (0 : ℝ), ∀ a ∈ M ∪ O, ∀ b ∈ M, 4 * w < gap (a - b) := by
    rcases ((hMfin.union hO).prod hMfin).toFinset.eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, fun a ha b hb => absurd ?_ (Finset.notMem_empty (a, b))⟩
      rw [← h, Finite.mem_toFinset]; exact ⟨ha, hb⟩
    · obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image _ (fun q : ℝ × ℝ => gap (q.1 - q.2)) h
      refine ⟨gap (q.1 - q.2) / 5, by linarith [hgap0 (q.1 - q.2)], fun a ha b hb => ?_⟩
      have := hmin (a, b) (by rw [Finite.mem_toFinset]; exact ⟨ha, hb⟩)
      linarith [hgap0 (q.1 - q.2)]
  let S : SwitchPattern p :=
    { centre := c, width := w, width_pos := hw0, centre_add := hcper
      spread := fun n => by
        have h := hw (e (idx (n + 1))) (.inl (hem _)) (e (idx n)) (hem _)
        have h2 := hgap (e (idx (n + 1)) - e (idx n)) (n / p - (n + 1) / p) fun heq => by
          have := hclt n
          simp only [c] at this
          push_cast at heq
          linarith
        have h3 := hclt n
        simp only [c] at h3 ⊢
        push_cast at h2
        rw [show e (idx (n + 1)) - e (idx n) - ((n / p : ℤ) - ((n + 1) / p : ℤ) : ℝ) =
          e (idx (n + 1)) + ((n + 1) / p : ℤ) - (e (idx n) + (n / p : ℤ)) by ring,
          abs_of_pos (by linarith)] at h2
        linarith }
  refine ⟨S, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨a, ha⟩ : t ∈ range e := by
      rw [he, Finset.range_orderEmbOfFin, Finite.coe_toFinset]; exact hNM ht
    refine ⟨(a : ℕ), ?_⟩
    have ei : idx (a : ℕ) = a := Fin.ext (by simp [idx, Int.emod_eq_of_lt, a.2])
    show |t - c (a : ℕ)| < w
    simp [c, ei, Int.ediv_eq_zero_of_lt, a.2, ha, hw0]
  · have key : ∀ n, S.width < |t - S.centre n| := fun n => by
      have h := hw t (.inr ht) (e (idx n)) (hem _)
      have h2 := hgap (t - e (idx n)) (n / p) fun heq => by
        have hb := hM1 (hem (idx n))
        have ht1 := hO1 ht
        have hz : (n / p : ℤ) = 0 := by
          have h₁ : ((n / p : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [ht1.2, hb.1.1]
          have h₂ : ((-1 : ℤ) : ℝ) < ((n / p : ℤ) : ℝ) := by push_cast; linarith [ht1.1, hb.1.2]
          rw [Int.cast_lt] at h₁ h₂
          omega
        rw [hz, Int.cast_zero, sub_eq_zero] at heq
        exact hb.2 (heq ▸ ht)
      show w < |t - (e (idx n) + (n / p : ℤ))|
      rw [← sub_sub]
      linarith
    exact ⟨fun ⟨n, hn⟩ => (key n).not_gt hn, fun ⟨n, hn⟩ => (key n).ne' hn⟩

end Canon
