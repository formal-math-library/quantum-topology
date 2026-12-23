/-
Families indexed by slopes in which the primitive members square to one: signs and types.
-/
import Canon.Lemmas.Skein.TorusProductToSum
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Basic
import Mathlib.RingTheory.Congruence.Basic

/-!
# Slope families with involutive members

Let `K` be an algebra over a field `F`, and let `α`, `β` be scalars with `α β = 1` and
`α² + β² = 1`, as `α = A` and `β = A⁻¹` for a primitive twelfth root of unity `A`.  Let
`x : ℤ × ℤ → K` be a family, used at coprime pairs, such that

* `x (-v) = x v`,
* `x v * x w = α • x (v + w) + β • x (v - w)` whenever `det v w = 1`,
* `x v * x v = 1` for coprime `v`.

These hold for the classes of the slope curves of the torus in the quotient of the skein algebra
by the skeins that vanish in every embedding into `ℝ³`, at a primitive twelfth root of unity.
This file shows that such a family has at most six values: `x v` is `x (r v)` or `-x (r v)`,
where `r v` is the reduction of `v` modulo `2`, one of `(1, 0)`, `(0, 1)` and `(1, 1)`; and
`x (1, 1)` is a multiple of `x (1, 0) * x (0, 1)`.

## Main results

* `Skein.TorusProductToSum.mul_eq_neg_mul_of_mul_self_eq_one`: two involutions whose two
  products resolve into involutions anticommute.
* `Skein.TorusProductToSum.exists_add_eq_of_ne_zero`: a coprime pair with non-zero entries is
  the sum of two smaller pairs of determinant `1` or `-1`.
* `Skein.TorusProductToSum.IsInvolutiveFamily.eq_or_eq_neg_reduce`: the value at a coprime pair
  is, up to sign, the value at its reduction modulo `2`.
* `Skein.TorusProductToSum.IsInvolutiveFamily.eq_or_eq_neg_of_reduce_eq`: coprime pairs with the
  same reduction modulo `2` have the same value up to sign.
* `Skein.TorusProductToSum.sub_mem_or_add_mem_of_reduce_eq`: the same for a family whose
  primitive members square to `1` modulo a two-sided ideal.
-/

namespace Skein
namespace TorusProductToSum

variable {F K : Type*} [Field F] [Ring K] [Algebra F K]

/-- **Anticommutation.**  Let `α β = 1`, `α² + β² = 1` and `3 ≠ 0` in the field of scalars.  If
`c`, `a`, `X`, `Y` square to `1` and `c * a = α • X + β • Y`, `a * c = β • X + α • Y`, then `c`
and `a` anticommute, `Y = -X` and `c * a = (α - β) • X`. -/
theorem mul_eq_neg_mul_of_mul_self_eq_one {α β : F} (hαβ : α * β = 1)
    (hα : α ^ 2 + β ^ 2 = 1) (h3 : (3 : F) ≠ 0) {c a X Y : K} (hc : c * c = 1)
    (ha : a * a = 1) (hX : X * X = 1) (hY : Y * Y = 1) (h1 : c * a = α • X + β • Y)
    (h2 : a * c = β • X + α • Y) :
    a * c = -(c * a) ∧ Y = -X ∧ c * a = (α - β) • X := by
  have hD : (α ^ 2 - β ^ 2) ^ 2 = -3 := by
    linear_combination (α ^ 2 + β ^ 2 + 1) * hα - 4 * (α * β + 1) * hαβ
  have hD0 : α ^ 2 - β ^ 2 ≠ 0 := by
    intro h0
    rw [h0] at hD
    exact h3 (by linear_combination hD)
  have hS0 : α + β ≠ 0 := by
    intro h0
    have hS : (α + β) ^ 2 = 3 := by linear_combination hα + 2 * hαβ
    rw [h0] at hS
    exact h3 (by linear_combination -hS)
  have h2αβ : 2 * α * β = 2 := by linear_combination 2 * hαβ
  have hcaac : c * a * (a * c) = 1 := by
    rw [mul_assoc, ← mul_assoc a a c, ha, one_mul, hc]
  have hacca : a * c * (c * a) = 1 := by
    rw [mul_assoc, ← mul_assoc c c a, hc, one_mul, ha]
  have e1 : (α ^ 2 - β ^ 2) • X = α • (c * a) - β • (a * c) := by
    rw [h1, h2]
    module
  have e2 : (α ^ 2 - β ^ 2) • Y = α • (a * c) - β • (c * a) := by
    rw [h1, h2]
    module
  have k1 : α ^ 2 • (c * a * (c * a)) + β ^ 2 • (a * c * (a * c)) = (-1 : F) • (1 : K) := by
    have sq : ((α ^ 2 - β ^ 2) • X) * ((α ^ 2 - β ^ 2) • X) =
        ((α ^ 2 - β ^ 2) ^ 2) • (1 : K) := by
      rw [smul_mul_smul_comm, hX, ← pow_two]
    have ex : (α • (c * a) - β • (a * c)) * (α • (c * a) - β • (a * c)) =
        α ^ 2 • (c * a * (c * a)) + β ^ 2 • (a * c * (a * c)) - (2 * α * β) • (1 : K) := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hcaac, hacca]
      module
    rw [e1, ex, hD, h2αβ] at sq
    linear_combination (norm := module) sq
  have k2 : β ^ 2 • (c * a * (c * a)) + α ^ 2 • (a * c * (a * c)) = (-1 : F) • (1 : K) := by
    have sq : ((α ^ 2 - β ^ 2) • Y) * ((α ^ 2 - β ^ 2) • Y) =
        ((α ^ 2 - β ^ 2) ^ 2) • (1 : K) := by
      rw [smul_mul_smul_comm, hY, ← pow_two]
    have ex : (α • (a * c) - β • (c * a)) * (α • (a * c) - β • (c * a)) =
        β ^ 2 • (c * a * (c * a)) + α ^ 2 • (a * c * (a * c)) - (2 * α * β) • (1 : K) := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hcaac, hacca]
      module
    rw [e2, ex, hD, h2αβ] at sq
    linear_combination (norm := module) sq
  have huv : c * a * (c * a) = a * c * (a * c) := by
    have hsub : (α ^ 2 - β ^ 2) • (c * a * (c * a) - a * c * (a * c)) = 0 := by
      linear_combination (norm := module) k1 - k2
    exact sub_eq_zero.1 ((smul_eq_zero.1 hsub).resolve_left hD0)
  have hu : c * a * (c * a) = -1 := by
    rw [← huv, ← add_smul, hα, one_smul, neg_one_smul] at k1
    exact k1
  have hanti : a * c = -(c * a) := by
    have h : a * c = c * (c * a * (c * a)) * a := by
      simp only [mul_assoc]
      rw [ha, mul_one, ← mul_assoc, hc, one_mul]
    rw [h, hu, mul_neg, mul_one, neg_mul]
  have hYX : Y = -X := by
    have hsum : (α + β) • (X + Y) = 0 := by
      linear_combination (norm := module) -h1 - h2 + hanti
    exact eq_neg_of_add_eq_zero_right ((smul_eq_zero.1 hsum).resolve_left hS0)
  refine ⟨hanti, hYX, ?_⟩
  rw [h1, hYX]
  module

/-! ### Splitting a coprime pair -/

/-- A coprime pair of positive integers is the sum of two pairs of determinant `1`, of smaller
total absolute value. -/
theorem exists_add_eq_of_pos {v : ℤ × ℤ} (hv : IsCoprime v.1 v.2) (h1 : 0 < v.1)
    (h2 : 0 < v.2) :
    ∃ u w : ℤ × ℤ, u + w = v ∧ det u w = 1 ∧
      u.1.natAbs + u.2.natAbs < v.1.natAbs + v.2.natAbs ∧
      w.1.natAbs + w.2.natAbs < v.1.natAbs + v.2.natAbs := by
  obtain ⟨p, q⟩ := v
  obtain ⟨a, b, hab⟩ := hv
  simp only at hab h1 h2 ⊢
  -- `r` is the residue of `-b` modulo `p`, and `p * s - q * r = 1`
  set r : ℤ := -b % p with hr
  set s : ℤ := a - q * (-b / p) with hs
  have hr0 : 0 ≤ r := Int.emod_nonneg _ h1.ne'
  have hr1 : r < p := Int.emod_lt_of_pos _ h1
  have hdiv : p * (-b / p) + r = -b := Int.mul_ediv_add_emod (-b) p
  have hrel : p * s - q * r = 1 := by
    rw [hs]
    linear_combination hab - q * hdiv
  have hs0 : 0 < s := by
    by_contra hcon
    have h4 : p * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1.le (not_lt.1 hcon)
    have h5 : 0 ≤ q * r := mul_nonneg h2.le hr0
    linarith
  have hs1 : s ≤ q := by
    by_contra hcon
    have h4 : p * (q + 1) ≤ p * s := mul_le_mul_of_nonneg_left (by omega) h1.le
    have h5 : q * r ≤ q * (p - 1) := mul_le_mul_of_nonneg_left (by omega) h2.le
    nlinarith
  refine ⟨(p - r, q - s), (r, s), Prod.ext (by simp) (by simp), ?_, ?_, ?_⟩
  · simp only [det]
    linear_combination hrel
  · simp only
    omega
  · simp only
    omega

/-- A coprime pair of non-zero integers is the sum of two pairs of determinant `1` or `-1`, of
smaller total absolute value. -/
theorem exists_add_eq_of_ne_zero {v : ℤ × ℤ} (hv : IsCoprime v.1 v.2) (h1 : v.1 ≠ 0)
    (h2 : v.2 ≠ 0) :
    ∃ u w : ℤ × ℤ, u + w = v ∧ (det u w = 1 ∨ det u w = -1) ∧
      u.1.natAbs + u.2.natAbs < v.1.natAbs + v.2.natAbs ∧
      w.1.natAbs + w.2.natAbs < v.1.natAbs + v.2.natAbs := by
  obtain ⟨p, q⟩ := v
  simp only at hv h1 h2 ⊢
  rcases lt_or_gt_of_ne h1 with hp | hp <;> rcases lt_or_gt_of_ne h2 with hq | hq
  · obtain ⟨u, w, huw, hdet, hu, hw⟩ := exists_add_eq_of_pos (v := (-p, -q)) hv.neg_neg
      (by simpa using hp) (by simpa using hq)
    have e1 := congrArg Prod.fst huw
    have e2 := congrArg Prod.snd huw
    simp only [Prod.fst_add, Prod.snd_add] at e1 e2 hu hw
    refine ⟨(-u.1, -u.2), (-w.1, -w.2), Prod.ext (by simp only [Prod.fst_add]; omega)
      (by simp only [Prod.snd_add]; omega), Or.inl ?_, by simp only; omega, by simp only; omega⟩
    simp only [det] at hdet ⊢
    linear_combination hdet
  · obtain ⟨u, w, huw, hdet, hu, hw⟩ := exists_add_eq_of_pos (v := (-p, q)) hv.neg_left
      (by simpa using hp) hq
    have e1 := congrArg Prod.fst huw
    have e2 := congrArg Prod.snd huw
    simp only [Prod.fst_add, Prod.snd_add] at e1 e2 hu hw
    refine ⟨(-u.1, u.2), (-w.1, w.2), Prod.ext (by simp only [Prod.fst_add]; omega)
      (by simp only [Prod.snd_add]; omega), Or.inr ?_, by simp only; omega, by simp only; omega⟩
    simp only [det] at hdet ⊢
    linear_combination -hdet
  · obtain ⟨u, w, huw, hdet, hu, hw⟩ := exists_add_eq_of_pos (v := (p, -q)) hv.neg_right
      hp (by simpa using hq)
    have e1 := congrArg Prod.fst huw
    have e2 := congrArg Prod.snd huw
    simp only [Prod.fst_add, Prod.snd_add] at e1 e2 hu hw
    refine ⟨(u.1, -u.2), (w.1, -w.2), Prod.ext (by simp only [Prod.fst_add]; omega)
      (by simp only [Prod.snd_add]; omega), Or.inr ?_, by simp only; omega, by simp only; omega⟩
    simp only [det] at hdet ⊢
    linear_combination -hdet
  · obtain ⟨u, w, huw, hdet, hu, hw⟩ := exists_add_eq_of_pos (v := (p, q)) hv hp hq
    exact ⟨u, w, huw, Or.inl hdet, hu, hw⟩

/-! ### Reduction modulo two -/

/-- The reduction of an integer pair modulo `2`, with entries `0` or `1`. -/
def reduce (v : ℤ × ℤ) : ℤ × ℤ := (v.1 % 2, v.2 % 2)

/-- The reduction of a sum is the reduction of the sum of the reductions. -/
theorem reduce_add (u w : ℤ × ℤ) : reduce (u + w) = reduce (reduce u + reduce w) := by
  simp only [reduce, Prod.fst_add, Prod.snd_add]
  exact Prod.ext (by omega) (by omega)

/-- The reductions modulo `2` of two pairs of odd determinant are two different pairs among
`(1, 0)`, `(0, 1)` and `(1, 1)`. -/
theorem reduce_cases_of_det {u w : ℤ × ℤ} (h : det u w = 1 ∨ det u w = -1) :
    (reduce u = (1, 0) ∧ reduce w = (0, 1)) ∨ (reduce u = (0, 1) ∧ reduce w = (1, 0)) ∨
    (reduce u = (1, 0) ∧ reduce w = (1, 1)) ∨ (reduce u = (1, 1) ∧ reduce w = (1, 0)) ∨
    (reduce u = (0, 1) ∧ reduce w = (1, 1)) ∨ (reduce u = (1, 1) ∧ reduce w = (0, 1)) := by
  have key : ∀ a b c d : ℤ, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) → (c = 0 ∨ c = 1) →
      (d = 0 ∨ d = 1) → (a * d - b * c) % 2 = 1 →
      (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∨ (a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 0) ∨
      (a = 1 ∧ b = 0 ∧ c = 1 ∧ d = 1) ∨ (a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 0) ∨
      (a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 1) ∨ (a = 1 ∧ b = 1 ∧ c = 0 ∧ d = 1) := by
    rintro a b c d (rfl | rfl) (rfl | rfl) (rfl | rfl) (rfl | rfl) <;> decide
  have hpar : (u.1 % 2 * (w.2 % 2) - u.2 % 2 * (w.1 % 2)) % 2 = 1 := by
    have h1 : (u.1 * w.2 - u.2 * w.1) % 2 = 1 := by
      simp only [det] at h
      rcases h with h | h <;> rw [h] <;> rfl
    rwa [Int.sub_emod, Int.mul_emod u.1, Int.mul_emod u.2, ← Int.sub_emod] at h1
  have hcases := key _ _ _ _ (Int.emod_two_eq_zero_or_one u.1) (Int.emod_two_eq_zero_or_one u.2)
    (Int.emod_two_eq_zero_or_one w.1) (Int.emod_two_eq_zero_or_one w.2) hpar
  simp only [reduce, Prod.mk.injEq]
  tauto

/-! ### Families of involutions indexed by slopes -/

/-- A family `x : ℤ × ℤ → K` with the formal properties of the classes of the slope curves of
the torus modulo the skeins that vanish in every embedding into `ℝ³`, at a primitive twelfth
root of unity: `x (-v) = x v`, the product-to-sum formula
`x v * x w = α • x (v + w) + β • x (v - w)` for `det v w = 1`, and `x v * x v = 1` for coprime
`v`. -/
def IsInvolutiveFamily (α β : F) (x : ℤ × ℤ → K) : Prop :=
  (∀ v, x (-v) = x v) ∧
    (∀ v w, det v w = 1 → x v * x w = α • x (v + w) + β • x (v - w)) ∧
      ∀ v : ℤ × ℤ, IsCoprime v.1 v.2 → x v * x v = 1

namespace IsInvolutiveFamily

variable {α β : F} {x : ℤ × ℤ → K}

/-- In a family of involutions indexed by slopes, the members of two slopes of determinant `1`
anticommute, and their product is a multiple of the member of the sum, whose opposite is the
member of the difference. -/
theorem mul_of_det_eq_one (hαβ : α * β = 1) (hα : α ^ 2 + β ^ 2 = 1) (h3 : (3 : F) ≠ 0)
    (hx : IsInvolutiveFamily α β x) {v w : ℤ × ℤ} (h : det v w = 1) :
    x w * x v = -(x v * x w) ∧ x (v - w) = -x (v + w) ∧ x v * x w = (α - β) • x (v + w) := by
  have hv : IsCoprime v.1 v.2 := isCoprime_left_of_det (Or.inl h)
  have hw : IsCoprime w.1 w.2 := isCoprime_right_of_det (Or.inl h)
  have hvw : IsCoprime (v + w).1 (v + w).2 :=
    isCoprime_right_of_det (v := v) (by rw [det_add_right, det_self, zero_add]; exact Or.inl h)
  have hvw' : IsCoprime (v - w).1 (v - w).2 :=
    isCoprime_right_of_det (v := v)
      (by rw [det_sub_right, det_self, zero_sub, h]; exact Or.inr rfl)
  have h1 := hx.2.1 v w h
  have h2 : x w * x v = β • x (v + w) + α • x (v - w) := by
    have h' := hx.2.1 w (-v) (by rw [det_neg_right, det_swap v w, h]; norm_num)
    have e1 : w + -v = -(v - w) := by abel
    have e2 : w - -v = v + w := by abel
    rw [hx.1 v, e1, e2, hx.1 (v - w)] at h'
    rw [h', add_comm]
  exact mul_eq_neg_mul_of_mul_self_eq_one hαβ hα h3 (hx.2.2 v hv) (hx.2.2 w hw)
    (hx.2.2 _ hvw) (hx.2.2 _ hvw') h1 h2

/-- The member of the sum of two slopes of determinant `1` is `β - α` times the product of their
members. -/
theorem apply_add_of_det_eq_one (hαβ : α * β = 1) (hα : α ^ 2 + β ^ 2 = 1) (h3 : (3 : F) ≠ 0)
    (hx : IsInvolutiveFamily α β x) {v w : ℤ × ℤ} (h : det v w = 1) :
    x (v + w) = (β - α) • (x v * x w) := by
  have hμ : (β - α) * (α - β) = 1 := by linear_combination -hα + 2 * hαβ
  rw [(hx.mul_of_det_eq_one hαβ hα h3 h).2.2, smul_smul, hμ, one_smul]

/-- The member of the sum of two slopes of determinant `-1` is `β - α` times the product of
their members in the opposite order. -/
theorem apply_add_of_det_eq_neg_one (hαβ : α * β = 1) (hα : α ^ 2 + β ^ 2 = 1)
    (h3 : (3 : F) ≠ 0) (hx : IsInvolutiveFamily α β x) {v w : ℤ × ℤ} (h : det v w = -1) :
    x (v + w) = (β - α) • (x w * x v) := by
  rw [add_comm]
  exact hx.apply_add_of_det_eq_one hαβ hα h3 (by rw [det_swap v w, h]; norm_num)

/-- The products of the members of two different slopes among `(1, 0)`, `(0, 1)` and `(1, 1)`:
up to sign, `β - α` times the product is the member of the third slope, the reduction modulo `2`
of the sum. -/
theorem smul_mul_eq_or_eq_neg (hαβ : α * β = 1) (hα : α ^ 2 + β ^ 2 = 1) (h3 : (3 : F) ≠ 0)
    (hx : IsInvolutiveFamily α β x) {s t : ℤ × ℤ}
    (h : (s = (1, 0) ∧ t = (0, 1)) ∨ (s = (0, 1) ∧ t = (1, 0)) ∨
      (s = (1, 0) ∧ t = (1, 1)) ∨ (s = (1, 1) ∧ t = (1, 0)) ∨
      (s = (0, 1) ∧ t = (1, 1)) ∨ (s = (1, 1) ∧ t = (0, 1))) :
    (β - α) • (x s * x t) = x (reduce (s + t)) ∨ (β - α) • (x s * x t) = -x (reduce (s + t)) := by
  have hd : det ((1, 0) : ℤ × ℤ) (0, 1) = 1 := by simp [det]
  have hC : x (1, 0) * x (1, 0) = 1 := hx.2.2 (1, 0) isCoprime_one_left
  have hB : x (0, 1) * x (0, 1) = 1 := hx.2.2 (0, 1) isCoprime_one_right
  have hBC : x (0, 1) * x (1, 0) = -(x (1, 0) * x (0, 1)) :=
    (hx.mul_of_det_eq_one hαβ hα h3 hd).1
  have hZ : x (1, 1) = (β - α) • (x (1, 0) * x (0, 1)) :=
    hx.apply_add_of_det_eq_one hαβ hα h3 hd
  have hμ : (β - α) * (β - α) = -1 := by linear_combination hα - 2 * hαβ
  have r1 : reduce (((1, 0) : ℤ × ℤ) + (0, 1)) = (1, 1) := by decide
  have r2 : reduce (((0, 1) : ℤ × ℤ) + (1, 0)) = (1, 1) := by decide
  have r3 : reduce (((1, 0) : ℤ × ℤ) + (1, 1)) = (0, 1) := by decide
  have r4 : reduce (((1, 1) : ℤ × ℤ) + (1, 0)) = (0, 1) := by decide
  have r5 : reduce (((0, 1) : ℤ × ℤ) + (1, 1)) = (1, 0) := by decide
  have r6 : reduce (((1, 1) : ℤ × ℤ) + (0, 1)) = (1, 0) := by decide
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [r1]
    exact Or.inl hZ.symm
  · rw [r2, hBC, smul_neg, ← hZ]
    exact Or.inr rfl
  · rw [r3]
    refine Or.inr ?_
    rw [hZ, mul_smul_comm, smul_smul, ← mul_assoc, hC, one_mul, hμ, neg_one_smul]
  · rw [r4]
    refine Or.inl ?_
    rw [hZ, smul_mul_assoc, smul_smul, mul_assoc, hBC, mul_neg, ← mul_assoc, hC, one_mul, hμ,
      smul_neg, neg_one_smul, neg_neg]
  · rw [r5]
    refine Or.inl ?_
    rw [hZ, mul_smul_comm, smul_smul, ← mul_assoc, hBC, neg_mul, mul_assoc, hB, mul_one, hμ,
      smul_neg, neg_one_smul, neg_neg]
  · rw [r6]
    refine Or.inr ?_
    rw [hZ, smul_mul_assoc, smul_smul, mul_assoc, hB, mul_one, hμ, neg_one_smul]

/-- **Slopes modulo two.**  In a family of involutions indexed by slopes, the member of a
coprime pair is, up to sign, the member of its reduction modulo `2`, one of `(1, 0)`, `(0, 1)`
and `(1, 1)`. -/
theorem eq_or_eq_neg_reduce (hαβ : α * β = 1) (hα : α ^ 2 + β ^ 2 = 1) (h3 : (3 : F) ≠ 0)
    (hx : IsInvolutiveFamily α β x) (v : ℤ × ℤ) (hv : IsCoprime v.1 v.2) :
    x v = x (reduce v) ∨ x v = -x (reduce v) := by
  suffices H : ∀ (n : ℕ) (v : ℤ × ℤ), v.1.natAbs + v.2.natAbs = n → IsCoprime v.1 v.2 →
      x v = x (reduce v) ∨ x v = -x (reduce v) from H _ v rfl hv
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v hn hv
    by_cases h1 : v.1 = 0
    · obtain ⟨p, q⟩ := v
      simp only at h1 hv
      subst h1
      rcases Int.isUnit_iff.1 (isCoprime_zero_left.1 hv) with rfl | rfl
      · exact Or.inl rfl
      · refine Or.inl ?_
        have e : ((0 : ℤ), (-1 : ℤ)) = -((0 : ℤ), (1 : ℤ)) := by simp
        rw [e, hx.1]
        rfl
    by_cases h2 : v.2 = 0
    · obtain ⟨p, q⟩ := v
      simp only at h2 hv
      subst h2
      rcases Int.isUnit_iff.1 (isCoprime_zero_right.1 hv) with rfl | rfl
      · exact Or.inl rfl
      · refine Or.inl ?_
        have e : ((-1 : ℤ), (0 : ℤ)) = -((1 : ℤ), (0 : ℤ)) := by simp
        rw [e, hx.1]
        rfl
    obtain ⟨u, w, rfl, hdet, hu, hw⟩ := exists_add_eq_of_ne_zero hv h1 h2
    have hu' := ih _ (hn ▸ hu) u rfl (isCoprime_left_of_det hdet)
    have hw' := ih _ (hn ▸ hw) w rfl (isCoprime_right_of_det hdet)
    have step : ∀ {s t r xu xw xv : K} {μ : F}, (μ • (s * t) = r ∨ μ • (s * t) = -r) →
        (xu = s ∨ xu = -s) → (xw = t ∨ xw = -t) → xv = μ • (xu * xw) → xv = r ∨ xv = -r := by
      intro s t r xu xw xv μ h hu hw hv
      subst hv
      rcases hu with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases h with h | h <;>
        simp only [neg_mul, mul_neg, smul_neg, neg_neg, h, true_or, or_true]
    rcases hdet with hdet | hdet
    · have hpair := hx.smul_mul_eq_or_eq_neg hαβ hα h3 (reduce_cases_of_det (Or.inl hdet))
      rw [← reduce_add] at hpair
      exact step hpair hu' hw' (hx.apply_add_of_det_eq_one hαβ hα h3 hdet)
    · have hdet' : det w u = 1 := by rw [det_swap u w, hdet]; norm_num
      have hpair := hx.smul_mul_eq_or_eq_neg hαβ hα h3 (reduce_cases_of_det (Or.inl hdet'))
      rw [← reduce_add, add_comm w u] at hpair
      exact step hpair hw' hu' (hx.apply_add_of_det_eq_neg_one hαβ hα h3 hdet)

/-- In a family of involutions indexed by slopes, two coprime pairs with the same reduction
modulo `2` have the same member up to sign. -/
theorem eq_or_eq_neg_of_reduce_eq (hαβ : α * β = 1) (hα : α ^ 2 + β ^ 2 = 1) (h3 : (3 : F) ≠ 0)
    (hx : IsInvolutiveFamily α β x) {v v' : ℤ × ℤ} (hv : IsCoprime v.1 v.2)
    (hv' : IsCoprime v'.1 v'.2) (h : reduce v' = reduce v) : x v' = x v ∨ x v' = -x v := by
  have h1 := hx.eq_or_eq_neg_reduce hαβ hα h3 v hv
  have h2 := hx.eq_or_eq_neg_reduce hαβ hα h3 v' hv'
  rw [h] at h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> simp

end IsInvolutiveFamily

/-! ### Families of involutions modulo a two-sided ideal -/

/-- **Slope classes modulo a two-sided ideal.**  Let `J` be a submodule of the algebra `K` that
is stable under left and right multiplication, and `x : ℤ × ℤ → K` a family with `x (-v) = x v`,
with the product-to-sum formula `x v * x w = α • x (v + w) + β • x (v - w)` for `det v w = 1`, and
with `x v * x v - 1` in `J` for coprime `v`.  Then for two coprime pairs `v` and `v'` with the
same reduction modulo `2`, either `x v' - x v` or `x v' + x v` lies in `J`. -/
theorem sub_mem_or_add_mem_of_reduce_eq {J : Submodule F K}
    (hJ : ∀ y ∈ J, ∀ z : K, y * z ∈ J ∧ z * y ∈ J) {α β : F} (hαβ : α * β = 1)
    (hα : α ^ 2 + β ^ 2 = 1) (h3 : (3 : F) ≠ 0) {x : ℤ × ℤ → K} (hneg : ∀ v, x (-v) = x v)
    (hmul : ∀ v w, det v w = 1 → x v * x w = α • x (v + w) + β • x (v - w))
    (hsq : ∀ v : ℤ × ℤ, IsCoprime v.1 v.2 → x v * x v - 1 ∈ J) {v v' : ℤ × ℤ}
    (hv : IsCoprime v.1 v.2) (hv' : IsCoprime v'.1 v'.2) (h : reduce v' = reduce v) :
    x v' - x v ∈ J ∨ x v' + x v ∈ J := by
  let I : TwoSidedIdeal K := TwoSidedIdeal.mk' (J : Set K) J.zero_mem
    (fun hy hz => J.add_mem hy hz) (fun hy => J.neg_mem hy) (fun {y z} hz => (hJ z hz y).2)
    (fun {y z} hy => (hJ y hy z).1)
  let π : K →ₐ[F] I.ringCon.Quotient := I.ringCon.mkₐ F
  have hπ : ∀ y z : K, π y = π z ↔ y - z ∈ J := fun y z => by
    change (y : I.ringCon.Quotient) = (z : I.ringCon.Quotient) ↔ _
    rw [RingCon.eq, TwoSidedIdeal.rel_iff, TwoSidedIdeal.mem_mk']
    rfl
  have hfam : IsInvolutiveFamily α β fun v => π (x v) := by
    refine ⟨fun v => ?_, fun v w hd => ?_, fun v hv => ?_⟩
    · simp only [hneg v]
    · simp only
      rw [← map_mul, hmul v w hd, map_add, map_smul, map_smul]
    · simp only
      rw [← map_mul, ← map_one π, hπ]
      exact hsq v hv
  rcases hfam.eq_or_eq_neg_of_reduce_eq hαβ hα h3 hv hv' h with h1 | h1
  · exact Or.inl ((hπ _ _).1 h1)
  · refine Or.inr ?_
    have h2 : π (x v') = π (-x v) := by rw [map_neg]; exact h1
    have h3 := (hπ _ _).1 h2
    rwa [sub_neg_eq_add] at h3

end TorusProductToSum
end Skein
