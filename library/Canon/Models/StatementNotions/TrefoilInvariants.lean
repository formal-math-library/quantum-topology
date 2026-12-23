/-
The reduced invariants of the right-handed trefoil coloured by symmetric powers, in closed form.
-/
import Canon.Homfly.SymmetricColoured.Sanity

/-!
# The coloured invariants of the trefoil

The sum `∑_j [r; j] w ^ j ∏_{i < j} (1 + Z x ^ i)` is given by its recursion in `r`, which removes
the last of `r` places. It satisfies a second recursion, and the two together give at
`w = x ^ (r + 1)` the recurrence of order two of the coloured invariants of the trefoil.

## Main results

* `StatementNotions.trefoilSum`, with `StatementNotions.trefoilSum_succ'`;
* `StatementNotions.isReducedSymmetricColouredHomfly_rightTrefoil`: the reduced coloured invariants of
  the right-handed trefoil.
-/

noncomputable section

open Homfly Homfly.SymColour

namespace StatementNotions

section Sum

variable {K : Type*} [Field K]

/-- The sum `∑_j [r; j] w ^ j ∏_{i < j} (1 + Z x ^ i)` with Gaussian binomials in `x`, by its
recursion in `r`. -/
def trefoilSum (Z x : K) : ℕ → K → K
  | 0, _ => 1
  | r + 1, w => (1 + Z * w * x ^ r) * trefoilSum Z x r w + w * x ^ r * trefoilSum Z x r (w / x)

/-- The second recursion of the sum. -/
theorem trefoilSum_succ' {x : K} (hx : x ≠ 0) (Z : K) (r : ℕ) (w : K) :
    trefoilSum Z x (r + 1) w =
      (1 + Z * w) * trefoilSum Z x r (w * x) + w * trefoilSum Z x r w := by
  induction r generalizing w with
  | zero => simp [trefoilSum]
  | succ r ih =>
    have h₁ : trefoilSum Z x (r + 1) (w * x) = (1 + Z * (w * x) * x ^ r) *
        trefoilSum Z x r (w * x) + w * x * x ^ r * trefoilSum Z x r w := by
      rw [trefoilSum, mul_div_cancel_right₀ _ hx]
    have h₂ : trefoilSum Z x (r + 1) w = (1 + Z * w * x ^ r) * trefoilSum Z x r w +
        w * x ^ r * trefoilSum Z x r (w / x) := rfl
    have h₃ := ih w
    have h₄ := ih (w / x)
    rw [div_mul_cancel₀ _ hx] at h₄
    rw [trefoilSum, h₁, h₃, h₄, pow_succ]
    have h₅ : (1 + Z * w) * trefoilSum Z x r (w * x) + w * trefoilSum Z x r w =
        (1 + Z * w * x ^ r) * trefoilSum Z x r w + w * x ^ r * trefoilSum Z x r (w / x) :=
      h₃.symm.trans h₂
    field_simp
    linear_combination (-w) * h₅

/-- The recurrence of order two of the sums at `w = x ^ (r + 1)`. -/
theorem trefoilSum_recurrence {x : K} (hx : x ≠ 0) (Z : K) (r : ℕ) :
    (1 + Z * x ^ (r + 2)) * (1 + Z * x ^ (2 * r + 2)) * trefoilSum Z x (r + 2) (x ^ (r + 3)) =
      ((1 + Z * x ^ (2 * r + 4)) * (1 + Z * x ^ (2 * r + 3)) * (1 + Z * x ^ (2 * r + 2)) -
          (1 + Z * x ^ (2 * r + 4)) * x ^ (r + 2) * (1 - x ^ (r + 1)) +
          (1 + Z * x ^ (r + 2)) * (1 + Z * x ^ (2 * r + 2)) * x ^ (2 * r + 4)) *
        trefoilSum Z x (r + 1) (x ^ (r + 2)) +
      (1 + Z * x ^ (2 * r + 4)) * x ^ (r + 2) * (1 - x ^ (r + 1)) * x ^ (2 * r + 2) *
        trefoilSum Z x r (x ^ (r + 1)) := by
  have e : ∀ n : ℕ, x ^ (n + 1) / x = x ^ n := fun n => by
    rw [pow_succ, mul_div_cancel_right₀ _ hx]
  have h₁ : trefoilSum Z x (r + 1) (x ^ (r + 2)) = (1 + Z * x ^ (r + 2) * x ^ r) *
      trefoilSum Z x r (x ^ (r + 2)) + x ^ (r + 2) * x ^ r * trefoilSum Z x r (x ^ (r + 1)) := by
    rw [trefoilSum, e]
  have h₂ : trefoilSum Z x (r + 1) (x ^ (r + 3)) = (1 + Z * x ^ (r + 3) * x ^ r) *
      trefoilSum Z x r (x ^ (r + 3)) + x ^ (r + 3) * x ^ r * trefoilSum Z x r (x ^ (r + 2)) := by
    rw [trefoilSum, e]
  have h₃ : trefoilSum Z x (r + 2) (x ^ (r + 3)) = (1 + Z * x ^ (r + 3) * x ^ (r + 1)) *
      trefoilSum Z x (r + 1) (x ^ (r + 3)) +
        x ^ (r + 3) * x ^ (r + 1) * trefoilSum Z x (r + 1) (x ^ (r + 2)) := by
    rw [trefoilSum, e]
  have h₄ := trefoilSum_succ' hx Z r (x ^ (r + 2))
  rw [show x ^ (r + 2) * x = x ^ (r + 3) by ring] at h₄
  rw [h₃, h₂]
  simp only [pow_add, pow_mul', pow_one] at h₁ h₄ ⊢
  linear_combination
    (-((1 + Z * ((x ^ r) ^ 2 * x ^ 2)) * (1 + Z * ((x ^ r) ^ 2 * x ^ 4)) *
      (1 + Z * ((x ^ r) ^ 2 * x ^ 3)))) * h₄ +
    (1 + Z * ((x ^ r) ^ 2 * x ^ 4)) * (x ^ r * x ^ 2) * (1 - x ^ r * x) * h₁

/-- The recurrence of the sums at `x = q⁻²`, `Z = -q² a⁻²`, times the ratios of the values of the
unknot, is that of the trefoil; `Y` is `q ^ r`. -/
theorem trefoil_relation {a q Y : K} (ha : a ≠ 0) (hq : q ≠ 0) (hY : Y ≠ 0)
    (h₁ : q ^ 2 * Y ^ 2 - 1 ≠ 0) (h₂ : q ^ 4 * Y ^ 2 - 1 ≠ 0) {u₀ u₁ u₂ : K}
    (h : (1 + -(q ^ 2 / a ^ 2) * ((Y ^ 2)⁻¹ * (q ^ 2)⁻¹ ^ 2)) *
        (1 + -(q ^ 2 / a ^ 2) * (((Y ^ 2)⁻¹) ^ 2 * (q ^ 2)⁻¹ ^ 2)) * u₂ =
      ((1 + -(q ^ 2 / a ^ 2) * ((Y ^ 2)⁻¹ ^ 2 * (q ^ 2)⁻¹ ^ 4)) *
        (1 + -(q ^ 2 / a ^ 2) * ((Y ^ 2)⁻¹ ^ 2 * (q ^ 2)⁻¹ ^ 3)) *
        (1 + -(q ^ 2 / a ^ 2) * ((Y ^ 2)⁻¹ ^ 2 * (q ^ 2)⁻¹ ^ 2)) -
          (1 + -(q ^ 2 / a ^ 2) * ((Y ^ 2)⁻¹ ^ 2 * (q ^ 2)⁻¹ ^ 4)) * ((Y ^ 2)⁻¹ * (q ^ 2)⁻¹ ^ 2) *
            (1 - (Y ^ 2)⁻¹ * (q ^ 2)⁻¹) +
          (1 + -(q ^ 2 / a ^ 2) * ((Y ^ 2)⁻¹ * (q ^ 2)⁻¹ ^ 2)) *
          (1 + -(q ^ 2 / a ^ 2) * ((Y ^ 2)⁻¹ ^ 2 * (q ^ 2)⁻¹ ^ 2)) *
            ((Y ^ 2)⁻¹ ^ 2 * (q ^ 2)⁻¹ ^ 4)) * u₁ +
      (1 + -(q ^ 2 / a ^ 2) * ((Y ^ 2)⁻¹ ^ 2 * (q ^ 2)⁻¹ ^ 4)) * ((Y ^ 2)⁻¹ * (q ^ 2)⁻¹ ^ 2) *
        (1 - (Y ^ 2)⁻¹ * (q ^ 2)⁻¹) * ((Y ^ 2)⁻¹ ^ 2 * (q ^ 2)⁻¹ ^ 2) * u₀) :
    a * trefoilC₀ a q (Y ^ 2) * u₀ + trefoilC₁ a q (Y ^ 2) * (q ^ 2 / a ^ 2 * u₁ *
        ((a * Y - (a * Y)⁻¹) / (Y * q - (Y * q)⁻¹))) +
      a * trefoilC₂ a q (Y ^ 2) * ((q ^ 2 / a ^ 2) ^ 2 * u₂ *
        (((a * Y - (a * Y)⁻¹) / (Y * q - (Y * q)⁻¹)) *
          ((a * (Y * q) - (a * (Y * q))⁻¹) / (Y * q ^ 2 - (Y * q ^ 2)⁻¹)))) = 0 := by
  have e₁ : (a * Y - (a * Y)⁻¹) / (Y * q - (Y * q)⁻¹) =
      q * (a ^ 2 * Y ^ 2 - 1) / (a * (q ^ 2 * Y ^ 2 - 1)) := by
    have : Y * q - (Y * q)⁻¹ = (q ^ 2 * Y ^ 2 - 1) / (Y * q) := by field_simp
    rw [this]
    field_simp
  have e₂ : (a * (Y * q) - (a * (Y * q))⁻¹) / (Y * q ^ 2 - (Y * q ^ 2)⁻¹) =
      q * (a ^ 2 * q ^ 2 * Y ^ 2 - 1) / (a * (q ^ 4 * Y ^ 2 - 1)) := by
    have : Y * q ^ 2 - (Y * q ^ 2)⁻¹ = (q ^ 4 * Y ^ 2 - 1) / (Y * q ^ 2) := by field_simp
    rw [this]
    field_simp
  rw [e₁, e₂]
  rw [← sub_eq_zero] at h
  refine Eq.trans ?_ (mul_eq_zero_of_right
    (-(a ^ 3 * q ^ 16 * Y ^ 12 * (a ^ 2 * Y ^ 2 - 1) / (q ^ 2 * Y ^ 2 - 1))) h)
  simp only [trefoilC₀, trefoilC₁, trefoilC₂]
  clear h e₁ e₂
  obtain ⟨D, hD⟩ : ∃ D, D = q ^ 2 * Y ^ 2 - 1 := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = q ^ 4 * Y ^ 2 - 1 := ⟨_, rfl⟩
  rw [← hD] at h₁ ⊢
  rw [← hE] at h₂ ⊢
  field_simp
  rw [hD]
  ring

end Sum

/-- The reduced invariant of the right-handed trefoil coloured by `S^r`, in closed form:
`(q² / a²) ^ r ∑_j [r; j] q ^ (-2 j (r + 1)) ∏_{i < j} (1 - a⁻² q ^ (2 - 2 i))` with Gaussian
binomials in `q⁻²`. -/
def trefoilReduced (r : ℕ) : AQField :=
  ((AQField.q : AQField) ^ 2 / (AQField.a : AQField) ^ 2) ^ r *
    trefoilSum (-((AQField.q : AQField) ^ 2 / (AQField.a : AQField) ^ 2)) ((AQField.q : AQField) ^ 2)⁻¹
      r (((AQField.q : AQField) ^ 2)⁻¹ ^ (r + 1))

/-- The ratio of the values of the unknot in consecutive colours. -/
theorem symmetricUnknotValue_succ (r : ℕ) : symmetricUnknotValue (r + 1) =
    symmetricUnknotValue r * (((AQField.a : AQField) * AQField.q ^ r -
      ((AQField.a : AQField) * AQField.q ^ r)⁻¹) /
        ((AQField.q : AQField) ^ (r + 1) - ((AQField.q : AQField) ^ (r + 1))⁻¹)) := by
  rw [symmetricUnknotValue, Finset.prod_range_succ, ← symmetricUnknotValue]
  simp

/-- A positive power of `q` is not `1`. -/
theorem q_pow_ne_one {m : ℕ} (hm : m ≠ 0) : (AQField.q : AQField) ^ m ≠ 1 := fun h =>
  zpow_ne_one_of_independent independent_AQField (m : ℤ) (by exact_mod_cast hm)
    (Units.ext (by simpa using h))

/-- The closed form satisfies the recurrence of the trefoil. -/
theorem trefoilReduced_recurrence (n : ℕ) :
    (AQField.a : AQField) * trefoilC₀ (AQField.a : AQField) AQField.q
          ((AQField.q : AQField) ^ (2 * n)) * (trefoilReduced n * symmetricUnknotValue n) +
        trefoilC₁ (AQField.a : AQField) AQField.q ((AQField.q : AQField) ^ (2 * n)) *
          (trefoilReduced (n + 1) * symmetricUnknotValue (n + 1)) +
        (AQField.a : AQField) * trefoilC₂ (AQField.a : AQField) AQField.q
          ((AQField.q : AQField) ^ (2 * n)) *
          (trefoilReduced (n + 2) * symmetricUnknotValue (n + 2)) = 0 := by
  have hq : (AQField.q : AQField) ≠ 0 := AQField.q.ne_zero
  have h := trefoilSum_recurrence (x := ((AQField.q : AQField) ^ 2)⁻¹) (by simp [hq])
    (-((AQField.q : AQField) ^ 2 / (AQField.a : AQField) ^ 2)) n
  have hm : ∀ m : ℕ, m ≠ 0 → (AQField.q : AQField) ^ m - 1 ≠ 0 := fun m hm h =>
    q_pow_ne_one hm (sub_eq_zero.1 h)
  have h₁ := hm (2 * n + 2) (by omega)
  have h₂ := hm (2 * n + 4) (by omega)
  rw [symmetricUnknotValue_succ (n + 1), symmetricUnknotValue_succ n]
  unfold trefoilReduced
  rw [show n + 1 + 1 = n + 2 by ring, show n + 2 + 1 = n + 3 by ring]
  generalize trefoilSum (-((AQField.q : AQField) ^ 2 / (AQField.a : AQField) ^ 2))
    ((AQField.q : AQField) ^ 2)⁻¹ n (((AQField.q : AQField) ^ 2)⁻¹ ^ (n + 1)) = u₀ at h ⊢
  generalize trefoilSum (-((AQField.q : AQField) ^ 2 / (AQField.a : AQField) ^ 2))
    ((AQField.q : AQField) ^ 2)⁻¹ (n + 1) (((AQField.q : AQField) ^ 2)⁻¹ ^ (n + 2)) = u₁ at h ⊢
  generalize trefoilSum (-((AQField.q : AQField) ^ 2 / (AQField.a : AQField) ^ 2))
    ((AQField.q : AQField) ^ 2)⁻¹ (n + 2) (((AQField.q : AQField) ^ 2)⁻¹ ^ (n + 3)) = u₂ at h ⊢
  have ep : ∀ k : ℕ, ((AQField.q : AQField) ^ 2)⁻¹ ^ (n + k) =
      (((AQField.q : AQField) ^ n) ^ 2)⁻¹ * ((AQField.q : AQField) ^ 2)⁻¹ ^ k := fun k => by
    rw [pow_add, inv_pow, ← pow_mul, ← pow_mul, mul_comm 2 n]
  have ep' : ∀ k : ℕ, ((AQField.q : AQField) ^ 2)⁻¹ ^ (2 * n + k) =
      (((AQField.q : AQField) ^ n) ^ 2)⁻¹ ^ 2 * ((AQField.q : AQField) ^ 2)⁻¹ ^ k := fun k => by
    rw [pow_add, pow_mul', inv_pow, ← pow_mul, ← pow_mul, mul_comm 2 n]
  rw [ep 2, ep 1, ep' 2, ep' 3, ep' 4, pow_one] at h
  have key := trefoil_relation AQField.a.ne_zero hq (pow_ne_zero n hq)
    (by rwa [← pow_mul, ← pow_add, mul_comm n 2, add_comm])
    (by rwa [← pow_mul, ← pow_add, mul_comm n 2, add_comm]) h
  rw [pow_mul', pow_succ (AQField.q : AQField) n, pow_succ (AQField.q : AQField) (n + 1),
    pow_succ (AQField.q : AQField) n,
    show (AQField.q : AQField) ^ n * AQField.q * AQField.q = AQField.q ^ n * AQField.q ^ 2 by ring]
  rw [← mul_zero (((AQField.q : AQField) ^ 2 / (AQField.a : AQField) ^ 2) ^ n *
    symmetricUnknotValue n), ← key]
  ring

/-- The coefficient of the double shift does not vanish. -/
theorem trefoilC₂_ne_zero (n : ℕ) : trefoilC₂ (AQField.a : AQField) AQField.q
    ((AQField.q : AQField) ^ (2 * n)) ≠ 0 := by
  have hq : (AQField.q : AQField) ≠ 0 := AQField.q.ne_zero
  have ha : (AQField.a : AQField) ≠ 0 := AQField.a.ne_zero
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 (by positivity)) (by positivity))
    fun h => ?_) fun h => ?_
  · exact q_pow_ne_one (m := 4 + 2 * n) (by omega) (by rw [pow_add]; exact sub_eq_zero.1 h)
  · refine independent_AQField 2 (2 + 4 * n) (Or.inl two_ne_zero) (Units.ext ?_)
    rw [sub_eq_zero, ← pow_mul, mul_assoc, ← pow_add] at h
    rw [show (2 : ℤ) + 4 * n = ((2 + 2 * n * 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      zpow_ofNat]
    simpa using h

/-- **The reduced coloured invariants of the right-handed trefoil.** -/
theorem isReducedSymmetricColouredHomfly_rightTrefoil :
    IsReducedSymmetricColouredHomfly Knot.rightTrefoil trefoilReduced := by
  obtain ⟨P, hP⟩ := SymmetricColouredSanity.exists_knot Knot.rightTrefoil
  have hT := eq_trefoilSeq hP
  have hv := zpow_ne_one_of_independent independent_AQField
  suffices h : ∀ n, trefoilReduced n * symmetricUnknotValue n = P n ∧
      trefoilReduced (n + 1) * symmetricUnknotValue (n + 1) = P (n + 1) by
    show IsSymmetricColouredHomfly Knot.rightTrefoil fun r =>
      trefoilReduced r * symmetricUnknotValue r
    rwa [funext fun n => (h n).1]
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [hT, trefoilSeq_zero hv (shiftBrc_ne_zero independent_AQField (-1)), trefoilReduced,
        pow_zero, one_mul, trefoilSum, one_mul, SymmetricColouredSanity.unknotValue_zero]
    · rw [SymmetricColouredSanity.rightTrefoil_colour_one hP,
        SymmetricColouredSanity.unknotValue_one, mul_comm]
      congr 1
      have hq : (AQField.q : AQField) ≠ 0 := AQField.q.ne_zero
      have ha : (AQField.a : AQField) ≠ 0 := AQField.a.ne_zero
      simp only [trefoilReduced, trefoilSum, zero_add, one_add_one_eq_two, pow_zero, pow_one,
        mul_one]
      field_simp
      ring
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have h₁ := trefoilReduced_recurrence n
    have h₂ := trefoilSeq_recurrence (a := AQField.a) (v := AQField.q) two_ne_zero hv n
    rw [← hT] at h₂
    rw [ih.1, ih.2] at h₁
    exact mul_left_cancel₀ (mul_ne_zero AQField.a.ne_zero (trefoilC₂_ne_zero n))
      (add_left_cancel (h₁.trans h₂.symm))

end StatementNotions
