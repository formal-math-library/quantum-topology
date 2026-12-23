/-
The linking signs of the great circles over a two-bridge link.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Int.ModEq

/-!
# Linking signs of the great circles over a two-bridge link

Over `b(p, q)` lie the great circles on which `z ∈ e^(i π k / p) ℝ` and
`w ∈ e^(i π q k / p) ℝ`, and the circle of index `k` winds around the circle of index `0` with the
sign of `sin (π k / p) sin (π q k / p)`.  An exponent `u` that carries this sign from `q` to `q'`, with `u ≡ ± 1` and `q' ≡ q`, or
`u ≡ ± q` and `q q' ≡ 1`, shows that the congruence of `q` and `q'` holds modulo `2 p`.

## Main results

* `Knot.TwoBridgeCover.modEq_two_mul_of_linkingSign`: the congruence modulo `2 p`.
-/

open Real

namespace Knot.TwoBridgeCover

/-- The sine of `π (x + p n) / p`. -/
theorem sin_pi_mul_add_div {p : ℕ} (hp : 0 < p) (x n : ℤ) :
    sin (π * ((x + p * n : ℤ) : ℝ) / p) = (-1) ^ n * sin (π * (x : ℝ) / p) := by
  rw [← Real.sin_add_int_mul_pi]
  congr 1
  have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  push_cast
  field_simp

/-- The product whose sign is the linking sign of the circles of indices `0` and `k`. -/
private noncomputable def linkingSine (p : ℕ) (q k : ℤ) : ℝ :=
  sin (π * (k : ℝ) / p) * sin (π * ((q * k : ℤ) : ℝ) / p)

/-- Changing the index by a multiple of `p` keeps the product when `q` is odd. -/
private theorem linkingSine_add {p : ℕ} (hp : 0 < p) {q : ℤ} (hq : Odd q) (k n : ℤ) :
    linkingSine p q (k + p * n) = linkingSine p q k := by
  rw [linkingSine, linkingSine, sin_pi_mul_add_div hp, show q * (k + p * n) = q * k + p * (q * n)
    by ring, sin_pi_mul_add_div hp, mul_mul_mul_comm, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
    show n + q * n = n * (1 + q) by ring, Even.neg_one_zpow ((odd_one.add_odd hq).mul_left n),
    one_mul]

/-- Changing the sign of the index keeps the product. -/
private theorem linkingSine_neg (p : ℕ) (q k : ℤ) :
    linkingSine p q (-k) = linkingSine p q k := by
  simp [linkingSine, neg_div]

/-- Changing `q` by `p m` multiplies the product by `(-1) ^ (m k)`. -/
private theorem linkingSine_shift {p : ℕ} (hp : 0 < p) (q k m : ℤ) :
    linkingSine p (q + p * m) k = (-1) ^ (m * k) * linkingSine p q k := by
  rw [linkingSine, linkingSine, show (q + p * m) * k = q * k + p * (m * k) by ring,
    sin_pi_mul_add_div hp]
  ring

/-- **The orientation of a two-bridge link.**  If `q'` is odd and an exponent `u` carries the
linking sign of the circles of indices `0, 1` for `q` to that of the indices `0, u` for `q'`,
where `u ≡ ± 1` and `q' ≡ q`, or `u ≡ ± q` and `q q' ≡ 1` modulo `p`, then `q' ≡ q` or
`q q' ≡ 1` modulo `2 p`. -/
theorem modEq_two_mul_of_linkingSign {p : ℕ} (hp : 0 < p) {q q' u : ℤ} (hq' : Odd q')
    (hu : ((u ≡ 1 [ZMOD p] ∨ u ≡ -1 [ZMOD p]) ∧ q' ≡ q [ZMOD p]) ∨
      ((u ≡ q [ZMOD p] ∨ u ≡ -q [ZMOD p]) ∧ q * q' ≡ 1 [ZMOD p]))
    (hs : 0 < sin (π * (u : ℝ) / p) * sin (π * ((q' * u : ℤ) : ℝ) / p) *
      (sin (π / p) * sin (π * (q : ℝ) / p))) :
    q' ≡ q [ZMOD 2 * p] ∨ q * q' ≡ 1 [ZMOD 2 * p] := by
  replace hs : 0 < linkingSine p q' u * linkingSine p q 1 := by simpa [linkingSine] using hs
  have hev : ∀ {a b : ℤ}, Even b → a + p * b ≡ a [ZMOD 2 * p] := by
    rintro a b ⟨c, rfl⟩
    exact Int.modEq_iff_dvd.2 ⟨-c, by ring⟩
  have hred : ∀ v : ℤ, u ≡ v [ZMOD p] → linkingSine p q' u = linkingSine p q' v := fun v hv => by
    obtain ⟨n, hn⟩ := Int.modEq_iff_add_fac.1 hv.symm
    rw [hn, linkingSine_add hp hq']
  have hneg : ∀ v : ℤ, (u ≡ v [ZMOD p] ∨ u ≡ -v [ZMOD p]) →
      linkingSine p q' u = linkingSine p q' v := by
    rintro v (h | h)
    · exact hred v h
    · rw [hred _ h, linkingSine_neg]
  have hsgn : ∀ {n : ℤ} {x : ℝ}, 0 < (-1) ^ n * x * x → Even n := fun {n x} h => by
    by_contra hn
    rw [(Int.not_even_iff_odd.1 hn).neg_one_zpow] at h
    nlinarith [mul_self_nonneg x]
  rcases hu with ⟨hu, hqq⟩ | ⟨hu, hqq⟩
  · obtain ⟨m, hm⟩ := Int.modEq_iff_add_fac.1 hqq.symm
    rw [hneg 1 hu, hm, linkingSine_shift hp, mul_one] at hs
    exact Or.inl (hm ▸ hev (hsgn hs))
  · obtain ⟨j, hj⟩ := Int.modEq_iff_add_fac.1 hqq.symm
    have key : linkingSine p q' q = (-1) ^ j * linkingSine p q 1 := by
      rw [linkingSine, linkingSine, mul_comm q' q, hj, sin_pi_mul_add_div hp, mul_one]
      simp only [Int.cast_one, mul_one]
      ring
    rw [hneg q hu, key] at hs
    exact Or.inr (hj ▸ hev (hsgn hs))

end Knot.TwoBridgeCover
