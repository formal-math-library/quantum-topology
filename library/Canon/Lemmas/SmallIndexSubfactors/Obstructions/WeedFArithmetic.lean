import Canon.Lemmas.PrincipalGraph.GapArithmetic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The arithmetic of the weed F at indices above four up to `21 / 4`

Let both graphs be a translate of the weed F cut off at depth `n + 3` (the truncation W10.7 of
AMP p. 80) over chains up to the branch depth `n`, with modulus `d`, `X = d ^ 2`. Write
`τ = [n] / d`, `P = [n + 1] - τ` for the branch of the dual graph that goes on, `r = p - τ`,
`Q = q - τ` for the two branches of the first graph, and `E` for the weight above the vertex `Y₃`
of depth `n + 3` of the dual graph. Everything is linear in `P`, `τ`, `r`, and
`E = (X² - 3 X + 1) P - X (X - 3) τ - X (2 X - 5) r`.

For `n ≥ 8` the triple point inequality and the positivity of the weight of `V₂` have no common
solution. For `n = 4` and `n = 6` the one-by-one block `u₂ P = X r Q` forces `E < 1`, so `E = 0`
and `X` is confined to a short interval; there the single path above `V₃` soon carries a weight
in `(0, 1)`, or one strictly between `2 cos (π / 8)` and `2 cos (π / 9)`. Both need `X < 5`; for
`n = 6` and `X > 5` the block alone makes the branches differ by more than one.

## Main results

* `SmallIndexSubfactors.weedF_values`: the weights.
* `SmallIndexSubfactors.false_of_weedF_eight_le`: the translates with `n ≥ 8`.
* `SmallIndexSubfactors.weedF_four`, `SmallIndexSubfactors.weedF_six`: the weights for `n = 4, 6`.
* `SmallIndexSubfactors.false_of_weedF_six_five_lt`: `n = 6` above five.
-/

open GapArithmetic

namespace SmallIndexSubfactors

/-- The weights of a translate of the weed F in `P`, `τ`, `r = p - τ` and `Q = q - τ`; here `x`
is the vertex below `Y₃`, and `e`, `w` are the weights above `Y₃` and above `V₃`. -/
theorem weedF_values {d s τ p q p' a₁ a₂ u₁ u₂ u₄ x v₁ v₂ v₃ e w : ℝ} (hd : 0 < d)
    (hpq : p + q = s) (hp' : p' = s - τ) (hp : d * p = d * τ + a₁) (hq : d * q = d * τ + a₂)
    (hu₁ : d * u₁ = a₁) (ha₁ : d * a₁ = p + u₁ + u₂) (ha₂ : d * a₂ = q + u₂ + u₄)
    (hx : d * a₂ = p' + x) (hv₁ : d * u₂ = a₁ + v₁) (hv₂ : d * u₂ = a₂ + v₂)
    (hu₄ : d * u₄ = a₂ + v₃) (he : d * v₃ = x + e) (hw : d * v₃ = u₄ + w) :
    a₁ = d * (p - τ) ∧ a₂ = d * (q - τ) ∧ q - τ = p' - τ - (p - τ) ∧
      u₂ = (d ^ 2 - 2) * (p - τ) - τ ∧ v₁ = d * ((d ^ 2 - 3) * (p - τ) - τ) ∧
      v₂ = d * ((d ^ 2 - 2) * (p - τ) - τ - (q - τ)) ∧ d * v₃ = d ^ 2 * (q - τ) - p' + e ∧
      e = (d ^ 4 - 3 * d ^ 2 + 1) * p' - d ^ 2 * (d ^ 2 - 3) * τ -
        d ^ 2 * (2 * d ^ 2 - 5) * (p - τ) ∧
      d ^ 2 * w = d ^ 2 * (d ^ 2 - 2) * (q - τ) - (d ^ 2 - 1) * (p' - e) := by
  obtain rfl : a₁ = d * (p - τ) := by linarith
  obtain rfl : a₂ = d * (q - τ) := by linarith
  obtain rfl : u₁ = p - τ := mul_left_cancel₀ hd.ne' hu₁
  obtain rfl : u₂ = (d ^ 2 - 2) * (p - τ) - τ := by linear_combination -ha₁
  obtain rfl : x = d ^ 2 * (q - τ) - p' := by linear_combination -hx
  have hv3 : d * v₃ = d ^ 2 * (q - τ) - p' + e := he
  subst hp' hpq
  refine ⟨rfl, rfl, by ring, rfl, by linear_combination -hv₁, by linear_combination -hv₂, hv3,
    ?_, ?_⟩
  · linear_combination -he - d ^ 2 * ha₂ - d * hu₄
  · linear_combination -d ^ 2 * hw - d * hu₄ + (d ^ 2 - 1) * he

/-- A sequence with `x (k + 2) = c x (k + 1) - x k`, `2 ≤ c`, grows from `0 ≤ x 0 ≤ x 1` on. -/
theorem le_of_recurrence {c : ℝ} (hc : 2 ≤ c) {x : ℕ → ℝ}
    (hrec : ∀ k, x (k + 2) = c * x (k + 1) - x k) (h0 : 0 ≤ x 0) (h1 : x 0 ≤ x 1) (k : ℕ) :
    x 1 ≤ x (k + 1) := by
  have h : ∀ m, x 1 ≤ x (m + 1) ∧ x m ≤ x (m + 1) := by
    intro m
    induction m with
    | zero => exact ⟨le_rfl, h1⟩
    | succ m ih =>
      have : x (m + 1) ≤ x (m + 2) := by
        rw [hrec]
        nlinarith [ih.1, ih.2]
      exact ⟨ih.1.trans this, this⟩
  exact (h k).1

/-- No translate of the weed F to a depth `n ≥ 8` with `4 < d ^ 2 ≤ 21 / 4`: the branches of the
first graph would differ by more than one, or the weight of `V₂` would not be positive. -/
theorem false_of_weedF_eight_le {d : ℝ} (hd : 0 < d) (h4 : 4 < d ^ 2) (h5 : d ^ 2 ≤ 21 / 4) {i : ℕ}
    {r Q P : ℝ} (hP : P = cheb d (2 * i + 8) - cheb d (2 * i + 7) / d)
    (hQ : Q = P - cheb d (2 * i + 7) / d - r) (htpo : (r - Q) ^ 2 ≤ 1)
    (he : 0 ≤ (d ^ 4 - 3 * d ^ 2 + 1) * P - d ^ 2 * (d ^ 2 - 3) * (cheb d (2 * i + 7) / d) -
      d ^ 2 * (2 * d ^ 2 - 5) * r)
    (hv₂ : 0 < (d ^ 2 - 2) * r - cheb d (2 * i + 7) / d - Q) : False := by
  have hrec : ∀ k, cheb d (k + 4) = (d ^ 2 - 2) * cheb d (k + 2) - cheb d k := fun k => by
    rw [cheb_add_two, cheb_add_two d (k + 1), cheb_add_two d k]
    ring
  have hgen : ∀ α β : ℝ, ∀ k,
      α * cheb d (2 * (k + 2) + 6) - β * (cheb d (2 * (k + 2) + 5) / d) =
      (d ^ 2 - 2) * (α * cheb d (2 * (k + 1) + 6) - β * (cheb d (2 * (k + 1) + 5) / d)) -
        (α * cheb d (2 * k + 6) - β * (cheb d (2 * k + 5) / d)) := fun α β k => by
    rw [show 2 * (k + 2) + 6 = 2 * k + 6 + 4 by ring, show 2 * (k + 2) + 5 = 2 * k + 5 + 4 by ring,
      hrec (2 * k + 6), hrec (2 * k + 5)]
    ring_nf
  have c3 : cheb d 3 = d * (d ^ 2 - 2) := by rw [cheb_add_two, cheb_two, cheb_one]; ring
  have c4 : cheb d 4 = d ^ 4 - 3 * d ^ 2 + 1 := by rw [cheb_add_two, c3, cheb_two]; ring
  have c5 : cheb d 5 = d * (d ^ 4 - 4 * d ^ 2 + 3) := by rw [cheb_add_two, c4, c3]; ring
  have c6 : cheb d 6 = d ^ 6 - 5 * d ^ 4 + 6 * d ^ 2 - 1 := by rw [cheb_add_two, c5, c4]; ring
  have t5 : cheb d 5 / d = d ^ 4 - 4 * d ^ 2 + 3 := by rw [c5]; field_simp
  have t7 : cheb d 7 / d = (d ^ 2 - 2) * (d ^ 4 - 4 * d ^ 2 + 3) - (d ^ 2 - 2) := by
    rw [hrec 3, c5, c3]; field_simp
  have c8 : cheb d 8 = (d ^ 2 - 2) * (d ^ 6 - 5 * d ^ 4 + 6 * d ^ 2 - 1) -
      (d ^ 4 - 3 * d ^ 2 + 1) := by rw [hrec 4, c6, c4]
  have eS : cheb d (2 * i + 8) = cheb d (2 * (i + 1) + 6) := by ring_nf
  have eT : cheb d (2 * i + 7) = cheb d (2 * (i + 1) + 5) := by ring_nf
  set X := d ^ 2 with hX
  have hX4 : d ^ 4 = X ^ 2 := by rw [hX]; ring
  have hX6 : d ^ 6 = X ^ 3 := by rw [hX]; ring
  simp only [hX4, hX6] at *
  clear_value X
  clear hX4 hX6
  set τ := cheb d (2 * i + 7) / d with hτ
  set δ := Q - r
  have hδ : δ ≤ 1 := le_of_sq_le_sq (by rw [one_pow]; linear_combination htpo) one_pos.le
  have hD : 0 < X * (2 * X - 5) := mul_pos (by linarith) (by linarith)
  have hbase : (X - 2) * P - X * τ ≤ δ * (X * (2 * X - 5)) := by
    subst Q
    linear_combination 2 * he
  have hv : 0 < (X - 3) * P - (X - 1) * τ - (X - 1) * δ := by
    subst Q
    linear_combination 2 * hv₂
  rcases le_or_gt X (118 / 25) with hlo | hhi
  · have key : ((X - 3) * P - (X - 1) * τ) * (X * (2 * X - 5)) - (X - 1) * ((X - 2) * P - X * τ) ≤
        0 := by
      obtain ⟨e, rfl, he0, he1⟩ : ∃ e, X = 4 + e ∧ 0 ≤ e ∧ e ≤ 18 / 25 :=
        ⟨X - 4, by ring, by linarith, by linarith⟩
      have e2 : e ^ 2 ≤ 18 / 25 * e := by nlinarith only [he0, he1]
      have e3 : e ^ 3 ≤ 18 / 25 * e ^ 2 := by nlinarith only [he0, he1, sq_nonneg e]
      have e4 : e ^ 4 ≤ 18 / 25 * e ^ 3 := by nlinarith only [he0, he1, pow_nonneg he0 3]
      have e5 : e ^ 5 ≤ 18 / 25 * e ^ 4 := by nlinarith only [he0, he1, pow_nonneg he0 4]
      have e6 : e ^ 6 ≤ 18 / 25 * e ^ 5 := by nlinarith only [he0, he1, pow_nonneg he0 5]
      have e7 : e ^ 7 ≤ 18 / 25 * e ^ 6 := by nlinarith only [he0, he1, pow_nonneg he0 6]
      have p := fun k => pow_nonneg he0 k
      have h := le_of_recurrence (c := 4 + e - 2)
        (x := fun k => (-((4 + e - 3) * ((4 + e) * (2 * (4 + e) - 5)) -
          (4 + e - 1) * (4 + e - 2))) * cheb d (2 * k + 6) -
          (-(2 * (4 + e - 2) * ((4 + e) * (2 * (4 + e) - 5)) - 2 * (4 + e - 1) ^ 2)) *
            (cheb d (2 * k + 5) / d)) (by linarith) (hgen
        (-((4 + e - 3) * ((4 + e) * (2 * (4 + e) - 5)) - (4 + e - 1) * (4 + e - 2)))
        (-(2 * (4 + e - 2) * ((4 + e) * (2 * (4 + e) - 5)) - 2 * (4 + e - 1) ^ 2)))
        (by
          change (0 : ℝ) ≤ _ * cheb d 6 - _ * (cheb d 5 / d)
          rw [c6, t5]
          ring_nf
          linarith [p 2, p 3, p 4, p 5, p 6, p 7])
        (by
          change _ * cheb d 6 - _ * (cheb d 5 / d) ≤ _ * cheb d 8 - _ * (cheb d 7 / d)
          rw [c6, t5, c8, t7]
          ring_nf
          linarith [p 2, p 3, p 4, p 5, p 6, p 7]) i
      rw [← eS, ← eT, ← hτ, show 2 * 1 + 6 = 8 from rfl, show 2 * 1 + 5 = 7 from rfl, c8, t7,
        show cheb d (2 * i + 8) = P + τ by linarith] at h
      ring_nf at h ⊢
      linarith [p 2, p 3, p 4, p 5, p 6, p 7]
    nlinarith only [key, mul_pos hv hD, mul_le_mul_of_nonneg_left hbase
      (show (0 : ℝ) ≤ X - 1 by linarith)]
  · have key : X * (2 * X - 5) < (X - 2) * P - X * τ := by
      obtain ⟨e, rfl, he0⟩ : ∃ e, X = 118 / 25 + e ∧ 0 ≤ e :=
        ⟨X - 118 / 25, by ring, by linarith⟩
      have p := fun k => pow_nonneg he0 k
      have h := le_of_recurrence (c := 118 / 25 + e - 2)
        (x := fun k => (118 / 25 + e - 2) * cheb d (2 * k + 6) -
          (2 * (118 / 25 + e) - 2) * (cheb d (2 * k + 5) / d)) (by linarith) (hgen
        (118 / 25 + e - 2) (2 * (118 / 25 + e) - 2))
        (by
          change (0 : ℝ) ≤ _ * cheb d 6 - _ * (cheb d 5 / d)
          rw [c6, t5]
          ring_nf
          linarith [p 2, p 3, p 4, p 5, p 6])
        (by
          change _ * cheb d 6 - _ * (cheb d 5 / d) ≤ _ * cheb d 8 - _ * (cheb d 7 / d)
          rw [c6, t5, c8, t7]
          ring_nf
          linarith [p 2, p 3, p 4, p 5, p 6]) i
      rw [← eS, ← eT, ← hτ, show 2 * 1 + 6 = 8 from rfl, show 2 * 1 + 5 = 7 from rfl, c8, t7,
        show cheb d (2 * i + 8) = P + τ by linarith] at h
      ring_nf at h ⊢
      linarith [p 2, p 3, p 4, p 5, p 6]
    nlinarith only [key, hbase, mul_le_mul_of_nonneg_right hδ hD.le]

/-- The positive root of `X r² + b r = c` with `c ≥ 0` is exceeded only by numbers where the
left side exceeds `c`. -/
theorem le_quadratic_of_le {X b c r R : ℝ} (hX : 0 ≤ X) (hc : 0 ≤ c) (hr : 0 < r) (hR : r ≤ R)
    (h : X * r ^ 2 + b * r = c) : c ≤ X * R ^ 2 + b * R := by
  have hb : 0 ≤ X * r + b := nonneg_of_mul_nonneg_right (by linarith [h]) hr
  nlinarith [mul_nonneg (sub_nonneg.2 hR)
    (add_nonneg (mul_nonneg hX (hr.le.trans hR)) hb)]

/-- The one-by-one block fixes `r` as a root of a quadratic: either nothing is above `Y₃` and
`N = X (2 X - 5) r` solves the equation below, or `N - 1` makes its left side nonnegative, where
`N = (X² - 3 X + 1) P - X (X - 3) τ`. -/
theorem weedF_quadratic {X P τ r Q e N : ℝ} (hX : 5 / 2 < X) (hc : 0 ≤ τ * P) (hr : 0 < r)
    (hQ : Q = P - τ - r) (hone : ((X - 2) * r - τ) * P = X * r * Q)
    (he : e = N - X * (2 * X - 5) * r) (he0 : e = 0 ∨ 1 ≤ e) :
    (e = 0 ∧ N ^ 2 + (X * τ - 2 * P) * (2 * X - 5) * N - X * τ * P * (2 * X - 5) ^ 2 = 0) ∨
      0 ≤ (N - 1) ^ 2 + (X * τ - 2 * P) * (2 * X - 5) * (N - 1) -
        X * τ * P * (2 * X - 5) ^ 2 := by
  have hquad : X * r ^ 2 + (X * τ - 2 * P) * r = τ * P := by
    subst Q
    linear_combination hone
  have hD : 0 < X * (2 * X - 5) := mul_pos (by linarith) (by linarith)
  rcases he0 with he0 | he1
  · refine Or.inl ⟨he0, ?_⟩
    obtain rfl : N = X * (2 * X - 5) * r := by linarith
    linear_combination X * (2 * X - 5) ^ 2 * hquad
  · refine Or.inr ?_
    have hR : r ≤ (N - 1) / (X * (2 * X - 5)) := (le_div_iff₀ hD).2 (by linarith)
    have h := mul_le_mul_of_nonneg_left (le_quadratic_of_le (by linarith) hc hr hR hquad)
      (mul_nonneg hD.le hD.le)
    generalize hRdef : (N - 1) / (X * (2 * X - 5)) = R at h
    obtain rfl : N = X * (2 * X - 5) * R + 1 := by
      rw [← hRdef, mul_div_cancel₀ _ hD.ne']
      ring
    refine nonneg_of_mul_nonneg_right ?_ (show 0 < X by linarith)
    linear_combination h

/-- The weed F for `n = 4`: nothing is above `Y₃`, and the weight above the single vertex above
`V₃` lies in `(0, 1)`. -/
theorem weedF_four {X P τ r Q e dv w : ℝ} (h4 : 4 < X) (h5 : X < 5) (hP : P = X ^ 2 - 4 * X + 3)
    (hτ : τ = X - 2) (hr : 0 < r) (hQ : Q = P - τ - r)
    (hone : ((X - 2) * r - τ) * P = X * r * Q)
    (he : e = (X ^ 2 - 3 * X + 1) * P - X * (X - 3) * τ - X * (2 * X - 5) * r)
    (he0 : e = 0 ∨ 1 ≤ e) (hdv : dv = X * Q - P + e)
    (hw : X * w = X * (X - 2) * Q - (X - 1) * (P - e)) :
    0 < w ∧ X * w < 2 * dv ∧ 0 < X * w - dv ∧ (X * w - dv) ^ 2 < X := by
  have hD : 0 < X * (2 * X - 5) := mul_pos (by linarith) (by linarith)
  rcases weedF_quadratic (by linarith) (by subst P τ; nlinarith) hr hQ hone he he0 with
    ⟨rfl, hG⟩ | h
  swap
  · exfalso
    subst P τ
    obtain ⟨t, rfl, ht0, ht1⟩ : ∃ t, X = 4 + t ∧ 0 < t ∧ t ≤ 1 :=
      ⟨X - 4, by ring, by linarith, by linarith⟩
    have q : ∀ k m, m ≤ k → t ^ k ≤ t ^ m := fun k m hkm => pow_le_pow_of_le_one ht0.le ht1 hkm
    ring_nf at h
    linarith [q 2 1 (by omega), q 3 2 (by omega), q 4 2 (by omega), q 5 2 (by omega),
      q 6 2 (by omega), q 7 2 (by omega), q 8 2 (by omega)]
  have hN : X * (2 * X - 5) * r = (X ^ 2 - 3 * X + 1) * P - X * (X - 3) * τ := by linarith
  subst P τ Q
  obtain ⟨t, rfl, ht0⟩ : ∃ t, X = 4 + t ∧ 0 < t := ⟨X - 4, by ring, by linarith⟩
  have ha : 969 / 1000 < t := by
    by_contra hle
    rw [not_lt] at hle
    have up : ∀ k m, k = m + 1 → t ^ k ≤ 969 / 1000 * t ^ m := fun k m hk => by
      rw [hk, pow_succ']
      exact mul_le_mul_of_nonneg_right hle (pow_nonneg ht0.le m)
    have p := fun k => pow_nonneg ht0.le k
    ring_nf at hG
    linarith [up 1 0 rfl, up 2 1 rfl, up 3 2 rfl, up 4 3 rfl, up 5 4 rfl, up 6 5 rfl, up 7 6 rfl,
      up 8 7 rfl, p 1, p 2, p 3, p 4]
  have hb : t < 4847 / 5000 := by
    by_contra hle
    rw [not_lt] at hle
    have lo : ∀ k m, k = m + 1 → 4847 / 5000 * t ^ m ≤ t ^ k := fun k m hk => by
      rw [hk, pow_succ']
      exact mul_le_mul_of_nonneg_right hle (pow_nonneg ht0.le m)
    have p := fun k => pow_nonneg ht0.le k
    ring_nf at hG
    linarith [lo 1 0 rfl, lo 2 1 rfl, lo 3 2 rfl, lo 4 3 rfl, lo 5 4 rfl, lo 6 5 rfl, lo 7 6 rfl,
      lo 8 7 rfl, p 1, p 2, p 3, p 4]
  obtain ⟨u, rfl, hu0, hu1⟩ : ∃ u, t = 969 / 1000 + u ∧ 0 ≤ u ∧ u ≤ 4 / 10000 :=
    ⟨t - 969 / 1000, by ring, by linarith, by linarith⟩
  have sm : ∀ k m, k = m + 1 → u ^ k ≤ 4 / 10000 * u ^ m := fun k m hk => by
    rw [hk, pow_succ']
    exact mul_le_mul_of_nonneg_right hu1 (pow_nonneg hu0 m)
  have p := fun k => pow_nonneg hu0 k
  generalize hY : 4 + (969 / 1000 + u) = Y at *
  have eQ : Y * (2 * Y - 5) * (Y ^ 2 - 4 * Y + 3 - (Y - 2) - r) =
      (Y ^ 2 - 2 * Y - 1) * (Y ^ 2 - 4 * Y + 3) - Y * (Y - 2) * (Y - 2) := by
    linear_combination -hN
  have ew : Y * (2 * Y - 5) * w = (Y - 2) * ((Y ^ 2 - 2 * Y - 1) * (Y ^ 2 - 4 * Y + 3) -
      Y * (Y - 2) * (Y - 2)) - (Y - 1) * (2 * Y - 5) * (Y ^ 2 - 4 * Y + 3) := by
    linear_combination (2 * Y - 5) * hw + (Y - 2) * eQ
  have ev : Y * (2 * Y - 5) * dv = Y * ((Y ^ 2 - 2 * Y - 1) * (Y ^ 2 - 4 * Y + 3) -
      Y * (Y - 2) * (Y - 2)) - Y * (2 * Y - 5) * (Y ^ 2 - 4 * Y + 3) := by
    linear_combination Y * (2 * Y - 5) * hdv + Y * eQ
  have hwb : 1462 / 1000 < w ∧ w < 1466 / 1000 := by
    constructor <;> refine lt_of_mul_lt_mul_left (a := Y * (2 * Y - 5)) ?_ hD.le <;>
      · rw [ew]
        subst hY
        ring_nf
        linarith [sm 2 1 rfl, sm 3 2 rfl, sm 4 3 rfl, sm 5 4 rfl, sm 6 5 rfl, p 2, p 3, p 4, p 5,
          p 6]
  have hdvb : 5078 / 1000 < dv ∧ dv < 5086 / 1000 := by
    constructor <;> refine lt_of_mul_lt_mul_left (a := Y * (2 * Y - 5)) ?_ hD.le <;>
      · rw [ev]
        subst hY
        ring_nf
        linarith [sm 2 1 rfl, sm 3 2 rfl, sm 4 3 rfl, sm 5 4 rfl, sm 6 5 rfl, p 2, p 3, p 4, p 5,
          p 6]
  have hY5 : 49690 / 10000 ≤ Y ∧ Y ≤ 49694 / 10000 := ⟨by linarith, by linarith⟩
  obtain ⟨hw0, hw1⟩ := hwb
  obtain ⟨hv0, hv1⟩ := hdvb
  have hlo : 0 < Y * w - dv := by nlinarith only [hw0, hw1, hv0, hv1, hY5.1, hY5.2]
  have hhi : Y * w - dv ≤ 2208 / 1000 := by nlinarith only [hw0, hw1, hv0, hv1, hY5.1, hY5.2]
  refine ⟨by linarith, by nlinarith only [hw0, hw1, hv0, hv1, hY5.1, hY5.2], hlo, ?_⟩
  nlinarith only [pow_le_pow_left₀ hlo.le hhi 2, hY5.1]

/-- The weed F for `n = 6`: nothing is above `Y₃`, and `X` lies in a short interval. -/
theorem weedF_six_interval {X P τ r Q e : ℝ} (h4 : 4 < X) (h5 : X < 5)
    (hP : P = X ^ 3 - 6 * X ^ 2 + 10 * X - 4) (hτ : τ = X ^ 2 - 4 * X + 3) (hr : 0 < r)
    (hQ : Q = P - τ - r) (hone : ((X - 2) * r - τ) * P = X * r * Q)
    (he : e = (X ^ 2 - 3 * X + 1) * P - X * (X - 3) * τ - X * (2 * X - 5) * r)
    (he0 : e = 0 ∨ 1 ≤ e) : e = 0 ∧ 49826 / 10000 < X ∧ X < 49831 / 10000 := by
  rcases weedF_quadratic (by linarith) (mul_nonneg (by subst τ; nlinarith)
      (by subst P; nlinarith [mul_pos (sub_pos.2 h4) (sub_pos.2 h4)])) hr hQ hone he he0 with
    ⟨rfl, hG⟩ | h
  swap
  · exfalso
    subst P τ
    obtain ⟨t, rfl, ht0, ht1⟩ : ∃ t, X = 4 + t ∧ 0 < t ∧ t < 1 :=
      ⟨X - 4, by ring, by linarith, by linarith⟩
    have q : ∀ k m, m ≤ k → t ^ k ≤ t ^ m :=
      fun k m hkm => pow_le_pow_of_le_one ht0.le ht1.le hkm
    have q4 : t ^ 4 < t ^ 3 := pow_lt_pow_right_of_lt_one₀ ht0 ht1 (by norm_num)
    ring_nf at h
    linarith [q 3 0 (by omega), q 3 1 (by omega), q 3 2 (by omega), q 5 3 (by omega),
      q 6 3 (by omega), q 7 3 (by omega), q 8 3 (by omega), q 9 3 (by omega), q 10 3 (by omega)]
  subst P τ
  obtain ⟨t, rfl, ht0⟩ : ∃ t, X = 4 + t ∧ 0 < t := ⟨X - 4, by ring, by linarith⟩
  have ha : 4913 / 5000 < t := by
    by_contra hle
    rw [not_lt] at hle
    have up : ∀ k m, k = m + 1 → t ^ k ≤ 4913 / 5000 * t ^ m := fun k m hk => by
      rw [hk, pow_succ']
      exact mul_le_mul_of_nonneg_right hle (pow_nonneg ht0.le m)
    have p := fun k => pow_nonneg ht0.le k
    ring_nf at hG
    linarith [up 1 0 rfl, up 2 1 rfl, up 3 2 rfl, up 4 3 rfl, up 5 4 rfl, up 6 5 rfl, up 7 6 rfl,
      up 8 7 rfl, up 9 8 rfl, up 10 9 rfl, p 1, p 2, p 3, p 4, p 5]
  have hb : t < 9831 / 10000 := by
    by_contra hle
    rw [not_lt] at hle
    have lo : ∀ k m, k = m + 1 → 9831 / 10000 * t ^ m ≤ t ^ k := fun k m hk => by
      rw [hk, pow_succ']
      exact mul_le_mul_of_nonneg_right hle (pow_nonneg ht0.le m)
    have p := fun k => pow_nonneg ht0.le k
    ring_nf at hG
    linarith [lo 1 0 rfl, lo 2 1 rfl, lo 3 2 rfl, lo 4 3 rfl, lo 5 4 rfl, lo 6 5 rfl, lo 7 6 rfl,
      lo 8 7 rfl, lo 9 8 rfl, lo 10 9 rfl, p 1, p 2, p 3, p 4, p 5]
  exact ⟨rfl, by linarith, by linarith⟩

/-- The weed F for `n = 6`: nothing is above `Y₃`, the path above `V₃` is a single one for two
steps, its third weight lies in `(37 / 20, 1873 / 1000)`, and `V₁`, `V₂` weigh more than
`21 d / 10`. -/
theorem weedF_six {X P τ r Q e dv w : ℝ} (h4 : 4 < X) (h5 : X < 5)
    (hP : P = X ^ 3 - 6 * X ^ 2 + 10 * X - 4) (hτ : τ = X ^ 2 - 4 * X + 3) (hr : 0 < r)
    (hQ : Q = P - τ - r) (hone : ((X - 2) * r - τ) * P = X * r * Q)
    (he : e = (X ^ 2 - 3 * X + 1) * P - X * (X - 3) * τ - X * (2 * X - 5) * r)
    (he0 : e = 0 ∨ 1 ≤ e) (hdv : dv = X * Q - P + e)
    (hw : X * w = X * (X - 2) * Q - (X - 1) * (P - e)) :
    (0 < w ∧ X * w < 2 * dv ∧ X * w - dv < 42 / 5) ∧
      (0 < X * w - dv ∧ X * w - dv < 2 * w) ∧
      (X * ((X - 1) * w - dv) < 2 * (X * w - dv) ∧ 37 / 20 < (X - 1) * w - dv ∧
        (X - 1) * w - dv < 1873 / 1000) ∧
      21 / 10 < (X - 2) * r - τ - Q ∧ 21 / 10 < (X - 3) * r - τ := by
  have hD : 0 < X * (2 * X - 5) := mul_pos (by linarith) (by linarith)
  obtain ⟨rfl, hX0, hX1⟩ := weedF_six_interval h4 h5 hP hτ hr hQ hone he he0
  have hN : X * (2 * X - 5) * r = (X ^ 2 - 3 * X + 1) * P - X * (X - 3) * τ := by linarith
  subst P τ Q
  clear hone he he0
  obtain ⟨u, rfl, hu0, hu1⟩ : ∃ u, X = 4 + (4913 / 5000 + u) ∧ 0 ≤ u ∧ u ≤ 5 / 10000 :=
    ⟨X - 4 - 4913 / 5000, by ring, by linarith, by linarith⟩
  have sm : ∀ k m, k = m + 1 → u ^ k ≤ 5 / 10000 * u ^ m := fun k m hk => by
    rw [hk, pow_succ']
    exact mul_le_mul_of_nonneg_right hu1 (pow_nonneg hu0 m)
  have p := fun k => pow_nonneg hu0 k
  generalize hY : 4 + (4913 / 5000 + u) = Y at *
  have eQ : Y * (2 * Y - 5) * (Y ^ 3 - 6 * Y ^ 2 + 10 * Y - 4 - (Y ^ 2 - 4 * Y + 3) - r) =
      (Y ^ 2 - 2 * Y - 1) * (Y ^ 3 - 6 * Y ^ 2 + 10 * Y - 4) -
        Y * (Y - 2) * (Y ^ 2 - 4 * Y + 3) := by
    linear_combination -hN
  have ew : Y * (2 * Y - 5) * w = (Y - 2) * ((Y ^ 2 - 2 * Y - 1) *
      (Y ^ 3 - 6 * Y ^ 2 + 10 * Y - 4) - Y * (Y - 2) * (Y ^ 2 - 4 * Y + 3)) -
      (Y - 1) * (2 * Y - 5) * (Y ^ 3 - 6 * Y ^ 2 + 10 * Y - 4) := by
    linear_combination (2 * Y - 5) * hw + (Y - 2) * eQ
  have ev : Y * (2 * Y - 5) * dv = Y * ((Y ^ 2 - 2 * Y - 1) *
      (Y ^ 3 - 6 * Y ^ 2 + 10 * Y - 4) - Y * (Y - 2) * (Y ^ 2 - 4 * Y + 3)) -
      Y * (2 * Y - 5) * (Y ^ 3 - 6 * Y ^ 2 + 10 * Y - 4) := by
    linear_combination Y * (2 * Y - 5) * hdv + Y * eQ
  have hwb : 378 / 100 < w ∧ w < 380 / 100 := by
    constructor <;> refine lt_of_mul_lt_mul_left (a := Y * (2 * Y - 5)) ?_ hD.le <;>
      · rw [ew]
        subst hY
        ring_nf
        linarith [sm 2 1 rfl, sm 3 2 rfl, sm 4 3 rfl, sm 5 4 rfl, sm 6 5 rfl, sm 7 6 rfl, p 2, p 3,
          p 4, p 5, p 6, p 7]
  have hdvb : 1321 / 100 < dv ∧ dv < 1325 / 100 := by
    constructor <;> refine lt_of_mul_lt_mul_left (a := Y * (2 * Y - 5)) ?_ hD.le <;>
      · rw [ev]
        subst hY
        ring_nf
        linarith [sm 2 1 rfl, sm 3 2 rfl, sm 4 3 rfl, sm 5 4 rfl, sm 6 5 rfl, sm 7 6 rfl, p 2, p 3,
          p 4, p 5, p 6, p 7]
  have hy : 37 / 20 < (Y - 1) * w - dv ∧ (Y - 1) * w - dv < 1873 / 1000 := by
    constructor <;> refine lt_of_mul_lt_mul_left (a := Y * (2 * Y - 5)) ?_ hD.le <;>
      · rw [show Y * (2 * Y - 5) * ((Y - 1) * w - dv) =
          (Y - 1) * (Y * (2 * Y - 5) * w) - Y * (2 * Y - 5) * dv by ring, ew, ev]
        subst hY
        ring_nf
        linarith [sm 2 1 rfl, sm 3 2 rfl, sm 4 3 rfl, sm 5 4 rfl, sm 6 5 rfl, sm 7 6 rfl, p 2, p 3,
          p 4, p 5, p 6, p 7]
  have hv : 21 / 10 < (Y - 2) * r - (Y ^ 2 - 4 * Y + 3) -
      (Y ^ 3 - 6 * Y ^ 2 + 10 * Y - 4 - (Y ^ 2 - 4 * Y + 3) - r) ∧
      21 / 10 < (Y - 3) * r - (Y ^ 2 - 4 * Y + 3) := by
    constructor <;> refine lt_of_mul_lt_mul_left (a := Y * (2 * Y - 5)) ?_ hD.le
    · rw [show Y * (2 * Y - 5) * ((Y - 2) * r - (Y ^ 2 - 4 * Y + 3) -
          (Y ^ 3 - 6 * Y ^ 2 + 10 * Y - 4 - (Y ^ 2 - 4 * Y + 3) - r)) =
          (Y - 1) * (Y * (2 * Y - 5) * r) -
            Y * (2 * Y - 5) * (Y ^ 3 - 6 * Y ^ 2 + 10 * Y - 4) by ring, hN]
      subst hY
      ring_nf
      linarith [sm 2 1 rfl, sm 3 2 rfl, sm 4 3 rfl, sm 5 4 rfl, sm 6 5 rfl, sm 7 6 rfl, p 2, p 3,
        p 4, p 5, p 6, p 7]
    · rw [show Y * (2 * Y - 5) * ((Y - 3) * r - (Y ^ 2 - 4 * Y + 3)) =
          (Y - 3) * (Y * (2 * Y - 5) * r) - Y * (2 * Y - 5) * (Y ^ 2 - 4 * Y + 3) by ring, hN]
      subst hY
      ring_nf
      linarith [sm 2 1 rfl, sm 3 2 rfl, sm 4 3 rfl, sm 5 4 rfl, sm 6 5 rfl, sm 7 6 rfl, p 2, p 3,
        p 4, p 5, p 6, p 7]
  obtain ⟨hw0, hw1⟩ := hwb
  obtain ⟨hv0, hv1⟩ := hdvb
  obtain ⟨hy0, hy1⟩ := hy
  have hY5 : Y < 49831 / 10000 + 1 / 10000 ∧ 49825 / 10000 < Y := ⟨by linarith, by linarith⟩
  refine ⟨⟨by linarith, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, hy0, hy1⟩, hv⟩ <;>
    nlinarith only [hw0, hw1, hv0, hv1, hy0, hy1, hY5.1, hY5.2]

/-- No translate of the weed F to the depth `n = 6` with `5 < X`: the one-by-one block makes the
branches of the first graph differ by more than one. -/
theorem false_of_weedF_six_five_lt {X P τ r Q : ℝ} (h5 : 5 < X)
    (hP : P = X ^ 3 - 6 * X ^ 2 + 10 * X - 4) (hτ : τ = X ^ 2 - 4 * X + 3) (hr : 0 < r)
    (hQ : Q = P - τ - r) (hone : ((X - 2) * r - τ) * P = X * r * Q)
    (htpo : (r - Q) ^ 2 ≤ 1) : False := by
  have hquad : X * r ^ 2 + (X * τ - 2 * P) * r = τ * P := by
    subst Q
    linear_combination hone
  obtain ⟨t, rfl, ht⟩ : ∃ t, X = 5 + t ∧ 0 < t := ⟨X - 5, by ring, by linarith⟩
  have p := fun k => pow_nonneg ht.le k
  have hc : 0 ≤ τ * P := by
    subst P τ
    ring_nf
    linarith [p 1, p 2, p 3, p 4, p 5]
  have hb : 0 ≤ (5 + t) * r + ((5 + t) * τ - 2 * P) :=
    nonneg_of_mul_nonneg_right (by linarith [hquad, hc]) hr
  have hR : P - τ - 1 ≤ 2 * r := by
    have := le_of_sq_le_sq (a := Q - r) (b := (1 : ℝ)) (by linear_combination htpo) one_pos.le
    linarith
  have hR0 : 0 ≤ P - τ - 1 := by
    subst P τ
    ring_nf
    linarith [p 2, p 3]
  have h : (5 + t) * (P - τ - 1) ^ 2 + 2 * ((5 + t) * τ - 2 * P) * (P - τ - 1) ≤ 4 * (τ * P) := by
    nlinarith only [hquad, mul_nonneg (sub_nonneg.2 hR)
      (add_nonneg (mul_nonneg (show (0 : ℝ) ≤ 5 + t by linarith) hR0) (add_nonneg hb hb))]
  subst P τ
  ring_nf at h
  linarith [p 2, p 3, p 4, p 5, p 6, p 7]

end SmallIndexSubfactors
