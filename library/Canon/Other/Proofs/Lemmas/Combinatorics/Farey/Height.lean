import Canon.Other.Proofs.Lemmas.Combinatorics.Farey

/-!
# The height change of a flip in the Farey model

A triangle of cusps has the weight `turn a b c`, the product of its three determinants. A flip of
the diagonal `a c` of a quadrilateral `a, b, c, d` changes the total weight by `flipDelta a b c d`.
Around a pentagon these changes are linearly related, with positive coefficients: this makes two
descending flips with a common triangle join below their common start. Two edges between the same
two faces never both descend.

## Main results

* `Canon.FareyCusp.pentagon_flipDelta`
* `Canon.FareyCusp.flipDelta_neg_of_pentagon`
* `Canon.FareyCusp.not_both_flipDelta_nonpos`
* `Canon.FareyCusp.isEdge_of_forall_excess_nonneg`
-/

namespace Canon.FareyCusp

variable {a b c d e : FareyCusp}

/-- The change of weight when the diagonal `a c` of the quadrilateral `a, b, c, d` becomes
`b d`. -/
def flipDelta (a b c d : FareyCusp) : ℤ := turn a b d + turn b c d - (turn a b c + turn a c d)

/-- Flipping back changes the weight by the opposite amount. -/
lemma flipDelta_rotate (a b c d : FareyCusp) : flipDelta b c d a = -flipDelta a b c d := by
  simp only [flipDelta, turn, det]; ring

/-- The two linear relations between the changes of weight around a pentagon. -/
lemma pentagon_flipDelta (a b c d e : FareyCusp) :
    flipDelta a b c e * turn a c d =
        flipDelta a c d e * turn a b c + flipDelta a b c d * turn a c e ∧
      flipDelta a b d e * turn a c d =
        flipDelta a c d e * turn a b d + flipDelta a b c d * turn a d e := by
  constructor <;> (simp only [flipDelta, turn, det]; ring)

/-- In a pentagon with both diagonals at `a`, of which neither ascends and one descends, both
second flips descend strictly. -/
lemma flipDelta_neg_of_pentagon (habc : sbtw a b c) (hacd : sbtw a c d) (hade : sbtw a d e)
    (h₁ : flipDelta a b c d ≤ 0) (h₂ : flipDelta a c d e ≤ 0)
    (hlt : flipDelta a b c d < 0 ∨ flipDelta a c d e < 0) :
    flipDelta a b c e < 0 ∧ flipDelta a b d e < 0 := by
  have p₁ : 0 < turn a b c := habc
  have p₂ : 0 < turn a c d := hacd
  have p₃ : 0 < turn a d e := hade
  have p₄ : 0 < turn a c e := sbtw_trans_right hacd hade
  have p₅ : 0 < turn a b d := sbtw_trans_right habc hacd
  obtain ⟨e₁, e₂⟩ := pentagon_flipDelta a b c d e
  constructor <;> rcases hlt with hlt | hlt
  all_goals by_contra hn
  all_goals push Not at hn
  · nlinarith [mul_nonneg hn p₂.le, mul_neg_of_neg_of_pos hlt p₄,
      mul_nonpos_of_nonpos_of_nonneg h₂ p₁.le]
  · nlinarith [mul_nonneg hn p₂.le, mul_neg_of_neg_of_pos hlt p₁,
      mul_nonpos_of_nonpos_of_nonneg h₁ p₄.le]
  · nlinarith [mul_nonneg hn p₂.le, mul_neg_of_neg_of_pos hlt p₃,
      mul_nonpos_of_nonpos_of_nonneg h₂ p₅.le]
  · nlinarith [mul_nonneg hn p₂.le, mul_neg_of_neg_of_pos hlt p₅,
      mul_nonpos_of_nonpos_of_nonneg h₁ p₃.le]

/-- The change of weight in the six lengths of the quadrilateral. -/
lemma flipDelta_mul_abs_det (habc : sbtw a b c) (hacd : sbtw a c d) :
    |det a c| * flipDelta a b c d =
      |det a b| * |det b c| * (|det c d| ^ 2 + |det d a| ^ 2 - |det a c| ^ 2) +
        |det c d| * |det d a| * (|det a b| ^ 2 + |det b c| ^ 2 - |det a c| ^ 2) := by
  have q₁ : 0 < turn a b d := sbtw_trans_right habc hacd
  have q₂ : 0 < turn b c d :=
    sbtw_cyclic_right (sbtw_trans_right (sbtw_cyclic_left hacd) (sbtw_cyclic_right habc))
  have p₁ : 0 < turn a b c := habc
  have p₂ : 0 < turn a c d := hacd
  have hp : |det a c| * |det b d| = |det a b| * |det c d| + |det d a| * |det b c| := by
    have hsum := det_plucker a b c d
    rw [← abs_mul, ← abs_mul, ← abs_mul]
    have key : 0 ≤ det a b * det c d * (det a d * det b c) := by
      have hbd : det b d ≠ 0 := fun h₀ => by simp [turn, h₀] at q₁
      have h₁ : turn a b d * turn b c d =
          det b d ^ 2 * (det a b * det c d * (det a d * det b c)) := by
        simp only [turn, det]; ring
      exact (pos_of_mul_pos_right (h₁ ▸ mul_pos q₁ q₂) (sq_nonneg _)).le
    have h₀ : det a c * det b d = det a b * det c d + det a d * det b c := by linarith
    rw [h₀, det_swap a d, neg_mul, abs_neg]
    rcases (mul_nonneg_iff.1 key) with ⟨x, y⟩ | ⟨x, y⟩
    · rw [abs_of_nonneg x, abs_of_nonneg y, abs_of_nonneg (add_nonneg x y)]
    · rw [abs_of_nonpos x, abs_of_nonpos y, abs_of_nonpos (add_nonpos x y)]; ring
  have e : ∀ x y z : FareyCusp, 0 < turn x y z →
      turn x y z = |det x y| * |det y z| * |det z x| := fun x y z h => by
    rw [← abs_mul, ← abs_mul, ← turn, abs_of_pos h]
  rw [flipDelta, e a b d q₁, e b c d q₂, e a b c p₁, e a c d p₂, det_swap a c, det_swap b d,
    abs_neg, abs_neg]
  linear_combination (|det a b| * |det d a| + |det b c| * |det c d|) * hp

/-- Two edges of lengths `x, y` between the same two faces, whose third sides have lengths `u, v`,
do not both have a flip that does not ascend. -/
lemma not_both_flipDelta_nonpos {x y u v : ℤ} (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (h₁ : y * u * (y ^ 2 + v ^ 2 - x ^ 2) + y * v * (y ^ 2 + u ^ 2 - x ^ 2) ≤ 0)
    (h₂ : x * u * (x ^ 2 + v ^ 2 - y ^ 2) + x * v * (x ^ 2 + u ^ 2 - y ^ 2) ≤ 0) : False := by
  have k₁ : u * (y ^ 2 + v ^ 2 - x ^ 2) + v * (y ^ 2 + u ^ 2 - x ^ 2) ≤ 0 :=
    nonpos_of_mul_nonpos_right (a := y) (by linarith) hy
  have k₂ : u * (x ^ 2 + v ^ 2 - y ^ 2) + v * (x ^ 2 + u ^ 2 - y ^ 2) ≤ 0 :=
    nonpos_of_mul_nonpos_right (a := x) (by linarith) hx
  nlinarith [mul_pos (mul_pos hu hv) (add_pos hu hv)]

/-- How far the cusp `x` lies beyond the triangle `a, b, c`: zero at its vertices, and the change
of weight of the flip when `x` is the opposite vertex of a neighbour. -/
def excess (a b c x : FareyCusp) : ℤ := turn x b c + turn a x c + turn a b x - turn a b c

/-- The excess is unchanged by rotating the triangle. -/
lemma excess_rotate (a b c x : FareyCusp) : excess b c a x = excess a b c x := by
  simp only [excess, turn, det]; ring

/-- Across a side whose flip does not descend the excess grows: seen from `a, b, c` a cusp beyond
`a c` is at least as far as seen from the neighbour `a, c, d`. -/
lemma excess_nonneg_of_neighbour {x : FareyCusp} (habc : sbtw a b c) (hacd : sbtw a c d)
    (hx : sbtw a c x) (hd : 0 ≤ flipDelta a b c d) (h : 0 ≤ excess a c d x) :
    0 ≤ excess a b c x := by
  have key : excess a b c x * turn a c d =
      excess a c d x * turn a b c + flipDelta a b c d * turn a c x := by
    simp only [excess, flipDelta, turn, det]; ring
  have p₁ : 0 < turn a b c := habc
  have p₂ : 0 < turn a c d := hacd
  have p₃ : 0 < turn a c x := hx
  refine nonneg_of_mul_nonneg_left ?_ p₂
  rw [key]
  positivity

/-- A triangle beyond which no cusp has negative excess has a Farey edge as side, hence, by
rotation, is a Farey triangle. -/
theorem isEdge_of_forall_excess_nonneg (habc : sbtw a b c) (h : ∀ x, 0 ≤ excess a b c x) :
    IsEdge a b := by
  set T := turn a b c with hTdef
  have hT : 0 < T := habc
  -- the excess plus `T`, as a quadratic form of the vector of `x`
  let P : ℤ → ℤ → ℤ := fun n d =>
    (n * b.den - d * b.num) * det b c * (c.num * d - c.den * n) +
      (a.num * d - a.den * n) * (n * c.den - d * c.num) * det c a +
      det a b * (b.num * d - b.den * n) * (n * a.den - d * a.num)
  have hP : ∀ x : FareyCusp, P x.num x.den = excess a b c x + T := fun x => by
    simp only [P, excess, hTdef, turn, det]; ring
  have hprim : ∀ n d : ℤ, IsCoprime n d → T ≤ P n d := fun n d hc => by
    obtain ⟨e, he, hn, hd⟩ := exists_ofVec n d hc
    have := hP (ofVec n d hc)
    rw [hn, hd] at this
    have he' : P (e * n) (e * d) = e * e * P n d := by simp only [P]; ring
    rw [he', he, one_mul] at this
    linarith [h (ofVec n d hc)]
  have hne : ∀ n d : ℤ, (n, d) ≠ (0, 0) → T ≤ P n d := fun n d hnd => by
    have hg : 0 < Int.gcd n d := Nat.pos_of_ne_zero fun h₀ => hnd (by
      obtain ⟨rfl, rfl⟩ := Int.gcd_eq_zero_iff.1 h₀; rfl)
    obtain ⟨n', d', hc, hn, hd⟩ := Int.exists_gcd_one hg
    generalize (Int.gcd n d : ℕ) = g at hg hn hd
    have e : P n d = (g : ℤ) ^ 2 * P n' d' := by
      subst hn hd
      simp only [P]; ring
    have := hprim n' d' (Int.isCoprime_iff_gcd_eq_one.2 hc)
    have : (1 : ℤ) ≤ (g : ℤ) ^ 2 := one_le_pow₀ (by exact_mod_cast hg)
    rw [e]
    nlinarith
  have hab : a ≠ b := fun e => by subst e; simp [hTdef, turn] at hT
  have hD : det a b ≠ 0 := det_ne_zero_iff.2 hab
  by_contra hedge
  have hD2 : 2 ≤ |det a b| := by
    have := Int.one_le_abs hD
    rcases eq_or_lt_of_le this with e | e
    · exact absurd ((abs_eq one_pos.le).1 e.symm) hedge
    · omega
  set B := P (a.num + b.num) (a.den + b.den) - 2 * T with hB
  have hcomb : ∀ s t : ℤ, P (s * a.num + t * b.num) (s * a.den + t * b.den) =
      T * (s * s + t * t) + B * (s * t) := fun s t => by
    simp only [P, hB, hTdef, turn, det]; ring
  have hvec : ∀ s : ℤ, s = 1 ∨ s = -1 → (a.num + s * b.num, a.den + s * b.den) ≠ (0, 0) :=
    fun s _ h₀ => by
      simp only [Prod.mk.injEq] at h₀
      exact hD (by rw [det]; linear_combination b.den * h₀.1 - b.num * h₀.2)
  have hB₁ : -T ≤ B := by
    have := hne _ _ (hvec 1 (Or.inl rfl))
    simp only [one_mul] at this
    linarith
  have hB₂ : B ≤ T := by
    have h₁ := hne _ _ (hvec (-1) (Or.inr rfl))
    have h₂ := hcomb 1 (-1)
    simp only [one_mul, neg_mul, mul_neg] at h₁ h₂
    linarith
  obtain ⟨x, y, hxy⟩ := a.coprime
  set D := det a b with hDdef
  set α := x * b.num + y * b.den
  -- a multiple of `D` close to `α`
  obtain ⟨m, hm⟩ : ∃ m : ℤ, 2 * |m * D - α| ≤ |D| := by
    have hr₀ : 0 ≤ α % D := Int.emod_nonneg α hD
    have hr : α % D < |D| := Int.emod_lt_abs α hD
    have hqr := Int.mul_ediv_add_emod α D
    rcases le_or_gt (2 * (α % D)) |D| with h' | h'
    · exact ⟨α / D,
          by rw [show α / D * D - α = -(α % D) by linarith, abs_neg, abs_of_nonneg hr₀]; exact h'⟩
    · refine ⟨α / D + (if 0 < D then 1 else -1), ?_⟩
      split
      next hpos =>
        rw [abs_of_pos hpos] at hr h' ⊢
        rw [abs_of_nonneg (by linarith)]; linarith
      next hneg =>
        have hneg' : D < 0 := lt_of_le_of_ne (not_lt.1 hneg) hD
        rw [abs_of_neg hneg'] at hr h' ⊢
        rw [abs_of_nonneg (by linarith)]; linarith
  set s := m * D - α
  have hz : IsCoprime (m * a.num - y) (m * a.den + x) :=
    ⟨-a.den, a.num, by linear_combination hxy⟩
  have hlow := hprim _ _ hz
  have hscale : D ^ 2 * P (m * a.num - y) (m * a.den + x) = T * (s * s + 1) + B * s := by
    have h₁ := hcomb s 1
    have e₁ : s * a.num + 1 * b.num = D * (m * a.num - y) := by
      simp only [s, α, hDdef, det]; linear_combination -b.num * hxy
    have e₂ : s * a.den + 1 * b.den = D * (m * a.den + x) := by
      simp only [s, α, hDdef, det]; linear_combination -b.den * hxy
    rw [e₁, e₂] at h₁
    have e₃ : ∀ k n d : ℤ, P (k * n) (k * d) = k ^ 2 * P n d := fun k n d => by
      simp only [P]; ring
    rw [e₃] at h₁
    linarith
  clear_value P B s α
  have hBs : B * s ≤ T * |s| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨hB₁, hB₂⟩) (abs_nonneg s)
  have hDsq : D ^ 2 = |D| ^ 2 := (sq_abs D).symm
  have hssq : s * s = |s| * |s| := (abs_mul_abs_self s).symm
  have h₃ : T * |D| ^ 2 ≤ T * (|s| * |s| + |s| + 1) := by
    have h₄ := mul_le_mul_of_nonneg_left hlow (sq_nonneg D)
    rw [hscale, hssq, hDsq] at h₄
    linarith
  have h₅ := le_of_mul_le_mul_left h₃ hT
  have h₆ : |s| * |s| * 4 ≤ |D| * |D| :=
    le_of_eq_of_le (by ring) (mul_self_le_mul_self (by positivity) hm)
  linarith [mul_le_mul_of_nonneg_left hD2 (abs_nonneg D), sq |D|]

end Canon.FareyCusp
