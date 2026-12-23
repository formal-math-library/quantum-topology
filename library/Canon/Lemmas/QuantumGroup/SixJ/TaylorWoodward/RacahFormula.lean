import Canon.RepresentationTheory.QuantumGroup.SixJ.Unitary
import Canon.TuraevViro.HalfIntegerAdmissible
import Canon.Lemmas.SixJ.EdgeAlgebra
import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.SineProduct
import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.Shape

/-!
# Racah's formula at a level in scaled variables

At the level `r` the shape of six spins is `(j + 1/2) / r`.  Its marks are `(T + 3/2) / r` for the
face sums `T` and `(Q + 2) / r` for the three pair sums and `r - 2`.  The symbol is a triangle
factor times the alternating sum of the values of an analytic summand at `(z + 2) / r`.
-/

noncomputable section

open Complex Finset SixJ

namespace QuantumGroup.SixJAsymptotic

variable {r : ℕ} {j : Fin 6 → ℚ} {T Q : Fin 4 → ℕ}

/-- The shape of six spins at the level `r`. -/
def scaledShape (r : ℕ) (j : Fin 6 → ℚ) (i : Fin 6) : ℝ := ((j i : ℝ) + 1 / 2) / r

/-- The lower and upper integral bounds of Racah's sum at the level `r`. -/
structure IsLevelSums (r : ℕ) (j : Fin 6 → ℚ) (T Q : Fin 4 → ℕ) : Prop where
  face : ∀ a, faceSum j a = T a
  pair : ∀ c : Fin 3, pairSum j c = Q c.castSucc
  last : Q 3 + 2 = r
  le : ∀ a c, T a ≤ Q c
  le_add : ∀ a c, Q c + 2 ≤ T a + r

/-- Admissible spins have such bounds. -/
theorem exists_isLevelSums (h : TuraevViro.HalfInteger.IsAdmissibleSixTuple r (j 0) (j 1) (j 2)
    (j 3) (j 4) (j 5)) : ∃ T Q, IsLevelSums r j T Q := by
  obtain ⟨⟨⟨n0, n1, n2, ⟨hn, -, -⟩, e0, e1, e2⟩, ⟨a1, a2, a3⟩, ⟨s0, hs0⟩, b0⟩,
    ⟨⟨-, n3, n5, -, -, e3, e5⟩, ⟨c1, c2, c3⟩, ⟨s2, hs2⟩, b2⟩,
    ⟨⟨-, n4, -, -, -, e4, -⟩, ⟨d1, d2, d3⟩, ⟨s1, hs1⟩, b1⟩, ⟨-, ⟨f1, f2, f3⟩, ⟨s3, hs3⟩, b3⟩⟩ := h
  have hpos : ∀ i, 0 ≤ j i := fun i => by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, e0, e1, e2, e3, e4, e5] <;>
      positivity
  have hr : 2 ≤ r := by omega
  have p0 := hpos 0; have p1 := hpos 1; have p2 := hpos 2
  have p3 := hpos 3; have p4 := hpos 4; have p5 := hpos 5
  have hle : ∀ a c, faceSum j a ≤ pairSum j c := fun a c => by
    fin_cases a <;> fin_cases c <;> simp [faceSum, pairSum] <;> linarith
  have hadd : ∀ a c, pairSum j c + 2 ≤ faceSum j a + r := fun a c => by
    fin_cases a <;> fin_cases c <;> simp [faceSum, pairSum] <;> linarith
  have hr' : ∀ a, faceSum j a ≤ (r : ℚ) - 2 := fun a => by
    fin_cases a <;> simp [faceSum] <;> linarith
  have hT : ∀ a, ∃ n : ℕ, faceSum j a = n := fun a => by
    have key : ∀ s : ℤ, faceSum j a = s → ∃ n : ℕ, faceSum j a = n := fun s hs => by
      refine ⟨s.toNat, ?_⟩
      have h0 : (0 : ℚ) ≤ s := hs ▸ (by fin_cases a <;> simp [faceSum] <;> linarith)
      rw [hs, ← Int.cast_natCast, Int.toNat_of_nonneg (by exact_mod_cast h0)]
    fin_cases a
    exacts [key s0 (by simp [faceSum]; linarith), key s1 (by simp [faceSum]; linarith),
      key s2 (by simp [faceSum]; linarith), key s3 (by simp [faceSum]; linarith)]
  choose T hT using hT
  have hQ : ∀ c, ∃ n : ℕ, pairSum j c = n := fun c => by
    have key : ∀ s : ℤ, pairSum j c = s → ∃ n : ℕ, pairSum j c = n := fun s hs => by
      refine ⟨s.toNat, ?_⟩
      have h0 : (0 : ℚ) ≤ s := hs ▸ le_trans (hT 0 ▸ Nat.cast_nonneg _) (hle 0 c)
      rw [hs, ← Int.cast_natCast, Int.toNat_of_nonneg (by exact_mod_cast h0)]
    fin_cases c
    · refine key (s0 + s3 - n2) ?_
      simp [pairSum, e0, e1, e2, e3, e4] at hs0 hs3 ⊢; linarith
    · refine key (s0 + s2 - n1) ?_
      simp [pairSum, e0, e1, e2, e3, e5] at hs0 hs2 ⊢; linarith
    · refine key (s0 + s1 - n0) ?_
      simp [pairSum, e0, e1, e2, e4, e5] at hs0 hs1 ⊢; linarith
  choose Q hQ using hQ
  refine ⟨T, Fin.snoc Q (r - 2), hT, fun c => by rw [hQ]; simp, ?_, fun a c => ?_, fun a c => ?_⟩
  · simp [Fin.snoc]; omega
  · induction c using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      have := hr' a
      rw [hT, show (r : ℚ) - 2 = ((r - 2 : ℕ) : ℚ) by rw [Nat.cast_sub hr]; norm_num] at this
      exact_mod_cast this
    | cast c =>
      simp only [Fin.snoc_castSucc]
      have := hle a c
      rw [hT, hQ] at this
      exact_mod_cast this
  · induction c using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; omega
    | cast c =>
      simp only [Fin.snoc_castSucc]
      have := hadd a c
      rw [hT, hQ] at this
      exact_mod_cast this

namespace IsLevelSums

variable (h : IsLevelSums r j T Q)
include h

theorem two_le : 2 ≤ r := by have := h.last; omega

theorem mul_markTau (a : Fin 4) : (r : ℝ) * markTau (scaledShape r j) a = T a + 3 / 2 := by
  have hr : (r : ℝ) ≠ 0 := by exact_mod_cast (by have := h.two_le; omega : r ≠ 0)
  have := congrArg (fun x : ℚ => (x : ℝ)) (h.face a)
  fin_cases a <;> simp [faceSum] at this <;> simp [markTau, scaledShape, ← this] <;> field_simp <;>
    ring

theorem mul_markKappa (c : Fin 4) : (r : ℝ) * markKappa (scaledShape r j) c = Q c + 2 := by
  have hr : (r : ℝ) ≠ 0 := by exact_mod_cast (by have := h.two_le; omega : r ≠ 0)
  induction c using Fin.lastCases with
  | last => simp [markKappa, ← h.last]
  | cast c =>
    have := congrArg (fun x : ℚ => (x : ℝ)) (h.pair c)
    fin_cases c <;> simp [pairSum] at this <;> simp [markKappa, scaledShape, ← this] <;>
      field_simp <;> ring

theorem sum_eq : Q 0 + Q 1 + Q 2 = T 0 + T 1 + T 2 + T 3 := by
  have := sum_faceSum (l := j)
  simp only [h.face, h.pair, Fin.sum_univ_four, Fin.sum_univ_three] at this
  exact_mod_cast this.symm

end IsLevelSums

/-- The summand, continued analytically in the scaled variable. -/
def summand (r : ℕ) (b : Fin 6 → ℝ) (w : ℂ) : ℂ :=
  (∏ a, invGamma r (r * (w - markTau b a) + 1 / 2)) *
    ∏ c, invGamma r (r * ((markKappa b c : ℂ) - w) + 1)

/-- The products of sines in the four triangle coefficients. -/
def triangleSines (r : ℕ) (T Q : Fin 4 → ℕ) : ℝ :=
  (∏ a, ∏ c : Fin 3, sineProd r (Q c.castSucc - T a)) / ∏ a, sineProd r (T a + 1)

theorem sineFactorial_eq (r n : ℕ) :
    sineFactorial r n = sineProd r n / Real.sin (Real.pi / r) ^ n := by
  rw [sineFactorial, sineProd, prod_div_distrib, prod_const, card_range]

namespace IsLevelSums

variable (h : IsLevelSums r j T Q)
include h

/-- Outside `[max T, min Q]` the summand vanishes at integers. -/
theorem summand_eq_zero {z : ℕ} (hz : (∃ a, z < T a) ∨ ∃ c, Q c < z) :
    summand r (scaledShape r j) (((z : ℂ) + 2) / r) = 0 := by
  have hr : (r : ℂ) ≠ 0 := by exact_mod_cast (by have := h.two_le; omega : r ≠ 0)
  rcases hz with ⟨a, ha⟩ | ⟨c, hc⟩
  · refine mul_eq_zero_of_left (prod_eq_zero (mem_univ a) ?_) _
    have : (r : ℂ) * markTau (scaledShape r j) a = T a + 3 / 2 := by
      simpa using congrArg (fun x : ℝ => (x : ℂ)) (h.mul_markTau a)
    rw [mul_sub, this, mul_div_cancel₀ _ hr,
      show (z : ℂ) + 2 - (T a + 3 / 2) + 1 / 2 = -((T a - z - 1 : ℕ) : ℂ) by
        rw [Nat.cast_sub (by omega), Nat.cast_sub ha.le]; push_cast; ring, invGamma_neg_natCast]
  · refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ c) ?_)
    have : (r : ℂ) * markKappa (scaledShape r j) c = Q c + 2 := by
      simpa using congrArg (fun x : ℝ => (x : ℂ)) (h.mul_markKappa c)
    rw [mul_sub, this, mul_div_cancel₀ _ hr,
      show (Q c : ℂ) + 2 - (z + 2) + 1 = -((z - Q c - 1 : ℕ) : ℂ) by
        rw [Nat.cast_sub (by omega), Nat.cast_sub hc.le]; push_cast; ring, invGamma_neg_natCast]

/-- A term of Racah's sum. -/
theorem racahTerm_eq {z : ℕ} (hT : ∀ a, T a ≤ z) (hQ : ∀ c, z ≤ Q c) :
    ((sineFactorial r (z + 1) / ((∏ a, sineFactorial r (z - T a)) *
        ∏ c : Fin 3, sineFactorial r (Q c.castSucc - z)) : ℝ) : ℂ) =
      (sineProd r (r - 1) / Real.sin (Real.pi / r) * (Real.pi / r) ^ 8 : ℝ) *
        summand r (scaledShape r j) (((z : ℂ) + 2) / r) := by
  have h2 := h.two_le
  have hz3 : z + 2 ≤ r := by have := hQ 3; have := h.last; omega
  have hr : (r : ℂ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hval : ∀ n, n + 1 < r → invGamma r (n + 1) = ((r / Real.pi / sineProd r n : ℝ) : ℂ) :=
    fun n hn => by
      have hp : (sineProd r n : ℂ) ≠ 0 := ofReal_ne_zero.2 (sineProd_pos (by omega)).ne'
      rw [ofReal_div, ofReal_div, eq_div_iff hp, invGamma_natCast_add_one hn]
      norm_cast
  have hτ : ∀ a, invGamma r (r * (((z : ℂ) + 2) / r - markTau (scaledShape r j) a) + 1 / 2) =
      ((r / Real.pi / sineProd r (z - T a) : ℝ) : ℂ) := fun a => by
    have e : (r : ℂ) * markTau (scaledShape r j) a = T a + 3 / 2 := by
      simpa using congrArg (fun x : ℝ => (x : ℂ)) (h.mul_markTau a)
    rw [← hval _ (by have := hT a; omega), mul_sub, e, mul_div_cancel₀ _ hr]
    congr 1
    rw [Nat.cast_sub (hT a)]; ring
  have hκ : ∀ c, invGamma r (r * ((markKappa (scaledShape r j) c : ℂ) - ((z : ℂ) + 2) / r) + 1) =
      ((r / Real.pi / sineProd r (Q c - z) : ℝ) : ℂ) := fun c => by
    have e : (r : ℂ) * markKappa (scaledShape r j) c = Q c + 2 := by
      simpa using congrArg (fun x : ℝ => (x : ℂ)) (h.mul_markKappa c)
    have hlt : Q c - z + 1 < r := by
      obtain ⟨a, -, ha⟩ := Finset.exists_max_image univ T univ_nonempty
      have := h.le_add a c; have := hT a; have := hQ c; omega
    rw [← hval _ hlt, mul_sub, e, mul_div_cancel₀ _ hr]
    congr 1
    rw [Nat.cast_sub (hQ c)]; ring
  simp only [summand, hτ, hκ, ← ofReal_prod, ← ofReal_mul]
  congr 1
  have hs : 0 < Real.sin (Real.pi / r) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ (by positivity)]
    have : (2 : ℝ) ≤ r := by exact_mod_cast h2
    nlinarith [Real.pi_pos]
  have hrefl := sineProd_mul_sineProd_reflect (r := r) (n := z + 1) (by omega)
  have p0 := sineProd_pos (r := r) (n := r - 1 - (z + 1)) (by omega)
  have hq3 : Q 3 - z = r - 1 - (z + 1) := by have := h.last; omega
  rw [← eq_div_iff p0.ne'] at hrefl
  simp only [sineFactorial_eq, Fin.prod_univ_four, Fin.prod_univ_three, hrefl]
  simp only [show (0 : Fin 3).castSucc = (0 : Fin 4) from rfl,
    show (1 : Fin 3).castSucc = (1 : Fin 4) from rfl,
    show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl, hq3]
  have hpow : Real.sin (Real.pi / r) ^ (z + 1) * Real.sin (Real.pi / r) ^ 0 =
      Real.sin (Real.pi / r) * (Real.sin (Real.pi / r) ^ (z - T 0) *
        Real.sin (Real.pi / r) ^ (z - T 1) * Real.sin (Real.pi / r) ^ (z - T 2) *
        Real.sin (Real.pi / r) ^ (z - T 3) * (Real.sin (Real.pi / r) ^ (Q 0 - z) *
        Real.sin (Real.pi / r) ^ (Q 1 - z) * Real.sin (Real.pi / r) ^ (Q 2 - z))) := by
    simp only [← pow_add, ← pow_succ']
    congr 1
    have := h.sum_eq
    have := hT 0; have := hT 1; have := hT 2; have := hT 3
    have := hQ 0; have := hQ 1; have := hQ 2
    omega
  rw [pow_zero, mul_one] at hpow
  rw [hpow]
  have := Real.pi_ne_zero
  have : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  field_simp

theorem sin_pi_div_pos : 0 < Real.sin (Real.pi / r) := by
  have : (2 : ℝ) ≤ r := by exact_mod_cast h.two_le
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ (by linarith)]
  nlinarith [Real.pi_pos]

theorem sineFactorial_nonneg {n : ℕ} (hn : n < r) : 0 ≤ sineFactorial r n := by
  rw [sineFactorial_eq]
  exact div_nonneg (sineProd_pos hn).le (pow_nonneg h.sin_pi_div_pos.le _)

/-- The product of the four triangle coefficients. -/
theorem triangle_eq {F : Fin 4 → ℝ}
    (hF : ∀ a, F a = (sineFactorial r (Q 0 - T (![3, 2, 1, 0] a)) *
      sineFactorial r (Q 1 - T (![2, 3, 0, 1] a)) * sineFactorial r (Q 2 - T (![1, 0, 3, 2] a))) /
      sineFactorial r (T a + 1)) :
    √(F 0) * √(F 1) * √(F 2) * √(F 3) = Real.sin (Real.pi / r) ^ 2 * √(triangleSines r T Q) := by
  have hlt : ∀ a c, Q c - T a < r := fun a c => by
    have := h.le_add a c; have := h.two_le; omega
  have hT1 : ∀ a, T a + 1 < r := fun a => by have := h.le a 3; have := h.last; omega
  have hpos : ∀ a, 0 ≤ F a := fun a => by
    rw [hF]
    exact div_nonneg (mul_nonneg (mul_nonneg (h.sineFactorial_nonneg (hlt _ _))
      (h.sineFactorial_nonneg (hlt _ _))) (h.sineFactorial_nonneg (hlt _ _)))
      (h.sineFactorial_nonneg (hT1 a))
  rw [← Real.sqrt_mul (hpos 0), ← Real.sqrt_mul (mul_nonneg (hpos 0) (hpos 1)),
    ← Real.sqrt_mul (mul_nonneg (mul_nonneg (hpos 0) (hpos 1)) (hpos 2))]
  set s := Real.sin (Real.pi / r)
  have hs : 0 < s := h.sin_pi_div_pos
  rw [show √(F 0 * F 1 * F 2 * F 3) = √((s ^ 2) ^ 2 * triangleSines r T Q) from ?_,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg s)]
  congr 1
  have hpow : ∏ a, s ^ (T a + 1) = (s ^ 2) ^ 2 * ∏ a, ∏ c : Fin 3, s ^ (Q c.castSucc - T a) := by
    simp only [prod_pow_eq_pow_sum, ← pow_mul, ← pow_add]
    congr 1
    simp only [Fin.sum_univ_four, Fin.sum_univ_three, show (0 : Fin 3).castSucc = (0 : Fin 4) from
      rfl, show (1 : Fin 3).castSucc = (1 : Fin 4) from rfl,
      show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl]
    have := h.sum_eq
    have l := h.le
    have := l 0 0; have := l 0 1; have := l 0 2; have := l 1 0; have := l 1 1; have := l 1 2
    have := l 2 0; have := l 2 1; have := l 2 2; have := l 3 0; have := l 3 1; have := l 3 2
    omega
  have e : F 0 * F 1 * F 2 * F 3 = (∏ a, ∏ c : Fin 3, sineFactorial r (Q c.castSucc - T a)) /
      ∏ a, sineFactorial r (T a + 1) := by
    simp only [hF, Fin.prod_univ_four, Fin.prod_univ_three, Matrix.cons_val, div_mul_div_comm,
      show (0 : Fin 3).castSucc = (0 : Fin 4) from rfl,
      show (1 : Fin 3).castSucc = (1 : Fin 4) from rfl,
      show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl]
    congr 1
    ring
  have hN : ∏ a, ∏ c : Fin 3, s ^ (Q c.castSucc - T a) ≠ 0 :=
    prod_ne_zero_iff.2 fun a _ => prod_ne_zero_iff.2 fun c _ => pow_ne_zero _ hs.ne'
  rw [e]
  simp only [sineFactorial_eq, prod_div_distrib, triangleSines]
  rw [show Real.sin (Real.pi / r) = s from rfl, hpow]
  field_simp

/-- **Racah's formula at a level.** -/
theorem unitarySixJ_eq : (unitarySixJ r j : ℂ) =
    (Real.sin (Real.pi / r) * sineProd r (r - 1) * (Real.pi / r) ^ 8 *
        √(triangleSines r T Q) : ℝ) *
      ∑ z ∈ Finset.Icc (univ.sup T) (univ.inf' univ_nonempty Q),
        (-1 : ℂ) ^ z * summand r (scaledShape r j) (((z : ℂ) + 2) / r) := by
  set s := Real.sin (Real.pi / r) with hsdef
  have hs : 0 < s := h.sin_pi_div_pos
  set S := fun z : ℕ => (-1 : ℝ) ^ z * sineFactorial r (z + 1) /
    ((∏ a, sineFactorial r (z - T a)) * ∏ c : Fin 3, sineFactorial r (Q c.castSucc - z)) with hS
  have hnat : ∀ (x : ℚ) (n : ℕ), x = n → ⌊x⌋₊ = n := fun x n hx => by rw [hx, Nat.floor_natCast]
  have hslot : ∀ (x : ℚ) a (c : Fin 3), x = pairSum j c - faceSum j a →
      ⌊x⌋₊ = Q c.castSucc - T a := fun x a c hx => hnat _ _ (by
    rw [hx, h.pair, h.face, Nat.cast_sub (h.le a _)])
  have hracah : unitarySixJ r j = s ^ 2 * √(triangleSines r T Q) *
      ∑ z ∈ Finset.Icc (max (max (T 0) (T 1)) (max (T 2) (T 3))) (min (Q 0) (min (Q 1) (Q 2))),
        S z := by
    unfold unitarySixJ racahFormula
    dsimp only
    simp only [hslot (j 0 + j 1 - j 2) 3 0 (by simp [faceSum, pairSum]; ring),
      hslot (j 0 - j 1 + j 2) 2 1 (by simp [faceSum, pairSum]; ring),
      hslot (-j 0 + j 1 + j 2) 1 2 (by simp [faceSum, pairSum]; ring),
      hslot (j 0 + j 4 - j 5) 2 0 (by simp [faceSum, pairSum]; ring),
      hslot (j 0 - j 4 + j 5) 3 1 (by simp [faceSum, pairSum]; ring),
      hslot (-j 0 + j 4 + j 5) 0 2 (by simp [faceSum, pairSum]; ring),
      hslot (j 3 + j 1 - j 5) 1 0 (by simp [faceSum, pairSum]; ring),
      hslot (j 3 - j 1 + j 5) 0 1 (by simp [faceSum, pairSum]; ring),
      hslot (-j 3 + j 1 + j 5) 3 2 (by simp [faceSum, pairSum]; ring),
      hslot (j 3 + j 4 - j 2) 0 0 (by simp [faceSum, pairSum]; ring),
      hslot (j 3 - j 4 + j 2) 1 1 (by simp [faceSum, pairSum]; ring),
      hslot (-j 3 + j 4 + j 2) 2 2 (by simp [faceSum, pairSum]; ring),
      hnat (j 0 + j 1 + j 2) (T 0) (h.face 0), hnat (j 0 + j 4 + j 5) (T 1) (h.face 1),
      hnat (j 3 + j 1 + j 5) (T 2) (h.face 2), hnat (j 3 + j 4 + j 2) (T 3) (h.face 3),
      hnat (j 0 + j 1 + j 3 + j 4) _ (h.pair 0), hnat (j 0 + j 2 + j 3 + j 5) _ (h.pair 1),
      hnat (j 1 + j 2 + j 4 + j 5) _ (h.pair 2)]
    rw [← h.triangle_eq (F := fun a => (sineFactorial r (Q 0 - T (![3, 2, 1, 0] a)) *
      sineFactorial r (Q 1 - T (![2, 3, 0, 1] a)) * sineFactorial r (Q 2 - T (![1, 0, 3, 2] a))) /
      sineFactorial r (T a + 1)) fun a => rfl]
    congr 1
  have hTs : ∀ a, T a ≤ univ.sup T := fun a => le_sup (mem_univ a)
  have hQr : ∀ c, univ.inf' univ_nonempty Q ≤ Q c := fun c => inf'_le _ (mem_univ c)
  have hm : univ.sup T = max (max (T 0) (T 1)) (max (T 2) (T 3)) :=
    le_antisymm (Finset.sup_le fun a _ => by fin_cases a <;> simp)
      (max_le (max_le (hTs 0) (hTs 1)) (max_le (hTs 2) (hTs 3)))
  have hcut : ∑ z ∈ Finset.Icc (univ.sup T) (min (Q 0) (min (Q 1) (Q 2))), S z =
      ∑ z ∈ Finset.Icc (univ.sup T) (univ.inf' univ_nonempty Q), S z := by
    refine (sum_subset (fun z hz => ?_) fun z hz hz' => ?_).symm
    · rw [Finset.mem_Icc] at hz ⊢
      exact ⟨hz.1, le_min (hz.2.trans (hQr 0)) (le_min (hz.2.trans (hQr 1)) (hz.2.trans (hQr 2)))⟩
    · rw [Finset.mem_Icc] at hz hz'
      push Not at hz'
      obtain ⟨c, -, hc⟩ := exists_mem_eq_inf' univ_nonempty Q
      have h3 := hz' hz.1
      rw [hc] at h3
      have h2 := h.two_le
      have hz4 : r ≤ z + 1 := by
        have := hz.2; simp only [le_min_iff] at this
        have := h.last
        fin_cases c <;> simp at h3 <;> omega
      have : sineFactorial r (z + 1) = 0 := by
        rw [sineFactorial, prod_eq_zero (i := r - 1) (mem_range.2 (by omega))]
        rw [show ((r - 1 : ℕ) : ℝ) + 1 = r by rw [Nat.cast_sub (by omega)]; ring,
          mul_div_cancel_right₀ _ (by exact_mod_cast (by omega : r ≠ 0)), Real.sin_pi, zero_div]
      simp [S, this]
  rw [hracah, ← hm, hcut, ofReal_mul, ofReal_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [Finset.mem_Icc] at hz
  have := h.racahTerm_eq (fun a => (hTs a).trans hz.1) (fun c => hz.2.trans (hQr c))
  simp only [hS, mul_div_assoc, ofReal_mul, ofReal_pow, ofReal_neg, ofReal_one, this]
  have : (Real.sin (Real.pi / r) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  simp only [← hsdef, ofReal_mul, ofReal_div, ofReal_pow] at *
  field_simp

end IsLevelSums

end QuantumGroup.SixJAsymptotic
