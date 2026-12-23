import Canon.Lemmas.QuantumGroup.SixJ.TriangleAtRoot
import Canon.RepresentationTheory.QuantumGroup.SixJ.Racah
import Canon.TuraevViro.Coefficient

/-!
# The squares of the quantum 6j-symbols at roots of unity

At `q = exp (2πi/r)`, `r` odd, the square of the quantum `6j`-symbol of six admissible even colours
is a quotient of Kauffman–Lins coefficients.

## Main results

* `Published3.turaevViroSixJSymbol_sq`
-/

namespace Published3

open QuantumGroup TuraevViro

/-- The Racah sum is homogeneous: the factorials in its terms have one argument more above than
below. -/
theorem racahSum_pow_mul {x : ℂ} (hx : x ≠ 0) (F : ℕ → ℂ) {a b c d e f : ℕ} (h₁ : Even (a + b + c))
    (h₂ : Even (a + e + f)) (h₃ : Even (b + d + f)) (h₄ : Even (c + d + e)) :
    racahSum (fun n => x ^ n * F n) a b c d e f = x * racahSum F a b c d e f := by
  rw [Nat.even_iff] at h₁ h₂ h₃ h₄
  simp only [racahSum, Finset.mul_sum, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  have h : z = (∑ i, (z - racahFaceSum a b c d e f i)) + ∑ i, (racahQuadSum a b c d e f i - z) := by
    simp only [racahFaceSum, racahQuadSum, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.cons_val,
      Finset.mem_Icc, max_le_iff, le_min_iff] at hz ⊢
    obtain ⟨⟨⟨l₁, l₂⟩, l₃, l₄⟩, u₁, u₂, u₃⟩ := hz
    omega
  have h' := congrArg (x ^ ·) h
  simp only [pow_add] at h'
  rw [pow_succ, mul_mul_mul_comm, ← h', mul_assoc (x ^ z), mul_left_comm, mul_div_mul_left _ _
    (pow_ne_zero _ hx), mul_left_comm, mul_div_assoc]

/-- **The square of the quantum `6j`-symbol** at `q = exp (2πi/r)`: that of the tetrahedral
coefficient over the trihedral coefficients of the four faces. -/
theorem turaevViroSixJSymbol_sq {r : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) {A : ℂˣ}
    (hA : A ^ 2 = turaevViroRoot r) {a b c d e f : ℕ}
    (h₁ : IsAdmissibleTuraevViroTriple r a b c) (h₂ : IsAdmissibleTuraevViroTriple r b d f)
    (h₃ : IsAdmissibleTuraevViroTriple r a e f) (h₄ : IsAdmissibleTuraevViroTriple r c d e) :
    turaevViroSixJSymbol r a b c d e f ^ 2 =
      tet A a b c d e f ^ 2 / (theta A a b c * theta A a e f * theta A b d f * theta A c d e) := by
  have hne : ∀ n < r, balancedFactorial (turaevViroRoot r) n ≠ 0 := fun n hn =>
    balancedFactorial_turaevViroRoot_ne_zero hr hn
  have hsq (x : ℂ) : (x ^ (1 / 2 : ℂ)) ^ 2 = x := by
    rw [← Complex.cpow_nat_mul]
    norm_num
  have hζ : (turaevViroZeta r : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (turaevViroZeta_pos_of_three_le r hr3).ne'
  obtain ⟨e1, e2, e3, e4⟩ : Even (a + b + c) ∧ Even (a + e + f) ∧ Even (b + d + f) ∧
      Even (c + d + e) := by
    have ev : ∀ {n}, n ∈ turaevViroColors r → Even n := fun h => (Finset.mem_filter.1 h).2
    exact ⟨((ev h₁.1).add (ev h₁.2.1)).add (ev h₁.2.2.1),
      ((ev h₃.1).add (ev h₃.2.1)).add (ev h₃.2.2.1), ((ev h₂.1).add (ev h₂.2.1)).add (ev h₂.2.2.1),
      ((ev h₄.1).add (ev h₄.2.1)).add (ev h₄.2.2.1)⟩
  rw [turaevViroSixJSymbol, racahSum_pow_mul hζ _ e1 e2 e3 e4, mul_left_comm, ← mul_assoc,
    ← mul_assoc]
  simp only [triangleCoefficient_turaevViroRoot, mul_pow, hsq]
  obtain ⟨m1, m2, m3, p1, p2, p3, p4⟩ := h₁
  obtain ⟨-, m4, m6, q1, q2, q3, q4⟩ := h₂
  obtain ⟨-, m5, -, s1, s2, s3, s4⟩ := h₃
  obtain ⟨-, -, -, t1, t2, t3, t4⟩ := h₄
  simp only [turaevViroColors, Finset.mem_filter, Finset.mem_range,
    Nat.even_iff] at m1 m2 m3 m4 m5 m6
  have hI : (Complex.I ^ (a + b + c + d + e + f)) ^ 2 = 1 := by
    obtain ⟨n, hn⟩ : ∃ n, a + b + c + d + e + f = 2 * n := ⟨(a + b + c + d + e + f) / 2, by omega⟩
    rw [hn, ← pow_mul, mul_comm, ← mul_assoc, pow_mul, show 2 * 2 = 4 from rfl, Complex.I_pow_four,
      one_pow]
  rw [hI, mul_one, ← mul_pow, mul_inv_cancel₀ hζ, one_pow, one_mul]
  have hF (n : ℕ) : QuantumGroup.qFactorial (turaevViroRoot r) n =
      balancedFactorial (turaevViroRoot r) n := rfl
  simp only [tet, theta, racahSum, racahQuadSum, racahFaceSum, hA, hF,
    Fin.prod_univ_four, Fin.prod_univ_three, Matrix.cons_val]
  rw [show (a + b + d + e) / 2 - (a + b + c) / 2 = (d + e - c) / 2 by omega,
    show (a + c + d + f) / 2 - (a + b + c) / 2 = (d + f - b) / 2 by omega,
    show (b + c + e + f) / 2 - (a + b + c) / 2 = (e + f - a) / 2 by omega,
    show (a + b + d + e) / 2 - (a + e + f) / 2 = (b + d - f) / 2 by omega,
    show (a + c + d + f) / 2 - (a + e + f) / 2 = (c + d - e) / 2 by omega,
    show (b + c + e + f) / 2 - (a + e + f) / 2 = (b + c - a) / 2 by omega,
    show (a + b + d + e) / 2 - (b + d + f) / 2 = (a + e - f) / 2 by omega,
    show (a + c + d + f) / 2 - (b + d + f) / 2 = (a + c - b) / 2 by omega,
    show (b + c + e + f) / 2 - (b + d + f) / 2 = (c + e - d) / 2 by omega,
    show (a + b + d + e) / 2 - (c + d + e) / 2 = (a + b - c) / 2 by omega,
    show (a + c + d + f) / 2 - (c + d + e) / 2 = (a + f - e) / 2 by omega,
    show (b + c + e + f) / 2 - (c + d + e) / 2 = (b + f - d) / 2 by omega]
  simp only [Nat.add_comm c a, Nat.add_comm f a, Nat.add_comm f b,
    Nat.add_comm e c]
  have hT : (-1 : ℂ) ^ ((a + b + c) / 2) * (-1) ^ ((a + e + f) / 2) * (-1) ^ ((b + d + f) / 2) *
      (-1) ^ ((c + d + e) / 2) = 1 := by
    rw [← pow_add, ← pow_add, ← pow_add]
    exact Even.neg_one_pow (Nat.even_iff.2 (by omega))
  have n1 := hne a (by omega)
  have n2 := hne b (by omega)
  have n3 := hne c (by omega)
  have n4 := hne d (by omega)
  have n5 := hne e (by omega)
  have n6 := hne f (by omega)
  have s1 := hne ((a + b + c) / 2 + 1) (by omega)
  have s2 := hne ((a + e + f) / 2 + 1) (by omega)
  have s3 := hne ((b + d + f) / 2 + 1) (by omega)
  have s4 := hne ((c + d + e) / 2 + 1) (by omega)
  have x1 := hne ((a + b - c) / 2) (by omega)
  have x2 := hne ((b + c - a) / 2) (by omega)
  have x3 := hne ((a + c - b) / 2) (by omega)
  have y1 := hne ((a + e - f) / 2) (by omega)
  have y2 := hne ((e + f - a) / 2) (by omega)
  have y3 := hne ((a + f - e) / 2) (by omega)
  have z1 := hne ((b + d - f) / 2) (by omega)
  have z2 := hne ((d + f - b) / 2) (by omega)
  have z3 := hne ((b + f - d) / 2) (by omega)
  have w1 := hne ((c + d - e) / 2) (by omega)
  have w2 := hne ((d + e - c) / 2) (by omega)
  have w3 := hne ((c + e - d) / 2) (by omega)
  simp only [min_assoc, ← mul_assoc]
  generalize Finset.sum (Finset.Icc (_ : ℕ) _) (_ : ℕ → ℂ) = S
  generalize (-1 : ℂ) ^ ((a + b + c) / 2) = u1 at *
  generalize (-1 : ℂ) ^ ((a + e + f) / 2) = u2 at *
  generalize (-1 : ℂ) ^ ((b + d + f) / 2) = u3 at *
  generalize (-1 : ℂ) ^ ((c + d + e) / 2) = u4 at *
  generalize balancedFactorial (turaevViroRoot r) = F at *
  have hu : u1 ≠ 0 ∧ u2 ≠ 0 ∧ u3 ≠ 0 ∧ u4 ≠ 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp at hT
  obtain ⟨v1, v2, v3, v4⟩ := hu
  field_simp
  linear_combination S ^ 2 * hT

/-- At an odd level three even colours are admissible for the symbols at `exp (2πi/r)` if they are
admissible. -/
theorem isAdmissibleTuraevViroTriple {r i j k : ℕ} (h : Admissible r i j k)
    (hi : i ∈ turaevViroColors r) (hj : j ∈ turaevViroColors r) (hk : k ∈ turaevViroColors r) :
    IsAdmissibleTuraevViroTriple r i j k := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h8⟩ := h
  exact ⟨hi, hj, hk, by omega, by omega, by omega, by omega⟩

end Published3
