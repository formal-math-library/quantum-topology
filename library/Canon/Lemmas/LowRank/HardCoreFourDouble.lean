import Canon.Lemmas.LowRank.Basic
import Canon.Lemmas.LowRank.PrimeData

/-!
# Modular data of rank four with a Galois double transposition

Let `N`, `S`, `d`, `θ` be congruence data on four self-dual labels, none of which but the unit
is invertible, and let a field automorphism have a Galois permutation that exchanges the unit
with a label `x` and the two other labels `a`, `b` with each other.  The entry `S x x` is then
`1` or `-1`.  This file treats the first case: the data are not prime
(`ModularData.IsCongruenceData.false_of_card_eq_four_of_double_transposition_of_S_eq_one`).

With `m = ± 1` the rows of `S` are `(1, d x, d a, d b)`, `(d x, 1, m d b, m d a)`,
`(d a, m d b, A, B)` and `(d b, m d a, B, A)`.  Orthogonality of the rows gives
`d x = - m d a d b`, `A B = - d a d b` and one of two shapes.

* `A = -1`, `B = d a d b`: the Verlinde formula gives `N a a x = N a a b = 0`, so `{1, a}` is
  closed under fusion, and the block of `S` on it has determinant `-1 - (d a)² ≠ 0`: the data
  are not prime.
* `d b = k d a` with `k = ± 1`, `A = (d a)²`, `B = - k`: the Verlinde formula gives `a b = x`,
  the balancing equation at `(a, b)` gives `(d a)² = 1`, and then `a a = 1`: the label `a` is
  invertible.
-/

namespace ModularData

open Finset Matrix

/-- The determinant of the block of a matrix on a set of two labels. -/
theorem det_block_pair {I R : Type*} [DecidableEq I] [CommRing R] (M : Matrix I I R) {o a : I}
    (hoa : o ≠ a) :
    (Matrix.of fun i j : ({o, a} : Finset I) => M i j).det = M o o * M a a - M o a * M a o := by
  let u : ({o, a} : Finset I) := ⟨o, by simp⟩
  let v : ({o, a} : Finset I) := ⟨a, by simp⟩
  have hinj : Function.Injective ![u, v] := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (congrArg Subtype.val hij) hoa
    · exact absurd (congrArg Subtype.val hij).symm hoa
    · rfl
  have hsurj : Function.Surjective ![u, v] := by
    rintro ⟨z, hz⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  let e : Fin 2 ≃ ({o, a} : Finset I) := Equiv.ofBijective _ ⟨hinj, hsurj⟩
  have key := Matrix.det_submatrix_equiv_self e
    (Matrix.of fun i j : ({o, a} : Finset I) => M i j)
  rw [← key, Matrix.det_fin_two]
  rfl

/-- A sum over a type with four elements, listed. -/
theorem sum_eq_of_card_eq_four {I : Type*} [Fintype I] [DecidableEq I]
    (hcard : Fintype.card I = 4) {o x a b : I} (hx : x ≠ o) (ha : a ≠ o) (hb : b ≠ o)
    (hax : a ≠ x) (hbx : b ≠ x) (hab : a ≠ b) {M : Type*} [AddCommMonoid M] (f : I → M) :
    ∑ v, f v = f o + f x + f a + f b := by
  have huniv : (Finset.univ : Finset I) = {o, x, a, b} := by
    symm
    apply Finset.eq_univ_of_card
    rw [hcard, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hab]
    · simp [hax.symm, hbx.symm]
    · simp [hx.symm, ha.symm, hb.symm]
  rw [huniv, Finset.sum_insert, Finset.sum_insert, Finset.sum_pair hab]
  · simp only [add_assoc]
  · simp [hax.symm, hbx.symm]
  · simp [hx.symm, ha.symm, hb.symm]

/-- The elements of a type with four elements, listed. -/
theorem eq_or_eq_of_card_eq_four {I : Type*} [Fintype I] [DecidableEq I]
    (hcard : Fintype.card I = 4) {o x a b : I} (hx : x ≠ o) (ha : a ≠ o) (hb : b ≠ o)
    (hax : a ≠ x) (hbx : b ≠ x) (hab : a ≠ b) (z : I) : z = o ∨ z = x ∨ z = a ∨ z = b := by
  have huniv : (Finset.univ : Finset I) = {o, x, a, b} := by
    symm
    apply Finset.eq_univ_of_card
    rw [hcard, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hab]
    · simp [hax.symm, hbx.symm]
    · simp [hx.symm, ha.symm, hb.symm]
  have hz := Finset.mem_univ z
  rw [huniv] at hz
  simpa using hz

/-- Orthogonality of the rows `(1, d₁, d₂, d₃)`, `(d₁, 1, m d₃, m d₂)`, `(d₂, m d₃, A, B)`,
`(d₃, m d₂, B, A)` with `m = ± 1` leaves two shapes of the last block. -/
private theorem shapes_of_orthogonality {d1 d2 d3 A B m : ℂ} (hm : m * m = 1) (h2 : d2 ≠ 0)
    (h3 : d3 ≠ 0) (R01 : d1 + d1 + d2 * (m * d3) + d3 * (m * d2) = 0)
    (R02 : d2 + d1 * (m * d3) + d2 * A + d3 * B = 0)
    (R03 : d3 + d1 * (m * d2) + d2 * B + d3 * A = 0)
    (R23 : d2 * d3 + m * d3 * (m * d2) + A * B + B * A = 0) :
    d1 = -m * d2 * d3 ∧ ((A = -1 ∧ B = d2 * d3) ∨
      ∃ k : ℂ, (k = 1 ∨ k = -1) ∧ d3 = k * d2 ∧ A = d2 ^ 2 ∧ B = -k) := by
  have hd1 : d1 = -m * d2 * d3 := by linear_combination (1 / 2 : ℂ) * R01
  refine ⟨hd1, ?_⟩
  have hAB : A * B = -(d2 * d3) := by
    linear_combination (1 / 2 : ℂ) * R23 - (d2 * d3 / 2) * hm
  have E2 : d2 * (1 - d3 ^ 2 + A) + d3 * B = 0 := by
    rw [hd1] at R02
    linear_combination R02 + (d2 * d3 ^ 2) * hm
  have E3 : d3 * (1 - d2 ^ 2 + A) + d2 * B = 0 := by
    rw [hd1] at R03
    linear_combination R03 + (d3 * d2 ^ 2) * hm
  have key : (d2 ^ 2 - d3 ^ 2) * (1 + A) = 0 := by linear_combination d2 * E2 - d3 * E3
  rcases mul_eq_zero.mp key with hsq | hA
  · have hfac : (d3 - d2) * (d3 + d2) = 0 := by linear_combination -hsq
    rcases mul_eq_zero.mp hfac with h | h
    · have hd3 : d3 = d2 := by linear_combination h
      rw [hd3] at E2 hAB ⊢
      have hB : B = -(1 - d2 ^ 2 + A) := by
        have h' : d2 * (1 - d2 ^ 2 + A + B) = 0 := by linear_combination E2
        rcases mul_eq_zero.mp h' with h'' | h''
        · exact absurd h'' h2
        · linear_combination h''
      have hq : (A + 1) * (A - d2 ^ 2) = 0 := by
        rw [hB] at hAB
        linear_combination -hAB
      rcases mul_eq_zero.mp hq with hA | hA
      · left
        exact ⟨by linear_combination hA, by rw [hB]; linear_combination -hA⟩
      · right
        exact ⟨1, Or.inl rfl, by ring, by linear_combination hA, by rw [hB]; linear_combination -hA⟩
    · have hd3 : d3 = -d2 := by linear_combination h
      rw [hd3] at E2 hAB ⊢
      have hB : B = 1 - d2 ^ 2 + A := by
        have h' : d2 * (1 - d2 ^ 2 + A - B) = 0 := by linear_combination E2
        rcases mul_eq_zero.mp h' with h'' | h''
        · exact absurd h'' h2
        · linear_combination -h''
      have hq : (A + 1) * (A - d2 ^ 2) = 0 := by
        rw [hB] at hAB
        linear_combination hAB
      rcases mul_eq_zero.mp hq with hA | hA
      · left
        exact ⟨by linear_combination hA, by rw [hB]; linear_combination hA⟩
      · right
        exact ⟨-1, Or.inr rfl, by ring, by linear_combination hA,
          by rw [hB]; linear_combination hA⟩
  · left
    have hA' : A = -1 := by linear_combination hA
    refine ⟨hA', ?_⟩
    have h' : d3 * (B - d2 * d3) = 0 := by
      rw [hA'] at E2
      linear_combination E2
    rcases mul_eq_zero.mp h' with h'' | h''
    · exact absurd h'' h3
    · linear_combination h''

/-- The two Verlinde sums that vanish in the first shape. -/
private theorem verlinde_first_shape {d1 d2 d3 m : ℂ} (hm : m = 1 ∨ m = -1) (h2 : d2 ≠ 0)
    (_h3 : d3 ≠ 0) (hd1 : d1 = -m * d2 * d3) :
    d2 * d2 * d1 + m * d3 * (m * d3) * 1 / d1 + (-1) * (-1) * (m * d3) / d2
        + d2 * d3 * (d2 * d3) * (m * d2) / d3 = 0 ∧
      d2 * d2 * d3 + m * d3 * (m * d3) * (m * d2) / d1 + (-1) * (-1) * (d2 * d3) / d2
        + d2 * d3 * (d2 * d3) * (-1) / d3 = 0 := by
  subst hd1
  rcases hm with rfl | rfl <;> constructor <;> field_simp <;> ring

/-- The Verlinde sums that vanish in the second shape. -/
private theorem verlinde_second_shape {d1 d2 m k : ℂ} (hm : m = 1 ∨ m = -1) (hk : k = 1 ∨ k = -1)
    (h2 : d2 ≠ 0) (hd1 : d1 = -m * d2 * (k * d2)) :
    d2 * d2 * d1 + m * (k * d2) * (m * (k * d2)) * 1 / d1 + d2 ^ 2 * d2 ^ 2 * (m * (k * d2)) / d2
        + -k * -k * (m * d2) / (k * d2) = 0 ∧
      d2 * d2 * (k * d2) + m * (k * d2) * (m * (k * d2)) * (m * d2) / d1
        + d2 ^ 2 * d2 ^ 2 * -k / d2 + -k * -k * d2 ^ 2 / (k * d2) = 0 ∧
      d2 * (k * d2) * (k * d2) + m * (k * d2) * (m * d2) * (m * d2) / d1
        + d2 ^ 2 * -k * -k / d2 + -k * d2 ^ 2 * d2 ^ 2 / (k * d2) = 0 ∧
      d2 * d2 * d2 + m * (k * d2) * (m * (k * d2)) * (m * (k * d2)) / d1
        + d2 ^ 2 * d2 ^ 2 * d2 ^ 2 / d2 + -k * -k * -k / (k * d2)
        = (d2 ^ 2 - 1) * (1 + d2 ^ 2) ^ 2 / d2 := by
  subst hd1
  rcases hm with rfl | rfl <;> rcases hk with rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
    field_simp <;> ring

namespace IsCongruenceData

variable {I : Type*} [Fintype I] [DecidableEq I] {N : I → I → I → ℕ} {dual : I → I} {one : I}
  {S : Matrix I I ℂ} {d θ : I → ℂ} {D γ : ℂ}

/-- Congruence data on four self-dual labels, none of which but the unit is invertible, for
which some field automorphism exchanges the unit with a label `x` and the two other labels
with each other, with `S x x = 1`, are not prime. -/
theorem false_of_card_eq_four_of_double_transposition_of_S_eq_one
    (h : IsCongruenceData N dual one S d θ D γ) (hp : IsPrimeData N one S)
    (hcard : Fintype.card I = 4)
    (hninv : ∀ x, x ≠ one → ∃ z, z ≠ one ∧ N x (dual x) z ≠ 0) (hsd : ∀ x, dual x = x)
    {σ : ℂ ≃+* ℂ} {π : Equiv.Perm I} {ε : I → ℂ} (hε : ∀ x, ε x = 1 ∨ ε x = -1)
    (hσ : ∀ x y, σ (S x y / D) = ε x * (S (π x) y / D)) {x a b : I} (hx : x ≠ one)
    (ha : a ≠ one) (hb : b ≠ one) (hax : a ≠ x) (hbx : b ≠ x) (hab : a ≠ b)
    (hπ1 : π one = x) (hπx : π x = one) (hπa : π a = b) (hπb : π b = a) (hxx : S x x = 1) :
    False := by
  have hsum : ∀ f : I → ℂ, ∑ v, f v = f one + f x + f a + f b :=
    sum_eq_of_card_eq_four hcard hx ha hb hax hbx hab
  have hfour : ∀ z, z = one ∨ z = x ∨ z = a ∨ z = b :=
    eq_or_eq_of_card_eq_four hcard hx ha hb hax hbx hab
  have hD := pow_ne_zero 2 h.D_ne_zero
  have h1 := h.pre.hd x
  have h2 := h.pre.hd a
  have h3 := h.pre.hd b
  -- the signs
  have e00 : ε one * ε one = 1 := by rcases hε one with e | e <;> rw [e] <;> norm_num
  have eaa : ε a * ε a = 1 := by rcases hε a with e | e <;> rw [e] <;> norm_num
  have g1 := h.galois_S_one hε hσ x
  rw [hπ1, hπx, h.pre.hd1, hxx, mul_one] at g1
  have g2 := h.galois_S_one hε hσ a
  rw [hπ1, hπa] at g2
  have g3 := h.galois_S_one hε hσ b
  rw [hπ1, hπb] at g3
  have g4 := h.galois_symm hσ a x
  rw [hπx, hπa, h.pre.hone, h.pre.hsymm b x, g3] at g4
  have g5 := h.galois_symm hσ a b
  rw [hπb, hπa] at g5
  have eab : ε a * ε b = 1 := by
    have h' : (ε x - ε a * (ε one * ε b)) * d a = 0 := by linear_combination g4
    have h'' : ε x = ε a * (ε one * ε b) :=
      sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right h2)
    rw [h''] at g1
    linear_combination -g1 - (ε a * ε b) * e00
  have eb : ε b = ε a := by linear_combination ε a * eab - ε b * eaa
  -- the entries of the `S`-matrix
  obtain ⟨m, hm, hmm, hxa, hxb⟩ : ∃ m : ℂ, (m = 1 ∨ m = -1) ∧ m * m = 1 ∧ S x a = m * d b ∧
      S x b = m * d a := by
    refine ⟨ε one * ε a, ?_, by linear_combination ε a * ε a * e00 + eaa, g2, by rw [g3, eb]⟩
    rcases hε one with e | e <;> rcases hε a with e' | e' <;> rw [e, e'] <;> norm_num
  have hbb : S b b = S a a := by
    rw [eb] at g5
    linear_combination -ε a * g5 - (S b b - S a a) * eaa
  have hS1 : ∀ y, S one y = d y := fun y => by rw [h.pre.hsymm, h.pre.hone]
  have hax' : S a x = m * d b := by rw [h.pre.hsymm, hxa]
  have hbx' : S b x = m * d a := by rw [h.pre.hsymm, hxb]
  have hba : S b a = S a b := h.pre.hsymm b a
  -- orthogonality of the rows
  have R01 := h.sum_S_mul_S one x
  rw [hsum, hsd, if_neg hx.symm] at R01
  simp only [hS1, hxx, hax', hbx', h.pre.hd1, one_mul, mul_one] at R01
  have R02 := h.sum_S_mul_S one a
  rw [hsum, hsd, if_neg ha.symm] at R02
  simp only [hS1, hxa, hba, h.pre.hd1, one_mul] at R02
  have R03 := h.sum_S_mul_S one b
  rw [hsum, hsd, if_neg hb.symm] at R03
  simp only [hS1, hxb, hbb, h.pre.hd1, one_mul] at R03
  have R23 := h.sum_S_mul_S a b
  rw [hsum, hsd, if_neg hab] at R23
  simp only [hS1, h.pre.hone, hxb, hax', hbb] at R23
  obtain ⟨hd1, hshape⟩ := shapes_of_orthogonality hmm h2 h3 R01 R02 R03 R23
  -- the Verlinde sums
  have V : ∀ y z w, S one y * S one z * S one w + S x y * S x z * S x w / d x
      + S a y * S a z * S a w / d a + S b y * S b z * S b w / d b = D ^ 2 * N y z w := by
    intro y z w
    have hV := h.verlinde y z w
    rw [hsum, hsd, h.pre.hd1, div_one] at hV
    exact hV
  have Vaax := V a a x
  simp only [hS1, hxa, hxx, hax', hbx', hba] at Vaax
  have Vaab := V a a b
  simp only [hS1, hxa, hxb, hba, hbb] at Vaab
  rcases hshape with ⟨hA, hB⟩ | ⟨k, hk, hd3, hA, hB⟩
  · -- first shape: the set `{one, a}` is closed under fusion and its block is invertible
    obtain ⟨P1, P2⟩ := verlinde_first_shape hm h2 h3 hd1
    rw [hA, hB] at Vaax Vaab
    have hNaax : N a a x = 0 := by
      have h' : D ^ 2 * (N a a x : ℂ) = 0 := by linear_combination P1 - Vaax
      exact_mod_cast (mul_eq_zero.mp h').resolve_left hD
    have hNaab : N a a b = 0 := by
      have h' : D ^ 2 * (N a a b : ℂ) = 0 := by linear_combination P2 - Vaab
      exact_mod_cast (mul_eq_zero.mp h').resolve_left hD
    have hK : ∀ i j l : I, i ∈ ({one, a} : Finset I) → j ∈ ({one, a} : Finset I) →
        N i j l ≠ 0 → l ∈ ({one, a} : Finset I) := by
      intro i j l hi hj hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj ⊢
      have hone : ∀ y, N one y l ≠ 0 → l = y := fun y hy => by
        by_contra hne
        exact hy (by rw [h.N_one_left, if_neg (Ne.symm hne)])
      rcases hi with hi | hi <;> rcases hj with hj | hj <;> rw [hi, hj] at hl
      · exact Or.inl (hone one hl)
      · exact Or.inr (hone a hl)
      · rw [h.pre.hcomm] at hl
        exact Or.inr (hone a hl)
      · rcases hfour l with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hNaax hl
        · exact Or.inr rfl
        · exact absurd hNaab hl
    have hdet : (Matrix.of fun i j : ({one, a} : Finset I) => S i j).det ≠ 0 := by
      rw [det_block_pair S ha.symm, hS1, hS1, h.pre.hone, h.pre.hd1, hA]
      intro h0
      have hre : d a = ((d a).re : ℂ) :=
        (Complex.conj_eq_iff_re.mp (h.conj_dim a)).symm
      rw [hre] at h0
      have h0' : (1 : ℝ) * -1 - (d a).re * (d a).re = 0 := by exact_mod_cast h0
      nlinarith [mul_self_nonneg (d a).re]
    rcases hp {one, a} (by simp) hK (isUnit_iff_ne_zero.mpr hdet) with h' | h'
    · exact ha (h' a (by simp))
    · have := h' x
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with e | e
      · exact hx e
      · exact hax e.symm
  · -- second shape: the label `a` is invertible
    rw [hd3] at hd1
    obtain ⟨Q1, Q2, Q3, Q4⟩ := verlinde_second_shape hm hk h2 hd1
    have hkk : k * k = 1 := by rcases hk with rfl | rfl <;> norm_num
    have hk0 : k ≠ 0 := by rcases hk with rfl | rfl <;> norm_num
    rw [hA, hB, hd3] at Vaax Vaab
    have hNaax : N a a x = 0 := by
      have h' : D ^ 2 * (N a a x : ℂ) = 0 := by linear_combination Q1 - Vaax
      exact_mod_cast (mul_eq_zero.mp h').resolve_left hD
    have hNaab : N a a b = 0 := by
      have h' : D ^ 2 * (N a a b : ℂ) = 0 := by linear_combination Q2 - Vaab
      exact_mod_cast (mul_eq_zero.mp h').resolve_left hD
    have Vabb := V a b b
    simp only [hS1, hxa, hxb, hba, hbb] at Vabb
    rw [hA, hB, hd3] at Vabb
    have hNabb : N a b b = 0 := by
      have h' : D ^ 2 * (N a b b : ℂ) = 0 := by linear_combination Q3 - Vabb
      exact_mod_cast (mul_eq_zero.mp h').resolve_left hD
    have hNaba : N a b a = 0 := by
      rw [h.pre.hcomm a b a, h.pre.hfrob b a a, hsd]
      exact hNaab
    have hNab1 : N a b one = 0 := by rw [h.N_right_one, hsd, if_neg hab]
    -- the balancing equation and the dimensions at `(a, b)`
    have hbal := h.pre.hθ a b
    rw [hsum, hNab1, hNaba, hNabb, hB] at hbal
    have hdim := h.dim_mul_dim a b
    rw [hsum, hNab1, hNaba, hNabb, hd3] at hdim
    have hkey : θ a * θ b = -(θ x * d a ^ 2) := by
      have h' : k * (θ a * θ b + θ x * d a ^ 2) = 0 := by
        simp only [Nat.cast_zero, zero_mul, add_zero, zero_add] at hbal hdim
        linear_combination -hbal + θ x * hdim
      rcases mul_eq_zero.mp h' with h'' | h''
      · exact absurd h'' hk0
      · linear_combination h''
    have hnorm : ‖d a‖ ^ 2 = 1 := by
      have h' := congrArg norm hkey
      rw [norm_mul, norm_neg, norm_mul, norm_pow, h.norm_theta, h.norm_theta, h.norm_theta] at h'
      linarith
    have hsq : d a ^ 2 = 1 := by
      have h' : d a * (starRingEnd ℂ) (d a) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
        norm_num
      rw [h.conj_dim] at h'
      linear_combination h'
    have Vaaa := V a a a
    simp only [hS1, hxa, hba] at Vaaa
    rw [hA, hB, hd3] at Vaaa
    have hNaaa : N a a a = 0 := by
      have h' : D ^ 2 * (N a a a : ℂ) = 0 := by
        rw [← Vaaa, Q4, hsq]
        ring
      exact_mod_cast (mul_eq_zero.mp h').resolve_left hD
    obtain ⟨z, hz1, hz⟩ := hninv a ha
    rw [hsd] at hz
    rcases hfour z with rfl | rfl | rfl | rfl
    · exact hz1 rfl
    · exact hz hNaax
    · exact hz hNaaa
    · exact hz hNaab

end IsCongruenceData

end ModularData
