/-
Rozansky's rationality for the Verma-type state sum of a braid word.
-/
import Canon.Lemmas.Algebra.DifferenceDegree
import Canon.Lemmas.MelvinMorton.Classical
import Canon.Lemmas.MelvinMorton.WeightShift
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Rationality of the Verma-type state sum

Rozansky's rationality theorem, for the Verma-type state sum of a word `w` of crossings whose
permutation is a full cycle: the coefficient of `(Q - 1) ^ n` in the state sum, as a function
of `t`, is a Laurent polynomial divided by the power `2 * n + 1` of the determinant
`det (1 - cutMatrix t w o)` (the Alexander polynomial, up to a power of `t`).

The file has three parts: amplitudes whose weights depend on the place of the crossing in the
word; the weights of the crossings divided by their classical parts, and the degree of their
coefficients in the labels; the perturbed classical model, MacMahon's master theorem for it,
and the rationality theorem `MelvinMorton.exists_coeff_stateSum_mul_det_pow_sub_mem`.

Lemma-level file: no notion of the library is defined here.
-/

section IndexedAmplitude

/-!
## Amplitudes with weights depending on the place in the word

`MelvinMorton.ampOf` takes one weight function for every crossing.  Here the weight may also
depend on the place of the crossing in the word, counted from the end of the word: this is
what is needed to perturb the crossings of a word independently of each other.

* `MelvinMorton.ampIdx`: the amplitude of a word for weights `W i c s n`, `i` the number of
  crossings after `c` in the word.
* `MelvinMorton.ampIdx_eq_coeff`: if the weights are the coefficients of linear substitutions,
  the amplitude is a coefficient of the substitution of the product of their matrices.
* `MelvinMorton.ampIdx_diag_mem_pow`: the filtration by the number of units moved.
* `MelvinMorton.sum_box_mul_det_sub_one_mem`: MacMahon's master theorem for a sum over a box of
  diagonal coefficients that are small outside the box.

-/

namespace MelvinMorton

universe u v

open MvPolynomial

variable {ι : Type u} [DecidableEq ι] [Fintype ι] {R : Type v} [CommRing R]

/-- The amplitude of a word `w` of crossings between a labelling `s` below and a labelling `s'`
above, for a weight function `W i c s n` that depends on the number `i` of crossings after `c`
in the word, on the crossing `c`, the labelling `s` below it and the number `n` of units
moved. -/
def ampIdx (W : ℕ → Crossing ι → (ι → ℕ) → ℕ → R) : List (Crossing ι) → (ι → ℕ) → (ι → ℕ) → R
  | [], s, s' => if s = s' then 1 else 0
  | c :: w, s, s' =>
    ∑ n ∈ Finset.range (c.bound s + 1), W w.length c s n * ampIdx W w (c.move s n) s'

/-- The matrix of a word for matrices `Mc i c` of its crossings that depend on the number `i`
of crossings after `c` in the word: their product, the first crossing of the list on the
right. -/
def wordMatrixIdx (Mc : ℕ → Crossing ι → Matrix ι ι R) : List (Crossing ι) → Matrix ι ι R
  | [] => 1
  | c :: w => wordMatrixIdx Mc w * Mc w.length c

/-- If the weights of every crossing are the coefficients of the substitution of its matrix,
then the amplitude of a word is a coefficient of the substitution of the matrix of the word
applied to a monomial. -/
theorem ampIdx_eq_coeff (W : ℕ → Crossing ι → (ι → ℕ) → ℕ → R)
    (Mc : ℕ → Crossing ι → Matrix ι ι R)
    (h : ∀ (i : ℕ) (c : Crossing ι) (P : MvPolynomial ι R) (s : ι → ℕ),
      coeff (expo s) (bind₁ (Mc i c).toMvPolynomial P) =
        ∑ n ∈ Finset.range (c.bound s + 1), W i c s n * coeff (expo (c.move s n)) P)
    (w : List (Crossing ι)) (s s' : ι → ℕ) :
    ampIdx W w s s' =
      coeff (expo s) (bind₁ (wordMatrixIdx Mc w).toMvPolynomial (monomial (expo s') 1)) := by
  induction w generalizing s with
  | nil =>
    rw [ampIdx, wordMatrixIdx, Matrix.toMvPolynomial_one, bind₁_X_left, AlgHom.id_apply,
      coeff_expo_monomial_expo]
    simp only [eq_comm]
  | cons c w ih =>
    rw [ampIdx, wordMatrixIdx]
    have h1 : bind₁ (wordMatrixIdx Mc w * Mc w.length c).toMvPolynomial
          (monomial (expo s') (1 : R))
        = bind₁ (Mc w.length c).toMvPolynomial
            (bind₁ (wordMatrixIdx Mc w).toMvPolynomial (monomial (expo s') 1)) := by
      rw [bind₁_bind₁]
      congr 2
      funext i
      rw [Matrix.toMvPolynomial_mul]
    rw [h1, h]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [ih]

/-- The diagonal amplitudes of a word are the diagonal coefficients of the substitution of its
matrix, under the hypothesis of `ampIdx_eq_coeff`. -/
theorem ampIdx_diag_eq_symCoeff (W : ℕ → Crossing ι → (ι → ℕ) → ℕ → R)
    (Mc : ℕ → Crossing ι → Matrix ι ι R)
    (h : ∀ (i : ℕ) (c : Crossing ι) (P : MvPolynomial ι R) (s : ι → ℕ),
      coeff (expo s) (bind₁ (Mc i c).toMvPolynomial P) =
        ∑ n ∈ Finset.range (c.bound s + 1), W i c s n * coeff (expo (c.move s n)) P)
    (w : List (Crossing ι)) (s : ι → ℕ) :
    ampIdx W w s s = Matrix.symCoeff (wordMatrixIdx Mc w) (expo s) := by
  rw [ampIdx_eq_coeff W Mc h, Matrix.symCoeff_eq_coeff_bind₁]

/-- Filtration. If the weight of a crossing that moves `n` units lies in the `n`-th power of an
ideal `I`, and along some strand the label grows by at least `D` from the bottom to the top of
the word, then the amplitude lies in `I ^ D`. -/
theorem ampIdx_mem_pow (I : Ideal R) (W : ℕ → Crossing ι → (ι → ℕ) → ℕ → R)
    (w : List (Crossing ι))
    (hW : ∀ i, i < w.length → ∀ (c : Crossing ι) (s : ι → ℕ) (n : ℕ), W i c s n ∈ I ^ n)
    (s s' : ι → ℕ) (D : ℕ) (x : ι) (hx : s x + D ≤ s' (wordPerm w x)) :
    ampIdx W w s s' ∈ I ^ D := by
  induction w generalizing s x D with
  | nil =>
    simp only [ampIdx]
    split_ifs with hs
    · subst hs
      have : D = 0 := by simpa [wordPerm] using hx
      subst this
      simp
    · exact Ideal.zero_mem _
  | cons c w ih =>
    simp only [ampIdx]
    apply Submodule.sum_mem
    intro n _
    have h1 := hW w.length (by simp) c s n
    by_cases hn : n ≤ D
    · have h2 : ampIdx W w (c.move s n) s' ∈ I ^ (D - n) := by
        apply ih (fun i hi => hW i (by simp; omega)) (c.move s n) (D - n) (c.swap x)
        have := c.move_swap_le s n x
        have hx' : s x + D ≤ s' (wordPerm w (c.swap x)) := by simpa [wordPerm] using hx
        omega
      have := Ideal.mul_mem_mul h1 h2
      rwa [← pow_add, Nat.add_sub_cancel' hn] at this
    · apply Ideal.mul_mem_right
      exact Ideal.pow_le_pow_right (by omega) h1

omit [DecidableEq ι] in
/-- For a permutation that is a single cycle through all positions, a labelling with label `0`
at `o` and a label `≥ D * card ι` somewhere grows by at least `D` along some step of the
cycle. -/
theorem exists_add_le_apply_of_isCycleOn {π : Equiv.Perm ι}
    (hπ : π.IsCycleOn (Set.univ : Set ι)) (s : ι → ℕ) (o x : ι) (ho : s o = 0) {D : ℕ}
    (hD : D ≠ 0) (hx : D * Fintype.card ι ≤ s x) : ∃ y, s y + D ≤ s (π y) := by
  by_contra hex
  simp only [not_exists, not_le] at hex
  have key : ∀ k : ℕ, s ((π ^ k) o) ≤ k * (D - 1) := by
    intro k
    induction k with
    | zero => simp [ho]
    | succ k ih =>
      have := hex ((π ^ k) o)
      rw [pow_succ', Equiv.Perm.mul_apply]
      have h3 : (k + 1) * (D - 1) = k * (D - 1) + (D - 1) := by ring
      omega
  have hπ' : π.IsCycleOn ((Finset.univ : Finset ι) : Set ι) := by
    simpa using hπ
  obtain ⟨k, hk, hkx⟩ := hπ'.exists_pow_eq (Finset.mem_univ o) (Finset.mem_univ x)
  have h1 := key k
  rw [hkx] at h1
  rw [Finset.card_univ] at hk
  have h2 : k * (D - 1) ≤ Fintype.card ι * (D - 1) := Nat.mul_le_mul_right _ hk.le
  have h3 : Fintype.card ι * (D - 1) < D * Fintype.card ι := by
    rw [Nat.mul_comm D]
    apply Nat.mul_lt_mul_of_pos_left (by omega)
    exact Fintype.card_pos_iff.mpr ⟨o⟩
  omega

/-- For a word whose permutation is a single cycle through all positions, a diagonal amplitude
at a labelling with label `0` at `o` and a label `≥ D * card ι` somewhere lies in `I ^ D`,
under the hypothesis of `ampIdx_mem_pow`. -/
theorem ampIdx_diag_mem_pow (I : Ideal R) (W : ℕ → Crossing ι → (ι → ℕ) → ℕ → R)
    (w : List (Crossing ι))
    (hW : ∀ i, i < w.length → ∀ (c : Crossing ι) (s : ι → ℕ) (n : ℕ), W i c s n ∈ I ^ n)
    (hw : (wordPerm w).IsCycleOn (Set.univ : Set ι)) (s : ι → ℕ) (o x : ι) (ho : s o = 0)
    (D : ℕ) (hx : D * Fintype.card ι ≤ s x) : ampIdx W w s s ∈ I ^ D := by
  by_cases hD : D = 0
  · subst hD
    simp
  obtain ⟨y, hy⟩ := exists_add_le_apply_of_isCycleOn hw s o x ho hD hx
  exact ampIdx_mem_pow I W w hW s s D y hy

/-- MacMahon's master theorem for a sum over a box.  Let the diagonal coefficients of the
substitution of a matrix `B` be `F s` at the labellings `s` with label `0` at `o` and vanish at
the others, and let `F s` lie in `J ^ D` as soon as a label of `s` is at least `D * card ι`.
Then the sum of `F` over a large enough box inverts `det (1 - B)` modulo `J ^ D`. -/
theorem sum_box_mul_det_sub_one_mem (J : Ideal R) (B : Matrix ι ι R) (o : ι)
    (F : (ι → ℕ) → R)
    (hB : ∀ s : ι → ℕ, Matrix.symCoeff B (expo s) = if s o = 0 then F s else 0) (D : ℕ)
    (hF : ∀ (s : ι → ℕ) (x : ι), s o = 0 → D * Fintype.card ι ≤ s x → F s ∈ J ^ D) (M : ℕ)
    (hM : D * Fintype.card ι + 1 ≤ M) :
    (∑ s ∈ box o M, F s) * Matrix.det (1 - B) - 1 ∈ J ^ D := by
  have hcpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨o⟩
  set K := Fintype.card ι * M + 1 with hK
  set f : (ι →₀ ℕ) → R := Matrix.symCoeff B with hf
  set T := (Finsupp.finite_of_degree_lt (σ := ι) K).toFinset with hT
  set B' := (box o M).map (Finsupp.equivFunOnFinite (α := ι) (M := ℕ)).symm.toEmbedding with hB'
  have hfe : ∀ s : ι → ℕ, f (expo s) = if s o = 0 then F s else 0 := hB
  have h1 : ∑ s ∈ box o M, F s = ∑ a ∈ B', f a := by
    rw [hB', Finset.sum_map]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hso : s o = 0 := (Finset.mem_filter.mp hs).2
    change _ = f (expo s)
    rw [hfe, if_pos hso]
  have hsub : B' ⊆ T := by
    intro a ha
    rw [hB', Finset.mem_map] at ha
    obtain ⟨s, hs, rfl⟩ := ha
    rw [hT, Set.Finite.mem_toFinset]
    change Finsupp.degree (expo s) < K
    rw [Finsupp.degree_eq_sum]
    have hle : ∑ i, (expo s) i ≤ ∑ _i : ι, M := by
      refine Finset.sum_le_sum fun i _ => ?_
      have := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hs).1) i
      simpa [Nat.lt_succ_iff] using this
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
    omega
  have h2 : ∀ a ∈ T \ B', f a ∈ J ^ D := by
    intro a ha
    obtain ⟨haT, haB⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨s, rfl⟩ : ∃ s : ι → ℕ, expo s = a :=
      ⟨a, Finsupp.equivFunOnFinite.symm_apply_apply a⟩
    rw [hfe]
    split_ifs with hso
    · have hex : ∃ x, M < s x := by
        by_contra hne
        simp only [not_exists, not_lt] at hne
        refine haB ?_
        rw [hB', Finset.mem_map]
        refine ⟨s, ?_, rfl⟩
        rw [box, Finset.mem_filter, Fintype.mem_piFinset]
        exact ⟨fun i => Finset.mem_range.mpr (Nat.lt_succ_of_le (hne i)), hso⟩
      obtain ⟨x, hx⟩ := hex
      exact hF s x hso (by omega)
    · exact Ideal.zero_mem _
  have h3 : ∀ a : ι →₀ ℕ, Finsupp.degree a < K → K ≤ Finsupp.degree a + Fintype.card ι →
      f a ∈ J ^ D := by
    intro a _ hak
    obtain ⟨s, rfl⟩ : ∃ s : ι → ℕ, expo s = a :=
      ⟨a, Finsupp.equivFunOnFinite.symm_apply_apply a⟩
    rw [hfe]
    split_ifs with hso
    · by_cases hex : ∃ x, D * Fintype.card ι ≤ s x
      · obtain ⟨x, hx⟩ := hex
        exact hF s x hso hx
      · exfalso
        simp only [not_exists, not_le] at hex
        have hle : ∑ i, (expo s) i ≤ ∑ _i : ι, D * Fintype.card ι :=
          Finset.sum_le_sum fun i _ => (hex i).le
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
        rw [Finsupp.degree_eq_sum] at hak
        have h4 : Fintype.card ι * (D * Fintype.card ι + 1) ≤ Fintype.card ι * M :=
          Nat.mul_le_mul_left _ hM
        have h5 : Fintype.card ι * (D * Fintype.card ι + 1)
            = Fintype.card ι * (D * Fintype.card ι) + Fintype.card ι := by ring
        omega
    · exact Ideal.zero_mem _
  have h4 := Matrix.sum_symCoeff_mul_det_sub_one_mem_of_tail J B K D (by omega) h3
  have h5 : ∑ a ∈ T, f a = ∑ a ∈ B', f a + ∑ a ∈ T \ B', f a := by
    rw [add_comm, Finset.sum_sdiff hsub]
  have h6 : (∑ s ∈ box o M, F s) * Matrix.det (1 - B) - 1
      = ((∑ a ∈ T, f a) * Matrix.det (1 - B) - 1)
        - (∑ a ∈ T \ B', f a) * Matrix.det (1 - B) := by
    rw [h1, h5]
    ring
  rw [h6]
  exact Ideal.sub_mem _ h4 (Ideal.mul_mem_right _ _ (Submodule.sum_mem _ h2))

/-- The coefficients of a polynomial after the scaling `x j ↦ d j * x j` of the variables. -/
theorem coeff_bind₁_diagonal (d : ι → R) (P : MvPolynomial ι R) (s : ι → ℕ) :
    coeff (expo s) (bind₁ (Matrix.diagonal d).toMvPolynomial P)
      = (∏ j, d j ^ s j) * coeff (expo s) P := by
  have hd : ∀ j, (Matrix.diagonal d).toMvPolynomial j = C (d j) * X j := by
    intro j
    have := Matrix.toMvPolynomial_diagonal_mul d (1 : Matrix ι ι R) j
    rwa [mul_one, Matrix.toMvPolynomial_one] at this
  induction P using MvPolynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ => rw [map_add, coeff_add, h₁, h₂, coeff_add, mul_add]
  | monomial v a =>
    obtain ⟨u, rfl⟩ : ∃ u : ι → ℕ, expo u = v := ⟨v, Finsupp.equivFunOnFinite.symm_apply_apply v⟩
    have h1 : bind₁ (Matrix.diagonal d).toMvPolynomial (monomial (expo u) a)
        = C (a * ∏ j, d j ^ u j) * monomial (expo u) 1 := by
      have hmon : monomial (expo u) a = C a * monomial (expo u) (1 : R) := by
        rw [C_mul_monomial, mul_one]
      rw [hmon, map_mul, bind₁_C_right, monomial_expo, map_prod, C_mul, map_prod,
        mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_pow, bind₁_X_right, hd, mul_pow, C_pow]
    rw [h1, coeff_C_mul, coeff_expo_monomial_expo, coeff_monomial]
    by_cases hus : u = s
    · subst hus
      simp
      ring
    · have : expo u ≠ expo s := fun h => hus (Finsupp.equivFunOnFinite.symm.injective h)
      simp [hus, this]

end MelvinMorton

end IndexedAmplitude

section RelativeWeight

/-!
## Crossing weights relative to their classical parts

The weight of a crossing of the Verma-type state sum is the weight
`τ ^ l * (l + n choose n)` of a linear substitution times a factor `weightRatio`, a function of
the number `n` of units moved and of the labels `l` and `u` of the two strands after the
crossing.  Over power series in `X = Q - 1` this factor, with the power `(1 - τ) ^ n` taken
out, has slope `2`: its coefficient of `X ^ j` is a polynomial of degree at most `2 * j` in
`(n, l, u)`.  This is the local input of Rozansky's rationality theorem.

-/

namespace MelvinMorton

open DifferenceDegree

universe u v

section QNumbers

variable {R : Type v} [CommRing R]

/-- The `Q`-number `[j] = 1 + Q + ⋯ + Q ^ (j - 1)`. -/
def qNat (Q : R) (j : ℕ) : R := ∑ i ∈ Finset.range j, Q ^ i

/-- `[a + b] = [a] + Q ^ a * [b]`. -/
theorem qNat_add (Q : R) (a b : ℕ) : qNat Q (a + b) = qNat Q a + Q ^ a * qNat Q b := by
  simp only [qNat, Finset.sum_range_add, pow_add, Finset.mul_sum]

/-- The two absorption rules of Gaussian binomial coefficients:
`[n + 1 choose k + 1] * [k + 1] = [n choose k] * [n + 1]` and
`[n + 1 choose k] * [n + 1 - k] = [n choose k] * [n + 1]`. -/
theorem gaussBinom_mul_qNat (Q : R) (n k : ℕ) :
    gaussBinom Q (n + 1) (k + 1) * qNat Q (k + 1) = gaussBinom Q n k * qNat Q (n + 1) ∧
      gaussBinom Q (n + 1) k * qNat Q (n + 1 - k) = gaussBinom Q n k * qNat Q (n + 1) := by
  induction n generalizing k with
  | zero =>
    rcases k with _ | _ | k
    · simp [gaussBinom, qNat]
    · simp [gaussBinom, qNat]
    · constructor
      · rw [gaussBinom_eq_zero_of_lt Q (by omega : 0 + 1 < k + 1 + 1 + 1),
          gaussBinom_eq_zero_of_lt Q (by omega : 0 < k + 1 + 1)]
        simp
      · rw [gaussBinom_eq_zero_of_lt Q (by omega : 0 + 1 < k + 1 + 1),
          gaussBinom_eq_zero_of_lt Q (by omega : 0 < k + 1 + 1)]
        simp
  | succ n ih =>
    have key : ∀ j, gaussBinom Q (n + 1 + 1) (j + 1) * qNat Q (j + 1)
          = gaussBinom Q (n + 1) j * qNat Q (n + 1 + 1) ∧
        gaussBinom Q (n + 1 + 1) (j + 1) * qNat Q (n + 1 - j)
          = gaussBinom Q (n + 1) (j + 1) * qNat Q (n + 1 + 1) := by
      intro j
      obtain ⟨h1, h2⟩ := ih j
      rcases le_or_gt j (n + 1) with hj | hj
      · have h3 : qNat Q (n + 1 + 1) = qNat Q (j + 1) + Q ^ (j + 1) * qNat Q (n + 1 - j) := by
          rw [← qNat_add]
          congr 1
          omega
        constructor
        · rw [gaussBinom, h3]
          linear_combination Q ^ (j + 1) * h1 - Q ^ (j + 1) * h2
        · rw [gaussBinom, h3]
          linear_combination h2 - h1
      · rw [gaussBinom_eq_zero_of_lt Q (by omega : n + 1 + 1 < j + 1),
          gaussBinom_eq_zero_of_lt Q (by omega : n + 1 < j),
          gaussBinom_eq_zero_of_lt Q (by omega : n + 1 < j + 1)]
        simp
    refine ⟨(key k).1, ?_⟩
    cases k with
    | zero => simp [gaussBinom]
    | succ j =>
      have := (key j).2
      rwa [show n + 1 + 1 - (j + 1) = n + 1 - j by omega]

end QNumbers

section Ratio

variable {R : Type v} [CommRing R] [Algebra ℚ R]

/-- The Gaussian binomial coefficient `[l + n choose n]` divided by the binomial coefficient
`(l + n choose n)`. -/
noncomputable def gaussRatio (Q : R) (l n : ℕ) : R :=
  (((l + n).choose n : ℚ)⁻¹) • gaussBinom Q (l + n) n

/-- The Gaussian binomial coefficient is the binomial coefficient times `gaussRatio`. -/
theorem choose_mul_gaussRatio (Q : R) (l n : ℕ) :
    ((l + n).choose n : R) * gaussRatio Q l n = gaussBinom Q (l + n) n := by
  have h : ((l + n).choose n : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left n l)).ne'
  rw [gaussRatio, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ h,
    one_smul]

/-- The `Q`-number `[m + 1]` divided by `m + 1`. -/
noncomputable def qRatio (Q : R) (m : ℕ) : R := ((m + 1 : ℚ)⁻¹) • qNat Q (m + 1)

/-- The quotient rule of `gaussRatio` in the direction of `n`. -/
theorem gaussRatio_succ_right (Q : R) (l n : ℕ) :
    gaussRatio Q l (n + 1) * qRatio Q n = gaussRatio Q l n * qRatio Q (l + n) := by
  have h1 := (gaussBinom_mul_qNat Q (l + n) n).1
  have h2 : ((l + n + 1).choose (n + 1) : ℚ) * (n + 1) = ((l + n).choose n : ℚ) * (l + n + 1) := by
    have := Nat.add_one_mul_choose_eq (l + n) n
    have h3 : (((l + n + 1) * (l + n).choose n : ℕ) : ℚ)
        = (((l + n + 1).choose (n + 1) * (n + 1) : ℕ) : ℚ) := by rw [this]
    push_cast at h3
    linarith
  have hc1 : ((l + n + 1).choose (n + 1) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hc2 : ((l + n).choose n : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hn : (n + 1 : ℚ) ≠ 0 := by positivity
  have hln : (l + n + 1 : ℚ) ≠ 0 := by positivity
  have h4 : (((l + n + 1).choose (n + 1) : ℚ)⁻¹ * (n + 1 : ℚ)⁻¹)
      = (((l + n).choose n : ℚ)⁻¹ * (l + n + 1 : ℚ)⁻¹) := by
    rw [← mul_inv, ← mul_inv, h2]
  simp only [gaussRatio, qRatio]
  rw [smul_mul_smul_comm, smul_mul_smul_comm, show l + (n + 1) = l + n + 1 by ring, h1, h4]
  push_cast
  rfl

/-- The quotient rule of `gaussRatio` in the direction of `l`. -/
theorem gaussRatio_succ_left (Q : R) (l n : ℕ) :
    gaussRatio Q (l + 1) n * qRatio Q l = gaussRatio Q l n * qRatio Q (l + n) := by
  have h1 := (gaussBinom_mul_qNat Q (l + n) n).2
  rw [show l + n + 1 - n = l + 1 by omega] at h1
  have h2 : ((l + n + 1).choose n : ℚ) * (l + 1) = ((l + n).choose n : ℚ) * (l + n + 1) := by
    have := Nat.choose_mul_succ_eq (l + n) n
    rw [show l + n + 1 - n = l + 1 by omega] at this
    have h3 : (((l + n).choose n * (l + n + 1) : ℕ) : ℚ)
        = (((l + n + 1).choose n * (l + 1) : ℕ) : ℚ) := by rw [this]
    push_cast at h3
    linarith
  have h4 : (((l + n + 1).choose n : ℚ)⁻¹ * (l + 1 : ℚ)⁻¹)
      = (((l + n).choose n : ℚ)⁻¹ * (l + n + 1 : ℚ)⁻¹) := by
    rw [← mul_inv, ← mul_inv, h2]
  simp only [gaussRatio, qRatio]
  rw [smul_mul_smul_comm, smul_mul_smul_comm, show l + 1 + n = l + n + 1 by ring, h1, h4]
  push_cast
  rfl

/-- The weight of a crossing divided by the weight `τ ^ l * (l + n choose n)` of a linear
substitution, as a function of the number `n` of units moved, of the label `l` of the strand
that gains them (before the crossing) and of the label `u` of the strand that loses them (after
the crossing): `q₁ ^ (l * (u + 1)) * q₂ ^ (l * n) * [l + n choose n] / (l + n choose n) *
∏ a < n, (α - β * (q₁ ^ (u + 1 + a) - 1))`. -/
noncomputable def weightRatio (Q q₁ q₂ α β : R) (n l u : ℕ) : R :=
  q₁ ^ (l * (u + 1)) * q₂ ^ (l * n) * gaussRatio Q l n *
    ∏ a ∈ Finset.range n, (α - β * (q₁ ^ (u + 1 + a) - 1))

/-- `weightRatio` commutes with ring homomorphisms. -/
theorem map_weightRatio {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (Q q₁ q₂ α β : R) (n l u : ℕ) :
    f (weightRatio Q q₁ q₂ α β n l u) = weightRatio (f Q) (f q₁) (f q₂) (f α) (f β) n l u := by
  simp only [weightRatio, gaussRatio, map_mul, map_pow, map_prod, map_sub, map_one,
    map_rat_smul, map_gaussBinom]

/-- The power `α ^ n` can be taken out of `weightRatio`. -/
theorem weightRatio_eq_pow_mul (Q q₁ q₂ α β γ : R) (h : α * γ = β) (n l u : ℕ) :
    weightRatio Q q₁ q₂ α β n l u = α ^ n * weightRatio Q q₁ q₂ 1 γ n l u := by
  have h1 : ∏ a ∈ Finset.range n, (α - β * (q₁ ^ (u + 1 + a) - 1))
      = ∏ a ∈ Finset.range n, (α * (1 - γ * (q₁ ^ (u + 1 + a) - 1))) :=
    Finset.prod_congr rfl fun a _ => by
      rw [← h]
      ring
  rw [weightRatio, weightRatio, h1, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_range]
  ring

end Ratio

section Weight

variable {ι : Type u} {R : Type v} [CommRing R] [Algebra ℚ R]

/-- The parameter of the classical part of a crossing: `t` for a positive crossing, `t⁻¹` for
a negative one. -/
def Crossing.tau (t : Rˣ) (c : Crossing ι) : R := if c.pos then (t : R) else ((t⁻¹ : Rˣ) : R)

/-- The first base of the powers in the weight of a crossing: `Q⁻¹` for a positive crossing,
`Q` for a negative one. -/
def Crossing.qa (Q : Rˣ) (c : Crossing ι) : R := if c.pos then ((Q⁻¹ : Rˣ) : R) else (Q : R)

/-- The second base of the powers in the weight of a crossing: `Q⁻¹` for a positive crossing,
`1` for a negative one. -/
def Crossing.qb (Q : Rˣ) (c : Crossing ι) : R := if c.pos then ((Q⁻¹ : Rˣ) : R) else 1

/-- The weight of a crossing divided by its classical part `τ ^ l * (l + n choose n)`, as a
function of the number `n` of units moved, the label `l` of the position that gains them
(before the crossing) and the label `u` of the position that loses them (after the
crossing). -/
noncomputable def Crossing.ratio (t Q : Rˣ) (c : Crossing ι) (n l u : ℕ) : R :=
  weightRatio (Q : R) (c.qa Q) (c.qb Q) (1 - c.tau t) (c.tau t) n l u

omit [Algebra ℚ R] in
/-- The parameter `τ` of a crossing commutes with ring homomorphisms. -/
theorem Crossing.map_tau {S : Type*} [CommRing S] (f : R →+* S) (t : Rˣ) (c : Crossing ι) :
    f (c.tau t) = c.tau (Units.map (f : R →* S) t) := by
  unfold Crossing.tau
  split_ifs
  · rfl
  · rw [← map_inv]
    rfl

omit [Algebra ℚ R] in
/-- The first base of a crossing commutes with ring homomorphisms. -/
theorem Crossing.map_qa {S : Type*} [CommRing S] (f : R →+* S) (Q : Rˣ) (c : Crossing ι) :
    f (c.qa Q) = c.qa (Units.map (f : R →* S) Q) := by
  unfold Crossing.qa
  split_ifs
  · rw [← map_inv]
    rfl
  · rfl

omit [Algebra ℚ R] in
/-- The second base of a crossing commutes with ring homomorphisms. -/
theorem Crossing.map_qb {S : Type*} [CommRing S] (f : R →+* S) (Q : Rˣ) (c : Crossing ι) :
    f (c.qb Q) = c.qb (Units.map (f : R →* S) Q) := by
  unfold Crossing.qb
  split_ifs
  · rw [← map_inv]
    rfl
  · rw [map_one]

/-- `Crossing.ratio` commutes with ring homomorphisms. -/
theorem Crossing.map_ratio {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (t Q : Rˣ)
    (c : Crossing ι) (n l u : ℕ) :
    f (c.ratio t Q n l u)
      = c.ratio (Units.map (f : R →* S) t) (Units.map (f : R →* S) Q) n l u := by
  rw [Crossing.ratio, Crossing.ratio, map_weightRatio, map_sub, map_one, Crossing.map_tau,
    Crossing.map_qa, Crossing.map_qb]
  rfl

omit [Algebra ℚ R] in
/-- Reversing the order of the factors `1 - β * q ^ (k - a)`, `a < n`. -/
theorem prod_one_sub_mul_pow_sub (β q : R) {k n : ℕ} (hn : n ≤ k) :
    ∏ a ∈ Finset.range n, (1 - β * q ^ (k - a))
      = ∏ a ∈ Finset.range n, ((1 - β) - β * (q ^ (k - n + 1 + a) - 1)) := by
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun a ha => ?_
  have ha' := Finset.mem_range.mp ha
  rw [show k - (n - 1 - a) = k - n + 1 + a by omega]
  ring

/-- The weight of a crossing is its classical part `τ ^ l * (l + n choose n)` times
`Crossing.ratio`. -/
theorem Crossing.weight_eq_mul_ratio (t Q : Rˣ) (c : Crossing ι) (s : ι → ℕ) {n : ℕ}
    (hn : n ≤ s c.src) :
    c.weight t Q s n = c.tau t ^ s c.tgt * ((s c.tgt + n).choose n : R) *
      c.ratio t Q n (s c.tgt) (s c.src - n) := by
  by_cases hc : c.pos
  · simp only [Crossing.src, Crossing.tgt, hc, if_true] at hn ⊢
    have h1 : s c.right * (s c.left + 1) = s c.right * (s c.left - n + 1) + s c.right * n := by
      rw [← Nat.mul_add]
      congr 1
      omega
    rw [Crossing.weight, if_pos hc, Crossing.ratio, weightRatio, Crossing.tau, Crossing.qa,
      Crossing.qb, if_pos hc, if_pos hc, if_pos hc, ← choose_mul_gaussRatio,
      prod_one_sub_mul_pow_sub _ _ hn, h1, pow_add]
    ring
  · simp only [Crossing.src, Crossing.tgt, hc, if_false, Bool.false_eq_true] at hn ⊢
    rw [Crossing.weight, if_neg hc, Crossing.ratio, weightRatio, Crossing.tau, Crossing.qa,
      Crossing.qb, if_neg hc, if_neg hc, if_neg hc, ← choose_mul_gaussRatio,
      prod_one_sub_mul_pow_sub _ _ hn, one_pow]
    ring

end Weight

section Slope

open PowerSeries

variable {A : Type v} [CommRing A] [Algebra ℚ A] {σ : Type*} [DecidableEq σ]

omit [Algebra ℚ A] in
/-- The coefficients of `(1 + X) ^ i` are the binomial coefficients. -/
theorem coeff_one_add_X_pow (i j : ℕ) :
    coeff j ((1 + X : PowerSeries A) ^ i) = (i.choose j : A) := by
  have h : ((1 + X : PowerSeries A) ^ i) =
      (((1 + Polynomial.X) ^ i : Polynomial A) : PowerSeries A) := by
    rw [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X]
  rw [h, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

omit [Algebra ℚ A] in
/-- The coefficients of the `Q`-number `[m]` at `Q = 1 + X`. -/
theorem coeff_qNat_one_add_X (m j : ℕ) :
    coeff j (qNat (1 + X : PowerSeries A) m) = (m.choose (j + 1) : A) := by
  induction m with
  | zero => simp [qNat]
  | succ m ih =>
    rw [qNat, Finset.sum_range_succ, ← qNat, map_add, ih, coeff_one_add_X_pow,
      Nat.choose_succ_succ' m j]
    push_cast
    ring

/-- The coefficients of `[m + 1] / (m + 1)` at `Q = 1 + X`. -/
theorem coeff_qRatio (m j : ℕ) :
    coeff j (qRatio (1 + X : PowerSeries A) m) = ((j + 1 : ℚ)⁻¹) • ((m.choose j : ℕ) : A) := by
  have hm : (m + 1 : ℚ) ≠ 0 := by positivity
  have hj : (j + 1 : ℚ) ≠ 0 := by positivity
  have h1 : (((m + 1).choose (j + 1) : ℕ) : A) =
      ((m + 1 : ℚ) * (j + 1 : ℚ)⁻¹) • ((m.choose j : ℕ) : A) := by
    have h2 := Nat.add_one_mul_choose_eq m j
    have h3 : (m + 1 : ℚ) * (m.choose j : ℚ) = ((m + 1).choose (j + 1) : ℚ) * (j + 1) := by
      exact_mod_cast h2
    have h4 : ((m + 1 : ℚ) * (j + 1 : ℚ)⁻¹) * (m.choose j : ℚ) = ((m + 1).choose (j + 1) : ℚ) := by
      field_simp
      linarith
    rw [Algebra.smul_def, ← map_natCast (algebraMap ℚ A) ((m + 1).choose (j + 1)),
      ← map_natCast (algebraMap ℚ A) (m.choose j), ← map_mul, h4]
  rw [qRatio, map_rat_smul, coeff_qNat_one_add_X, h1, smul_smul, ← mul_assoc, inv_mul_cancel₀ hm,
    one_mul]

/-- The constant term of `[m + 1] / (m + 1)` at `Q = 1 + X` is `1`. -/
theorem constantCoeff_qRatio (m : ℕ) :
    constantCoeff (qRatio (1 + X : PowerSeries A) m) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_qRatio]
  simp

/-- The series `[l s + 1] / (l s + 1)` at `Q = 1 + X`, `l` a step function, have slope `1`. -/
theorem hasSlope_qRatio {l : (σ → ℕ) → ℕ} (hl : IsStep l) :
    HasSlope 1 (fun s => qRatio (1 + X : PowerSeries A) (l s)) := by
  intro j
  have h : (fun s => coeff j (qRatio (1 + X : PowerSeries A) (l s)))
      = fun s => (DistribSMul.toAddMonoidHom A ((j + 1 : ℚ)⁻¹)) (((l s).choose j : ℕ) : A) := by
    funext s
    rw [coeff_qRatio]
    rfl
  rw [h]
  exact ((degLT_choose hl j).map _).mono (by omega)

/-- The coefficient of `X ^ j` in `[l s + 1] / (l s + 1) - 1` at `Q = 1 + X` has difference
degree less than `2 * j`. -/
theorem degLT_coeff_qRatio_sub_one {l : (σ → ℕ) → ℕ} (hl : IsStep l) (j : ℕ) :
    DegLT (2 * j) (fun s => coeff j (qRatio (1 + X : PowerSeries A) (l s) - 1)) :=
  (hasSlope_qRatio hl).degLT_coeff_sub_one (fun _ => constantCoeff_qRatio _) j

/-- The Gaussian binomial coefficients divided by the binomial coefficients, at `Q = 1 + X`,
have slope `2` as a function of their two arguments. -/
theorem hasSlope_gaussRatio {il jn : σ} (h : il ≠ jn) :
    HasSlope 2 (fun s : σ → ℕ => gaussRatio (1 + X : PowerSeries A) (s il) (s jn)) := by
  have hz : ∀ j, DegLT (2 * j) (fun _ : σ → ℕ => coeff j (0 : PowerSeries A)) := by
    intro j
    simp only [map_zero]
    exact degLT_zero_fun _
  refine HasSlope.of_mul_eq_mul fun i => ?_
  by_cases h1 : i = jn
  · subst h1
    refine ⟨fun s => qRatio (1 + X) (s il + s i) - 1, fun s => qRatio (1 + X) (s i) - 1,
      fun s => ?_, degLT_coeff_qRatio_sub_one (isStep_add_apply h), 
      degLT_coeff_qRatio_sub_one (isStep_apply i)⟩
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h, add_zero,
      add_sub_cancel]
    exact gaussRatio_succ_right _ _ _
  · by_cases h2 : i = il
    · subst h2
      refine ⟨fun s => qRatio (1 + X) (s i + s jn) - 1, fun s => qRatio (1 + X) (s i) - 1,
        fun s => ?_, degLT_coeff_qRatio_sub_one (isStep_add_apply h),
        degLT_coeff_qRatio_sub_one (isStep_apply i)⟩
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm h), add_zero,
        add_sub_cancel]
      exact gaussRatio_succ_left _ _ _
    · refine ⟨fun _ => 0, fun _ => 0, fun s => ?_, hz, hz⟩
      simp only [Pi.add_apply, Pi.single_eq_of_ne (Ne.symm h1), Pi.single_eq_of_ne (Ne.symm h2),
        add_zero]

omit [Algebra ℚ A] in
/-- The functions `1 - γ * (q ^ e s - 1)`, `e` a step function and `q` with constant term `1`,
have slope `1`. -/
theorem hasSlope_one_sub_mul_pow_sub_one (γ : PowerSeries A) {q : PowerSeries A}
    (hq : constantCoeff q = 1) {e : (σ → ℕ) → ℕ} (he : IsStep e) :
    HasSlope 1 (fun s => 1 - γ * (q ^ e s - 1)) :=
  (hasSlope_const 1 1).sub
    ((hasSlope_const 1 γ).mul ((hasSlope_pow hq he).sub (hasSlope_const 1 1)))

omit [Algebra ℚ A] in
/-- The coefficient of `X ^ j` in `-γ * (q ^ e s - 1)` has difference degree less than
`2 * j`. -/
theorem degLT_coeff_mul_pow_sub_one (γ : PowerSeries A) {q : PowerSeries A}
    (hq : constantCoeff q = 1) {e : (σ → ℕ) → ℕ} (he : IsStep e) (j : ℕ) :
    DegLT (2 * j) (fun s => coeff j (1 - γ * (q ^ e s - 1) - 1)) :=
  (hasSlope_one_sub_mul_pow_sub_one γ hq he).degLT_coeff_sub_one
    (fun s => by simp [hq]) j

omit [Algebra ℚ A] in
/-- The products `∏ a < n, (1 - γ * (q ^ (u + 1 + a) - 1))` have slope `2` as a function of
`n` and `u`. -/
theorem hasSlope_prod_one_sub (γ : PowerSeries A) {q : PowerSeries A}
    (hq : constantCoeff q = 1) {jn iu : σ} (h : jn ≠ iu) :
    HasSlope 2 (fun s : σ → ℕ =>
      ∏ a ∈ Finset.range (s jn), (1 - γ * (q ^ (s iu + 1 + a) - 1))) := by
  have hz : ∀ j, DegLT (2 * j) (fun _ : σ → ℕ => coeff j (0 : PowerSeries A)) := by
    intro j
    simp only [map_zero]
    exact degLT_zero_fun _
  refine HasSlope.of_mul_eq_mul fun i => ?_
  by_cases h1 : i = jn
  · subst h1
    refine ⟨fun s => 1 - γ * (q ^ (s iu + s i + 1) - 1) - 1, fun _ => 0, fun s => ?_,
      degLT_coeff_mul_pow_sub_one γ hq ((isStep_add_apply (Ne.symm h)).add_const 1), hz⟩
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm h), add_zero,
      add_sub_cancel, Finset.prod_range_succ]
    rw [show s iu + 1 + s i = s iu + s i + 1 by ring, mul_one]
  · by_cases h2 : i = iu
    · subst h2
      refine ⟨fun s => 1 - γ * (q ^ (s i + s jn + 1) - 1) - 1,
        fun s => 1 - γ * (q ^ (s i + 1) - 1) - 1, fun s => ?_,
        degLT_coeff_mul_pow_sub_one γ hq ((isStep_add_apply (Ne.symm h)).add_const 1),
        degLT_coeff_mul_pow_sub_one γ hq ((isStep_apply i).add_const 1)⟩
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h, add_zero,
        add_sub_cancel]
      have h3 := Finset.prod_range_succ' (fun a => 1 - γ * (q ^ (s i + 1 + a) - 1)) (s jn)
      have h4 := Finset.prod_range_succ (fun a => 1 - γ * (q ^ (s i + 1 + a) - 1)) (s jn)
      rw [h3] at h4
      have h5 : ∀ a, s i + 1 + 1 + a = s i + 1 + (a + 1) := fun a => by ring
      simp only [h5, add_zero] at h4 ⊢
      rw [h4, show s i + 1 + s jn = s i + s jn + 1 by ring]
    · refine ⟨fun _ => 0, fun _ => 0, fun s => ?_, hz, hz⟩
      simp only [Pi.add_apply, Pi.single_eq_of_ne (Ne.symm h1), Pi.single_eq_of_ne (Ne.symm h2),
        add_zero]

/-- **Local rationality.**  At `Q = 1 + X`, for power series `q₁`, `q₂` with constant term `1`
and any `γ`, the function `weightRatio (1 + X) q₁ q₂ 1 γ` of the three labels has slope `2`:
its coefficient of `X ^ j` is a polynomial of degree at most `2 * j` in the labels. -/
theorem hasSlope_weightRatio (q₁ q₂ γ : PowerSeries A) (h₁ : constantCoeff q₁ = 1)
    (h₂ : constantCoeff q₂ = 1) {jn il iu : σ} (hln : il ≠ jn) (hnu : jn ≠ iu) :
    HasSlope 2 (fun s : σ → ℕ => weightRatio (1 + X) q₁ q₂ 1 γ (s jn) (s il) (s iu)) := by
  have e1 : HasSlope 2 (fun s : σ → ℕ => q₁ ^ (s il * (s iu + 1))) :=
    hasSlope_pow_mul h₁ (isStep_apply il) ((isStep_apply iu).add_const 1)
  have e2 : HasSlope 2 (fun s : σ → ℕ => q₂ ^ (s il * s jn)) :=
    hasSlope_pow_mul h₂ (isStep_apply il) (isStep_apply jn)
  have e3 := hasSlope_gaussRatio (A := A) hln
  have e4 := hasSlope_prod_one_sub γ h₁ hnu
  exact ((e1.mul e2).mul e3).mul e4

end Slope

end MelvinMorton

end RelativeWeight

section PerturbedModel

/-!
## The perturbed classical model and rationality

The proof follows Rozansky's.  Every crossing of the word gets three parameters `a`, `b`, `d`
of its own and every strand position a parameter `z`; the *perturbed classical model* is the
linear substitution `x src ↦ a * x src + τ * b * x tgt`, `x tgt ↦ d * x src` at every crossing
(`τ = t` or `t⁻¹`), followed by the scaling by the `z`.

* `MelvinMorton.sum_box_pamp_mul_det_sub_one_mem`: by MacMahon's master theorem the generating
  polynomial of the perturbed model inverts `det (1 - pcut t w o)`, modulo high powers of the
  ideal generated by `t - 1` and the deviations of the parameters from their classical values
  `a = 1 - τ`, `b = d = z = 1`.
* `MelvinMorton.stateEval`, `MelvinMorton.stateEval_sum_box`: a linear map from polynomials in
  the parameters to power series in `X = Q - 1` that sends the generating polynomial of the
  perturbed model to the state sum; it replaces the monomial `a ^ n * b ^ l * d ^ u` of a
  crossing by the weight of the crossing divided by its classical part.
* `MelvinMorton.coeff_stateEval_eq_zero`: the coefficient of `X ^ n` in `stateEval` vanishes on
  the power `2 * n + 1` of the ideal of the deviations, because the coefficient of `X ^ j` in
  the weights is a polynomial of degree at most `2 * j` in the labels.
* `MelvinMorton.coeff_stateSum_mul_det_pow_sub_mem`: rationality with the numerator,
  `MelvinMorton.exists_coeff_stateSum_mul_det_pow_sub_mem`: rationality.

-/

namespace MelvinMorton

universe u v

open MvPolynomial DifferenceDegree

variable {ι : Type u} [DecidableEq ι] [Fintype ι] {A : Type v} [CommRing A]

/-- The parameters of the perturbed classical model of a word: three parameters `(i, 0)`,
`(i, 1)`, `(i, 2)` for the crossing followed by `i` crossings in the word, and one parameter
for every strand position. -/
abbrev Param (ι : Type u) : Type u := (ℕ × Fin 3) ⊕ ι

/-- The exponent `n`, `l`, `u` of the three parameters of the `i`-th crossing. -/
noncomputable def pexp (ι : Type u) (i n l u : ℕ) : Param ι →₀ ℕ :=
  Finsupp.single (Sum.inl (i, 0)) n + Finsupp.single (Sum.inl (i, 1)) l +
    Finsupp.single (Sum.inl (i, 2)) u

omit [DecidableEq ι] [Fintype ι] in
/-- The exponent of the first parameter. -/
theorem pexp_zero (i n l u : ℕ) : pexp ι i n l u (Sum.inl (i, 0)) = n := by
  classical
  simp [pexp]

omit [DecidableEq ι] [Fintype ι] in
/-- The exponent of the second parameter. -/
theorem pexp_one (i n l u : ℕ) : pexp ι i n l u (Sum.inl (i, 1)) = l := by
  classical
  simp [pexp]

omit [DecidableEq ι] [Fintype ι] in
/-- The exponent of the third parameter. -/
theorem pexp_two (i n l u : ℕ) : pexp ι i n l u (Sum.inl (i, 2)) = u := by
  classical
  simp [pexp]

omit [DecidableEq ι] [Fintype ι] in
/-- The exponents of the parameters of the other crossings vanish. -/
theorem pexp_of_ne (i n l u : ℕ) {i' : ℕ} (h : i' ≠ i) (k : Fin 3) :
    pexp ι i n l u (Sum.inl (i', k)) = 0 := by
  classical
  simp [pexp, Ne.symm h]

omit [DecidableEq ι] [Fintype ι] in
/-- The exponents of the parameters of the strand positions vanish. -/
theorem pexp_inr (i n l u : ℕ) (j : ι) : pexp ι i n l u (Sum.inr j) = 0 := by
  classical
  simp [pexp]

/-- The weight of a crossing in the perturbed classical model: the monomial
`a ^ n * b ^ l * d ^ u` in the parameters `a`, `b`, `d` of the crossing, with the coefficient
`τ ^ l * (l + n choose n)`; here `n` units are moved, `l` is the label of the position that
gains them and `u` the label, after the crossing, of the position that loses them. -/
noncomputable def pweight (t : Aˣ) (i : ℕ) (c : Crossing ι) (s : ι → ℕ) (n : ℕ) :
    MvPolynomial (Param ι) A :=
  monomial (pexp ι i n (s c.tgt) (s c.src - n))
    (c.tau t ^ s c.tgt * ((s c.tgt + n).choose n : A))

/-- The matrix of a crossing in the perturbed classical model: the substitution
`x src ↦ a * x src + τ * b * x tgt`, `x tgt ↦ d * x src`. -/
noncomputable def pmatrix (t : Aˣ) (i : ℕ) (c : Crossing ι) :
    Matrix ι ι (MvPolynomial (Param ι) A) :=
  Matrix.diagonal (fun j => if j = c.tgt then X (Sum.inl (i, 2)) else 1) *
    elemMatrix c.src c.tgt (X (Sum.inl (i, 0))) (C (c.tau t) * X (Sum.inl (i, 1)))

omit [DecidableEq ι] [Fintype ι] in
/-- The perturbed weight as a product of powers of the parameters. -/
theorem pweight_eq (t : Aˣ) (i : ℕ) (c : Crossing ι) (s : ι → ℕ) (n : ℕ) :
    pweight t i c s n = C (c.tau t ^ s c.tgt * ((s c.tgt + n).choose n : A)) *
      (X (Sum.inl (i, 0)) ^ n * X (Sum.inl (i, 1)) ^ s c.tgt *
        X (Sum.inl (i, 2)) ^ (s c.src - n)) := by
  simp only [pweight, pexp, X_pow_eq_monomial, monomial_mul, C_mul_monomial, mul_one]

/-- The perturbed weights are the coefficients of the substitution of the perturbed matrix. -/
theorem coeff_bind₁_pmatrix (t : Aˣ) (i : ℕ) (c : Crossing ι)
    (P : MvPolynomial ι (MvPolynomial (Param ι) A)) (s : ι → ℕ) :
    coeff (expo s) (bind₁ (pmatrix t i c).toMvPolynomial P) =
      ∑ n ∈ Finset.range (c.bound s + 1), pweight t i c s n * coeff (expo (c.move s n)) P := by
  have h1 : bind₁ (pmatrix t i c).toMvPolynomial P
      = bind₁ (elemMatrix c.src c.tgt (X (Sum.inl (i, 0)) : MvPolynomial (Param ι) A)
            (C (c.tau t) * X (Sum.inl (i, 1)))).toMvPolynomial
          (bind₁ (Matrix.diagonal
            (fun j => if j = c.tgt then (X (Sum.inl (i, 2)) : MvPolynomial (Param ι) A)
              else 1)).toMvPolynomial P) := by
    rw [bind₁_bind₁, pmatrix]
    congr 2
    funext j
    rw [Matrix.toMvPolynomial_mul]
  rw [h1, coeff_bind₁_elemMatrix c.src_ne_tgt, Crossing.bound_eq]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [coeff_bind₁_diagonal, ← Crossing.move_eq, pweight_eq]
  have h2 : ∏ j, (if j = c.tgt then (X (Sum.inl (i, 2)) : MvPolynomial (Param ι) A) else 1)
      ^ c.move s n j = X (Sum.inl (i, 2)) ^ (s c.src - n) := by
    rw [Finset.prod_eq_single c.tgt]
    · rw [if_pos rfl, Crossing.move_eq, Function.update_self]
    · intro j _ hj
      rw [if_neg hj, one_pow]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [h2]
  simp only [mul_pow, map_mul, map_natCast, map_pow]
  ring

/-- The amplitude of a word in the perturbed classical model. -/
noncomputable def pamp (t : Aˣ) (w : List (Crossing ι)) (s s' : ι → ℕ) :
    MvPolynomial (Param ι) A :=
  ampIdx (pweight t) w s s'

/-- The exponent with the entries of a labelling at the parameters of the strand positions. -/
noncomputable def zexp (s : ι → ℕ) : Param ι →₀ ℕ := (expo s).mapDomain Sum.inr

omit [DecidableEq ι] in
/-- The entries of `zexp s` at the parameters of the strand positions. -/
theorem zexp_inr (s : ι → ℕ) (j : ι) : zexp s (Sum.inr j) = s j := by
  rw [zexp, Finsupp.mapDomain_apply Sum.inr_injective]
  rfl

omit [DecidableEq ι] in
/-- The entries of `zexp s` at the parameters of the crossings vanish. -/
theorem zexp_inl (s : ι → ℕ) (x : ℕ × Fin 3) : zexp s (Sum.inl x) = 0 := by
  rw [zexp]
  exact Finsupp.mapDomain_of_notMem_range _ _ (by simp)

omit [DecidableEq ι] in
/-- The monomial of `zexp s` is the product of the powers of the parameters of the strand
positions. -/
theorem monomial_zexp (s : ι → ℕ) :
    (monomial (zexp s) (1 : A)) = ∏ j, (X (Sum.inr j) : MvPolynomial (Param ι) A) ^ s j := by
  have h := congrArg (rename (Sum.inr : ι → Param ι)) (monomial_expo (R := A) s)
  rw [rename_monomial, map_prod] at h
  rw [zexp, h]
  exact Finset.prod_congr rfl fun j _ => by rw [map_pow, rename_X]

/-- The matrix of a word in the perturbed classical model, with the row of the base position
`o` replaced by zero and the row of every other position scaled by its parameter. -/
noncomputable def pcut (t : Aˣ) (w : List (Crossing ι)) (o : ι) :
    Matrix ι ι (MvPolynomial (Param ι) A) :=
  Matrix.diagonal (fun j => if j = o then 0 else X (Sum.inr j)) * wordMatrixIdx (pmatrix t) w

/-- The diagonal coefficients of the substitution of `pcut t w o`. -/
theorem symCoeff_pcut (t : Aˣ) (w : List (Crossing ι)) (o : ι) (s : ι → ℕ) :
    Matrix.symCoeff (pcut t w o) (expo s)
      = if s o = 0 then monomial (zexp s) 1 * pamp t w s s else 0 := by
  rw [pcut, Matrix.symCoeff_diagonal_mul,
    ← ampIdx_diag_eq_symCoeff (pweight t) (pmatrix t) (coeff_bind₁_pmatrix t), ← pamp]
  split_ifs with h
  · rw [monomial_zexp]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j = o
    · subst hj
      simp [h]
    · simp [hj]
  · rw [Finset.prod_eq_zero (Finset.mem_univ o), zero_mul]
    simp [h]

/-- The values of the parameters at the classical point of a word: `1 - τ` for the first
parameter of every crossing, `1` for all other parameters. -/
def twist (t : Aˣ) : List (Crossing ι) → Param ι → A
  | [], _ => 1
  | c :: w, v => (if v = Sum.inl (w.length, 0) then 1 - c.tau t else 1) * twist t w v

omit [Fintype ι] in
/-- The classical value of the parameter of a strand position is `1`. -/
theorem twist_inr (t : Aˣ) (w : List (Crossing ι)) (j : ι) : twist t w (Sum.inr j) = 1 := by
  induction w with
  | nil => rfl
  | cons c w ih => simp [twist, ih]

omit [Fintype ι] in
/-- The classical value of a parameter of a crossing that is not in the word is `1`. -/
theorem twist_inl_of_le (t : Aˣ) (w : List (Crossing ι)) {i : ℕ} (hi : w.length ≤ i)
    (k : Fin 3) : twist t w (Sum.inl (i, k)) = 1 := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [List.length_cons] at hi
    have h : (Sum.inl (i, k) : Param ι) ≠ Sum.inl (w.length, 0) := by
      intro h
      have := congrArg Prod.fst (Sum.inl_injective h)
      simp at this
      omega
    rw [twist, if_neg h, one_mul, ih (by omega)]

omit [Fintype ι] in
/-- The classical values of the second and third parameters of a crossing are `1`. -/
theorem twist_inl_of_ne_zero (t : Aˣ) (w : List (Crossing ι)) (i : ℕ) {k : Fin 3}
    (hk : k ≠ 0) : twist t w (Sum.inl (i, k)) = 1 := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    have h : (Sum.inl (i, k) : Param ι) ≠ Sum.inl (w.length, 0) := by
      intro h
      exact hk (congrArg Prod.snd (Sum.inl_injective h))
    rw [twist, if_neg h, one_mul, ih]

omit [Fintype ι] in
/-- Prepending a crossing does not change the classical values of the parameters of the
crossings of the word. -/
theorem twist_cons_of_lt (t : Aˣ) (c : Crossing ι) (w : List (Crossing ι)) {i : ℕ}
    (hi : i < w.length) (k : Fin 3) :
    twist t (c :: w) (Sum.inl (i, k)) = twist t w (Sum.inl (i, k)) := by
  have h : (Sum.inl (i, k) : Param ι) ≠ Sum.inl (w.length, 0) := by
    intro h
    have := congrArg Prod.fst (Sum.inl_injective h)
    simp at this
    omega
  rw [twist, if_neg h, one_mul]

omit [Fintype ι] in
/-- The classical value of the first parameter of the first crossing of a word is `1 - τ`. -/
theorem twist_cons_self (t : Aˣ) (c : Crossing ι) (w : List (Crossing ι)) :
    twist t (c :: w) (Sum.inl (w.length, 0)) = 1 - c.tau t := by
  rw [twist, if_pos rfl, twist_inl_of_le t w le_rfl, mul_one]

omit [DecidableEq ι] [Fintype ι] in
/-- `1 - τ` is a multiple of `t - 1`. -/
theorem Crossing.exists_one_sub_tau_eq (t : Aˣ) (c : Crossing ι) :
    ∃ a : A, 1 - c.tau t = a * ((t : A) - 1) := by
  by_cases hc : c.pos
  · refine ⟨-1, ?_⟩
    rw [Crossing.tau, if_pos hc]
    ring
  · refine ⟨((t⁻¹ : Aˣ) : A), ?_⟩
    rw [Crossing.tau, if_neg hc, mul_sub, Units.inv_mul, mul_one]

/-- The ideal generated by the differences of the parameters and their classical values. -/
noncomputable def pIdeal (t : Aˣ) (w : List (Crossing ι)) : Ideal (MvPolynomial (Param ι) A) :=
  Ideal.span (Set.range fun v : Param ι => X v - C (twist t w v))

omit [Fintype ι] in
/-- The classical value of the first parameter of a crossing of the word is a multiple of
`t - 1`. -/
theorem C_twist_mem (t : Aˣ) (w : List (Crossing ι)) {i : ℕ} (hi : i < w.length) :
    (C (twist t w (Sum.inl (i, 0))) : MvPolynomial (Param ι) A)
      ∈ Ideal.span {(C ((t : A) - 1) : MvPolynomial (Param ι) A)} := by
  induction w with
  | nil => simp at hi
  | cons c w ih =>
    rw [List.length_cons] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · rw [twist_cons_of_lt t c w h]
      exact ih h
    · subst h
      obtain ⟨a, ha⟩ := c.exists_one_sub_tau_eq t
      rw [twist_cons_self, ha, C_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

omit [Fintype ι] in
/-- The perturbed weight of a crossing of the word that moves `n` units lies in the `n`-th
power of the ideal generated by `t - 1` and `pIdeal`. -/
theorem pweight_mem_pow (t : Aˣ) (w : List (Crossing ι)) {i : ℕ} (hi : i < w.length)
    (c : Crossing ι) (s : ι → ℕ) (n : ℕ) :
    pweight t i c s n ∈ (Ideal.span {(C ((t : A) - 1) : MvPolynomial (Param ι) A)} ⊔
      pIdeal t w) ^ n := by
  have hX : (X (Sum.inl (i, 0)) : MvPolynomial (Param ι) A)
      ∈ Ideal.span {(C ((t : A) - 1) : MvPolynomial (Param ι) A)} ⊔ pIdeal t w := by
    have h1 : (X (Sum.inl (i, 0)) : MvPolynomial (Param ι) A)
        = C (twist t w (Sum.inl (i, 0))) +
          (X (Sum.inl (i, 0)) - C (twist t w (Sum.inl (i, 0)))) := by
      ring
    rw [h1]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (C_twist_mem t w hi))
      (Ideal.mem_sup_right (Ideal.subset_span ⟨_, rfl⟩))
  rw [pweight_eq]
  refine Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ ?_))
  exact Ideal.pow_mem_pow hX n

/-- MacMahon's master theorem in the perturbed classical model: for a word whose permutation
is a full cycle, the sum over a large box of the perturbed diagonal amplitudes, weighted by the
monomials of the labellings, inverts `det (1 - pcut t w o)` modulo the `D`-th power of the ideal
generated by `t - 1` and `pIdeal`. -/
theorem sum_box_pamp_mul_det_sub_one_mem (t : Aˣ) (w : List (Crossing ι))
    (hw : (wordPerm w).IsCycleOn (Set.univ : Set ι)) (o : ι) (D M : ℕ)
    (hM : D * Fintype.card ι + 1 ≤ M) :
    (∑ s ∈ box o M, monomial (zexp s) 1 * pamp t w s s) * Matrix.det (1 - pcut t w o) - 1
      ∈ (Ideal.span {(C ((t : A) - 1) : MvPolynomial (Param ι) A)} ⊔ pIdeal t w) ^ D :=
  sum_box_mul_det_sub_one_mem _ (pcut t w o) o _ (symCoeff_pcut t w o) D
    (fun s x ho hx => Ideal.mul_mem_left _ _
      (ampIdx_diag_mem_pow _ (pweight t) w (fun _ hi c s n => pweight_mem_pow t w hi c s n)
        hw s o x ho D hx)) M hM

omit [DecidableEq ι] [Fintype ι] in
/-- A polynomial is congruent to its value at a point modulo the ideal generated by the
differences of the variables and their values. -/
theorem sub_C_eval_mem_span {σ : Type*} (e : σ → A) (P : MvPolynomial σ A) :
    P - C (eval e P) ∈ Ideal.span (Set.range fun v : σ => (X v - C (e v) : MvPolynomial σ A)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have h : p + q - C (eval e (p + q)) = (p - C (eval e p)) + (q - C (eval e q)) := by
      rw [map_add, C_add]
      ring
    rw [h]
    exact Ideal.add_mem _ hp hq
  | mul_X p v hp =>
    have h : p * X v - C (eval e (p * X v))
        = (p - C (eval e p)) * X v + C (eval e p) * (X v - C (e v)) := by
      rw [map_mul, eval_X, C_mul]
      ring
    rw [h]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp)
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, rfl⟩))

omit [Fintype ι] in
/-- The matrix `elemMatrix p q α β` under a ring homomorphism. -/
theorem elemMatrix_map {S : Type*} [CommRing S] (f : A →+* S) (p q : ι) (α β : A) :
    (elemMatrix p q α β).map f = elemMatrix p q (f α) (f β) := by
  ext a b
  simp only [Matrix.map_apply, elemMatrix, Matrix.of_apply]
  split_ifs <;> simp

/-- At the classical values of its parameters the perturbed matrix of a crossing is the matrix
of the crossing at `Q = 1`. -/
theorem map_eval_pmatrix (t : Aˣ) (i : ℕ) (c : Crossing ι) (e : Param ι → A)
    (h0 : e (Sum.inl (i, 0)) = 1 - c.tau t) (h1 : e (Sum.inl (i, 1)) = 1)
    (h2 : e (Sum.inl (i, 2)) = 1) : (pmatrix t i c).map (eval e) = c.matrix t := by
  have hd : (Matrix.diagonal fun j => if j = c.tgt then
      (X (Sum.inl (i, 2)) : MvPolynomial (Param ι) A) else 1).map (eval e) = 1 := by
    rw [Matrix.diagonal_map (map_zero _), ← Matrix.diagonal_one]
    congr 1
    funext j
    split_ifs
    · rw [eval_X, h2]
    · rw [map_one]
  rw [pmatrix, Matrix.map_mul, hd, one_mul, elemMatrix_map, eval_X, map_mul, eval_C, eval_X, h0,
    h1, mul_one, Crossing.matrix, Crossing.src, Crossing.tgt, Crossing.tau]
  split_ifs <;> rfl

/-- At the classical values of its parameters the perturbed matrix of a word is the matrix of
the word at `Q = 1`. -/
theorem map_eval_wordMatrixIdx (t : Aˣ) (w : List (Crossing ι)) (e : Param ι → A)
    (he : ∀ (i : ℕ) (k : Fin 3), i < w.length → e (Sum.inl (i, k)) = twist t w (Sum.inl (i, k))) :
    (wordMatrixIdx (pmatrix t) w).map (eval e) = wordMatrix t w := by
  induction w with
  | nil => simp [wordMatrixIdx, wordMatrix]
  | cons c w ih =>
    have he' : ∀ (i : ℕ) (k : Fin 3), i < w.length →
        e (Sum.inl (i, k)) = twist t w (Sum.inl (i, k)) := by
      intro i k hi
      rw [he i k (by simp; omega), twist_cons_of_lt t c w hi]
    rw [wordMatrixIdx, wordMatrix, Matrix.map_mul, ih he']
    congr 1
    refine map_eval_pmatrix t w.length c e ?_ ?_ ?_
    · rw [he _ _ (by simp), twist_cons_self]
    · rw [he _ _ (by simp), twist_inl_of_ne_zero t _ _ (by decide)]
    · rw [he _ _ (by simp), twist_inl_of_ne_zero t _ _ (by decide)]

/-- At the classical values of the parameters the determinant of the perturbed model is the
determinant of the model at `Q = 1`. -/
theorem eval_twist_det (t : Aˣ) (w : List (Crossing ι)) (o : ι) :
    eval (twist t w) (Matrix.det (1 - pcut t w o)) = Matrix.det (1 - cutMatrix t w o) := by
  have hd : (Matrix.diagonal fun j => if j = o then
      (0 : MvPolynomial (Param ι) A) else X (Sum.inr j)).map (eval (twist t w))
      = Matrix.diagonal fun j => if j = o then 0 else 1 := by
    rw [Matrix.diagonal_map (map_zero _)]
    congr 1
    funext j
    split_ifs
    · rw [map_zero]
    · rw [eval_X, twist_inr]
  rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_sub _ (map_sub _),
    Matrix.map_one _ (map_zero _) (map_one _), pcut, Matrix.map_mul, hd,
    map_eval_wordMatrixIdx t w _ (fun _ _ _ => rfl), cutMatrix]

/-- The determinant of the perturbed model is congruent to the determinant of the model at
`Q = 1` modulo `pIdeal`. -/
theorem C_det_sub_det_mem (t : Aˣ) (w : List (Crossing ι)) (o : ι) :
    C (Matrix.det (1 - cutMatrix t w o)) - Matrix.det (1 - pcut t w o) ∈ pIdeal t w := by
  have h := sub_C_eval_mem_span (twist t w) (Matrix.det (1 - pcut t w o))
  rw [eval_twist_det] at h
  have h2 := neg_mem h
  rwa [neg_sub] at h2

/-! ### The functional that turns the perturbed classical model into the state sum -/

section Series

variable [Algebra ℚ A]

/-- A unit `t` of `A` as a constant power series. -/
noncomputable def tSer (t : Aˣ) : (PowerSeries A)ˣ :=
  Units.map (PowerSeries.C : A →+* PowerSeries A).toMonoidHom t

variable (A) in
/-- The unit `Q = 1 + X` of the ring of power series. -/
noncomputable def qSer : (PowerSeries A)ˣ :=
  IsUnit.unit (a := (1 + PowerSeries.X : PowerSeries A))
    (PowerSeries.isUnit_iff_constantCoeff.2 (by simp))

omit [Algebra ℚ A] in
/-- The value of `qSer` is `1 + X`. -/
theorem val_qSer : ((qSer A : (PowerSeries A)ˣ) : PowerSeries A) = 1 + PowerSeries.X :=
  IsUnit.unit_spec _

omit [DecidableEq ι] [Fintype ι] [Algebra ℚ A] in
/-- The parameter `τ` of a crossing for the constant power series `t`. -/
theorem Crossing.tau_tSer (t : Aˣ) (c : Crossing ι) :
    c.tau (tSer t) = PowerSeries.C (c.tau t) := by
  unfold Crossing.tau
  split_ifs <;> rfl

/-- The product over the crossings of a word of the factors `Crossing.ratio` of their weights,
as a function of the exponents of the parameters of the crossings. -/
noncomputable def labelG (t Q : (PowerSeries A)ˣ) :
    List (Crossing ι) → (Param ι →₀ ℕ) → PowerSeries A
  | [], _ => 1
  | c :: w, m => c.ratio t Q (m (Sum.inl (w.length, 0))) (m (Sum.inl (w.length, 1)))
      (m (Sum.inl (w.length, 2))) * labelG t Q w m

/-- The linear map with `X ^ m ↦ H m * labelG t Q w m` sends the perturbed amplitudes of the
word `w`, times a monomial in the other parameters, to the amplitudes of `w`: here `H` does not
depend on the exponents of the parameters of the crossings of `w`. -/
theorem labelEval_monomial_mul_pamp (t : Aˣ) (Q : (PowerSeries A)ˣ) (w : List (Crossing ι))
    (H : (Param ι →₀ ℕ) → PowerSeries A)
    (hH : ∀ m m' : Param ι →₀ ℕ, (∀ j, m (Sum.inr j) = m' (Sum.inr j)) →
      (∀ i k, w.length ≤ i → m (Sum.inl (i, k)) = m' (Sum.inl (i, k))) → H m = H m')
    (m : Param ι →₀ ℕ) (hm : ∀ i k, i < w.length → m (Sum.inl (i, k)) = 0) (s s' : ι → ℕ) :
    labelEval A (fun m' => H m' * labelG (tSer t) Q w m') (monomial m 1 * pamp t w s s')
      = H m * amp (tSer t) Q w s s' := by
  induction w generalizing H m s with
  | nil =>
    rw [pamp, ampIdx, amp_nil]
    split_ifs
    · rw [mul_one, labelEval_monomial, one_smul, labelG, mul_one]
    · rw [mul_zero, map_zero, mul_zero]
  | cons c w ih =>
    rw [pamp, ampIdx, amp_cons, Finset.mul_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' : n ≤ s c.src := by
      have h0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      rwa [Crossing.bound_eq] at h0
    have e1 : monomial m (1 : A) * (pweight t w.length c s n *
          ampIdx (pweight t) w (c.move s n) s')
        = (c.tau t ^ s c.tgt * ((s c.tgt + n).choose n : A)) •
          (monomial (m + pexp ι w.length n (s c.tgt) (s c.src - n)) 1 *
            pamp t w (c.move s n) s') := by
      rw [pweight, smul_eq_C_mul, ← mul_assoc, monomial_mul, one_mul, ← mul_assoc,
        C_mul_monomial, mul_one, pamp]
    have e2 : (fun m' => H m' * labelG (tSer t) Q (c :: w) m')
        = fun m' => (H m' * c.ratio (tSer t) Q (m' (Sum.inl (w.length, 0)))
            (m' (Sum.inl (w.length, 1))) (m' (Sum.inl (w.length, 2)))) *
              labelG (tSer t) Q w m' := by
      funext m'
      rw [labelG, mul_assoc]
    have hm0 : ∀ k : Fin 3, m (Sum.inl (w.length, k)) = 0 := fun k => hm _ k (by simp)
    rw [e1, map_smul, e2, ih]
    · have h3 : H (m + pexp ι w.length n (s c.tgt) (s c.src - n)) = H m := by
        refine hH _ _ (fun j => ?_) fun i k hi => ?_
        · rw [Finsupp.add_apply, pexp_inr, add_zero]
        · rw [Finsupp.add_apply, pexp_of_ne _ _ _ _ (by simp at hi; omega), add_zero]
      simp only [Finsupp.add_apply, pexp_zero, pexp_one, pexp_two, hm0, zero_add]
      rw [h3, Crossing.weight_eq_mul_ratio _ _ _ _ hn', Crossing.tau_tSer,
        PowerSeries.smul_eq_C_mul, map_mul, map_pow, map_natCast]
      ring
    · intro m₁ m₂ h1 h2
      rw [hH m₁ m₂ h1 fun i k hi => h2 i k (by simp at hi; omega), h2 _ _ le_rfl,
        h2 _ _ le_rfl, h2 _ _ le_rfl]
    · intro i k hi
      rw [Finsupp.add_apply, hm i k (by simp; omega), pexp_of_ne _ _ _ _ (by omega)]

/-- The linear map from the parameters of the perturbed classical model to power series in
`X = Q - 1` that sends the monomial with exponents `m` to `Q ^ |m_z| * labelG m`, where `m_z`
are the exponents of the parameters of the strand positions. -/
noncomputable def stateEval (t : Aˣ) (w : List (Crossing ι)) :
    MvPolynomial (Param ι) A →ₗ[A] PowerSeries A :=
  labelEval A fun m => ((qSer A : (PowerSeries A)ˣ) : PowerSeries A) ^ (∑ j, m (Sum.inr j)) *
    labelG (tSer t) (qSer A) w m

/-- `stateEval` sends the generating polynomial of the perturbed classical model over a box to
the partial state sum. -/
theorem stateEval_sum_box (t : Aˣ) (w : List (Crossing ι)) (o : ι) (M : ℕ) :
    stateEval t w (∑ s ∈ box o M, monomial (zexp s) 1 * pamp t w s s)
      = stateSum (tSer t) (qSer A) w o M := by
  rw [map_sum, stateSum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [stateEval, labelEval_monomial_mul_pamp t (qSer A) w
    (fun m => ((qSer A : (PowerSeries A)ˣ) : PowerSeries A) ^ (∑ j, m (Sum.inr j)))
    (fun m m' h1 _ => by simp only [h1]) (zexp s) (fun i k _ => zexp_inl s _)]
  simp only [zexp_inr]

/-- The product of the powers `(1 - τ) ^ n` of the classical values of the first parameters
of the crossings of a word, `n` their exponents. -/
def twistChar (t : Aˣ) : List (Crossing ι) → (Param ι →₀ ℕ) → A
  | [], _ => 1
  | c :: w, m => (1 - c.tau t) ^ m (Sum.inl (w.length, 0)) * twistChar t w m

omit [Fintype ι] [Algebra ℚ A] in
/-- Raising an exponent by one multiplies `twistChar` by the classical value of the
parameter. -/
theorem twistChar_add_single (t : Aˣ) (w : List (Crossing ι)) (m : Param ι →₀ ℕ)
    (v : Param ι) : twistChar t w (m + Finsupp.single v 1) = twist t w v * twistChar t w m := by
  induction w with
  | nil => simp [twistChar, twist]
  | cons c w ih =>
    rw [twistChar, twist, ih, Finsupp.add_apply, Finsupp.single_apply, twistChar]
    split_ifs
    · rw [pow_succ]
      ring
    · rw [add_zero]
      ring

/-- The product over the crossings of a word of the factors `weightRatio` of their weights with
the powers `(1 - τ) ^ n` taken out, times `Q ^ |s_z|`, as a function of the exponents of all
parameters; `γ c` stands for `τ / (1 - τ)`. -/
noncomputable def slopeG (γ : Crossing ι → PowerSeries A) :
    List (Crossing ι) → (Param ι → ℕ) → PowerSeries A
  | [], s => (1 + PowerSeries.X) ^ (∑ j, s (Sum.inr j))
  | c :: w, s => weightRatio (1 + PowerSeries.X) (c.qa (qSer A)) (c.qb (qSer A)) 1 (γ c)
      (s (Sum.inl (w.length, 0))) (s (Sum.inl (w.length, 1))) (s (Sum.inl (w.length, 2))) *
        slopeG γ w s

omit [Algebra ℚ A] in
/-- The constant term of `Q⁻¹` is `1`. -/
theorem constantCoeff_qSer_inv :
    PowerSeries.constantCoeff (((qSer A)⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) = 1 := by
  have h : PowerSeries.constantCoeff (((qSer A : (PowerSeries A)ˣ) : PowerSeries A) *
      (((qSer A)⁻¹ : (PowerSeries A)ˣ) : PowerSeries A)) = 1 := by
    rw [Units.mul_inv, map_one]
  rwa [map_mul, val_qSer, map_add, map_one, PowerSeries.constantCoeff_X, add_zero, one_mul] at h

omit [DecidableEq ι] [Fintype ι] [Algebra ℚ A] in
/-- The constant term of the first base of a crossing is `1`. -/
theorem Crossing.constantCoeff_qa (c : Crossing ι) :
    PowerSeries.constantCoeff (c.qa (qSer A)) = 1 := by
  unfold Crossing.qa
  split_ifs
  · exact constantCoeff_qSer_inv
  · rw [val_qSer, map_add, map_one, PowerSeries.constantCoeff_X, add_zero]

omit [DecidableEq ι] [Fintype ι] [Algebra ℚ A] in
/-- The constant term of the second base of a crossing is `1`. -/
theorem Crossing.constantCoeff_qb (c : Crossing ι) :
    PowerSeries.constantCoeff (c.qb (qSer A)) = 1 := by
  unfold Crossing.qb
  split_ifs
  · exact constantCoeff_qSer_inv
  · rw [map_one]

/-- **Rationality, local to global.**  The function `slopeG γ w` of the exponents of all
parameters has slope `2`: its coefficient of `X ^ j` is a polynomial of degree at most `2 * j`
in the exponents. -/
theorem hasSlope_slopeG (γ : Crossing ι → PowerSeries A) (w : List (Crossing ι)) :
    HasSlope 2 (slopeG γ w) := by
  induction w with
  | nil =>
    have hs : IsStep (fun s : Param ι → ℕ => ∑ j, s (Sum.inr j)) := by
      intro v
      rcases v with x | j₀
      · exact Or.inr fun s => by simp
      · exact Or.inl fun s => by
          simp [Finset.sum_add_distrib, Pi.single_apply]
    exact (hasSlope_pow (by simp) hs).mono (by omega)
  | cons c w ih =>
    have h1 : (Sum.inl (w.length, 1) : Param ι) ≠ Sum.inl (w.length, 0) := by
      intro h
      have := congrArg Prod.snd (Sum.inl_injective h)
      simp at this
    have h2 : (Sum.inl (w.length, 0) : Param ι) ≠ Sum.inl (w.length, 2) := by
      intro h
      have := congrArg Prod.snd (Sum.inl_injective h)
      simp at this
    exact (hasSlope_weightRatio _ _ (γ c) c.constantCoeff_qa c.constantCoeff_qb h1 h2).mul ih

omit [DecidableEq ι] in
/-- If `γ c` is `τ / (1 - τ)` for every crossing, the function of the exponents that defines
`stateEval` is `twistChar` times `slopeG`. -/
theorem pow_mul_labelG_eq (t : Aˣ) (γ : Crossing ι → PowerSeries A)
    (hγ : ∀ c : Crossing ι,
      (1 - PowerSeries.C (c.tau t)) * γ c = PowerSeries.C (c.tau t))
    (w : List (Crossing ι)) (m : Param ι →₀ ℕ) :
    ((qSer A : (PowerSeries A)ˣ) : PowerSeries A) ^ (∑ j, m (Sum.inr j)) *
        labelG (tSer t) (qSer A) w m
      = PowerSeries.C (twistChar t w m) * slopeG γ w ⇑m := by
  induction w with
  | nil => rw [labelG, twistChar, slopeG, map_one, one_mul, mul_one, val_qSer]
  | cons c w ih =>
    have h1 : ∀ n l u : ℕ, c.ratio (tSer t) (qSer A) n l u
        = PowerSeries.C ((1 - c.tau t) ^ n) * weightRatio (1 + PowerSeries.X) (c.qa (qSer A))
            (c.qb (qSer A)) 1 (γ c) n l u := by
      intro n l u
      rw [Crossing.ratio, Crossing.tau_tSer, weightRatio_eq_pow_mul _ _ _ _ _ _ (hγ c), val_qSer,
        map_pow, map_sub, map_one]
    rw [labelG, twistChar, slopeG, h1, map_mul, mul_left_comm, ih]
    ring

/-- If every `1 - τ` has a quotient `γ c = τ / (1 - τ)`, the coefficient of `X ^ n` in
`stateEval` vanishes on the power `2 * n + 1` of `pIdeal`. -/
theorem coeff_stateEval_eq_zero_of_quotient (t : Aˣ) (γ : Crossing ι → PowerSeries A)
    (hγ : ∀ c : Crossing ι,
      (1 - PowerSeries.C (c.tau t)) * γ c = PowerSeries.C (c.tau t))
    (w : List (Crossing ι)) {n d : ℕ} (hd : 2 * n + 1 ≤ d) {P : MvPolynomial (Param ι) A}
    (hP : P ∈ pIdeal t w ^ d) : PowerSeries.coeff n (stateEval t w P) = 0 := by
  have h1 : stateEval t w
      = labelEval A fun m => PowerSeries.C (twistChar t w m) * slopeG γ w ⇑m := by
    rw [stateEval]
    congr 1
    funext m
    exact pow_mul_labelG_eq t γ hγ w m
  have h3 := map_labelEval (PowerSeries.coeff (R := A) n)
    (fun m => PowerSeries.C (twistChar t w m) * slopeG γ w ⇑m) P
  rw [h1, h3]
  have h2 : (fun m : Param ι →₀ ℕ =>
        PowerSeries.coeff n (PowerSeries.C (twistChar t w m) * slopeG γ w ⇑m))
      = fun m => twistChar t w m • (fun s => PowerSeries.coeff n (slopeG γ w s)) ⇑m := by
    funext m
    rw [PowerSeries.coeff_C_mul, smul_eq_mul]
  rw [h2]
  exact labelEval_eq_zero_of_mem_pow (twist t w) (twistChar t w) (twistChar_add_single t w)
    ((hasSlope_slopeG γ w n).mono hd) hP

end Series

/-! ### Change of the ring of coefficients -/

section BaseChange

variable [Algebra ℚ A] {K : Type*} [CommRing K] [Algebra ℚ K]

omit [Fintype ι] [Algebra ℚ A] [Algebra ℚ K] in
/-- The classical values of the parameters commute with ring homomorphisms. -/
theorem twist_map (ρ : A →+* K) (t : Aˣ) (w : List (Crossing ι)) (v : Param ι) :
    twist (Units.map (ρ : A →* K) t) w v = ρ (twist t w v) := by
  induction w with
  | nil => simp [twist]
  | cons c w ih =>
    rw [twist, twist, ih, map_mul, ← Crossing.map_tau]
    split_ifs <;> simp

omit [Fintype ι] [Algebra ℚ A] [Algebra ℚ K] in
/-- The powers of `pIdeal` are sent to the powers of `pIdeal` by a change of coefficients. -/
theorem map_mem_pIdeal_pow (ρ : A →+* K) (t : Aˣ) (w : List (Crossing ι)) {d : ℕ}
    {P : MvPolynomial (Param ι) A} (hP : P ∈ pIdeal t w ^ d) :
    MvPolynomial.map ρ P ∈ pIdeal (Units.map (ρ : A →* K) t) w ^ d := by
  have h := Ideal.mem_map_of_mem (MvPolynomial.map ρ) hP
  rw [Ideal.map_pow] at h
  refine Ideal.pow_right_mono ?_ d h
  rw [pIdeal, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  refine Ideal.subset_span ⟨v, ?_⟩
  simp only [twist_map, map_sub, MvPolynomial.map_X, MvPolynomial.map_C]

omit [Algebra ℚ A] [Algebra ℚ K] in
/-- The constant series `t` under a change of coefficients. -/
theorem map_tSer (ρ : A →+* K) (t : Aˣ) :
    Units.map
        ((PowerSeries.map ρ : PowerSeries A →+* PowerSeries K) : PowerSeries A →* PowerSeries K)
      (tSer t) = tSer (Units.map (ρ : A →* K) t) := by
  ext1
  simp [tSer]

omit [Algebra ℚ A] [Algebra ℚ K] in
/-- The series `Q = 1 + X` under a change of coefficients. -/
theorem map_qSer (ρ : A →+* K) :
    Units.map
        ((PowerSeries.map ρ : PowerSeries A →+* PowerSeries K) : PowerSeries A →* PowerSeries K)
      (qSer A) = qSer K := by
  ext1
  rw [Units.coe_map, val_qSer, val_qSer]
  simp

omit [DecidableEq ι] [Fintype ι] in
/-- `labelG` commutes with a change of coefficients. -/
theorem map_labelG (ρ : A →+* K) (t : Aˣ) (w : List (Crossing ι)) (m : Param ι →₀ ℕ) :
    PowerSeries.map ρ (labelG (tSer t) (qSer A) w m)
      = labelG (tSer (Units.map (ρ : A →* K) t)) (qSer K) w m := by
  induction w with
  | nil => simp [labelG]
  | cons c w ih => rw [labelG, labelG, map_mul, ih, Crossing.map_ratio, map_tSer, map_qSer]

omit [DecidableEq ι] in
/-- `stateEval` commutes with a change of coefficients. -/
theorem map_stateEval (ρ : A →+* K) (t : Aˣ) (w : List (Crossing ι))
    (P : MvPolynomial (Param ι) A) :
    PowerSeries.map ρ (stateEval t w P)
      = stateEval (Units.map (ρ : A →* K) t) w (MvPolynomial.map ρ P) := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | monomial m a =>
    have hq : PowerSeries.map ρ ((qSer A : (PowerSeries A)ˣ) : PowerSeries A)
        = ((qSer K : (PowerSeries K)ˣ) : PowerSeries K) := by
      rw [val_qSer, val_qSer]
      simp
    rw [stateEval, stateEval, labelEval_monomial, MvPolynomial.map_monomial, labelEval_monomial,
      PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul, map_mul, map_mul, map_pow,
      PowerSeries.map_C, map_labelG, hq]

end BaseChange

/-! ### Rationality -/

section Rationality

variable [Algebra ℚ A]

/-- **Vanishing.**  If the ring of coefficients embeds into a field in which `t ≠ 1`, the
coefficient of `X ^ n` in `stateEval` vanishes on the power `2 * n + 1` of `pIdeal`: the
coefficient of `(Q - 1) ^ n` only sees the perturbation up to order `2 * n`. -/
theorem coeff_stateEval_eq_zero {K : Type*} [Field K] [Algebra ℚ K] (ρ : A →+* K)
    (hρ : Function.Injective ρ) (t : Aˣ) (ht : ρ t ≠ 1) (w : List (Crossing ι)) {n d : ℕ}
    (hd : 2 * n + 1 ≤ d) {P : MvPolynomial (Param ι) A} (hP : P ∈ pIdeal t w ^ d) :
    PowerSeries.coeff n (stateEval t w P) = 0 := by
  apply hρ
  rw [map_zero, ← PowerSeries.coeff_map, map_stateEval]
  refine coeff_stateEval_eq_zero_of_quotient (Units.map (ρ : A →* K) t)
    (fun c => PowerSeries.C (c.tau (Units.map (ρ : A →* K) t) /
      (1 - c.tau (Units.map (ρ : A →* K) t)))) (fun c => ?_) w hd (map_mem_pIdeal_pow ρ t w hP)
  have h1 : (1 : K) - c.tau (Units.map (ρ : A →* K) t) ≠ 0 := by
    intro h
    unfold Crossing.tau at h
    split_ifs at h
    · exact ht (sub_eq_zero.mp h).symm
    · have h2 : (((Units.map (ρ : A →* K) t)⁻¹ : Kˣ) : K) = 1 := (sub_eq_zero.mp h).symm
      have h3 := Units.mul_inv (Units.map (ρ : A →* K) t)
      rw [h2, mul_one] at h3
      exact ht h3
  rw [← map_one PowerSeries.C, ← map_sub, ← map_mul, mul_div_cancel₀ _ h1]

omit [Algebra ℚ A] in
/-- A power of the classical determinant is a multiple of the determinant of the perturbed model,
modulo the same power of `pIdeal`. -/
theorem exists_mul_det_sub_mem (t : Aˣ) (w : List (Crossing ι)) (o : ι) (N : ℕ) :
    ∃ U : MvPolynomial (Param ι) A, U * Matrix.det (1 - pcut t w o) -
      C (Matrix.det (1 - cutMatrix t w o)) ^ N ∈ pIdeal t w ^ N := by
  set D₀ := Matrix.det (1 - cutMatrix t w o) with hD₀
  set det' := Matrix.det (1 - pcut t w o) with hdet'
  set δ : MvPolynomial (Param ι) A := C D₀ - det' with hδ
  refine ⟨∑ i ∈ Finset.range N, C D₀ ^ i * δ ^ (N - 1 - i), ?_⟩
  have h := geom_sum₂_mul (C D₀ : MvPolynomial (Param ι) A) δ N
  rw [show (C D₀ : MvPolynomial (Param ι) A) - δ = det' by rw [hδ]; ring] at h
  rw [h, sub_sub_cancel_left]
  exact neg_mem (Ideal.pow_mem_pow (C_det_sub_det_mem t w o) N)

/-- **Rozansky's rationality with its numerator.**  Let the ring of coefficients embed into a
field in which `t ≠ 1`, let `w` be a word whose permutation is a full cycle and let `U` times the
determinant of the perturbed model be the power `2 * n + 1` of `det (1 - cutMatrix t w o)`
modulo that power of `pIdeal`.  Then the coefficient of `(Q - 1) ^ n` in the partial state sums
at `Q = 1 + X`, times the same power of the determinant, tends to that of `stateEval t w U` in
the `(t - 1)`-adic topology. -/
theorem coeff_stateSum_mul_det_pow_sub_mem {K : Type*} [Field K] [Algebra ℚ K]
    (ρ : A →+* K) (hρ : Function.Injective ρ) (t : Aˣ) (ht : ρ t ≠ 1) (w : List (Crossing ι))
    (hw : (wordPerm w).IsCycleOn (Set.univ : Set ι)) (o : ι) (n : ℕ)
    {U : MvPolynomial (Param ι) A} (hU : U * Matrix.det (1 - pcut t w o) -
      C (Matrix.det (1 - cutMatrix t w o)) ^ (2 * n + 1) ∈ pIdeal t w ^ (2 * n + 1))
    (D M : ℕ) (hM : (D + (2 * n + 1)) * Fintype.card ι + 1 ≤ M) :
    PowerSeries.coeff n (stateSum (tSer t) (qSer A) w o M) *
        Matrix.det (1 - cutMatrix t w o) ^ (2 * n + 1) - PowerSeries.coeff n (stateEval t w U)
      ∈ Ideal.span {(t : A) - 1} ^ D := by
  set N := 2 * n + 1 with hN
  set D₀ := Matrix.det (1 - cutMatrix t w o) with hD₀
  set det' := Matrix.det (1 - pcut t w o) with hdet'
  set P : MvPolynomial (Param ι) A := ∑ s ∈ box o M, monomial (zexp s) 1 * pamp t w s s with hP
  set E : MvPolynomial (Param ι) A := P * det' - 1 with hE
  have hEmem : E ∈ (Ideal.span {(C ((t : A) - 1) : MvPolynomial (Param ι) A)} ⊔
      pIdeal t w) ^ (D + N) := sum_box_pamp_mul_det_sub_one_mem t w hw o (D + N) M hM
  have hkey : C (D₀ ^ N) * P = (C D₀ ^ N - U * det') * P + U + E * U := by
    rw [C_pow, hE]
    ring
  have h1 : PowerSeries.coeff n (stateEval t w (C (D₀ ^ N) * P))
      = PowerSeries.coeff n (stateSum (tSer t) (qSer A) w o M) * D₀ ^ N := by
    rw [← smul_eq_C_mul, map_smul, map_smul, hP, stateEval_sum_box, smul_eq_mul, mul_comm]
  have h2 : PowerSeries.coeff n (stateEval t w ((C D₀ ^ N - U * det') * P)) = 0 :=
    coeff_stateEval_eq_zero ρ hρ t ht w le_rfl
      (Ideal.mul_mem_right _ _ (by simpa using neg_mem hU))
  have h3 : PowerSeries.coeff n (stateEval t w (E * U)) ∈ Ideal.span {(t : A) - 1} ^ D := by
    have h4 : E * U ∈ Ideal.span {(C ((t : A) - 1) : MvPolynomial (Param ι) A)} ^ D ⊔
        pIdeal t w ^ N :=
      Ideal.sup_pow_add_le_pow_sup_pow (Ideal.mul_mem_right _ _ hEmem)
    obtain ⟨x₁, hx₁, x₂, hx₂, hx⟩ := Submodule.mem_sup.mp h4
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hx₁
    obtain ⟨y, rfl⟩ := hx₁
    rw [← hx, map_add, map_add, coeff_stateEval_eq_zero ρ hρ t ht w le_rfl hx₂, add_zero,
      mul_comm y, ← C_pow, ← smul_eq_C_mul, map_smul, map_smul, smul_eq_mul,
      Ideal.span_singleton_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have h5 : PowerSeries.coeff n (stateSum (tSer t) (qSer A) w o M) * D₀ ^ N
      - PowerSeries.coeff n (stateEval t w U) = PowerSeries.coeff n (stateEval t w (E * U)) := by
    rw [← h1, hkey, map_add, map_add, map_add, map_add, h2]
    ring
  rw [h5]
  exact h3

/-- **Rozansky's rationality for the Verma-type state sum.**  Let the ring of coefficients
embed into a field in which `t ≠ 1`, and let `w` be a word whose permutation is a full cycle.
For every `n` there is an element `r` of the ring of coefficients such that the coefficient of
`(Q - 1) ^ n` in the partial state sums at `Q = 1 + X`, times the power `2 * n + 1` of
`det (1 - cutMatrix t w o)`, tends to `r` in the `(t - 1)`-adic topology as the box grows. -/
theorem exists_coeff_stateSum_mul_det_pow_sub_mem {K : Type*} [Field K] [Algebra ℚ K]
    (ρ : A →+* K) (hρ : Function.Injective ρ) (t : Aˣ) (ht : ρ t ≠ 1) (w : List (Crossing ι))
    (hw : (wordPerm w).IsCycleOn (Set.univ : Set ι)) (o : ι) (n : ℕ) :
    ∃ r : A, ∀ D M : ℕ, (D + (2 * n + 1)) * Fintype.card ι + 1 ≤ M →
      PowerSeries.coeff n (stateSum (tSer t) (qSer A) w o M) *
          Matrix.det (1 - cutMatrix t w o) ^ (2 * n + 1) - r
        ∈ Ideal.span {(t : A) - 1} ^ D := by
  obtain ⟨U, hU⟩ := exists_mul_det_sub_mem t w o (2 * n + 1)
  exact ⟨_, coeff_stateSum_mul_det_pow_sub_mem ρ hρ t ht w hw o n hU⟩

end Rationality

end MelvinMorton

end PerturbedModel
