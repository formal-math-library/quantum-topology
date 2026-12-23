/-
Transposition of skew Jacobi–Trudi determinants.
-/
import Canon.Lemmas.SymmetricFunction.CompleteSeries
import Canon.Lemmas.TopologicalVertex.SkewBranching
import Canon.SymmetricFunction.PowerSumSpecialization
import Canon.SymmetricFunction.Skew
import Mathlib.Data.Matrix.Block

/-!
# The skew Schur functions of transposed diagrams

Two inverse Toeplitz matrices have complementary minors with equal values up to signs, and the
positions `μ_i + n - 1 - i` and `n + j - μ'_j` of the border of a diagram in an `n × m` box are
complementary.  So a skew determinant in a sequence `h` is, up to a sign, that of the transposed
diagrams in the inverse sequence; one box added changes the sign, which is read off at a triangular
determinant.  In power sums this says that `s_(μ'/η')` is `s_(μ/η)` at `(-1)^(k-1) p_k`.

## Main results

* `SymmetricFunction.skewDet_transpose`: the determinants.
* `SymmetricFunction.specializePowerSum_skewSchur_transpose`: the values in power sums.
-/

noncomputable section

open Finset Matrix JacobiTrudi TopologicalVertex

namespace SymmetricFunction

variable {C : Type*} [CommRing C]

/-- Of two inverse matrices in blocks, the determinant of the lower right block of the second
times that of the first is the determinant of the upper left block of the first. -/
theorem det_mul_det_toBlocks₂₂ {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a]
    [DecidableEq b] {A B : Matrix (a ⊕ b) (a ⊕ b) C} (h : A * B = 1) :
    A.det * B.toBlocks₂₂.det = A.toBlocks₁₁.det := by
  have h' := h
  rw [← fromBlocks_toBlocks A, ← fromBlocks_toBlocks B, fromBlocks_multiply,
    ← fromBlocks_one, fromBlocks_inj] at h'
  have e := congrArg Matrix.det (show A * fromBlocks (1 : Matrix a a C) B.toBlocks₁₂ 0 B.toBlocks₂₂ =
      fromBlocks A.toBlocks₁₁ 0 A.toBlocks₂₁ 1 by
    conv_lhs => rw [← fromBlocks_toBlocks A]
    rw [fromBlocks_multiply, h'.2.1, h'.2.2.2]
    simp)
  rw [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one, one_mul, det_one,
    mul_one] at e
  exact e

/-- The Toeplitz matrix of a sequence. -/
def toeplitz (h : ℕ → C) (N : ℕ) : Matrix (Fin N) (Fin N) C :=
  Matrix.of fun r c => extend h ((r : ℤ) - (c : ℕ))

/-- A Toeplitz matrix with `h 0 = 1` has determinant `1`. -/
theorem det_toeplitz {h : ℕ → C} (h0 : h 0 = 1) (N : ℕ) : (toeplitz h N).det = 1 := by
  rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular fun i j (hij : j < i) => ?_]
  · exact prod_eq_one fun i _ => by
      rw [transpose_apply, toeplitz, of_apply, sub_self, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
        extend_natCast, h0]
  · rw [transpose_apply, toeplitz, of_apply, extend_of_neg]
    exact sub_neg.2 (Int.ofNat_lt.2 hij)

/-- Inverse series give inverse Toeplitz matrices. -/
theorem toeplitz_mul_toeplitz {h g : ℕ → C}
    (hg : ∀ n, (∑ x ∈ antidiagonal n, h x.1 * g x.2) = if n = 0 then 1 else 0) (N : ℕ) :
    toeplitz h N * toeplitz g N = 1 := by
  ext r c
  rw [mul_apply, one_apply]
  rcases lt_or_ge (r : ℕ) c with hrc | hrc
  · rw [if_neg (fun e => by subst e; omega)]
    refine sum_eq_zero fun k _ => ?_
    rcases lt_or_ge (r : ℕ) k with hk | hk
    · rw [toeplitz, of_apply, extend_of_neg h (by omega), zero_mul]
    · rw [toeplitz, toeplitz, of_apply, of_apply, extend_of_neg g (by omega), mul_zero]
  · rw [show (if r = c then (1 : C) else 0) = if (r : ℕ) - c = 0 then 1 else 0 from
      if_congr (by rw [Fin.ext_iff]; omega) rfl rfl, ← hg]
    refine sum_bij_ne_zero (fun k _ _ => ((r : ℕ) - k, (k : ℕ) - c)) ?_ ?_ ?_ ?_
    · intro k _ hk
      have h1 : ¬(r : ℤ) - (k : ℕ) < 0 := fun hc => hk (by simp [toeplitz, extend_of_neg h hc])
      have h2 : ¬(k : ℤ) - (c : ℕ) < 0 := fun hc => hk (by simp [toeplitz, extend_of_neg g hc])
      rw [HasAntidiagonal.mem_antidiagonal]
      omega
    · intro k _ hk l _ hl e
      have h2 : ¬(k : ℤ) - (c : ℕ) < 0 := fun hc => hk (by simp [toeplitz, extend_of_neg g hc])
      have h3 : ¬(l : ℤ) - (c : ℕ) < 0 := fun hc => hl (by simp [toeplitz, extend_of_neg g hc])
      have := congrArg Prod.snd e
      exact Fin.ext (by simp only at this; omega)
    · intro x hx hne
      rw [HasAntidiagonal.mem_antidiagonal] at hx
      have hr := r.isLt
      have e : toeplitz h N r ⟨c + x.2, by omega⟩ * toeplitz g N ⟨c + x.2, by omega⟩ c =
          h x.1 * g x.2 := by
        simp only [toeplitz, of_apply]
        rw [show (r : ℤ) - ((c + x.2 : ℕ) : ℤ) = (x.1 : ℕ) by omega,
          show ((c + x.2 : ℕ) : ℤ) - (c : ℕ) = (x.2 : ℕ) by omega, extend_natCast, extend_natCast]
      exact ⟨⟨c + x.2, by omega⟩, mem_univ _, by rwa [e],
        Prod.ext (by simp only; omega) (by simp only; omega)⟩
    · intro k _ hk
      have h1 : ¬(r : ℤ) - (k : ℕ) < 0 := fun hc => hk (by simp [toeplitz, extend_of_neg h hc])
      have h2 : ¬(k : ℤ) - (c : ℕ) < 0 := fun hc => hk (by simp [toeplitz, extend_of_neg g hc])
      simp only [toeplitz, of_apply]
      rw [show (r : ℤ) - (k : ℕ) = (((r : ℕ) - k : ℕ) : ℤ) by omega,
        show (k : ℤ) - (c : ℕ) = (((k : ℕ) - c : ℕ) : ℤ) by omega, extend_natCast, extend_natCast]

/-- The border positions of a diagram in an `n × m` box: first those of the rows, then those of
the columns. -/
def borderFun (μ : YoungDiagram) (n m : ℕ) (hm : μ.rowLen 0 ≤ m) : Fin n ⊕ Fin m → Fin (n + m)
  | .inl i => ⟨μ.rowLen i + (n - 1 - i), by
      have := μ.rowLen_anti 0 i (Nat.zero_le _)
      omega⟩
  | .inr j => ⟨n + j - μ.colLen j, by omega⟩

/-- The border positions of rows and columns are complementary. -/
theorem bijective_borderFun (μ : YoungDiagram) (n m : ℕ) (hn : μ.colLen 0 ≤ n)
    (hm : μ.rowLen 0 ≤ m) : Function.Bijective (borderFun μ n m hm) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp⟩
  have key : ∀ i j : ℕ, j < μ.rowLen i ↔ i < μ.colLen j := fun i j => by
    rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]
  rintro (⟨i, hi⟩ | ⟨i, hi⟩) (⟨j, hj⟩ | ⟨j, hj⟩) e <;>
    simp only [borderFun, Fin.ext_iff] at e
  · congr 1
    ext1
    rcases le_total i j with h | h <;> have := μ.rowLen_anti _ _ h <;> simp only <;> omega
  · have := key i j
    have := μ.colLen_anti 0 j (Nat.zero_le _)
    omega
  · have := key j i
    have := μ.colLen_anti 0 i (Nat.zero_le _)
    omega
  · congr 1
    ext1
    have h1 := μ.colLen_anti 0 i (Nat.zero_le _)
    have h2 := μ.colLen_anti 0 j (Nat.zero_le _)
    rcases le_total i j with h | h <;> have := μ.colLen_anti _ _ h <;> simp only <;> omega

/-- The border positions as an equivalence. -/
def borderEquiv (μ : YoungDiagram) (n m : ℕ) (hn : μ.colLen 0 ≤ n) (hm : μ.rowLen 0 ≤ m) :
    Fin n ⊕ Fin m ≃ Fin (n + m) :=
  Equiv.ofBijective _ (bijective_borderFun μ n m hn hm)

/-- The relative sign of the border positions of two diagrams. -/
def borderSign (μ η : YoungDiagram) (n m : ℕ) (hn : μ.colLen 0 ≤ n) (hm : μ.rowLen 0 ≤ m)
    (hn' : η.colLen 0 ≤ n) (hm' : η.rowLen 0 ≤ m) : ℤˣ :=
  Equiv.Perm.sign ((borderEquiv η n m hn' hm').trans (borderEquiv μ n m hn hm).symm)

/-- A skew determinant and the one of the transposed diagrams in the inverse sequence agree up
to the relative sign of the border positions. -/
theorem skewDet_eq_borderSign_mul {n m : ℕ} {μ η : YoungDiagram} (hn : μ.colLen 0 ≤ n)
    (hn' : η.colLen 0 ≤ n) (hm : μ.rowLen 0 ≤ m) (hm' : η.rowLen 0 ≤ m) {h g : ℕ → C}
    (h0 : h 0 = 1)
    (hg : ∀ k, (∑ x ∈ antidiagonal k, h x.1 * g x.2) = if k = 0 then 1 else 0) :
    skewDet h n μ η =
      ((borderSign μ η n m hn hm hn' hm' : ℤ) : C) * skewDet g m μ.transpose η.transpose := by
  set ρ := borderEquiv μ n m hn hm
  set γ := borderEquiv η n m hn' hm'
  have hAB : (toeplitz h (n + m)).submatrix ρ γ * (toeplitz g (n + m)).submatrix γ ρ = 1 := by
    rw [submatrix_mul_equiv, toeplitz_mul_toeplitz hg, submatrix_one_equiv]
  have h11 : ((toeplitz h (n + m)).submatrix ρ γ).toBlocks₁₁.det = skewDet h n μ η := by
    rw [skewDet]
    congr 1
    ext i j
    simp only [toBlocks₁₁, submatrix_apply, of_apply, toeplitz, ρ, γ, borderEquiv,
      Equiv.ofBijective_apply, borderFun]
    congr 1
    omega
  have h22 : ((toeplitz g (n + m)).submatrix γ ρ).toBlocks₂₂.det =
      skewDet g m μ.transpose η.transpose := by
    rw [skewDet, ← det_transpose (M := Matrix.of fun i j : Fin m => _)]
    congr 1
    ext i j
    simp only [toBlocks₂₂, submatrix_apply, of_apply, toeplitz, ρ, γ, borderEquiv,
      Equiv.ofBijective_apply, borderFun, transpose_apply, YoungDiagram.rowLen_transpose]
    have h1 := μ.colLen_anti 0 j (Nat.zero_le _)
    have h2 := η.colLen_anti 0 i (Nat.zero_le _)
    congr 1
    omega
  have hdet : ((toeplitz h (n + m)).submatrix ρ γ).det =
      ((Equiv.Perm.sign (γ.trans ρ.symm) : ℤ) : C) := by
    have : (toeplitz h (n + m)).submatrix ρ γ =
        ((toeplitz h (n + m)).submatrix ρ ρ).submatrix id (γ.trans ρ.symm) := by
      ext i j
      simp
    rw [this, det_permute', det_submatrix_equiv_self, det_toeplitz h0, mul_one]
  rw [← h11, ← h22, ← det_mul_det_toBlocks₂₂ hAB, hdet]
  rfl

/-- The determinant of a diagram and itself. -/
theorem skewDet_self (h : ℕ → C) (h0 : h 0 = 1) (L : ℕ) (μ : YoungDiagram) :
    skewDet h L μ μ = 1 := by
  rw [skewDet, Matrix.det_of_isUpperTriangular fun i j (hij : j < i) => ?_]
  · exact prod_eq_one fun i _ => by
      rw [of_apply, show (μ.rowLen i : ℤ) - μ.rowLen i - (i : ℕ) + (i : ℕ) = (0 : ℕ) by omega,
        extend_natCast, h0]
  · rw [of_apply, extend_of_neg]
    have h1 := μ.rowLen_anti j i hij.le
    have : (j : ℕ) < i := hij
    omega

/-- The determinant of a diagram and a diagram with one box less is `h 1`. -/
theorem skewDet_of_single {h : ℕ → C} (h0 : h 0 = 1) {L : ℕ} {μ η : YoungDiagram} {i₀ : ℕ}
    (hi : i₀ < L) (h1 : μ.rowLen i₀ = η.rowLen i₀ + 1)
    (hne : ∀ i, i ≠ i₀ → μ.rowLen i = η.rowLen i) : skewDet h L μ η = h 1 := by
  rw [skewDet, Matrix.det_of_isUpperTriangular fun i j (hij : j < i) => ?_]
  · rw [Finset.prod_eq_single ⟨i₀, hi⟩]
    · rw [of_apply, show (μ.rowLen ((⟨i₀, hi⟩ : Fin L) : ℕ) : ℤ) -
          η.rowLen ((⟨i₀, hi⟩ : Fin L) : ℕ) - ((⟨i₀, hi⟩ : Fin L) : ℕ) +
          ((⟨i₀, hi⟩ : Fin L) : ℕ) = ((1 : ℕ) : ℤ) by simp only; omega, extend_natCast]
    · intro i _ hii
      rw [of_apply, hne i (fun e => hii (Fin.ext e)),
        show (η.rowLen i : ℤ) - η.rowLen i - (i : ℕ) + (i : ℕ) = (0 : ℕ) by omega,
        extend_natCast, h0]
    · simp
  · rw [of_apply, extend_of_neg]
    have h2 := μ.rowLen_anti j i hij.le
    have h3 : (j : ℕ) < i := hij
    have h4 := η.rowLen_anti j i hij.le
    by_cases hj : (j : ℕ) = i₀
    · rw [hne i (by omega)]
      omega
    · rw [← hne j hj]
      omega

/-- Scaling a sequence by the powers of `-1`. -/
theorem skewDet_neg_one_pow (g : ℕ → C) (L : ℕ) (μ η : YoungDiagram) (hμ : μ.colLen 0 ≤ L)
    (hη : η.colLen 0 ≤ L) :
    skewDet (fun k => (-1) ^ k * g k) L μ η = (-1) ^ (μ.card + η.card) * skewDet g L μ η := by
  have key : Matrix.of (fun i j : Fin L => extend (fun k => (-1) ^ k * g k)
      ((μ.rowLen i : ℤ) - η.rowLen j - (i : ℕ) + (j : ℕ))) =
      Matrix.of (fun i j : Fin L => (-1 : C) ^ (η.rowLen j + (j : ℕ)) *
        (((-1 : C) ^ (μ.rowLen i + (i : ℕ))) *
          extend g ((μ.rowLen i : ℤ) - η.rowLen j - (i : ℕ) + (j : ℕ)))) := by
    ext i j
    simp only [of_apply]
    rcases lt_or_ge ((μ.rowLen i : ℤ) - η.rowLen j - (i : ℕ) + (j : ℕ)) 0 with hp | hp
    · rw [extend_of_neg _ hp, extend_of_neg _ hp, mul_zero, mul_zero]
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hp
      rw [hk, extend_natCast, extend_natCast, ← mul_assoc, ← pow_add,
        show η.rowLen j + (j : ℕ) + (μ.rowLen i + (i : ℕ)) = k + 2 * (η.rowLen j + (i : ℕ)) by omega,
        pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  have hrow := Matrix.det_mul_row (fun j : Fin L => (-1 : C) ^ (η.rowLen j + (j : ℕ)))
    (Matrix.of fun i j : Fin L => ((-1 : C) ^ (μ.rowLen i + (i : ℕ))) *
      extend g ((μ.rowLen i : ℤ) - η.rowLen j - (i : ℕ) + (j : ℕ)))
  have hcol := Matrix.det_mul_column (fun i : Fin L => (-1 : C) ^ (μ.rowLen i + (i : ℕ)))
    (Matrix.of fun i j : Fin L => extend g ((μ.rowLen i : ℤ) - η.rowLen j - (i : ℕ) + (j : ℕ)))
  simp only [of_apply] at hrow hcol
  rw [skewDet, key, hrow, hcol, ← mul_assoc, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, ← pow_add,
    skewDet, show μ.card = μ.cells.card from rfl, show η.card = η.cells.card from rfl,
    card_eq_sum_range μ hμ, card_eq_sum_range η hη,
    ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range, sum_add_distrib, sum_add_distrib]
  congr 1
  rw [show (∑ i : Fin L, η.rowLen i) + (∑ i : Fin L, (i : ℕ)) +
      ((∑ i : Fin L, μ.rowLen i) + ∑ i : Fin L, (i : ℕ)) =
    (∑ i : Fin L, μ.rowLen i) + (∑ i : Fin L, η.rowLen i) + 2 * ∑ i : Fin L, (i : ℕ) by ring,
    pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

/-- The border signs compose. -/
theorem borderSign_trans (μ κ η : YoungDiagram) (n m : ℕ) (hn : μ.colLen 0 ≤ n)
    (hm : μ.rowLen 0 ≤ m) (hn' : κ.colLen 0 ≤ n) (hm' : κ.rowLen 0 ≤ m) (hn'' : η.colLen 0 ≤ n)
    (hm'' : η.rowLen 0 ≤ m) :
    borderSign μ η n m hn hm hn'' hm'' =
      borderSign μ κ n m hn hm hn' hm' * borderSign κ η n m hn' hm' hn'' hm'' := by
  rw [borderSign, borderSign, borderSign, ← Equiv.Perm.sign_trans]
  congr 1
  ext x
  simp

/-- The border sign of a diagram against the empty one. -/
theorem borderSign_bot (μ : YoungDiagram) (n m : ℕ) (hn : μ.colLen 0 ≤ n) (hm : μ.rowLen 0 ≤ m)
    (hn' : (⊥ : YoungDiagram).colLen 0 ≤ n) (hm' : (⊥ : YoungDiagram).rowLen 0 ≤ m) :
    borderSign μ ⊥ n m hn hm hn' hm' = (-1) ^ μ.card := by
  induction hc : μ.card using Nat.strong_induction_on generalizing μ with
  | _ c ih =>
    subst hc
    rcases Nat.eq_zero_or_pos (μ.colLen 0) with h0 | h0
    · obtain rfl : μ = ⊥ := diagram_ext fun i => by
        rw [rowLen_bot, TopologicalVertex.rowLen_eq_zero (by omega)]
      simp [borderSign, YoungDiagram.card]
    set i₀ := μ.colLen 0 - 1 with hi₀
    have hrow : 0 < μ.rowLen i₀ := by
      rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]
      omega
    have hlast : ∀ i, i₀ < i → μ.rowLen i = 0 := fun i hi =>
      TopologicalVertex.rowLen_eq_zero (by omega)
    set f : ℕ → ℕ := fun i => if i = i₀ then μ.rowLen i - 1 else μ.rowLen i with hf
    have hfa : ∀ i, f (i + 1) ≤ f i := fun i => by
      have h1 := μ.rowLen_anti i (i + 1) (by omega)
      simp only [hf]
      split_ifs with ha hb hb <;> try omega
      have := hlast (i + 1) (by omega)
      omega
    set η := ofRowFun f (μ.colLen 0) hfa with hη
    have hrl : ∀ i, η.rowLen i = f i := fun i => by
      refine rowLen_ofRowFun f _ hfa (fun j hj => ?_) i
      simp only [hf]
      rw [if_neg (by omega), TopologicalVertex.rowLen_eq_zero hj]
    have hcl : η.colLen 0 ≤ μ.colLen 0 := by
      refine colLen_zero_mono fun x hx => ?_
      rw [YoungDiagram.mem_iff_lt_rowLen, hrl] at hx
      rw [YoungDiagram.mem_iff_lt_rowLen]
      simp only [hf] at hx
      split_ifs at hx <;> omega
    have hne : ∀ i, i ≠ i₀ → μ.rowLen i = η.rowLen i := fun i hi => by
      rw [hrl]; simp [hf, hi]
    have h1 : μ.rowLen i₀ = η.rowLen i₀ + 1 := by
      rw [hrl]; simp only [hf, if_true]; omega
    have hηn : η.colLen 0 ≤ n := hcl.trans hn
    have hηm : η.rowLen 0 ≤ m := by
      rw [hrl]; simp only [hf]; split_ifs <;> omega
    have hcard : μ.card = η.card + 1 := by
      show μ.cells.card = η.cells.card + 1
      rw [card_eq_sum_range μ le_rfl, card_eq_sum_range η hcl,
        ← add_sum_erase _ μ.rowLen (mem_range.2 (show i₀ < μ.colLen 0 by omega)),
        ← add_sum_erase _ η.rowLen (mem_range.2 (show i₀ < μ.colLen 0 by omega)), h1,
        sum_congr rfl fun i hi => hne i (ne_of_mem_erase hi)]
      ring
    have hstep : borderSign μ η n m hn hm hηn hηm = -1 := by
      have hinv : ∀ k, (∑ x ∈ antidiagonal k, (1 : ℤ) *
          (if x.2 = 0 then 1 else if x.2 = 1 then -1 else 0)) = if k = 0 then 1 else 0 := by
        intro k
        simp only [one_mul]
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun a b =>
          if b = 0 then (1 : ℤ) else if b = 1 then -1 else 0, ← sum_range_reflect,
          sum_congr rfl fun x hx => by
            rw [show k - (k + 1 - 1 - x) = x by simp at hx; omega]]
        rcases k with _ | k
        · simp
        · rw [sum_range_succ', sum_range_succ']
          simp
      have e := skewDet_eq_borderSign_mul hn hηn hm hηm (h := fun _ => (1 : ℤ))
        (g := fun k => if k = 0 then 1 else if k = 1 then -1 else 0) rfl hinv
      set j₀ := η.rowLen i₀
      have key : ∀ (ν : YoungDiagram) (i j : ℕ), i < ν.colLen j ↔ j < ν.rowLen i := fun ν i j => by
        rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]
      have hcolne : ∀ j, j ≠ j₀ → μ.transpose.rowLen j = η.transpose.rowLen j := fun j hj => by
        rw [YoungDiagram.rowLen_transpose, YoungDiagram.rowLen_transpose]
        refine eq_of_forall_lt_iff fun i => ?_
        rw [key, key]
        rcases eq_or_ne i i₀ with rfl | hi
        · omega
        · rw [hne i hi]
      have hcol1 : μ.transpose.rowLen j₀ = η.transpose.rowLen j₀ + 1 := by
        rw [YoungDiagram.rowLen_transpose, YoungDiagram.rowLen_transpose]
        have a1 : η.colLen j₀ = i₀ := by
          refine eq_of_forall_lt_iff fun i => ?_
          rw [key]
          rcases lt_trichotomy i i₀ with hi | rfl | hi
          · have := μ.rowLen_anti i i₀ hi.le
            have := hne i (by omega)
            omega
          · omega
          · have := hlast i hi
            have := hne i (by omega)
            omega
        have a2 : μ.colLen j₀ = i₀ + 1 := by
          refine eq_of_forall_lt_iff fun i => ?_
          rw [key]
          rcases lt_trichotomy i i₀ with hi | rfl | hi
          · have := μ.rowLen_anti i i₀ hi.le
            omega
          · omega
          · have := hlast i hi
            omega
        omega
      rw [skewDet_of_single rfl (by omega) h1 hne, skewDet_of_single (h0 := by simp)
        (show j₀ < m by have := μ.rowLen_anti 0 i₀ (Nat.zero_le _); omega) hcol1 hcolne] at e
      rcases Int.units_eq_one_or (borderSign μ η n m hn hm hηn hηm) with hu | hu
      · rw [hu] at e; norm_num at e
      · exact hu
    rw [borderSign_trans μ η ⊥ n m hn hm hηn hηm hn' hm', hstep,
      ih η.card (by omega) η hηn hηm rfl, hcard, pow_succ']

/-- **The skew Jacobi–Trudi determinant of the transposed diagrams.**  If `h` and `k ↦ (-1)^k e k`
are inverse series, the determinant of `h` is that of `e` at the transposed diagrams. -/
theorem skewDet_transpose {n m : ℕ} {μ η : YoungDiagram} (hn : μ.colLen 0 ≤ n)
    (hn' : η.colLen 0 ≤ n) (hm : μ.rowLen 0 ≤ m) (hm' : η.rowLen 0 ≤ m) {h e : ℕ → C}
    (h0 : h 0 = 1)
    (he : ∀ k, (∑ x ∈ antidiagonal k, h x.1 * ((-1) ^ x.2 * e x.2)) = if k = 0 then 1 else 0) :
    skewDet h n μ η = skewDet e m μ.transpose η.transpose := by
  have hb : (⊥ : YoungDiagram).colLen 0 ≤ n := (colLen_zero_mono bot_le).trans hn
  have hb' : (⊥ : YoungDiagram).rowLen 0 ≤ m := by rw [rowLen_bot]; exact Nat.zero_le _
  have hs : borderSign μ η n m hn hm hn' hm' = (-1) ^ (μ.card + η.card) := by
    have h1 := borderSign_trans μ η ⊥ n m hn hm hn' hm' hb hb'
    rw [borderSign_bot μ n m hn hm hb hb', borderSign_bot η n m hn' hm' hb hb'] at h1
    rw [pow_add, h1, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
  have hcl : ∀ ν : YoungDiagram, ν.transpose.colLen 0 = ν.rowLen 0 := fun ν => by
    rw [YoungDiagram.colLen_transpose]
  have hcard : ∀ ν : YoungDiagram, ν.transpose.card = ν.card := fun ν =>
    Finset.card_map _
  rw [skewDet_eq_borderSign_mul hn hn' hm hm' (g := fun k => (-1) ^ k * e k) h0 he, hs,
    skewDet_neg_one_pow e m _ _ (by rw [hcl]; exact hm) (by rw [hcl]; exact hm'), hcard, hcard]
  push_cast
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- The size of a skew determinant does not matter once it covers the rows. -/
theorem skewDet_eq_of_le {h : ℕ → C} (h0 : h 0 = 1) {L M : ℕ} {μ η : YoungDiagram}
    (hμ : μ.colLen 0 ≤ L) (hη : η.colLen 0 ≤ L) (hLM : L ≤ M) :
    skewDet h M μ η = skewDet h L μ η := by
  induction hLM with
  | refl => rfl
  | step hle ih => rw [skewDet_succ h0 (hμ.trans hle) (hη.trans hle), ih]

section Values

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- The value of a skew Schur function in power sums as a skew determinant. -/
theorem specializePowerSum_skewSchur (p : ℕ → A) {μ η : YoungDiagram} (h : η ≤ μ) :
    specializePowerSum p (skewSchur ℚ μ η) =
      skewDet (completeOfPowerSum p) (μ.colLen 0) μ η := by
  rw [skewSchur, if_pos h, AlgHom.map_det]
  refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, complete, extend]
  generalize (μ.rowLen i : ℤ) - η.rowLen j - (i : ℕ) + (j : ℕ) = z
  rcases lt_trichotomy z 0 with hz | hz | hz
  · rw [if_pos hz, if_neg (not_le.2 hz), map_zero]
  · subst hz
    simp [completeOfPowerSum]
  · rw [if_neg (not_lt.2 hz.le), if_neg hz.ne', if_pos hz.le, specializePowerSum,
      MvPolynomial.aeval_X]
    congr 1
    omega

/-- **Skew Schur functions of transposed diagrams**: the value at `p` is that of the original
diagrams at `(-1)^(k-1) p_k`. -/
theorem specializePowerSum_skewSchur_transpose (p : ℕ → A) (μ η : YoungDiagram) :
    specializePowerSum p (skewSchur ℚ μ.transpose η.transpose) =
      specializePowerSum (fun k => (-1) ^ (k + 1) * p k) (skewSchur ℚ μ η) := by
  by_cases h : η ≤ μ
  · have ht : η.transpose ≤ μ.transpose := YoungDiagram.transpose_le_iff.2 h
    rw [specializePowerSum_skewSchur p ht, specializePowerSum_skewSchur _ h,
      YoungDiagram.colLen_transpose]
    refine (skewDet_transpose le_rfl (colLen_zero_mono h) le_rfl ?_ ?_ fun k => ?_).symm
    · rw [← YoungDiagram.colLen_transpose, ← YoungDiagram.colLen_transpose]
      exact colLen_zero_mono ht
    · simp [completeOfPowerSum]
    · rw [sum_congr rfl fun x _ => by rw [← completeOfPowerSum_scale (-1 : A) p x.2],
        ← completeOfPowerSum_add]
      refine Eq.trans (congrArg (fun q => completeOfPowerSum q k) (funext fun j => ?_))
        (completeOfPowerSum_zero_fun k)
      ring
  · have ht : ¬η.transpose ≤ μ.transpose := fun hc => h (YoungDiagram.transpose_le_iff.1 hc)
    simp [skewSchur, h, ht]

end Values

end SymmetricFunction
