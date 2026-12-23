/-
The Hankel combination of the adjoint operators along one direction, on words.
-/
import Canon.Lemmas.EllipticHall.Bracket
import Canon.Lemmas.SkeinStructure.Independence.HankelDeterminant
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Group.UniqueProds.Basic

/-!
# Shifting words into a cone

Let elements `P x`, `x ∈ ℤ²`, of an algebra have the bracket
`[P x, P y] = (s ^ D - s ^ (-D)) P (x + y)`, `D = det x y`, and let `z = (1, j)`.  The adjoint of
`P (k z)` acts on words `P (x 1) ⋯ P (x n)` by the operator `shift z k`, the sum over the places of
a translation by `k z` weighted by `s ^ (k d) - s ^ (-k d)`, `d = det z (x i)`.  On the words of one
`d` these are power sums, so their Hankel determinant `hankelShift z L M` of size `2 L` kills the
words with fewer than `L` letters and the words with a letter on the line of `z`, is injective on
the other words of `L` letters, and moves each of their letters at least `M` steps along `z`.

## Main results

* `SkeinStructure.wordEval_hankelShift`: the operator on words is the one of the algebra.
* `SkeinStructure.hankelShift_eq_zero_of_lt`: shorter words go to zero.
* `SkeinStructure.hankelShift_eq_zero_imp`: injectivity.
* `SkeinStructure.le_of_hankelShift_ne_zero`: the translation.
-/

noncomputable section

namespace SkeinStructure

open EllipticHall Equiv

variable {K : Type*} [Field K] (s : Kˣ) (j : ℤ) {n : ℕ}

/-- The formal combinations of words of `n` letters in `ℤ²`. -/
abbrev Words (K : Type*) [Field K] (n : ℕ) : Type _ := (Fin n → ℤ × ℤ) →₀ K

/-- The vector `k (1, j)`. -/
def direction (k : ℕ) : ℤ × ℤ := ((k : ℤ), (k : ℤ) * j)

/-- The offset `det (1, j) x` of a vector from the line of `(1, j)`. -/
def offset (x : ℤ × ℤ) : ℤ := x.2 - j * x.1

/-- The determinant with a multiple of the direction. -/
theorem det_direction (k : ℕ) (x : ℤ × ℤ) : det (direction j k) x = k * offset j x := by
  simp [det, direction, offset]; ring

/-- The sum over the places of the translation by `k (1, j)` with the weight of the bracket. -/
def shift (k : ℕ) : Module.End K (Words K n) :=
  Finsupp.linearCombination K fun x => ∑ i,
    qDiff s (k * offset j (x i)) • Finsupp.single (x + Pi.single i (direction j k)) (1 : K)

/-- The Hankel determinant of size `2 L` from the index `M` on in the operators `D k`. -/
def hankelOp {E : Type*} [Ring E] (D : ℕ → E) (L M : ℕ) : E :=
  ∑ σ : Perm (Fin (L + L)), Perm.sign σ • (List.ofFn fun r => D (M + σ r + r)).prod

/-- An intertwiner of two families of operators intertwines their Hankel determinants. -/
theorem map_hankelOp {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (F : V →ₗ[K] W) (D : ℕ → Module.End K V) (D' : ℕ → Module.End K W)
    (h : ∀ k x, F (D k x) = D' k (F x)) (L M : ℕ) (x : V) :
    F (hankelOp D L M x) = hankelOp D' L M (F x) := by
  have hl : ∀ (l : List ℕ) x, F ((l.map D).prod x) = (l.map D').prod (F x) := by
    intro l
    induction l with
    | nil => simp
    | cons k l ih => intro x; simp [h, ih]
  simp only [hankelOp, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have e := hl (List.ofFn fun r : Fin (L + L) => M + σ r + r) x
  simp only [List.map_ofFn, Function.comp_def] at e
  simp only [LinearMap.smul_apply, ← e, Units.smul_def, map_zsmul]

/-- The Hankel determinant of the operators `shift`. -/
def hankelShift (L M : ℕ) : Module.End K (Words K n) :=
  hankelOp (shift s j) L M

section Algebra

variable {A : Type*} [Ring A] [Algebra K A] (P : ℤ × ℤ → A)

/-- The value of a word of letters in an algebra. -/
def wordEval : Words K n →ₗ[K] A :=
  Finsupp.linearCombination K fun x => (List.ofFn (P ∘ x)).prod

/-- The value of one word. -/
theorem wordEval_single (x : Fin n → ℤ × ℤ) (c : K) :
    wordEval P (Finsupp.single x c) = c • (List.ofFn (P ∘ x)).prod :=
  Finsupp.linearCombination_single _ _ _

variable {P}

/-- The bracket with one letter acts on a product as a derivation. -/
theorem mul_prod_sub_prod_mul
    (hP : ∀ x y, P x * P y - P y * P x = qDiff s (det x y) • P (x + y)) (z : ℤ × ℤ)
    (x : Fin n → ℤ × ℤ) :
    P z * (List.ofFn (P ∘ x)).prod - (List.ofFn (P ∘ x)).prod * P z =
      ∑ i, qDiff s (det z (x i)) • (List.ofFn (P ∘ (x + Pi.single i z))).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 : (fun i : Fin n => P ((x + Pi.single (0 : Fin (n + 1)) z : Fin (n + 1) → ℤ × ℤ)
        i.succ)) = fun i => P (x i.succ) := by
      funext i; simp
    have h1 : ∀ i : Fin n,
        (fun k : Fin n => P ((x + Pi.single i.succ z : Fin (n + 1) → ℤ × ℤ) k.succ)) =
          P ∘ ((x ∘ Fin.succ) + Pi.single i z) := by
      intro i; funext k
      simp [Pi.single_apply]
    have h2 := ih (x ∘ Fin.succ)
    simp only [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ, Function.comp_apply, h0, h1]
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Fin.succ_ne_zero _).symm,
      add_zero, ← Algebra.mul_smul_comm, ← Finset.mul_sum]
    simp only [Function.comp_apply] at h2
    rw [← h2, Algebra.mul_smul_comm, ← Algebra.smul_mul_assoc, add_comm (x 0) z, ← hP z (x 0)]
    simp only [Function.comp_def]
    noncomm_ring

/-- The adjoint of `P (k (1, j))` acts on words by `shift`. -/
theorem wordEval_shift (hP : ∀ x y, P x * P y - P y * P x = qDiff s (det x y) • P (x + y))
    (k : ℕ) (f : Words K n) :
    wordEval P (shift s j k f) =
      (LinearMap.mulLeft K (P (direction j k)) - LinearMap.mulRight K (P (direction j k)))
        (wordEval P f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single x c =>
    simp only [shift, Finsupp.linearCombination_single, map_smul, map_sum, wordEval_single,
      one_smul, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      mul_prod_sub_prod_mul s hP, det_direction]

/-- The Hankel operator on words is the one of the algebra, whatever the length. -/
theorem wordEval_hankelShift
    (hP : ∀ x y, P x * P y - P y * P x = qDiff s (det x y) • P (x + y))
    (L M : ℕ) (f : Words K n) :
    wordEval P (hankelShift s j L M f) =
      hankelOp (fun k => LinearMap.mulLeft K (P (direction j k)) -
        LinearMap.mulRight K (P (direction j k))) L M (wordEval P f) :=
  map_hankelOp _ _ _ (wordEval_shift s j hP) L M f

end Algebra

section Fibre

/-- The first coordinates of a word whose offsets are `δ`, as a monomial. -/
def fibre (δ : Fin n → ℤ) : Words K n →ₗ[K] AddMonoidAlgebra K (Fin n → ℤ) :=
  Finsupp.linearCombination K fun x =>
    if (fun i => offset j (x i)) = δ then AddMonoidAlgebra.single (fun i => (x i).1) 1 else 0

/-- The power sum of the weighted variables `s ^ (± δ i) T i`. -/
def fibrePowerSum (δ : Fin n → ℤ) (k : ℕ) : AddMonoidAlgebra K (Fin n → ℤ) :=
  ∑ i, AddMonoidAlgebra.single (Pi.single i (k : ℤ)) (qDiff s (k * δ i))

/-- The determinant of the power sums of the variables. -/
def fibreDet (δ : Fin n → ℤ) (L M : ℕ) : AddMonoidAlgebra K (Fin n → ℤ) :=
  (Matrix.of fun r c : Fin (L + L) => fibrePowerSum s δ (M + r + c)).det

/-- On one fibre the shift is the multiplication by the power sum. -/
theorem fibre_shift (δ : Fin n → ℤ) (k : ℕ) (f : Words K n) :
    fibre j δ (shift s j k f) = fibrePowerSum s δ k * fibre j δ f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg, mul_add]
  | single x c =>
    have hd : ∀ i, (fun l => offset j ((x + Pi.single i (direction j k) : Fin n → ℤ × ℤ) l)) =
        fun l => offset j (x l) := fun i => funext fun l => by
      rcases eq_or_ne l i with rfl | h
      · simp [offset, direction]; ring
      · simp [Pi.single_eq_of_ne h]
    have hm : ∀ i, (fun l => ((x + Pi.single i (direction j k) : Fin n → ℤ × ℤ) l).1) =
        Pi.single i (k : ℤ) + fun l => (x l).1 := fun i => funext fun l => by
      rcases eq_or_ne l i with rfl | h
      · simp [direction]; ring
      · simp [Pi.single_eq_of_ne h]
    simp only [shift, fibre, Finsupp.linearCombination_single, map_smul, map_sum, one_smul, hd, hm]
    rw [mul_smul_comm]
    congr 1
    split_ifs with h
    · subst h
      simp only [fibrePowerSum, Finset.sum_mul, AddMonoidAlgebra.single_mul_single, mul_one,
        AddMonoidAlgebra.smul_single, smul_eq_mul]
    · simp

/-- On one fibre the Hankel operator is the multiplication by the determinant. -/
theorem fibre_hankelShift (δ : Fin n → ℤ) (L M : ℕ) (f : Words K n) :
    fibre j δ (hankelShift s j L M f) = fibreDet s δ L M * fibre j δ f := by
  let F : ℕ → Module.End K (AddMonoidAlgebra K (Fin n → ℤ)) :=
    fun k => LinearMap.mulLeft K (fibrePowerSum s δ k)
  refine (map_hankelOp (fibre j δ) (shift s j) F (fibre_shift s j δ) L M f).trans ?_
  have : ∀ (l : List ℕ) a, (l.map F).prod a = (l.map (fibrePowerSum s δ)).prod * a := by
    intro l
    induction l with
    | nil => simp
    | cons k l ih => intro a; simp [F, ih, mul_assoc]
  simp only [hankelOp, fibreDet, Matrix.det_apply, LinearMap.sum_apply, Finset.sum_mul,
    LinearMap.smul_apply, smul_mul_assoc]
  refine Finset.sum_congr rfl fun σ _ => congrArg _ ?_
  have e := this (List.ofFn fun r : Fin (L + L) => M + σ r + r) (fibre j δ f)
  simp only [List.map_ofFn, Function.comp_def] at e
  rw [e, List.prod_ofFn]
  rfl

/-- The coefficient in a fibre is the coefficient of the word. -/
theorem coeff_fibre (f : Words K n) (x : Fin n → ℤ × ℤ) :
    (fibre j (fun i => offset j (x i)) f).coeff (fun i => (x i).1) = f x := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single y c =>
    rcases eq_or_ne y x with rfl | h
    · simp [fibre]
    · rw [fibre, Finsupp.linearCombination_single, Finsupp.single_eq_of_ne h.symm]
      split_ifs with hd
      · rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, AddMonoidAlgebra.coeff_single,
          Finsupp.single_eq_of_ne, smul_zero]
        intro hm
        refine h (funext fun i => ?_)
        have h1 := congrFun hm i
        have h2 := congrFun hd i
        simp only [offset] at h1 h2
        exact Prod.ext h1.symm (by rw [h1] at *; linarith)
      · simp

/-- A combination of words is zero when all its fibres are. -/
theorem eq_zero_of_fibre {f : Words K n} (h : ∀ δ, fibre j δ f = 0) : f = 0 := by
  ext x
  rw [← coeff_fibre j f x, h]
  simp

/-- The determinant vanishes for fewer than `L` variables. -/
theorem fibreDet_eq_zero (δ : Fin n → ℤ) {L M : ℕ} (h : n < L) : fibreDet s δ L M = 0 := by
  have e : ∀ k, fibrePowerSum s δ k = ∑ i : Fin n ⊕ Fin n,
      Sum.elim (fun _ => (1 : AddMonoidAlgebra K (Fin n → ℤ))) (fun _ => -1) i *
        Sum.elim (fun i => AddMonoidAlgebra.single (Pi.single i 1) ((s ^ δ i : Kˣ) : K))
          (fun i => AddMonoidAlgebra.single (Pi.single i 1) ((s ^ (-δ i) : Kˣ) : K)) i ^ k := by
    intro k
    simp only [fibrePowerSum, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, one_mul,
      neg_one_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_pow, ← Pi.single_smul,
      ← AddMonoidAlgebra.single_sub, qDiff, ← Units.val_pow_eq_pow_val,
      ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
    simp [mul_comm]
  simp only [fibreDet, e]
  exact hankel_det_sum_pow_eq_zero (by simp; omega) _ _ _

/-- The determinant for `L` variables: a multiple of the product of their `M`th powers. -/
theorem fibreDet_eq (δ : Fin n → ℤ) (M : ℕ) :
    fibreDet s δ n M = (AddMonoidAlgebra.single (fun _ => (M : ℤ)) 1 ^ 2 *
      (-1) ^ n) * (Matrix.vandermonde (Fin.append
        (fun i => AddMonoidAlgebra.single (Pi.single i 1) ((s ^ δ i : Kˣ) : K))
        (fun i => AddMonoidAlgebra.single (Pi.single i 1) ((s ^ (-δ i) : Kˣ) : K)))).det ^ 2 := by
  have e : ∀ k, fibrePowerSum s δ k = ∑ i : Fin (n + n),
      Fin.append (fun _ : Fin n => (1 : AddMonoidAlgebra K (Fin n → ℤ))) (fun _ : Fin n => -1) i *
        Fin.append (fun i => AddMonoidAlgebra.single (Pi.single i 1) ((s ^ δ i : Kˣ) : K))
          (fun i => AddMonoidAlgebra.single (Pi.single i 1) ((s ^ (-δ i) : Kˣ) : K)) i ^ k := by
    intro k
    simp only [fibrePowerSum, Fin.sum_univ_add, Fin.append_left, Fin.append_right, one_mul,
      neg_one_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_pow, ← Pi.single_smul,
      ← AddMonoidAlgebra.single_sub, qDiff, ← Units.val_pow_eq_pow_val,
      ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
    simp [mul_comm]
  simp only [fibreDet, e]
  rw [hankel_det_sum_pow, Fin.prod_univ_add]
  congr 1
  simp only [Fin.append_left, Fin.append_right, one_mul, neg_one_mul,
    Finset.prod_neg, Finset.card_univ, Fintype.card_fin, AddMonoidAlgebra.single_pow]
  have hsum : ∑ i : Fin n, M • (Pi.single i (1 : ℤ) : Fin n → ℤ) = fun _ => (M : ℤ) := by
    funext l; simp [Finset.sum_apply, Pi.single_apply]
  simp only [AddMonoidAlgebra.prod_single, hsum]
  rw [mul_left_comm, AddMonoidAlgebra.single_mul_single, ← Finset.prod_mul_distrib,
    Finset.prod_eq_one fun i _ => by rw [← mul_pow, ← Units.val_mul, ← zpow_add, add_neg_cancel,
      zpow_zero, Units.val_one, one_pow], two_nsmul, one_pow]
  exact mul_comm _ _

variable (hs : ∀ m : ℤ, m ≠ 0 → (s ^ m : Kˣ) ≠ 1)
include hs

/-- The determinant for `L` variables is not zero off the line. -/
theorem fibreDet_ne_zero (δ : Fin n → ℤ) (hδ : ∀ i, δ i ≠ 0) (M : ℕ) : fibreDet s δ n M ≠ 0 := by
  rw [fibreDet_eq]
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ (by simp)))
    (pow_ne_zero _ (Matrix.det_vandermonde_ne_zero_iff.2 ?_))
  · exact AddMonoidAlgebra.single_ne_zero.2 one_ne_zero
  have key : ∀ (i l : Fin n) (a b : ℤ),
      AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℤ) ((s ^ a : Kˣ) : K) =
        AddMonoidAlgebra.single (Pi.single l 1 : Fin n → ℤ) ((s ^ b : Kˣ) : K) →
      i = l ∧ a = b := by
    intro i l a b h
    have h' := congrArg AddMonoidAlgebra.coeff h
    rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single] at h'
    rcases Finsupp.single_eq_single_iff _ _ _ _ |>.1 h' with ⟨h1, h2⟩ | ⟨h1, -⟩
    · refine ⟨?_, ?_⟩
      · by_contra hne
        simpa [Pi.single_eq_of_ne hne] using congrFun h1 i
      · by_contra hne
        refine hs (a - b) (sub_ne_zero.2 hne) ?_
        rw [zpow_sub, Units.ext h2, mul_inv_cancel]
    · exact absurd h1 (Units.ne_zero _)
  intro p q h
  induction p using Fin.addCases with
  | left a =>
    induction q using Fin.addCases with
    | left b => rw [(key a b _ _ (by simpa only [Fin.append_left, Fin.append_right] using h)).1]
    | right b =>
      obtain ⟨rfl, hab⟩ := key a b (δ a) (-δ b) (by simpa only [Fin.append_left,
          Fin.append_right] using h)
      exact absurd (by omega) (hδ a)
  | right a =>
    induction q using Fin.addCases with
    | left b =>
      obtain ⟨rfl, hab⟩ := key a b (-δ a) (δ b) (by simpa only [Fin.append_left,
          Fin.append_right] using h)
      exact absurd (by omega) (hδ a)
    | right b => rw [(key a b (-δ a) (-δ b) (by simpa only [Fin.append_left,
        Fin.append_right] using h)).1]

omit hs in
/-- Shorter words go to zero. -/
theorem hankelShift_eq_zero_of_lt {L M : ℕ} (h : n < L) (f : Words K n) :
    hankelShift s j L M f = 0 :=
  eq_zero_of_fibre j fun δ => by rw [fibre_hankelShift, fibreDet_eq_zero s δ h, zero_mul]

/-- The operator is injective on the words whose letters are off the line. -/
theorem hankelShift_eq_zero_imp {M : ℕ} {f : Words K n}
    (hf : ∀ x, f x ≠ 0 → ∀ i, offset j (x i) ≠ 0) (h : hankelShift s j n M f = 0) : f = 0 := by
  refine eq_zero_of_fibre j fun δ => ?_
  by_cases hδ : ∀ i, δ i ≠ 0
  · have := fibre_hankelShift s j δ n M f
    rw [h, map_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (fibreDet_ne_zero s hs δ hδ M)
  · rw [fibre, Finsupp.linearCombination_apply]
    refine Finset.sum_eq_zero fun x hx => ?_
    simp only
    rw [if_neg, smul_zero]
    rintro rfl
    exact hδ (hf x (Finsupp.mem_support_iff.1 hx))

omit hs

/-- The operator moves every letter at least `M` steps along the direction. -/
theorem le_of_hankelShift_ne_zero {M : ℕ} {x y : Fin n → ℤ × ℤ}
    (h : hankelShift s j n M (Finsupp.single x 1) y ≠ 0) (i : Fin n) :
    offset j (y i) = offset j (x i) ∧ (x i).1 + M ≤ (y i).1 := by
  rw [← coeff_fibre j (hankelShift s j n M (Finsupp.single x 1)) y, fibre_hankelShift] at h
  set δ := fun i => offset j (y i) with hδ
  by_cases hx : (fun i => offset j (x i)) = δ
  swap
  · rw [fibre, Finsupp.linearCombination_single, if_neg hx] at h
    simp at h
  refine ⟨(congrFun hx i).symm, ?_⟩
  rw [fibre, Finsupp.linearCombination_single, if_pos hx, one_smul] at h
  let φ : MvPolynomial (Fin n) K →ₐ[K] AddMonoidAlgebra K (Fin n → ℤ) :=
    MvPolynomial.aeval fun i => AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) 1
  have hX : ∀ (i : Fin n) (c : K), AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) c ∈ φ.range :=
    fun i c => ⟨MvPolynomial.C c * MvPolynomial.X i, by simp [φ]⟩
  obtain ⟨C, hC⟩ : ∃ C, fibreDet s δ n M = AddMonoidAlgebra.single (fun _ => (M : ℤ)) 1 * φ C := by
    have hT : AddMonoidAlgebra.single (fun _ : Fin n => (M : ℤ)) (1 : K) ∈ φ.range := by
      have : AddMonoidAlgebra.single (fun _ : Fin n => (M : ℤ)) (1 : K) =
          ∏ i, AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : K) ^ M := by
        simp only [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.prod_single, one_pow,
          Finset.prod_const_one]
        congr 1
        funext l
        simp [Finset.sum_apply, Pi.single_apply]
      rw [this]
      exact prod_mem fun i _ => pow_mem (hX i 1) M
    obtain ⟨C, hC⟩ : AddMonoidAlgebra.single (fun _ : Fin n => (M : ℤ)) (1 : K) * (-1) ^ n *
        (Matrix.vandermonde (Fin.append
          (fun i => AddMonoidAlgebra.single (Pi.single i 1) ((s ^ δ i : Kˣ) : K))
          (fun i => AddMonoidAlgebra.single (Pi.single i 1) ((s ^ (-δ i) : Kˣ) : K)))).det ^ 2
        ∈ φ.range := by
      refine mul_mem (mul_mem hT (pow_mem (neg_mem (one_mem _)) _)) (pow_mem ?_ _)
      rw [Matrix.det_apply]
      refine sum_mem fun σ _ => ?_
      rw [Units.smul_def]
      refine zsmul_mem (prod_mem fun r _ => ?_) _
      rw [Matrix.vandermonde_apply]
      refine pow_mem ?_ _
      induction σ r using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right, hX]
    refine ⟨C, (fibreDet_eq s δ M).trans ?_⟩
    rw [show φ C = _ from hC]
    ring
  have hsupp : ∀ (p : MvPolynomial (Fin n) K) (k : Fin n → ℤ),
      (φ p).coeff k ≠ 0 → ∀ i, 0 ≤ k i := by
    intro p
    induction p using MvPolynomial.induction_on' with
    | monomial d c =>
      intro k hk i
      have hφ : φ (MvPolynomial.monomial d c) =
          AddMonoidAlgebra.single (fun i => (d i : ℤ)) c := by
        simp only [φ, MvPolynomial.aeval_monomial, AddMonoidAlgebra.single_pow, one_pow]
        rw [Finsupp.prod_fintype d _ fun i => by rw [zero_smul]; rfl,
          AddMonoidAlgebra.prod_single, Finset.prod_const_one]
        simp only [AddMonoidAlgebra.coe_algebraMap, Algebra.algebraMap_self, RingHom.id_apply,
          Function.comp_apply, AddMonoidAlgebra.single_mul_single, mul_one, zero_add]
        congr 1
        funext l
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hφ, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hk
      split_ifs at hk with hd
      · rw [← hd]; exact Int.natCast_nonneg _
      · exact absurd rfl hk
    | add p q hp hq =>
      intro k hk i
      by_cases h1 : (φ p).coeff k = 0
      · exact hq k (by simpa [h1] using hk) i
      · exact hp k h1 i
  rw [hC, mul_right_comm, AddMonoidAlgebra.single_mul_single, one_mul] at h
  classical
  obtain ⟨a, ha, b, hb, hab⟩ : ∃ a ∈ (AddMonoidAlgebra.single
      ((fun _ : Fin n => (M : ℤ)) + fun i => (x i).1) (1 : K)).coeff.support,
      ∃ b ∈ (φ C).coeff.support, a + b = fun i => (y i).1 :=
    Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset _ _ (Finsupp.mem_support_iff.2 h))
  have h1 := hsupp C b (Finsupp.mem_support_iff.1 hb) i
  rw [AddMonoidAlgebra.coeff_single] at ha
  have ha := Finset.mem_singleton.1 (Finsupp.support_single_subset ha)
  have h2 := congrFun hab i
  simp only [ha, Pi.add_apply] at h2
  omega

end Fibre

end SkeinStructure
