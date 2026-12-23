/-
Cartan data of the classical and exceptional types, and their finite type.
-/
import Canon.RootSystem.Basic
import Canon.RootSystem.Datum
import Canon.Lemmas.QuantumGroup.CartanExamples
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Cartan data of the types `B`, `C`, `D`, `E` and `F`

For the types `B_n`, `C_n`, `D_n`, `E₆`, `E₇`, `E₈` and `F₄` a positive multiple of the matrix
`d i * a i j` is written as a weighted sum `∑ k, w k * L k i * L k j` with positive weights and
an injective integral matrix `L`; for the classical types `L` gives the simple roots in the
standard orthogonal basis `ε`.  Two data that are not of finite type are added: the affine type
`A₂⁽¹⁾` and a hyperbolic datum of rank two, whose Cartan matrix is not singular.

In a Cartan datum `a i j = 2 (α_i, α_j) / (α_i, α_i)`, so the row of a short root carries the
larger entry; for `B` and `C` this is the transpose of the convention of Mathlib.

## Main results

* `isFiniteType_of_sum_sq`: the criterion.
* `isFiniteType_typeB`, `isFiniteType_typeC`, `isFiniteType_typeD`, `isFiniteType_typeE6`,
  `isFiniteType_typeE7`, `isFiniteType_typeE8`, `isFiniteType_typeF4`.
* `isFiniteType_sum_iff`, `isNormalized_sum_iff`: the orthogonal sum of two data.
-/

namespace QuantumGroup

namespace CartanDatum

namespace FiniteTypes

/-- A datum is of finite type when a positive multiple of its form is a positively weighted sum
of squares of linear forms without a common zero. -/
theorem isFiniteType_of_sum_sq {I κ : Type*} [Fintype I] [Fintype κ] (C : CartanDatum I) {m : ℤ}
    (hm : 0 < m) (w : κ → ℤ) (L : κ → I → ℤ) (hw : ∀ k, 0 < w k)
    (hform : ∀ i j, m * ((C.d i : ℤ) * C.cartan i j) = ∑ k, w k * (L k i * L k j))
    (hinj : ∀ β : I → ℤ, (∀ k, ∑ i, L k i * β i = 0) → β = 0) : C.IsFiniteType := by
  intro β hβ
  have key : m * C.rootNorm β = ∑ k, w k * (∑ i, L k i * β i) ^ 2 :=
    calc m * C.rootNorm β
        = ∑ i, ∑ j, m * ((C.d i : ℤ) * C.cartan i j) * (β i * β j) := by
          simp only [rootNorm, form, toWeight, simpleRoot, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ k, w k * (∑ i, L k i * β i) ^ 2 := by
          simp only [hform, Finset.sum_mul, pow_two, Finset.mul_sum]
          refine (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans
            (Finset.sum_comm.trans ?_)
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨k, hk⟩ : ∃ k, ∑ i, L k i * β i ≠ 0 := by
    by_contra h
    push Not at h
    exact hβ (hinj β h)
  refine pos_of_mul_pos_right (key ▸ Finset.sum_pos' (fun l _ => ?_) ⟨k, Finset.mem_univ k, ?_⟩)
    hm.le
  · exact mul_nonneg (hw l).le (sq_nonneg _)
  · exact mul_pos (hw k) (lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hk).symm)

/-- A lower triangular integral matrix with nonzero diagonal has no nonzero kernel vector. -/
theorem eq_zero_of_lower_triangular {n : ℕ} (L : Fin n → Fin n → ℤ)
    (hlow : ∀ k i, k < i → L k i = 0) (hdiag : ∀ k, L k k ≠ 0) (β : Fin n → ℤ)
    (h : ∀ k, ∑ i, L k i * β i = 0) : β = 0 := by
  funext k
  induction k using WellFoundedLT.induction with
  | _ k ih =>
    have hk := h k
    rw [Finset.sum_eq_single k (fun i _ hne => ?_) (by simp)] at hk
    · exact (mul_eq_zero.1 hk).resolve_left (hdiag k)
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [ih i hlt]
      · simp [hlow k i hgt]

/-- The `k`-th vector of the standard basis of `ℤ ^ n`, the zero vector if `n ≤ k`. -/
def stdVec {n : ℕ} (k : ℕ) (a : Fin n) : ℤ :=
  if a.val = k then 1 else 0

/-- The scalar product of two standard basis vectors. -/
theorem sum_stdVec_mul_stdVec (n k l : ℕ) :
    ∑ a : Fin n, stdVec k a * stdVec l a = if k = l ∧ k < n then 1 else 0 := by
  by_cases hk : k < n
  · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin n)]
    · simp [stdVec, hk]
    · intro a _ ha
      have : a.val ≠ k := fun h => ha (Fin.ext h)
      simp [stdVec, this]
    · simp
  · simp only [hk, and_false, if_false]
    refine Finset.sum_eq_zero fun a _ => ?_
    have : a.val ≠ k := by omega
    simp [stdVec, this]

/-- The simple root `α_i` of `so(2n + 1)` in the basis `ε`: `ε_i - ε_(i+1)`, and `ε_(n-1)` for
the last index. -/
def coordB (n : ℕ) (a i : Fin n) : ℤ :=
  stdVec i.val a - stdVec (i.val + 1) a

/-- The simple root `α_i` of `sp(2n)` in the basis `ε`: `ε_i - ε_(i+1)`, and `2 ε_(n-1)` for
the last index. -/
def coordC (n : ℕ) (a i : Fin n) : ℤ :=
  (if i.val + 1 = n then 2 else 1) * stdVec i.val a - stdVec (i.val + 1) a

/-- The simple root `α_i` of `so(2n)` in the basis `ε`: `ε_i - ε_(i+1)`, and
`ε_(n-2) + ε_(n-1)` for the last index. -/
def coordD (n : ℕ) (a i : Fin n) : ℤ :=
  if i.val + 1 = n then stdVec (n - 2) a + stdVec (n - 1) a
  else stdVec i.val a - stdVec (i.val + 1) a

/-- Twice the scalar products of the simple roots of `so(2n + 1)` are the entries `d i * a i j`. -/
theorem coordB_form (n : ℕ) (i j : Fin n) :
    (((if i.val + 1 = n then 1 else 2 : ℕ)) : ℤ) * (CartanMatrix.B n).transpose i j =
      2 * ∑ a, coordB n a i * coordB n a j := by
  simp only [coordB, mul_sub, sub_mul, Finset.sum_sub_distrib, sum_stdVec_mul_stdVec,
    Matrix.transpose_apply, CartanMatrix.B, Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> push_cast <;> omega

/-- The scalar products of the simple roots of `sp(2n)` are the entries `d i * a i j`. -/
theorem coordC_form (n : ℕ) (i j : Fin n) :
    (((if i.val + 1 = n then 2 else 1 : ℕ)) : ℤ) * (CartanMatrix.C n).transpose i j =
      ∑ a, coordC n a i * coordC n a j := by
  simp only [coordC, mul_sub, sub_mul, mul_assoc, mul_left_comm (stdVec _ _), ← Finset.mul_sum,
    Finset.sum_sub_distrib, sum_stdVec_mul_stdVec, Matrix.transpose_apply, CartanMatrix.C,
    Matrix.of_apply, Fin.ext_iff]
  by_cases hn : n = 1
  · subst hn
    fin_cases i; fin_cases j; rfl
  · split_ifs <;> push_cast <;> omega

/-- The scalar products of the simple roots of `so(2n)`, `n ≥ 2`, are the Cartan integers. -/
theorem coordD_form (m : ℕ) (i j : Fin (m + 2)) :
    CartanMatrix.D (m + 2) i j = ∑ a, coordD (m + 2) a i * coordD (m + 2) a j := by
  simp only [coordD, CartanMatrix.D, Matrix.of_apply, Fin.ext_iff]
  by_cases hi : i.val + 1 = m + 2 <;> by_cases hj : j.val + 1 = m + 2 <;>
    simp only [hi, hj, if_true, if_false, mul_sub, sub_mul, mul_add, add_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_stdVec_mul_stdVec, true_and, and_true,
      or_true, or_false] <;>
    split_ifs <;> omega

/-- The Cartan datum of type `B_n`, that of `so(2n + 1)`: the last simple root is short, with
symmetrizer `1`, the others long, with symmetrizer `2`. -/
def typeB (n : ℕ) : CartanDatum (Fin n) where
  cartan := (CartanMatrix.B n).transpose
  d i := if i.val + 1 = n then 1 else 2
  cartan_diag i := CartanMatrix.B_diag n i
  cartan_nonpos i j h := CartanMatrix.B_off_diag_nonpos n j i h.symm
  d_pos i := by split_ifs <;> omega
  symm i j := by
    rw [coordB_form, coordB_form]
    simp only [mul_comm (coordB n _ i)]

/-- The Cartan datum of type `C_n`, that of `sp(2n)`: the last simple root is long, with
symmetrizer `2`, the others short, with symmetrizer `1`. -/
def typeC (n : ℕ) : CartanDatum (Fin n) where
  cartan := (CartanMatrix.C n).transpose
  d i := if i.val + 1 = n then 2 else 1
  cartan_diag i := CartanMatrix.C_diag n i
  cartan_nonpos i j h := CartanMatrix.C_off_diag_nonpos n j i h.symm
  d_pos i := by split_ifs <;> omega
  symm i j := by
    rw [coordC_form, coordC_form]
    simp only [mul_comm (coordC n _ i)]

/-- The Cartan datum of type `D_n`, that of `so(2n)`, with all symmetrizers `1`. -/
def typeD (n : ℕ) : CartanDatum (Fin n) :=
  ofSymm (CartanMatrix.D n) (CartanMatrix.D_diag n) (CartanMatrix.D_off_diag_nonpos n)
    (CartanMatrix.D_isSymm n)

/-- The Cartan datum of type `E₆`. -/
def typeE6 : CartanDatum (Fin 6) :=
  ofSymm CartanMatrix.E₆ (by decide) CartanMatrix.E₆_off_diag_nonpos CartanMatrix.E₆_isSymm

/-- The Cartan datum of type `E₇`. -/
def typeE7 : CartanDatum (Fin 7) :=
  ofSymm CartanMatrix.E₇ (by decide) CartanMatrix.E₇_off_diag_nonpos CartanMatrix.E₇_isSymm

/-- The Cartan datum of type `E₈`. -/
def typeE8 : CartanDatum (Fin 8) :=
  ofSymm CartanMatrix.E₈ (by decide) CartanMatrix.E₈_off_diag_nonpos CartanMatrix.E₈_isSymm

/-- The Cartan datum of type `F₄`, with symmetrizers `(1, 1, 2, 2)`: two short simple roots
followed by two long ones. -/
def typeF4 : CartanDatum (Fin 4) where
  cartan := CartanMatrix.F₄
  d := ![1, 1, 2, 2]
  cartan_diag := by decide
  cartan_nonpos := CartanMatrix.F₄_off_diag_nonpos
  d_pos := by decide
  symm := by decide

/-- The affine datum `A₂⁽¹⁾`, whose diagram is a triangle. -/
def affineA2 : CartanDatum (Fin 3) where
  cartan := !![2, -1, -1; -1, 2, -1; -1, -1, 2]
  d _ := 1
  cartan_diag := by decide
  cartan_nonpos := by intro i j; fin_cases i <;> fin_cases j <;> decide
  d_pos := by decide
  symm := by decide

/-- A hyperbolic datum of rank two, with Cartan determinant `-5`. -/
def hyperbolicRankTwo : CartanDatum (Fin 2) where
  cartan := !![2, -3; -3, 2]
  d _ := 1
  cartan_diag := by decide
  cartan_nonpos := by intro i j; fin_cases i <;> fin_cases j <;> decide
  d_pos := by decide
  symm := by decide

/-- Type `B_n` is of finite type. -/
theorem isFiniteType_typeB (n : ℕ) : (typeB n).IsFiniteType := by
  refine isFiniteType_of_sum_sq _ one_pos (fun _ => 2) (coordB n) (fun _ => two_pos)
    (fun i j => ?_) (eq_zero_of_lower_triangular _ (fun k i hki => ?_) fun k => ?_)
  · rw [one_mul, ← Finset.mul_sum]
    exact coordB_form n i j
  · simp only [coordB, stdVec]
    rw [Fin.lt_def] at hki
    split_ifs <;> omega
  · simp [coordB, stdVec]

/-- Type `C_n` is of finite type. -/
theorem isFiniteType_typeC (n : ℕ) : (typeC n).IsFiniteType := by
  refine isFiniteType_of_sum_sq _ one_pos (fun _ => 1) (coordC n) (fun _ => one_pos)
    (fun i j => ?_) (eq_zero_of_lower_triangular _ (fun k i hki => ?_) fun k => ?_)
  · simp only [one_mul]
    exact coordC_form n i j
  · simp only [coordC, stdVec]
    rw [Fin.lt_def] at hki
    split_ifs <;> omega
  · simp only [coordC, stdVec]
    split_ifs <;> omega

/-- Type `D_n` is of finite type for `n ≥ 2`. -/
theorem isFiniteType_typeD (m : ℕ) : (typeD (m + 2)).IsFiniteType := by
  refine isFiniteType_of_sum_sq _ one_pos (fun _ => 1) (coordD (m + 2)) (fun _ => one_pos)
    (fun i j => ?_) fun β h => ?_
  · simpa [typeD, ofSymm] using coordD_form m i j
  -- the coordinates before the last two are determined by those before them
  have hlow : ∀ (k : ℕ) (hk : k < m), β ⟨k, by omega⟩ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have hk' := h ⟨k, by omega⟩
      rw [Finset.sum_eq_single (⟨k, by omega⟩ : Fin (m + 2)) (fun i _ hne => ?_) (by simp)] at hk'
      · simpa [coordD, stdVec, show k + 1 ≠ m + 2 by omega, show k ≠ m + 1 by omega] using hk'
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [Fin.lt_def] at hlt
          rw [show β i = 0 from ih i.val hlt (lt_trans hlt hk), mul_zero]
        · rw [Fin.lt_def] at hgt
          refine mul_eq_zero_of_left ?_ _
          simp only [coordD, stdVec] at *
          split_ifs <;> omega
  let p : Fin (m + 2) := ⟨m, by omega⟩
  let q : Fin (m + 2) := ⟨m + 1, by omega⟩
  have hpq : p ≠ q := by simp [p, q, Fin.ext_iff]
  have hrest : ∀ k i, i ≠ p ∧ i ≠ q → coordD (m + 2) k i * β i = 0 := fun k i hi => by
    have hp : i.val ≠ m := fun e => hi.1 (Fin.ext e)
    have hq : i.val ≠ m + 1 := fun e => hi.2 (Fin.ext e)
    rw [show β i = 0 from hlow i.val (by omega), mul_zero]
  have h1 := h p
  have h2 := h q
  rw [Fintype.sum_eq_add p q hpq (hrest _)] at h1 h2
  simp [coordD, stdVec, p, q] at h1 h2
  funext i
  rcases lt_trichotomy i.val m with hi | hi | hi
  · exact hlow i.val hi
  · rw [show i = p from Fin.ext hi]
    simp only [p, Pi.zero_apply]
    linarith
  · rw [show i = q from Fin.ext (by simp only [q]; omega)]
    simp only [q, Pi.zero_apply]
    linarith

/-- Type `E₆` is of finite type. -/
theorem isFiniteType_typeE6 : typeE6.IsFiniteType :=
  isFiniteType_of_sum_sq typeE6 (show (0 : ℤ) < 60 by decide) ![45, 3, 3, 5, 10, 30]
    ![![1, 0, 0, 0, 0, 0], ![-3, 4, 0, 0, 0, 0], ![-4, -3, 5, 0, 0, 0], ![0, -3, -3, 4, 0, 0],
      ![0, 0, 0, -2, 3, 0], ![0, 0, 0, 0, -1, 2]]
    (by decide) (by decide +kernel)
    (eq_zero_of_lower_triangular _ (by decide) (by decide))

/-- Type `E₇` is of finite type. -/
theorem isFiniteType_typeE7 : typeE7.IsFiniteType :=
  isFiniteType_of_sum_sq typeE7 (show (0 : ℤ) < 60 by decide) ![30, 40, 2, 3, 5, 10, 30]
    ![![1, 0, 0, 0, 0, 0, 0], ![-1, 1, 0, 0, 0, 0, 0], ![-5, -4, 6, 0, 0, 0, 0],
      ![0, -4, -4, 5, 0, 0, 0], ![0, 0, 0, -3, 4, 0, 0], ![0, 0, 0, 0, -2, 3, 0],
      ![0, 0, 0, 0, 0, -1, 2]]
    (by decide) (by decide +kernel)
    (eq_zero_of_lower_triangular _ (by decide) (by decide))

/-- Type `E₈` is of finite type. -/
theorem isFiniteType_typeE8 : typeE8.IsFiniteType :=
  isFiniteType_of_sum_sq typeE8 (show (0 : ℤ) < 420 by decide)
    ![105, 15, 10, 14, 21, 35, 70, 210]
    ![![1, 0, 0, 0, 0, 0, 0, 0], ![-5, 4, 0, 0, 0, 0, 0, 0], ![-6, -5, 7, 0, 0, 0, 0, 0],
      ![0, -5, -5, 6, 0, 0, 0, 0], ![0, 0, 0, -4, 5, 0, 0, 0], ![0, 0, 0, 0, -3, 4, 0, 0],
      ![0, 0, 0, 0, 0, -2, 3, 0], ![0, 0, 0, 0, 0, 0, -1, 2]]
    (by decide) (by decide +kernel)
    (eq_zero_of_lower_triangular _ (by decide) (by decide))

/-- Type `F₄` is of finite type. -/
theorem isFiniteType_typeF4 : typeF4.IsFiniteType :=
  isFiniteType_of_sum_sq typeF4 (show (0 : ℤ) < 6 by decide) ![3, 1, 2, 6]
    ![![1, 0, 0, 0], ![-3, 2, 0, 0], ![0, -2, 3, 0], ![0, 0, -1, 2]]
    (by decide) (by decide +kernel)
    (eq_zero_of_lower_triangular _ (by decide) (by decide))

section Sum

variable {I J : Type*} (C : CartanDatum I) (C' : CartanDatum J)

/-- The orthogonal sum of two Cartan data: the datum of the direct product of the two Lie
algebras. -/
def sum : CartanDatum (I ⊕ J) where
  cartan := Matrix.fromBlocks C.cartan 0 0 C'.cartan
  d := Sum.elim C.d C'.d
  cartan_diag i := by cases i <;> simp [C.cartan_diag, C'.cartan_diag]
  cartan_nonpos i j h := by
    cases i <;> cases j <;> simp at h ⊢ <;>
      first | exact C.cartan_nonpos _ _ h | exact C'.cartan_nonpos _ _ h
  d_pos i := by cases i <;> simp [C.d_pos, C'.d_pos]
  symm i j := by cases i <;> cases j <;> simp [C.symm, C'.symm]

/-- The square length in an orthogonal sum is the sum of the square lengths of the two parts. -/
theorem rootNorm_sum [Fintype I] [Fintype J] (β : I → ℤ) (γ : J → ℤ) :
    (sum C C').rootNorm (Sum.elim β γ) = C.rootNorm β + C'.rootNorm γ := by
  simp [rootNorm, form, toWeight, simpleRoot, sum, Fintype.sum_sum_type, Finset.sum_apply]

/-- An orthogonal sum is of finite type exactly when both parts are. -/
theorem isFiniteType_sum_iff [Fintype I] [Fintype J] :
    (sum C C').IsFiniteType ↔ C.IsFiniteType ∧ C'.IsFiniteType := by
  refine ⟨fun h => ⟨fun β hβ => ?_, fun γ hγ => ?_⟩, fun ⟨h, h'⟩ δ hδ => ?_⟩
  · have := h (Sum.elim β 0) fun e => hβ (funext fun i => congrFun e (Sum.inl i))
    rw [rootNorm_sum] at this
    simpa [rootNorm, form] using this
  · have := h (Sum.elim 0 γ) fun e => hγ (funext fun i => congrFun e (Sum.inr i))
    rw [rootNorm_sum] at this
    simpa [rootNorm, form] using this
  · rw [← Sum.elim_comp_inl_inr δ, rootNorm_sum]
    have hn : ∀ β, 0 ≤ C.rootNorm β := fun β => by
      by_cases e : β = 0
      · simp [e, rootNorm, form]
      · exact (h β e).le
    have hn' : ∀ γ, 0 ≤ C'.rootNorm γ := fun γ => by
      by_cases e : γ = 0
      · simp [e, rootNorm, form]
      · exact (h' γ e).le
    by_cases e : δ ∘ Sum.inl = 0
    · refine add_pos_of_nonneg_of_pos (hn _) (h' _ fun e' => hδ (funext ?_))
      rintro (i | i)
      exacts [congrFun e i, congrFun e' i]
    · exact add_pos_of_pos_of_nonneg (h _ e) (hn' _)

/-- An orthogonal sum is normalised exactly when both parts are. -/
theorem isNormalized_sum_iff [Fintype I] [Fintype J] :
    (sum C C').IsNormalized ↔ C.IsNormalized ∧ C'.IsNormalized := by
  classical
  refine ⟨fun h => ⟨fun S hS hc => ?_, fun S hS hc => ?_⟩, fun ⟨h, h'⟩ S hS hc => ?_⟩
  · obtain ⟨j, hj, hd⟩ := h (S.map Function.Embedding.inl) (hS.map) (by
      rintro x hx y hy hl
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hx
      cases y with
      | inl y => exact hc i hi y (fun e => hy (Finset.mem_map_of_mem _ e)) (by
          simpa [IsLinked, sum] using hl)
      | inr y => simp [IsLinked, sum] at hl)
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
    exact ⟨i, hi, hd⟩
  · obtain ⟨j, hj, hd⟩ := h (S.map Function.Embedding.inr) (hS.map) (by
      rintro x hx y hy hl
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hx
      cases y with
      | inr y => exact hc i hi y (fun e => hy (Finset.mem_map_of_mem _ e)) (by
          simpa [IsLinked, sum] using hl)
      | inl y => simp [IsLinked, sum] at hl)
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
    exact ⟨i, hi, hd⟩
  · obtain ⟨x, hx⟩ := hS
    cases x with
    | inl x =>
      obtain ⟨j, hj, hd⟩ := h S.toLeft ⟨x, Finset.mem_toLeft.2 hx⟩ fun i hi k hk hl =>
        hc _ (Finset.mem_toLeft.1 hi) (Sum.inl k) (fun e => hk (Finset.mem_toLeft.2 e))
          (by simpa [IsLinked, sum] using hl)
      exact ⟨Sum.inl j, Finset.mem_toLeft.1 hj, hd⟩
    | inr x =>
      obtain ⟨j, hj, hd⟩ := h' S.toRight ⟨x, Finset.mem_toRight.2 hx⟩ fun i hi k hk hl =>
        hc _ (Finset.mem_toRight.1 hi) (Sum.inr k) (fun e => hk (Finset.mem_toRight.2 e))
          (by simpa [IsLinked, sum] using hl)
      exact ⟨Sum.inr j, Finset.mem_toRight.1 hj, hd⟩

end Sum

end FiniteTypes

end CartanDatum

end QuantumGroup
