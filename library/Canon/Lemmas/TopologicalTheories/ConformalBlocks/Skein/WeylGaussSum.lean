/-
The Gauss sum of the squared Weyl denominators over the weights of a level in type A.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.ShiftedGaussSum
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The Gauss sum over the alcove of type A

For `N` integer coordinates `y` the phase `exp(πi (∑ y² - (∑ y)² / N) / κ)` and the squared
modulus of the Vandermonde determinant of the points `exp(2πi y_i / κ)` are invariant under
permutations, under adding a constant and under adding `κ j` with `N ∣ ∑ j`.  Over a box of side
`N κ` the sum of their product is a product of shifted Gauss sums times a determinant, and it is
`κ N^(N-1) N!` times the sum over the decreasing `y` with `y_last = 0` and `y_0 < κ`.

## Main results

* `FarTopology.ConformalBlocks.Skein.sum_box_phase_mul_normSq`: the sum over the box.
* `FarTopology.ConformalBlocks.Skein.sum_box_eq_sum_alcove`: the box against the alcove.
* `FarTopology.ConformalBlocks.Skein.sum_alcove_phase_mul_normSq`: the sum over the alcove.
-/

open Complex Finset

noncomputable section

namespace FarTopology.ConformalBlocks.Skein

variable {N n κ : ℕ}

/-- The phase `exp(πi (N ∑ y² - (∑ y)²) / Nκ)`. -/
def weightPhase (κ : ℕ) (y : Fin N → ℤ) : ℂ :=
  cexp (Real.pi * I * ((N : ℂ) * ∑ k, (y k : ℂ) ^ 2 - (∑ k, (y k : ℂ)) ^ 2) / (N * κ))

/-- The point `exp(2πi y_k / κ)` of the unit circle. -/
def rootPoint (κ : ℕ) (y : Fin N → ℤ) (k : Fin N) : ℂ :=
  cexp (2 * Real.pi * I * (y k : ℂ) / κ)

/-- The squared modulus of the Vandermonde determinant of the points of `y`. -/
def weylNormSq (κ : ℕ) (y : Fin N → ℤ) : ℂ :=
  (Matrix.vandermonde (rootPoint κ y)).det *
    (Matrix.vandermonde fun k => (rootPoint κ y k)⁻¹).det

/-- The product over `i < j` of `2 sin(π (y_i - y_j) / κ)`. -/
def pairSines (κ : ℕ) (y : Fin N → ℤ) : ℝ :=
  ∏ i : Fin N, ∏ j ∈ Ioi i, 2 * Real.sin (Real.pi * ((y i : ℝ) - y j) / κ)

/-- The decreasing sequence `N - 1, …, 0` of the weight `ρ`. -/
def rhoPoint (N : ℕ) (k : Fin N) : ℤ :=
  (N : ℤ) - 1 - (k : ℕ)

/-- The difference of two points of the unit circle is a sine. -/
theorem exp_two_mul_sub_exp_two_mul (a b : ℝ) :
    cexp (2 * a * I) - cexp (2 * b * I) =
      cexp (((a + b : ℝ) : ℂ) * I) * (2 * I * (Real.sin (a - b) : ℂ)) := by
  have h : ∀ x : ℝ, (2 : ℂ) * I * (Real.sin x : ℂ) = cexp (x * I) - cexp (-(x * I)) := fun x => by
    rw [ofReal_sin, Complex.sin, ← neg_mul]
    linear_combination (cexp (-(x : ℂ) * I) - cexp ((x : ℂ) * I)) * I_mul_I
  rw [h, mul_sub, ← exp_add, ← exp_add]
  push_cast
  ring_nf

/-- The squared modulus is the square of the product of sines. -/
theorem weylNormSq_eq (κ : ℕ) (y : Fin N → ℤ) :
    weylNormSq κ y = ((pairSines κ y : ℝ) : ℂ) ^ 2 := by
  rw [weylNormSq, Matrix.det_vandermonde, Matrix.det_vandermonde, pairSines, ofReal_prod,
    ← prod_mul_distrib, ← prod_pow]
  refine prod_congr rfl fun i _ => ?_
  rw [ofReal_prod, ← prod_mul_distrib, ← prod_pow]
  refine prod_congr rfl fun j _ => ?_
  have e : ∀ k, rootPoint κ y k = cexp (2 * ((Real.pi * y k / κ : ℝ) : ℂ) * I) := fun k => by
    rw [rootPoint]; push_cast; ring_nf
  have e' : ∀ k, (rootPoint κ y k)⁻¹ = cexp (2 * ((-(Real.pi * y k / κ) : ℝ) : ℂ) * I) :=
    fun k => by
    rw [e, ← Complex.exp_neg]; push_cast; ring_nf
  rw [e', e', e, e, exp_two_mul_sub_exp_two_mul, exp_two_mul_sub_exp_two_mul,
    show Real.pi * y j / κ - Real.pi * y i / κ = -(Real.pi * ((y i : ℝ) - y j) / κ) by ring,
    show -(Real.pi * (y j : ℝ) / κ) - -(Real.pi * y i / κ) = Real.pi * ((y i : ℝ) - y j) / κ by
      ring, mul_mul_mul_comm, ← exp_add, Real.sin_neg]
  push_cast
  ring_nf
  simp [I_sq]

/-- A common translation and multiples of `κ` do not change the squared modulus. -/
theorem weylNormSq_add (hκ : 0 < κ) (y : Fin N → ℤ) (a : ℤ) (j : Fin N → ℤ) :
    weylNormSq κ (fun k => y k + a + κ * j k) = weylNormSq κ y := by
  have e : ∀ k, rootPoint κ (fun k => y k + a + κ * j k) k =
      cexp (2 * Real.pi * I * (a : ℂ) / κ) * rootPoint κ y k := fun k => by
    have : (κ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hκ.ne'
    rw [rootPoint, rootPoint, ← exp_add]
    refine exp_eq_exp_iff_exists_int.2 ⟨j k, ?_⟩
    push_cast
    field_simp
    ring
  have hne : cexp (2 * Real.pi * I * (a : ℂ) / κ) ≠ 0 := exp_ne_zero _
  simp only [weylNormSq, Matrix.det_vandermonde, ← prod_mul_distrib, e, mul_inv, ← mul_sub]
  refine prod_congr rfl fun i _ => prod_congr rfl fun k _ => ?_
  rw [mul_mul_mul_comm, mul_inv_cancel₀ hne, one_mul]

/-- The squared modulus is symmetric. -/
theorem weylNormSq_comp (κ : ℕ) (y : Fin N → ℤ) (σ : Equiv.Perm (Fin N)) :
    weylNormSq κ (y ∘ σ) = weylNormSq κ y := by
  have h : ∀ u : Fin N → ℂ, (Matrix.vandermonde fun k => u (σ k)).det =
      (Equiv.Perm.sign σ : ℤ) * (Matrix.vandermonde u).det := fun u => by
    rw [← Matrix.det_permute σ]; rfl
  show (Matrix.vandermonde fun k => rootPoint κ y (σ k)).det *
      (Matrix.vandermonde fun k => (rootPoint κ y (σ k))⁻¹).det = _
  rw [h, h fun k => (rootPoint κ y k)⁻¹, weylNormSq, mul_mul_mul_comm]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]

/-- The squared modulus vanishes when two coordinates are congruent modulo `κ`. -/
theorem weylNormSq_eq_zero (hκ : 0 < κ) {y : Fin N → ℤ} {i k : Fin N} (hne : i ≠ k)
    (h : (κ : ℤ) ∣ y i - y k) : weylNormSq κ y = 0 := by
  obtain ⟨m, hm⟩ := h
  have e : rootPoint κ y i = rootPoint κ y k := by
    refine exp_eq_exp_iff_exists_int.2 ⟨m, ?_⟩
    have hm' : ((y i : ℂ) - y k) = κ * m := by exact_mod_cast hm
    have : (κ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hκ.ne'
    field_simp
    linear_combination hm'
  rw [weylNormSq, Matrix.det_vandermonde_eq_zero_iff.2 ⟨i, k, e, hne⟩, zero_mul]

/-- A common translation does not change the phase. -/
theorem weightPhase_add (κ : ℕ) (y : Fin N → ℤ) (a : ℤ) :
    weightPhase κ (fun k => y k + a) = weightPhase κ y := by
  simp only [weightPhase, Int.cast_add, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, add_sq, ← mul_sum, ← sum_mul]
  congr 1
  ring

/-- The phase is symmetric. -/
theorem weightPhase_comp (κ : ℕ) (y : Fin N → ℤ) (σ : Equiv.Perm (Fin N)) :
    weightPhase κ (y ∘ σ) = weightPhase κ y := by
  simp only [weightPhase, Function.comp_apply]
  rw [Equiv.sum_comp σ fun k => (y k : ℂ), Equiv.sum_comp σ fun k => (y k : ℂ) ^ 2]

/-- Adding `κ j` with `N ∣ ∑ j` does not change the phase. -/
theorem weightPhase_add_mul (hN : 0 < N) (hκ : 0 < κ) (y j : Fin N → ℤ)
    (hj : (N : ℤ) ∣ ∑ k, j k) :
    weightPhase κ (fun k => y k + κ * j k) = weightPhase κ y := by
  obtain ⟨m, hm⟩ := hj
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hκ' : (κ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hκ.ne'
  choose e he using fun k => Int.even_mul_succ_self (j k - 1)
  obtain ⟨d, hd⟩ := Int.even_mul_succ_self (m - 1)
  have h2 : ∑ k, (j k : ℂ) ^ 2 = N * m + 2 * ∑ k, (e k : ℂ) := by
    have : ∑ k, (j k : ℂ) ^ 2 = ∑ k, ((j k : ℂ) + 2 * e k) := sum_congr rfl fun k _ => by
      have h := congrArg (fun z : ℤ => (z : ℂ)) (he k)
      push_cast at h
      linear_combination h
    rw [this, sum_add_distrib, ← mul_sum, ← Int.cast_sum, hm]
    push_cast
    ring
  have h1 : ∑ k, (j k : ℂ) = N * m := by rw [← Int.cast_sum, hm]; push_cast; ring
  have hd' : (m : ℂ) ^ 2 - m = 2 * d := by
    have h := congrArg (fun z : ℤ => (z : ℂ)) hd
    push_cast at h
    linear_combination h
  refine exp_eq_exp_iff_exists_int.2
    ⟨∑ k, y k * j k - (∑ k, y k) * m + κ * (∑ k, e k - N * d), ?_⟩
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, sum_add_distrib, add_sq, mul_pow,
    Int.cast_sub, Int.cast_sum, ← mul_sum, mul_assoc, mul_left_comm _ (κ : ℂ)]
  rw [h1, h2]
  field_simp
  linear_combination -((κ : ℂ) ^ 2 * N ^ 2) * hd'

/-- The point of the box of side `N κ` with residues and multiples `y`. -/
def blockPoint (y : Fin N → Fin κ × Fin N) (k : Fin N) : ℤ :=
  ((y k).1 : ℕ) + κ * ((y k).2 : ℕ)

/-- **The Gauss sum of the box against a character of sum zero.** -/
theorem sum_box_phase_mul_exp (hN : 0 < N) (hκ : 0 < κ) (v : Fin N → ℤ) (hv : ∑ k, v k = 0) :
    ∑ y : Fin N → Fin κ × Fin N, weightPhase κ (blockPoint y) *
        cexp (2 * Real.pi * I * (∑ k, (blockPoint y k : ℂ) * v k) / κ) =
      (κ : ℂ) * ((N : ℂ) * shiftedSum κ) ^ N / shiftedSum (N * κ) *
        cexp (-(Real.pi * I * (∑ k, (v k : ℂ) ^ 2) / κ)) := by
  have hM : 0 < N * κ := Nat.mul_pos hN hκ
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hκ' : (κ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hκ.ne'
  rw [div_mul_eq_mul_div, eq_div_iff (shiftedSum_ne_zero hM), sum_mul]
  have h1 : ∀ y : Fin N → Fin κ × Fin N, weightPhase κ (blockPoint y) *
      cexp (2 * Real.pi * I * (∑ k, (blockPoint y k : ℂ) * v k) / κ) * shiftedSum (N * κ) =
      ∑ t ∈ range (N * κ), shiftedTerm (N * κ) t * ∏ k, cexp (Real.pi * I *
        ((N : ℂ) * (((y k).1 : ℕ) + κ * ((y k).2 : ℕ) : ℂ) ^ 2 +
          (2 * (((t : ℤ) + N * v k : ℤ) : ℂ) + N * κ) *
            (((y k).1 : ℕ) + κ * ((y k).2 : ℕ) : ℂ)) / (N * κ)) := fun y => by
    set a := cexp (Real.pi * I * (∑ k, (blockPoint y k : ℂ) ^ 2) / κ) *
      cexp (2 * Real.pi * I * (∑ k, (blockPoint y k : ℂ) * v k) / κ) with ha
    have e : weightPhase κ (blockPoint y) *
        cexp (2 * Real.pi * I * (∑ k, (blockPoint y k : ℂ) * v k) / κ) =
        a * cexp (-(Real.pi * I * ((∑ k, blockPoint y k : ℤ) : ℂ) ^ 2 / (N * κ : ℕ))) := by
      rw [ha, weightPhase, ← exp_add, ← exp_add, ← exp_add]
      congr 1
      push_cast
      field_simp
      ring
    rw [e, mul_assoc, ← sum_exp_linear hM, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [← exp_sum, mul_left_comm, ha, ← exp_add, ← exp_add]
    congr 2
    simp only [blockPoint, Int.cast_sum, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul,
      mul_sum, sum_div, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    field_simp
    ring
  simp only [h1]
  have hfac : ∀ t : ℕ, ∑ y : Fin N → Fin κ × Fin N, ∏ k, cexp (Real.pi * I *
      ((N : ℂ) * (((y k).1 : ℕ) + κ * ((y k).2 : ℕ) : ℂ) ^ 2 +
        (2 * (((t : ℤ) + N * v k : ℤ) : ℂ) + N * κ) *
          (((y k).1 : ℕ) + κ * ((y k).2 : ℕ) : ℂ)) / (N * κ)) =
      ∏ k, ∑ a : Fin κ × Fin N, cexp (Real.pi * I *
        ((N : ℂ) * ((a.1 : ℕ) + κ * (a.2 : ℕ) : ℂ) ^ 2 +
          (2 * (((t : ℤ) + N * v k : ℤ) : ℂ) + N * κ) *
            ((a.1 : ℕ) + κ * (a.2 : ℕ) : ℂ)) / (N * κ)) := fun t =>
    (Fintype.prod_sum fun k (a : Fin κ × Fin N) => cexp (Real.pi * I *
      ((N : ℂ) * ((a.1 : ℕ) + κ * (a.2 : ℕ) : ℂ) ^ 2 +
        (2 * (((t : ℤ) + N * v k : ℤ) : ℂ) + N * κ) *
          ((a.1 : ℕ) + κ * (a.2 : ℕ) : ℂ)) / (N * κ))).symm
  rw [sum_comm]
  simp only [← mul_sum, hfac, sum_exp_quadratic_blocks hN hκ]
  have hdvd : ∀ (t : ℕ) k, (N : ℤ) ∣ (t : ℤ) + N * v k ↔ N ∣ t := fun t k => by
    rw [Int.dvd_add_left (dvd_mul_right _ _), Int.natCast_dvd_natCast]
  have h3 : ∀ t : ℕ, (∏ k, if (N : ℤ) ∣ (t : ℤ) + N * v k then (N : ℂ) * shiftedSum κ *
        cexp (-(Real.pi * I * (2 * (((t : ℤ) + N * v k : ℤ) : ℂ) / N + κ) ^ 2 / (4 * κ))) else 0) =
      if N ∣ t then ∏ k, (N : ℂ) * shiftedSum κ *
        cexp (-(Real.pi * I * (2 * (((t : ℤ) + N * v k : ℤ) : ℂ) / N + κ) ^ 2 / (4 * κ))) else 0 :=
    fun t => by
      split_ifs with h
      · simp [hdvd, h]
      · exact prod_eq_zero (mem_univ (⟨0, hN⟩ : Fin N)) (by simp [hdvd, h])
  simp only [h3, mul_ite, mul_zero, ← sum_filter]
  have himg : (range (N * κ)).filter (N ∣ ·) = (range κ).image (N * ·) := by
    ext t
    simp only [mem_filter, mem_range, mem_image]
    exact ⟨fun ⟨ht, u, hu⟩ => ⟨u, Nat.lt_of_mul_lt_mul_left (hu ▸ ht), hu.symm⟩,
      fun ⟨u, hu, e⟩ => e ▸ ⟨Nat.mul_lt_mul_of_pos_left hu hN, dvd_mul_right _ _⟩⟩
  rw [himg, sum_image fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hN h]
  have hconst : ∀ u : ℕ, shiftedTerm (N * κ) ((N * u : ℕ) : ℤ) * ∏ k, (N : ℂ) * shiftedSum κ *
      cexp (-(Real.pi * I * (2 * (((((N * u : ℕ) : ℤ)) + N * v k : ℤ) : ℂ) / N + κ) ^ 2 /
        (4 * κ))) =
      ((N : ℂ) * shiftedSum κ) ^ N * cexp (-(Real.pi * I * (∑ k, (v k : ℂ) ^ 2) / κ)) := fun u => by
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← exp_sum, mul_left_comm,
      shiftedTerm, ← exp_add]
    congr 2
    have hs : ∑ k, (v k : ℂ) = 0 := by exact_mod_cast hv
    have e : ∀ k, -(Real.pi * I * (2 * (((((N * u : ℕ) : ℤ)) + N * v k : ℤ) : ℂ) / N + κ) ^ 2 /
        (4 * κ)) = -(Real.pi * I * ((2 * (u : ℂ) + κ) ^ 2 + 4 * (2 * (u : ℂ) + κ) * v k) /
        (4 * κ)) + -(Real.pi * I * (v k : ℂ) ^ 2 / κ) := fun k => by
      push_cast
      field_simp
      ring
    rw [sum_congr rfl fun k _ => e k]
    simp only [sum_add_distrib, sum_neg_distrib, ← sum_div, ← mul_sum, hs, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_zero, add_zero]
    push_cast
    field_simp
    ring
  rw [sum_congr rfl fun u _ => hconst u, sum_const, card_range, nsmul_eq_mul]
  ring

/-- The sum below `N`. -/
theorem sum_id_fin : ∀ N : ℕ, ∑ j : Fin N, ((j : ℕ) : ℂ) = (N : ℂ) * ((N : ℂ) - 1) / 2
  | 0 => by simp
  | n + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, sum_id_fin n]
    push_cast
    ring

/-- The sum of `a (i + j) + b` over the pairs `i < j`. -/
theorem sum_Ioi_affine (a b : ℂ) : ∀ N : ℕ,
    ∑ i : Fin N, ∑ j ∈ Ioi i, (a * ((i : ℕ) + (j : ℕ) : ℂ) + b) =
      a * N * ((N : ℂ) - 1) ^ 2 / 2 + b * N * ((N : ℂ) - 1) / 2 := by
  intro N
  induction N generalizing b with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.sum_Ioi_zero]
    simp only [Fin.sum_Ioi_succ, Fin.val_zero, Fin.val_succ, Nat.cast_zero, Nat.cast_add,
      Nat.cast_one, zero_add]
    have h : ∀ i j : Fin n, a * (((i : ℕ) : ℂ) + 1 + (((j : ℕ) : ℂ) + 1)) + b =
        a * ((i : ℕ) + (j : ℕ) : ℂ) + (b + 2 * a) := fun i j => by ring
    simp only [h, ih]
    simp only [sum_add_distrib, ← mul_sum, mul_add, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sum_id_fin]
    ring

/-- The sum of the squares below `N`. -/
theorem sum_sq_fin : ∀ N : ℕ, ∑ j : Fin N, ((j : ℕ) : ℂ) ^ 2 =
    (N : ℂ) * ((N : ℂ) - 1) * (2 * (N : ℂ) - 1) / 6
  | 0 => by simp
  | n + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, sum_sq_fin n]
    push_cast
    ring

/-- **The Vandermonde determinant of the powers of `exp(2πi / κ)`.** -/
theorem det_vandermonde_powers (N κ : ℕ) :
    (Matrix.vandermonde (rootPoint κ fun k : Fin N => ((k : ℕ) : ℤ))).det =
      cexp (Real.pi * I * ((N : ℂ) * ((N : ℂ) - 1) ^ 2 / (2 * κ) + N * ((N : ℂ) - 1) / 4)) *
        (pairSines κ (rhoPoint N) : ℝ) := by
  have key : ∀ i j : Fin N, rootPoint κ (fun k : Fin N => ((k : ℕ) : ℤ)) j -
      rootPoint κ (fun k : Fin N => ((k : ℕ) : ℤ)) i =
      cexp (Real.pi * I / κ * ((i : ℕ) + (j : ℕ) : ℂ) + Real.pi * I / 2) *
        ((2 * Real.sin (Real.pi * ((rhoPoint N i : ℝ) - rhoPoint N j) / κ) : ℝ) : ℂ) :=
      fun i j => by
    have h : ∀ k : Fin N, rootPoint κ (fun k : Fin N => ((k : ℕ) : ℤ)) k =
        cexp (2 * ((Real.pi * (k : ℕ) / κ : ℝ) : ℂ) * I) := fun k => by
      rw [rootPoint]; push_cast; ring_nf
    rw [h, h, exp_two_mul_sub_exp_two_mul, exp_add,
      show cexp (Real.pi * I / 2) = I by
        rw [show (Real.pi : ℂ) * I / 2 = (Real.pi / 2 : ℝ) * I by push_cast; ring, exp_mul_I]
        simp,
      show Real.pi * ((rhoPoint N i : ℝ) - rhoPoint N j) / κ =
        Real.pi * (j : ℕ) / κ - Real.pi * (i : ℕ) / κ by simp only [rhoPoint]; push_cast; ring]
    push_cast
    ring_nf
  rw [Matrix.det_vandermonde, pairSines, ofReal_prod]
  rw [prod_congr rfl fun i _ => (prod_congr rfl fun j _ => key i j).trans prod_mul_distrib,
    prod_mul_distrib]
  simp only [← exp_sum, sum_Ioi_affine, ofReal_prod]
  congr 2
  ring

/-- **The sum over the box.** -/
theorem sum_box_phase_mul_normSq (hN : 0 < N) (hκ : 0 < κ) :
    ∑ y : Fin N → Fin κ × Fin N, weightPhase κ (blockPoint y) * weylNormSq κ (blockPoint y) =
      (κ : ℂ) * ((N : ℂ) * shiftedSum κ) ^ N / shiftedSum (N * κ) * (N.factorial : ℂ) *
        (cexp (Real.pi * I *
          ((N : ℂ) * ((N : ℂ) - 1) / 4 - N * ((N : ℂ) ^ 2 - 1) / (6 * κ))) *
            (pairSines κ (rhoPoint N) : ℝ)) := by
  set G := (κ : ℂ) * ((N : ℂ) * shiftedSum κ) ^ N / shiftedSum (N * κ)
  set Q := ∑ k : Fin N, ((k : ℕ) : ℂ) ^ 2 with hQ
  set W : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.of fun a b => cexp (2 * Real.pi * I * (a : ℕ) * (b : ℕ) / κ) with hW
  have hexp : ∀ y : Fin N → Fin κ × Fin N, weylNormSq κ (blockPoint y) =
      ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
        (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) *
          cexp (2 * Real.pi * I * (∑ k, (blockPoint y k : ℂ) *
            (((σ k : ℕ) : ℤ) - ((τ k : ℕ) : ℤ) : ℤ)) / κ) := fun y => by
    rw [weylNormSq, ← Matrix.det_transpose, ← Matrix.det_transpose (Matrix.vandermonde _),
      Matrix.det_apply', Matrix.det_apply', sum_mul_sum]
    refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => ?_
    simp only [Matrix.transpose_apply, Matrix.vandermonde_apply, rootPoint, ← Complex.exp_neg,
      ← exp_nat_mul, ← exp_sum]
    rw [mul_mul_mul_comm, ← exp_add, ← sum_add_distrib, mul_sum, sum_div]
    congr 2
    refine sum_congr rfl fun k _ => ?_
    push_cast
    ring
  simp only [hexp, mul_sum]
  rw [sum_comm]
  simp only [sum_comm (s := (univ : Finset (Fin N → Fin κ × Fin N)))]
  have hv : ∀ σ τ : Equiv.Perm (Fin N), ∑ k, (((σ k : ℕ) : ℤ) - ((τ k : ℕ) : ℤ)) = 0 :=
    fun σ τ => by
    rw [sum_sub_distrib, Equiv.sum_comp σ fun k : Fin N => ((k : ℕ) : ℤ),
      Equiv.sum_comp τ fun k : Fin N => ((k : ℕ) : ℤ), sub_self]
  have hterm : ∀ σ τ : Equiv.Perm (Fin N), ∑ y : Fin N → Fin κ × Fin N,
      weightPhase κ (blockPoint y) * (((Equiv.Perm.sign σ : ℤ) : ℂ) * (Equiv.Perm.sign τ : ℤ) *
        cexp (2 * Real.pi * I * (∑ k, (blockPoint y k : ℂ) *
          (((σ k : ℕ) : ℤ) - ((τ k : ℕ) : ℤ) : ℤ)) / κ)) =
      G * cexp (-(2 * Real.pi * I * Q / κ)) *
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * (Equiv.Perm.sign τ : ℤ) * ∏ k, W (σ k) (τ k)) :=
      fun σ τ => by
    have hpull : ∑ y : Fin N → Fin κ × Fin N, weightPhase κ (blockPoint y) *
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * (Equiv.Perm.sign τ : ℤ) *
          cexp (2 * Real.pi * I * (∑ k, (blockPoint y k : ℂ) *
            (((σ k : ℕ) : ℤ) - ((τ k : ℕ) : ℤ) : ℤ)) / κ)) =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * (Equiv.Perm.sign τ : ℤ) *
          ∑ y : Fin N → Fin κ × Fin N, weightPhase κ (blockPoint y) *
            cexp (2 * Real.pi * I * (∑ k, (blockPoint y k : ℂ) *
              (((σ k : ℕ) : ℤ) - ((τ k : ℕ) : ℤ) : ℤ)) / κ) := by
      rw [mul_sum]
      exact sum_congr rfl fun y _ => by ring
    have hsq : cexp (-(Real.pi * I * (∑ k, ((((σ k : ℕ) : ℤ) - ((τ k : ℕ) : ℤ) : ℤ) : ℂ) ^ 2) /
        κ)) =
        cexp (-(2 * Real.pi * I * Q / κ)) * ∏ k, W (σ k) (τ k) := by
      simp only [hW, Matrix.of_apply, ← exp_sum, ← exp_add]
      congr 1
      have h1 : Q = ∑ k, ((σ k : ℕ) : ℂ) ^ 2 :=
        (Equiv.sum_comp σ fun k : Fin N => ((k : ℕ) : ℂ) ^ 2).symm
      have h2 : Q = ∑ k, ((τ k : ℕ) : ℂ) ^ 2 :=
        (Equiv.sum_comp τ fun k : Fin N => ((k : ℕ) : ℂ) ^ 2).symm
      push_cast
      simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum, ← h1, ← h2,
        ← sum_div]
      ring
    rw [hpull, sum_box_phase_mul_exp hN hκ _ (hv σ τ), hsq]
    ring
  simp only [hterm, ← mul_sum]
  have hin : ∀ τ : Equiv.Perm (Fin N), ∑ σ : Equiv.Perm (Fin N),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * (Equiv.Perm.sign τ : ℤ) * ∏ k, W (σ k) (τ k) = W.det :=
    fun τ => by
      rw [Matrix.det_apply', ← Equiv.sum_comp (Equiv.mulRight τ)]
      refine sum_congr rfl fun π' _ => ?_
      simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, map_mul, Units.val_mul, Int.cast_mul]
      rw [Equiv.prod_comp τ fun l => W (π' l) l]
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;> simp [hs]
  rw [sum_comm]
  simp only [hin, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hdet : W.det = (Matrix.vandermonde (rootPoint κ fun k : Fin N => ((k : ℕ) : ℤ))).det := by
    congr 1
    ext a b
    rw [Matrix.vandermonde_apply, rootPoint, ← exp_nat_mul, hW, Matrix.of_apply]
    push_cast
    ring_nf
  rw [hdet, det_vandermonde_powers, hQ, sum_sq_fin,
    show Real.pi * I * ((N : ℂ) * ((N : ℂ) - 1) / 4 - N * ((N : ℂ) ^ 2 - 1) / (6 * κ)) =
      -(2 * Real.pi * I * ((N : ℂ) * ((N : ℂ) - 1) * (2 * (N : ℂ) - 1) / 6) / κ) +
        Real.pi * I * ((N : ℂ) * ((N : ℂ) - 1) ^ 2 / (2 * κ) + N * ((N : ℂ) - 1) / 4) by ring,
    exp_add]
  ring

/-- The residues of `r` seen from the coordinate `k`. -/
def anchorPoint [NeZero κ] (r : Fin N → Fin κ) (k i : Fin N) : ℤ :=
  ((r i - r k : Fin κ) : ℕ)

/-- The number of coordinates of `r` below the coordinate `k`. -/
def anchorRank (r : Fin N → Fin κ) (k : Fin N) : ℕ :=
  (univ.filter fun i => r i < r k).card

/-- Seen from `k`, the residues are a translate of `r` with `κ` added to those below `r k`. -/
theorem anchorPoint_eq [NeZero κ] (r : Fin N → Fin κ) (k i : Fin N) :
    anchorPoint r k i = ((r i : ℕ) : ℤ) + -((r k : ℕ) : ℤ) +
      κ * (if r i < r k then 1 else 0 : ℤ) := by
  rw [anchorPoint]
  split_ifs with h
  · rw [Fin.coe_sub_iff_lt.2 h]
    have h' : (r i : ℕ) < r k := h
    have := (r k).isLt
    omega
  · rw [Fin.sub_val_of_le (not_lt.1 h)]
    have h' : (r k : ℕ) ≤ r i := not_lt.1 h
    omega

/-- The coordinates of an injective `r` have distinct ranks. -/
theorem anchorRank_injective {r : Fin N → Fin κ} (hr : Function.Injective r) :
    Function.Injective fun k => (⟨anchorRank r k,
      (card_lt_card (ssubset_univ_iff.2 fun h => absurd
        ((Finset.ext_iff.1 h k).2 (mem_univ k)) (by simp))).trans_eq (by simp)⟩ : Fin N) := by
  intro a b h
  by_contra hne
  have h' : anchorRank r a = anchorRank r b := Fin.val_eq_of_eq h
  rcases lt_or_gt_of_ne (hr.ne hne) with hlt | hlt
  · exact h'.not_lt (card_lt_card ⟨fun i => by simp; exact fun hi => hi.trans hlt,
      fun hs => by have := @hs a; simp [hlt] at this⟩)
  · exact h'.not_gt (card_lt_card ⟨fun i => by simp; exact fun hi => hi.trans hlt,
      fun hs => by have := @hs b; simp [hlt] at this⟩)

/-- The product of the phase and the squared modulus. -/
def alcoveTerm (κ : ℕ) (y : Fin N → ℤ) : ℂ :=
  weightPhase κ y * weylNormSq κ y

/-- Over the multiples of `κ` the sum at residues `r` is `N^(N-1)` times the sum over anchors. -/
theorem sum_multiples_eq [NeZero κ] (r : Fin (n + 1) → Fin κ) :
    ∑ j : Fin (n + 1) → Fin (n + 1), alcoveTerm κ (blockPoint fun k => (r k, j k)) =
      ((n + 1 : ℕ) : ℂ) ^ n * ∑ k, alcoveTerm κ (anchorPoint r k) := by
  have hκ : 0 < κ := NeZero.pos κ
  have hnorm : ∀ c : Fin (n + 1) → ℤ, weylNormSq κ (fun i => ((r i : ℕ) : ℤ) + κ * c i) =
      weylNormSq κ fun i => ((r i : ℕ) : ℤ) := fun c => by
    rw [← weylNormSq_add hκ (fun i => ((r i : ℕ) : ℤ)) 0 c]
    simp
  have hanchor : ∀ k, weylNormSq κ (anchorPoint r k) = weylNormSq κ fun i => ((r i : ℕ) : ℤ) :=
    fun k => by
      rw [← weylNormSq_add hκ (fun i => ((r i : ℕ) : ℤ)) (-((r k : ℕ) : ℤ))
        fun i => if r i < r k then 1 else 0]
      exact congrArg _ (funext (anchorPoint_eq r k))
  have hblock : ∀ j : Fin (n + 1) → Fin (n + 1), blockPoint (fun k => (r k, j k)) =
      fun k => ((r k : ℕ) : ℤ) + κ * ((j k : ℕ) : ℤ) := fun j => rfl
  by_cases hr : Function.Injective r
  swap
  · obtain ⟨a, b, hab, hne⟩ : ∃ a b, r a = r b ∧ a ≠ b := by
      simpa [Function.Injective] using hr
    have h0 : weylNormSq κ (fun i => ((r i : ℕ) : ℤ)) = 0 :=
      weylNormSq_eq_zero hκ hne (by simp [hab])
    simp only [alcoveTerm, hblock, hnorm, hanchor, h0, mul_zero, sum_const_zero]
  let unit : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) := fun c => Pi.single 0 c
  let g : Fin (n + 1) → ℂ := fun c => alcoveTerm κ (blockPoint fun k => (r k, unit c k))
  have hdep : ∀ (j : Fin (n + 1) → ℤ) (c : Fin (n + 1)),
      ((∑ k, j k : ℤ) : ZMod (n + 1)) = ((c : ℕ) : ZMod (n + 1)) →
      weightPhase κ (fun i => ((r i : ℕ) : ℤ) + κ * j i) =
        weightPhase κ (blockPoint fun k => (r k, unit c k)) := fun j c h => by
    set p : Fin (n + 1) → ℤ := fun k => ((unit c k : Fin (n + 1)) : ℕ)
    have hp : ∑ k, p k = ((c : ℕ) : ℤ) := by
      rw [sum_eq_single (0 : Fin (n + 1)) (fun k _ hk => by simp [p, unit, hk]) (by simp)]
      simp [p, unit]
    rw [← weightPhase_add_mul n.succ_pos hκ (blockPoint fun k => (r k, unit c k))
      (fun k => j k - p k)]
    · congr 1
      funext k
      simp only [blockPoint, p]
      ring
    · rw [sum_sub_distrib, hp, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, h]
      simp
  have hg : ∀ (j : Fin (n + 1) → Fin (n + 1)),
      alcoveTerm κ (blockPoint fun k => (r k, j k)) = g (∑ k, j k) := fun j => by
    simp only [g, alcoveTerm]
    rw [show weightPhase κ (blockPoint fun k => (r k, j k)) = _ from
      hdep (fun k => ((j k : ℕ) : ℤ)) (∑ k, j k) ?_]
    · simp only [hblock, hnorm]
    · simp only [Int.cast_sum, Int.cast_natCast]
      exact (sum_congr rfl fun x _ => ZMod.natCast_zmod_val (n := n + 1) (j x)).trans
        (ZMod.natCast_zmod_val (n := n + 1) (∑ k, j k)).symm
  simp only [hg]
  have hcount : ∑ j : Fin (n + 1) → Fin (n + 1), g (∑ k, j k) =
      ((n + 1 : ℕ) : ℂ) ^ n * ∑ c, g c := by
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n + 1) => Fin (n + 1)), Fintype.sum_prod_type,
      sum_comm]
    simp only [Fin.consEquiv_apply]
    rw [sum_congr rfl fun t _ => (sum_congr rfl fun a _ => congrArg g (Fin.sum_cons a t)).trans
      (Equiv.sum_comp (Equiv.addRight (∑ k, t k)) g)]
    simp [Finset.sum_const]
  rw [hcount]
  congr 1
  refine (Fintype.sum_bijective _ ((Fintype.bijective_iff_injective_and_card _).2
    ⟨anchorRank_injective hr, rfl⟩) _ _ fun k => ?_).symm
  simp only [g, alcoveTerm, hblock, hnorm, hanchor]
  congr 1
  refine Eq.trans ?_ (hdep (fun i => if r i < r k then 1 else 0) _ ?_)
  · rw [← weightPhase_add κ (fun i => ((r i : ℕ) : ℤ) + κ * (if r i < r k then 1 else 0))
      (-((r k : ℕ) : ℤ))]
    congr 1
    funext i
    rw [anchorPoint_eq]
    ring
  · simp [anchorRank, Finset.sum_boole]

/-- The alcove: decreasing residues which end in `0`. -/
def alcovePoints (n κ : ℕ) [NeZero κ] : Finset (Fin (n + 1) → Fin κ) :=
  open Classical in univ.filter fun x => StrictAnti x ∧ x (Fin.last n) = 0

/-- The arrangements of the alcove points are the injective residues containing `0`. -/
theorem sum_perm_alcove [NeZero κ] (f : (Fin (n + 1) → Fin κ) → ℂ)
    (hf : ∀ x (σ : Equiv.Perm (Fin (n + 1))), f (x ∘ σ) = f x)
    (h0 : ∀ r, ¬Function.Injective r → f r = 0) :
    ∑ k : Fin (n + 1), ∑ r : Fin (n + 1) → Fin κ with r k = 0, f r =
      ((n + 1).factorial : ℂ) * ∑ x ∈ alcovePoints n κ, f x := by
  classical
  set S := univ.filter fun r : Fin (n + 1) → Fin κ => Function.Injective r ∧ ∃ k, r k = 0
  have h1 : ∑ k : Fin (n + 1), ∑ r : Fin (n + 1) → Fin κ with r k = 0, f r = ∑ r ∈ S, f r := by
    simp only [sum_filter]
    rw [sum_comm, sum_filter]
    refine sum_congr rfl fun r _ => ?_
    by_cases hr : Function.Injective r
    · split_ifs with h
      · obtain ⟨-, k, hk⟩ := h
        rw [sum_eq_single k (fun l _ hl => if_neg fun e => hl (hr (e.trans hk.symm))) (by simp),
          if_pos hk]
      · exact sum_eq_zero fun k _ => if_neg fun e => h ⟨hr, k, e⟩
    · simp [hr, h0 r hr]
  rw [h1, mul_sum, ← sum_nbij' (s := (univ : Finset (Equiv.Perm (Fin (n + 1)))) ×ˢ alcovePoints n κ)
    (f := fun p => f (p.2 ∘ p.1)) (i := fun p => p.2 ∘ p.1)
    (j := fun r => ((Fin.revPerm.trans (Tuple.sort r)).symm, r ∘ Tuple.sort r ∘ Fin.revPerm))
    ?_ ?_ ?_ ?_ fun _ _ => rfl]
  · rw [sum_product]
    simp only [hf, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      mul_sum]
  · rintro ⟨σ, x⟩ hx
    simp only [mem_product, alcovePoints, mem_filter] at hx
    exact mem_filter.2 ⟨mem_univ _, hx.2.2.1.injective.comp σ.injective,
      σ.symm (Fin.last n), by simp [hx.2.2.2]⟩
  · intro r hr
    obtain ⟨-, hinj, k, hk⟩ := mem_filter.1 hr
    have ha : StrictAnti (r ∘ Tuple.sort r ∘ Fin.revPerm) :=
      ((Tuple.monotone_sort r).strictMono_of_injective (hinj.comp (Tuple.sort r).injective)
        ).comp_strictAnti Fin.rev_strictAnti
    refine mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, ha, ?_⟩⟩
    obtain ⟨l, hl⟩ := ((Tuple.sort r).surjective.comp Fin.revPerm.surjective) k
    exact le_antisymm ((ha.antitone (Fin.le_last l)).trans_eq (by simp at hl ⊢; rw [hl, hk]))
      (Fin.zero_le _)
  · rintro ⟨σ, x⟩ hx
    simp only [mem_product, alcovePoints, mem_filter] at hx
    have hxa := hx.2.2.1
    have hs : (x ∘ σ) ∘ Tuple.sort (x ∘ σ) ∘ Fin.revPerm = x := by
      have ha : StrictAnti ((x ∘ σ) ∘ Tuple.sort (x ∘ σ) ∘ Fin.revPerm) :=
        ((Tuple.monotone_sort (x ∘ σ)).strictMono_of_injective
          ((hxa.injective.comp σ.injective).comp (Tuple.sort (x ∘ σ)).injective)
          ).comp_strictAnti Fin.rev_strictAnti
      have h := ((ha.comp Fin.rev_strictAnti).range_inj (hxa.comp Fin.rev_strictAnti)).1 (by
        rw [Fin.rev_surjective.range_comp, Fin.rev_surjective.range_comp,
          ((Tuple.sort (x ∘ σ)).surjective.comp Fin.revPerm.surjective).range_comp,
          σ.surjective.range_comp])
      funext i
      simpa using congrFun h (Fin.rev i)
    refine Prod.ext (Equiv.ext fun i => hxa.injective ?_) hs
    have := congrFun hs ((Fin.revPerm.trans (Tuple.sort (x ∘ σ))).symm i)
    simp only [Function.comp_apply] at this ⊢
    rw [← this]
    simp
  · intro r hr
    funext i
    simp

/-- **The box against the alcove.** -/
theorem sum_box_eq_sum_alcove [NeZero κ] :
    ∑ y : Fin (n + 1) → Fin κ × Fin (n + 1), alcoveTerm κ (blockPoint y) =
      ((n + 1 : ℕ) : ℂ) ^ n * κ * ((n + 1).factorial : ℂ) *
        ∑ x ∈ alcovePoints n κ, alcoveTerm κ fun i => ((x i : ℕ) : ℤ) := by
  rw [← Equiv.sum_comp (Equiv.arrowProdEquivProdArrow _ _ _).symm, Fintype.sum_prod_type]
  refine Eq.trans (sum_congr rfl fun r _ => sum_multiples_eq r) ?_
  rw [← mul_sum, mul_assoc, mul_assoc]
  congr 1
  rw [sum_comm, ← sum_perm_alcove (fun x => alcoveTerm κ fun i => ((x i : ℕ) : ℤ)), mul_sum]
  · refine sum_congr rfl fun k _ => ?_
    have hc : ∀ z : ℂ, (κ : ℂ) * z = ∑ _c : Fin κ, z := fun z => by simp
    rw [hc]
    refine Eq.trans ?_ (sum_product (univ : Finset (Fin κ)) _
      fun p : Fin κ × (Fin (n + 1) → Fin κ) => alcoveTerm κ fun i => ((p.2 i : ℕ) : ℤ))
    refine sum_nbij' (fun r => (r k, fun i => r i - r k)) (fun p i => p.2 i + p.1) ?_ ?_ ?_ ?_ ?_
    · intro r _
      simp
    · intro p _
      simp
    · intro r _
      funext i
      simp
    · intro p hp
      obtain ⟨-, hp⟩ := mem_product.1 hp
      simp only [mem_filter] at hp
      exact Prod.ext (by simp [hp.2]) (funext fun i => by simp [hp.2])
    · intro r _
      rfl
  · intro x σ
    exact congrArg₂ (· * ·) (weightPhase_comp κ (fun i => ((x i : ℕ) : ℤ)) σ)
      (weylNormSq_comp κ (fun i => ((x i : ℕ) : ℤ)) σ)
  · intro r hr
    obtain ⟨a, b, hab, hne⟩ : ∃ a b, r a = r b ∧ a ≠ b := by
      simpa [Function.Injective] using hr
    rw [alcoveTerm, weylNormSq_eq_zero (NeZero.pos κ) hne (by simp [hab]), mul_zero]

/-- **The Gauss sum over the alcove of type A.** -/
theorem sum_alcove_phase_mul_normSq [NeZero κ] :
    ∑ x ∈ alcovePoints n κ, alcoveTerm κ (fun i => ((x i : ℕ) : ℤ)) =
      ((√((n + 1 : ℕ) : ℝ) * √(κ : ℝ) ^ n * pairSines κ (rhoPoint (n + 1)) : ℝ) : ℂ) *
        cexp (Real.pi * I * ((n : ℂ) / 4 + ((n : ℂ) + 1) * n / 4 -
          ((n : ℂ) + 1) * (((n : ℂ) + 1) ^ 2 - 1) / (6 * κ))) := by
  have hκ : 0 < κ := NeZero.pos κ
  have h := sum_box_phase_mul_normSq (N := n + 1) n.succ_pos hκ
  have hb := sum_box_eq_sum_alcove (n := n) (κ := κ)
  simp only [alcoveTerm] at hb ⊢
  rw [h] at hb
  have hne : ((n + 1 : ℕ) : ℂ) ^ n * κ * ((n + 1).factorial : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 n.succ_ne_zero))
      (Nat.cast_ne_zero.2 hκ.ne')) (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
  refine mul_left_cancel₀ hne (hb.symm.trans ?_)
  have hsqN : ((√((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * (√((n + 1 : ℕ) : ℝ) : ℝ) = ((n + 1 : ℕ) : ℂ) := by
    rw [← ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), ofReal_natCast]
  have hN0 : ((√((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ≠ 0 := fun h => by
    rw [h, mul_zero] at hsqN
    exact Nat.cast_ne_zero.2 n.succ_ne_zero hsqN.symm
  have hk0 : ((√(κ : ℝ) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 hκ))
  rw [shiftedSum_eq hκ, shiftedSum_eq (Nat.mul_pos n.succ_pos hκ), Nat.cast_mul (n + 1) κ,
    Real.sqrt_mul (Nat.cast_nonneg _), mul_pow, mul_pow, ← exp_nat_mul]
  rw [show Real.pi * I * ((n : ℂ) / 4 + ((n : ℂ) + 1) * n / 4 -
          ((n : ℂ) + 1) * (((n : ℂ) + 1) ^ 2 - 1) / (6 * κ)) =
      Real.pi * I * (((n + 1 : ℕ) : ℂ) * (((n + 1 : ℕ) : ℂ) - 1) / 4 -
          (n + 1 : ℕ) * (((n + 1 : ℕ) : ℂ) ^ 2 - 1) / (6 * κ)) +
        (((n + 1 : ℕ) : ℂ) * (Real.pi * I / 4) - Real.pi * I / 4) by push_cast; ring,
    exp_add, exp_sub, pow_succ ((√(κ : ℝ) : ℝ) : ℂ), pow_succ ((n + 1 : ℕ) : ℂ)]
  push_cast at hsqN hN0 ⊢
  field_simp
  linear_combination (-((κ : ℂ) * ((n + 1).factorial : ℂ) *
    (pairSines κ (rhoPoint (n + 1)) : ℂ))) * hsqN

end FarTopology.ConformalBlocks.Skein

end
