/-
Determinants of sines: the Pieri identity, the closed product form, and the sum of squares
over all increasing exponent vectors at the roots of unity of order `4 N + 2`.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Sine determinants

For angles `θ` and exponents `c`, `sineDet θ c` is the determinant of the matrix
`sin (θ a * c b)`. These determinants give the dimensions in the categories of symplectic type
at equal rank and level.

* `TensorCat.SymplecticLevel.sum_sineDet_shift`: raising or lowering one exponent, summed over
  all exponents, multiplies the determinant by the sum of the `2 cos (θ a)`.
* `TensorCat.SymplecticLevel.sineDet_succ_eq_prod`: the product form for angles `a + 1`.
* `TensorCat.SymplecticLevel.sum_sineDet_sq`: the squares over the increasing exponent vectors
  between `1` and `2 N` sum to `((2 N + 1) / 2) ^ N`.
-/

namespace TensorCat.SymplecticLevel

open Real Matrix Finset
open scoped Real

variable {N : ℕ}

/-- The determinant of the sines of the products of angles and exponents. -/
noncomputable def sineDet (θ : Fin N → ℝ) (c : Fin N → ℝ) : ℝ :=
  (Matrix.of fun a b => sin (θ a * c b)).det

/-- The matrix of `sineDet` after one exponent is changed. -/
theorem sineDet_update (θ c : Fin N → ℝ) (b : Fin N) (t : ℝ) :
    sineDet θ (Function.update c b t) =
      ((Matrix.of fun a b => sin (θ a * c b)).updateCol b fun a => sin (θ a * t)).det := by
  unfold sineDet
  congr 1
  ext a b'
  rcases eq_or_ne b' b with rfl | h <;> simp [*]

/-- Two equal exponents make the determinant vanish. -/
theorem sineDet_eq_zero_of_eq {θ c : Fin N → ℝ} {i j : Fin N} (hij : i ≠ j) (h : c i = c j) :
    sineDet θ c = 0 :=
  Matrix.det_zero_of_column_eq hij fun a => by simp [h]

/-- An exponent killing every sine makes the determinant vanish. -/
theorem sineDet_eq_zero_of_sin_eq_zero {θ c : Fin N → ℝ} {i : Fin N}
    (h : ∀ a, sin (θ a * c i) = 0) : sineDet θ c = 0 :=
  Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h a]

/-- A sum of determinants with one column replaced by its weighted self is the determinant
times the sum of the weights. -/
theorem sum_det_updateCol_weighted {R : Type*} [CommRing R] {n : Type*} [Fintype n]
    [DecidableEq n] (M : Matrix n n R) (w : n → R) :
    ∑ b, (M.updateCol b fun a => w a * M a b).det = (∑ a, w a) * M.det := by
  have h : ∀ b, (M.updateCol b fun a => w a * M a b).det =
      ∑ a, w a * (M a b * M.adjugate b a) := by
    intro b
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp only [h]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum, ← Matrix.mul_apply, Matrix.mul_adjugate]
  simp

/-- **Pieri identity.** Raising and lowering one exponent, summed over the exponents, multiplies
the determinant by the sum of `2 cos (θ a)`. -/
theorem sum_sineDet_shift (θ c : Fin N → ℝ) :
    ∑ b, (sineDet θ (Function.update c b (c b + 1)) + sineDet θ (Function.update c b (c b - 1))) =
      (∑ a, 2 * cos (θ a)) * sineDet θ c := by
  rw [sineDet, ← sum_det_updateCol_weighted (Matrix.of fun a b => sin (θ a * c b))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sineDet_update, sineDet_update, ← Matrix.det_updateCol_add]
  congr 2
  ext a
  simp only [Pi.add_apply, Matrix.of_apply, mul_add, mul_sub, mul_one, sin_add, sin_sub]
  ring

/-- The product form of the determinant of the sines of the multiples `a + 1` of angles. -/
theorem sineDet_succ_eq_prod (x : Fin N → ℝ) :
    (Matrix.of fun a b : Fin N => sin ((((a : ℕ) : ℝ) + 1) * x b)).det =
      (∏ b, sin (x b)) * ∏ i, ∏ j ∈ Ioi i, (2 * cos (x j) - 2 * cos (x i)) := by
  classical
  have hS : ∀ n : ℕ, (Polynomial.Chebyshev.S ℝ n).natDegree = n ∧
      (Polynomial.Chebyshev.S ℝ n).Monic := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => simp
    | one => simp [Polynomial.monic_X]
    | more k hk hk' =>
      have h : Polynomial.Chebyshev.S ℝ ((k + 2 : ℕ) : ℤ) =
          Polynomial.X * Polynomial.Chebyshev.S ℝ ((k + 1 : ℕ) : ℤ) -
            Polynomial.Chebyshev.S ℝ (k : ℤ) := by
        push_cast
        exact Polynomial.Chebyshev.S_add_two ℝ _
      have h1 : (Polynomial.X * Polynomial.Chebyshev.S ℝ ((k + 1 : ℕ) : ℤ)).natDegree = k + 2 := by
        rw [Polynomial.natDegree_X_mul hk'.2.ne_zero, hk'.1]
      have hlt : (Polynomial.Chebyshev.S ℝ (k : ℤ)).natDegree <
          (Polynomial.X * Polynomial.Chebyshev.S ℝ ((k + 1 : ℕ) : ℤ)).natDegree := by
        rw [h1, hk.1]
        omega
      refine ⟨?_, ?_⟩
      · rw [h, Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, h1]
      · rw [h]
        exact (Polynomial.monic_X.mul hk'.2).sub_of_left
          (Polynomial.degree_lt_degree hlt)
  have key := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde (fun i => 2 * cos (x i))
    (fun a : Fin N => Polynomial.Chebyshev.S ℝ (a : ℕ)) (fun a => (hS a).1) fun a => (hS a).2
  rw [Matrix.det_vandermonde] at key
  rw [key, ← Matrix.det_mul_column, ← Matrix.det_transpose]
  congr 1
  ext b a
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  rw [mul_comm (sin (x b)), Polynomial.Chebyshev.S_two_mul_real_cos]
  push_cast
  rfl

/-- The sum of the squares of all maximal minors, taken over all choices of columns, is `N!`
times the determinant of the product with the transpose. -/
theorem sum_det_submatrix_sq {R : Type*} [CommRing R] {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix (Fin N) m R) :
    ∑ f : Fin N → m, (A.submatrix id f).det ^ 2 = (N.factorial : R) * (A * Aᵀ).det := by
  classical
  have h1 : (A * Aᵀ).det = ∑ f : Fin N → m, (∏ a, A a (f a)) * (A.submatrix id f).det := by
    calc (A * Aᵀ).det = ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : R) *
          ∏ a, ∑ j, A (σ a) j * A a j := by
          simp [Matrix.det_apply', Matrix.mul_apply]
      _ = ∑ σ : Equiv.Perm (Fin N), ∑ f : Fin N → m,
          (∏ a, A a (f a)) * ((Equiv.Perm.sign σ : R) * ∏ a, A (σ a) (f a)) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Fintype.prod_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.prod_mul_distrib]
          ring
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun f _ => ?_
          simp [Matrix.det_apply', Finset.mul_sum]
  calc ∑ f : Fin N → m, (A.submatrix id f).det ^ 2
      = ∑ f : Fin N → m, ∑ τ : Equiv.Perm (Fin N),
          (Equiv.Perm.sign τ : R) * (∏ a, A (τ a) (f a)) * (A.submatrix id f).det := by
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [← Finset.sum_mul, sq]
        congr 1
        simp [Matrix.det_apply']
    _ = ∑ _τ : Equiv.Perm (Fin N), (A * Aᵀ).det := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [h1]
        refine Fintype.sum_equiv (τ.arrowCongr (Equiv.refl m)) _ _ fun f => ?_
        have hdet : (A.submatrix id fun a => f (τ.symm a)).det =
            (Equiv.Perm.sign τ : R) * (A.submatrix id f).det := by
          rw [show (A.submatrix id fun a => f (τ.symm a)) =
              (A.submatrix id f).submatrix id τ.symm from rfl, Matrix.det_permute']
          simp
        have hprod : ∏ a, A a (f (τ.symm a)) = ∏ a, A (τ a) (f a) :=
          (Fintype.prod_equiv τ _ _ fun a => by simp).symm
        change _ = (∏ a, A a (f (τ.symm a))) * (A.submatrix id fun a => f (τ.symm a)).det
        rw [hprod, hdet]
        ring
    _ = _ := by simp [Fintype.card_perm, nsmul_eq_mul]

/-- The sum of the squares over strictly increasing choices of columns is the determinant of
the product with the transpose. -/
theorem sum_det_submatrix_sq_mono {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {m : Type*}
    [Fintype m] [LinearOrder m] (A : Matrix (Fin N) m R) :
    ∑ e : Fin N ↪o m, (A.submatrix id e).det ^ 2 = (A * Aᵀ).det := by
  classical
  have hN : (N.factorial : R) ≠ 0 := Nat.cast_ne_zero.2 N.factorial_ne_zero
  apply mul_left_cancel₀ hN
  rw [← sum_det_submatrix_sq]
  have hinj : Function.Injective fun p : (Fin N ↪o m) × Equiv.Perm (Fin N) => ⇑p.1 ∘ p.2 := by
    rintro ⟨e, σ⟩ ⟨e', σ'⟩ h
    have hr : Set.range e = Set.range e' := by
      simpa [Set.range_comp] using congrArg Set.range h
    have he : e = e' := OrderEmbedding.range_inj.1 hr
    subst he
    refine Prod.ext rfl (Equiv.ext fun a => e.injective (congrFun h a))
  have hzero : ∀ f : Fin N → m, f ∉ Set.range (fun p : (Fin N ↪o m) × Equiv.Perm (Fin N) =>
      ⇑p.1 ∘ p.2) → (A.submatrix id f).det ^ 2 = 0 := by
    intro f hf
    by_cases hfi : Function.Injective f
    · refine absurd ⟨(OrderEmbedding.ofStrictMono (f ∘ Tuple.sort f) ?_,
        (Tuple.sort f).symm), ?_⟩ hf
      · exact (Tuple.monotone_sort f).strictMono_of_injective
          (hfi.comp (Tuple.sort f).injective)
      · funext a
        simp
    · simp only [Function.Injective, not_forall] at hfi
      obtain ⟨a, b, hab, hne⟩ := hfi
      rw [Matrix.det_zero_of_column_eq hne fun i => by simp [hab]]
      simp
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image
      fun p : (Fin N ↪o m) × Equiv.Perm (Fin N) => ⇑p.1 ∘ p.2))
    (fun f _ hf => hzero f fun ⟨p, hp⟩ => hf (Finset.mem_image.2 ⟨p, Finset.mem_univ _, hp⟩)),
    Finset.sum_image fun p _ p' _ h => hinj h, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have : ∀ σ : Equiv.Perm (Fin N), (A.submatrix id (⇑e ∘ σ)).det ^ 2 =
      (A.submatrix id e).det ^ 2 := fun σ => by
    rw [show A.submatrix id (⇑e ∘ σ) = (A.submatrix id e).submatrix id σ from rfl,
      Matrix.det_permute', mul_pow]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  simp [this, Fintype.card_perm]

/-- The cosine sums over a period at the angles `π k / l`. -/
theorem sum_cos_pi_div {l : ℕ} {k : ℤ} (hk : k ≠ 0) (hk' : |k| < 2 * l) :
    ∑ j ∈ range l, cos (π * k / l * j) = (1 - (-1 : ℝ) ^ k) / 2 := by
  have hl : (0 : ℝ) < l := by
    have := abs_nonneg k
    exact_mod_cast (show (0 : ℤ) < l by omega)
  have hs : sin (π * k / l / 2) ≠ 0 := by
    intro h
    obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 h
    have hnk : (k : ℝ) = ((2 * l * n : ℤ) : ℝ) := by
      push_cast
      field_simp at hn
      linarith
    have hnk' : k = 2 * l * n := by exact_mod_cast hnk
    rcases eq_or_ne n 0 with rfl | hn0
    · simp at hnk'
      exact hk hnk'
    · rw [hnk', abs_mul] at hk'
      have := Int.one_le_abs hn0
      rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 * l)] at hk'
      nlinarith
  have h := sin_mul_sum_cos l (π * k / l) 0
  simp only [add_zero] at h
  have key : sin (l * (π * k / l) / 2) * cos ((l - 1) * (π * k / l) / 2) =
      sin (π * k / l / 2) * ((1 - (-1 : ℝ) ^ k) / 2) := by
    have e : sin (l * (π * k / l) / 2) * cos ((l - 1) * (π * k / l) / 2) =
        (sin (k * π - π * k / l / 2) + sin (π * k / l / 2)) / 2 := by
      rw [sin_add_sin]
      have e1 : (k * π - π * k / l / 2 + π * k / l / 2) / 2 = l * (π * k / l) / 2 := by
        field_simp
        ring
      have e2 : (k * π - π * k / l / 2 - π * k / l / 2) / 2 = (l - 1) * (π * k / l) / 2 := by
        field_simp
        ring
      rw [e1, e2]
      ring
    rw [e, sin_int_mul_pi_sub]
    ring
  exact mul_left_cancel₀ hs (h.trans key)

/-- The angles `π k (a + 1) / (2 N + 1)`. -/
noncomputable def levelAngle (N : ℕ) (k : ℝ) (a : Fin N) : ℝ :=
  π * k * ((a : ℕ) + 1) / (2 * N + 1)

/-- The sines at the angles `π (a + 1) / (2 N + 1)` form orthogonal rows. -/
theorem sum_sin_levelAngle_mul (a a' : Fin N) :
    ∑ j : Fin (2 * N), sin (levelAngle N 1 a * ((j : ℕ) + 1)) *
      sin (levelAngle N 1 a' * ((j : ℕ) + 1)) = if a = a' then (2 * (N : ℝ) + 1) / 2 else 0 := by
  set u : ℤ := ((a : ℕ) : ℤ) - (a' : ℕ) with hu
  set v : ℤ := ((a : ℕ) : ℤ) + (a' : ℕ) + 2 with hv
  have hsum : ∑ j : Fin (2 * N), sin (levelAngle N 1 a * ((j : ℕ) + 1)) *
      sin (levelAngle N 1 a' * ((j : ℕ) + 1)) =
      ((∑ j ∈ range (2 * N + 1), cos (π * u / ((2 * N + 1 : ℕ) : ℝ) * j)) -
        ∑ j ∈ range (2 * N + 1), cos (π * v / ((2 * N + 1 : ℕ) : ℝ) * j)) / 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, sub_self, add_zero, Finset.sum_div]
    rw [← Fin.sum_univ_eq_sum_range (fun x => (cos (π * (u : ℝ) / ((2 * N + 1 : ℕ) : ℝ) *
      ((x + 1 : ℕ) : ℝ)) - cos (π * (v : ℝ) / ((2 * N + 1 : ℕ) : ℝ) * ((x + 1 : ℕ) : ℝ))) / 2)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cos_sub_cos]
    have e1 : (π * (u : ℝ) / ((2 * N + 1 : ℕ) : ℝ) * ((j : ℕ) + 1 : ℕ) +
        π * (v : ℝ) / ((2 * N + 1 : ℕ) : ℝ) * ((j : ℕ) + 1 : ℕ)) / 2 =
          levelAngle N 1 a * ((j : ℕ) + 1) := by
      simp only [levelAngle, hu, hv]
      push_cast
      ring
    have e2 : (π * (u : ℝ) / ((2 * N + 1 : ℕ) : ℝ) * ((j : ℕ) + 1 : ℕ) -
        π * (v : ℝ) / ((2 * N + 1 : ℕ) : ℝ) * ((j : ℕ) + 1 : ℕ)) / 2 =
          -(levelAngle N 1 a' * ((j : ℕ) + 1)) := by
      simp only [levelAngle, hu, hv]
      push_cast
      ring
    rw [e1, e2, sin_neg]
    ring
  rw [hsum]
  have ha := a.isLt
  have ha' := a'.isLt
  have hvb : |v| < 2 * ((2 * N + 1 : ℕ) : ℤ) := by
    rw [abs_lt]
    push_cast
    omega
  rw [sum_cos_pi_div (l := 2 * N + 1) (k := v) (by omega) hvb]
  split_ifs with h
  · subst h
    have : Even v := ⟨(a : ℕ) + 1, by omega⟩
    rw [this.neg_one_zpow]
    simp [hu]
  · have hub : |u| < 2 * ((2 * N + 1 : ℕ) : ℤ) := by
      rw [abs_lt]
      push_cast
      omega
    have hu0 : u ≠ 0 := fun h0 => h (Fin.ext (by omega))
    rw [sum_cos_pi_div (l := 2 * N + 1) (k := u) hu0 hub]
    have : (-1 : ℝ) ^ v = (-1 : ℝ) ^ u := by
      rw [show v = u + 2 * ((a' : ℕ) + 1) by omega, zpow_add₀ (by norm_num), zpow_mul]
      norm_num
    rw [this]
    ring

/-- **Sum of squares.** Over the increasing exponent vectors between `1` and `2 N` the squares
of the sine determinants sum to `((2 N + 1) / 2) ^ N`. -/
theorem sum_sineDet_sq (N : ℕ) :
    ∑ e : Fin N ↪o Fin (2 * N), sineDet (levelAngle N 1) (fun b => ((e b : ℕ) : ℝ) + 1) ^ 2 =
      ((2 * (N : ℝ) + 1) / 2) ^ N := by
  let A : Matrix (Fin N) (Fin (2 * N)) ℝ :=
    Matrix.of fun a j => sin (levelAngle N 1 a * (((j : ℕ) : ℝ) + 1))
  have h : A * Aᵀ = Matrix.diagonal fun _ => (2 * (N : ℝ) + 1) / 2 := by
    ext a a'
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    exact sum_sin_levelAngle_mul a a'
  have key := sum_det_submatrix_sq_mono A
  rw [h, Matrix.det_diagonal, Finset.prod_const, Finset.card_fin] at key
  exact key

end TensorCat.SymplecticLevel
