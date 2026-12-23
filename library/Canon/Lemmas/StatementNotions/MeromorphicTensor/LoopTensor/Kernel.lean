/-
Currents that are multiplied by series with other recurrences.
-/
import Canon.Lemmas.QuantumGroup.GTL.Spectrum

/-!
# Dressed currents

Let `p` and `r` be coprime polynomials.  On the double sequences with the recurrence `p` in the
first variable and `r` in the second the difference of the two shifts has an inverse, which is a
finite combination of shifts.  With it a series with the recurrence `p` acts on a current with the
recurrence `r`: where both are expansions of rational functions, the dressed current is the part of
their product with the poles of the current.

## Main definitions

* `StatementNotions.MeromorphicTensor.ShiftKernel p r`: the inverses.
* `StatementNotions.MeromorphicTensor.ShiftKernel.dressed`: the dressed currents.
* `StatementNotions.MeromorphicTensor.Exchanges`: the quadratic relation of two currents.
* `StatementNotions.MeromorphicTensor.seriesMul`: the product of two one-sided series.

## Main results

* `StatementNotions.MeromorphicTensor.exists_shiftKernel`
* `StatementNotions.MeromorphicTensor.ShiftKernel.exchanges_dressed`
* `StatementNotions.MeromorphicTensor.ShiftKernel.dressed_add_dressed`
* `StatementNotions.MeromorphicTensor.commutator_of_exchanges`
-/

noncomputable section

open Polynomial QuantumGroup.GTL Finset LinearRecurrence

namespace StatementNotions.MeromorphicTensor

/-- A finite combination of shifts in two variables which inverts the difference of the two unit
shifts on the double sequences annihilated by `p` in the first variable and by `r` in the second. -/
structure ShiftKernel (p r : ℂ[X]) where
  /-- The index set of the combination. -/
  ι : Type
  /-- It is finite. -/
  [fintype : Fintype ι]
  /-- The coefficients. -/
  coeff : ι → ℂ
  /-- The shifts of the first variable. -/
  fst : ι → ℕ
  /-- The shifts of the second variable. -/
  snd : ι → ℕ
  /-- The combination inverts the difference of the shifts. -/
  sum_sub_sum : ∀ b : ℤ → ℤ → ℂ, (∀ m n, IsGeneratingPoly p fun i : ℕ => b (m + i) n) →
    (∀ m n, IsGeneratingPoly r fun j : ℕ => b m (n + j)) → ∀ m n,
    ∑ t, coeff t * b (m + fst t) (n + 1 + snd t) - ∑ t, coeff t * b (m + 1 + fst t) (n + snd t) =
      b m n

instance {p r : ℂ[X]} (K : ShiftKernel p r) : Fintype K.ι :=
  K.fintype

/-- A sequence on a polynomial, as a sum over the coefficients. -/
theorem evalSeq_eq_sum_fin {M : Type*} [AddCommGroup M] [Module ℂ M] (c : ℕ → M) (f : ℂ[X]) :
    evalSeq c f = ∑ i : Fin (f.natDegree + 1), f.coeff i • c i := by
  conv_lhs => rw [f.as_sum_range]
  simp only [map_sum, ← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, evalSeq_X_pow,
    Finset.sum_range]

/-- Coprime polynomials have such a kernel. -/
theorem exists_shiftKernel {p r : ℂ[X]} (h : IsCoprime p r) : Nonempty (ShiftKernel p r) := by
  obtain ⟨u, v, huv⟩ := h
  refine ⟨{
    ι := Fin (v.natDegree + 1) × Σ k : Fin (r.natDegree + 1), Fin k
    coeff := fun t => -(v.coeff t.1 * r.coeff t.2.1)
    fst := fun t => t.1 + (t.2.1 - 1 - t.2.2)
    snd := fun t => t.2.2
    sum_sub_sum := fun b hp hr m n => ?_ }⟩
  rw [← sum_sub_distrib, Fintype.sum_prod_type]
  simp only [Fintype.sum_sigma]
  have hstep : ∀ (i : Fin (v.natDegree + 1)) (k : Fin (r.natDegree + 1)),
      ∑ a : Fin k, (-(v.coeff i * r.coeff k) * b (m + (i + (k - 1 - a) : ℕ)) (n + 1 + (a : ℕ)) -
        -(v.coeff i * r.coeff k) * b (m + 1 + (i + (k - 1 - a) : ℕ)) (n + (a : ℕ))) =
      v.coeff i * (r.coeff k * b (m + (i + k : ℕ)) n) -
        v.coeff i * (r.coeff k * b (m + i) (n + k)) := by
    intro i k
    set f : ℕ → ℂ := fun a => v.coeff i * (r.coeff k * b (m + (i + (k - a) : ℕ)) (n + a))
    rw [show v.coeff i * (r.coeff k * b (m + (i + k : ℕ)) n) -
      v.coeff i * (r.coeff k * b (m + i) (n + k)) = f 0 - f k by simp [f], ← sum_range_sub',
      Finset.sum_range]
    refine sum_congr rfl fun a _ => ?_
    simp only [f]
    rw [show m + 1 + ((i + (k - 1 - a) : ℕ) : ℤ) = m + ((i + (k - a) : ℕ) : ℤ) by omega,
      show (k : ℕ) - 1 - a = k - (a + 1) by omega,
      show n + 1 + ((a : ℕ) : ℤ) = n + ((a + 1 : ℕ) : ℤ) by push_cast; ring]
    ring
  have hr' : ∀ m, ∑ k : Fin (r.natDegree + 1), r.coeff k * b m (n + k) = 0 := fun m => by
    have := isGeneratingPoly_iff.1 (hr m n) 1
    rwa [one_mul, evalSeq_eq_sum_fin] at this
  have hv : evalSeq (fun i : ℕ => b (m + i) n) (v * r) = ∑ i : Fin (v.natDegree + 1),
      v.coeff i * ∑ k : Fin (r.natDegree + 1), r.coeff k * b (m + (i + k : ℕ)) n := by
    conv_lhs => rw [v.as_sum_range, r.as_sum_range, sum_mul_sum]
    simp only [mul_sum, map_sum, ← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, smul_mul_smul_comm,
      ← pow_add, map_smul, evalSeq_X_pow, Finset.sum_range, smul_eq_mul, mul_assoc]
  simp only [hstep, sum_sub_distrib, ← mul_sum, hr', mul_zero, sub_zero]
  rw [← hv, ← add_sub_cancel_left (u * p) (v * r), huv, map_sub, isGeneratingPoly_iff.1 (hp m n),
    ← pow_zero X, evalSeq_X_pow]
  simp

namespace ShiftKernel

variable {p r : ℂ[X]} (K : ShiftKernel p r) {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- The combination of the shifts of a double sequence. -/
def sum (b : ℤ → ℤ → M) (m n : ℤ) : M :=
  ∑ t, K.coeff t • b (m + K.fst t) (n + K.snd t)

/-- The combination inverts the difference of the shifts on sequences of vectors. -/
theorem sum_sub {b : ℤ → ℤ → M} (hp : ∀ m n, IsGeneratingPoly p fun i : ℕ => b (m + i) n)
    (hr : ∀ m n, IsGeneratingPoly r fun j : ℕ => b m (n + j)) (m n : ℤ) :
    K.sum b m (n + 1) - K.sum b (m + 1) n = b m n := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro f
  have := K.sum_sub_sum (fun m n => f (b m n)) (fun m n => isGeneratingPoly_map (hp m n) f)
    (fun m n => isGeneratingPoly_map (hr m n) f) m n
  simpa [sum, sub_eq_zero] using this

/-- The values of the combination at two points of an antidiagonal. -/
theorem sum_add_natCast {b : ℤ → ℤ → M} (hp : ∀ m n, IsGeneratingPoly p fun i : ℕ => b (m + i) n)
    (hr : ∀ m n, IsGeneratingPoly r fun j : ℕ => b m (n + j)) (N : ℕ) (m n : ℤ) :
    K.sum b m (n + N) = K.sum b (m + N) n + ∑ j ∈ range N, b (m + N - 1 - j) (n + j) := by
  induction N generalizing m n with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ', show n + ((N + 1 : ℕ) : ℤ) = n + 1 + N by push_cast; ring, ih m (n + 1),
      ← sub_add_cancel (K.sum b (m + N) (n + 1)) (K.sum b (m + N + 1) n), K.sum_sub hp hr,
      show m + ((N + 1 : ℕ) : ℤ) = m + N + 1 by push_cast; ring, add_comm (b _ _), add_assoc,
      add_comm (b _ _)]
    congr 2
    · refine sum_congr rfl fun j _ => ?_
      congr 1 <;> push_cast <;> ring
    · congr 1 <;> simp

/-- The same combination with the two variables exchanged. -/
def swap : ShiftKernel r p where
  ι := K.ι
  coeff t := -K.coeff t
  fst := K.snd
  snd := K.fst
  sum_sub_sum b hr hp m n := by
    rw [← K.sum_sub_sum (fun m n => b n m) (fun m n => hp n m) (fun m n => hr n m) n m]
    simp only [neg_mul, sum_neg_distrib]
    ring

/-- The value of the exchanged combination. -/
theorem swap_sum (b : ℤ → ℤ → M) (m n : ℤ) :
    K.swap.sum b m n = -K.sum (fun i j => b j i) n m := by
  simp only [sum, ← sum_neg_distrib, ← neg_smul]
  rfl

end ShiftKernel

/-- Two families exchange with the factor `a`, as two currents of a quantum loop algebra do. -/
def Exchanges {A : Type*} [Ring A] [Algebra ℂ A] (a : ℂ) (c d : ℤ → A) : Prop :=
  ∀ n l, c (n + 1) * d l - a • (d l * c (n + 1)) = a • (c n * d (l + 1)) - d (l + 1) * c n

variable {A : Type*} [Ring A] [Algebra ℂ A] {a : ℂ} {c d : ℤ → A}

/-- Exchanging is symmetric. -/
theorem Exchanges.symm (h : Exchanges a c d) : Exchanges a d c := fun n l => by
  linear_combination (norm := abel) h l n

/-- A sum of families. -/
theorem Exchanges.add {c' : ℤ → A} (h : Exchanges a c d) (h' : Exchanges a c' d) :
    Exchanges a (fun n => c n + c' n) d := fun n l => by
  simp only [add_mul, mul_add, smul_add]
  linear_combination (norm := abel) h n l + h' n l

/-- The product of two series in `z⁻¹` for `u = 1`, in `z` for `u = -1`. -/
def seriesMul (u : ℤˣ) (φ θ : ℤ → A) (n : ℤ) : A :=
  ∑ j ∈ range (n.natAbs + 1), φ ((u : ℤ) * j) * θ (n - (u : ℤ) * j)

namespace ShiftKernel

variable {p r : ℂ[X]} (K : ShiftKernel p r)

/-- The values of the series `φ` on the current `y`: `δ` is the difference of the expansions of the
series at `∞` and at `0`. -/
def dressed (φ δ y : ℤ → A) (l : ℤ) : A :=
  φ 0 * y l + K.sum (fun m n => δ m * y n) 1 l

/-- **The dressed current exchanges with a current as its series does**, if that commutes with the
current that is dressed. -/
theorem exchanges_dressed {φ δ x y : ℤ → A} (hxy : ∀ k l, Commute (x k) (y l))
    (h0 : φ (-1) = 0) (h1 : δ 1 = φ 1) (hφ : Exchanges a φ x) (hδ : Exchanges a δ x)
    (hp : ∀ m, IsGeneratingPoly p fun i : ℕ => δ (m + i))
    (hr : ∀ n, IsGeneratingPoly r fun j : ℕ => y (n + j)) :
    Exchanges a (K.dressed φ δ y) x := fun n l => by
  have he : K.sum (fun m n => δ m * y n) 1 (n + 1) =
      δ 1 * y n + K.sum (fun m n => δ m * y n) 2 n := by
    rw [← sub_eq_iff_eq_add]
    exact K.sum_sub (b := fun m n => δ m * y n)
      (fun m n => isGeneratingPoly_map (hp m) (LinearMap.mulRight ℂ (y n)))
      (fun m n => isGeneratingPoly_map (hr n) (LinearMap.mulLeft ℂ (δ m))) 1 n
  have key : K.sum (fun m n => δ m * y n) 2 n * x l - a • (x l * K.sum (fun m n => δ m * y n) 2 n) =
      a • (K.sum (fun m n => δ m * y n) 1 n * x (l + 1)) -
        x (l + 1) * K.sum (fun m n => δ m * y n) 1 n := by
    simp only [sum, sum_mul, mul_sum, smul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    have h := congrArg (· * y (n + K.snd t)) (hδ (1 + K.fst t) l)
    simp only [sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, (hxy _ _).eq] at h ⊢
    rw [show (2 : ℤ) + K.fst t = 1 + K.fst t + 1 by ring]
    linear_combination (norm := module) K.coeff t • h
  have e0 := congrArg (· * y (n + 1)) (hφ (-1) l)
  have e1 := congrArg (· * y n) (hφ 0 l)
  simp only [neg_add_cancel, zero_add, h0, zero_mul, mul_zero, smul_zero, sub_zero, sub_mul,
    smul_mul_assoc, mul_assoc, (hxy _ _).eq] at e0 e1
  simp only [dressed, he, h1, add_mul, mul_add, smul_add, mul_assoc]
  linear_combination (norm := module) key + e0 + e1

/-- The coefficients of the dressed current. -/
def mode (φ δ : ℤ → A) : Option K.ι → A
  | none => φ 0
  | some t => K.coeff t • δ (1 + K.fst t)

/-- The shifts of the dressed current. -/
def shift : Option K.ι → ℕ
  | none => 0
  | some t => K.snd t

/-- The dressed current as a finite combination of the shifts of the current. -/
theorem dressed_eq_sum (φ δ y : ℤ → A) (l : ℤ) :
    K.dressed φ δ y l = ∑ t, K.mode φ δ t * y (l + K.shift t) := by
  simp [dressed, sum, Fintype.sum_option, mode, shift]

/-- An element commuting with the coefficients. -/
theorem commute_mode {φ δ : ℤ → A} {z : A} (h0 : Commute (φ 0) z) (h : ∀ m, Commute (δ m) z)
    (t : Option K.ι) : Commute (K.mode φ δ t) z := by
  cases t with
  | none => exact h0
  | some t => exact (h _).smul_left _

/-- The dressed current satisfies the recurrences of the current. -/
theorem isGeneratingPoly_dressed {φ δ y : ℤ → A} {g : ℂ[X]}
    (h : ∀ n, IsGeneratingPoly g fun j : ℕ => y (n + j)) (n : ℤ) :
    IsGeneratingPoly g fun j : ℕ => K.dressed φ δ y (n + j) :=
  isGeneratingPoly_iff.2 fun f => by
    simp only [evalSeq_apply, starProd, Polynomial.sum, dressed_eq_sum, smul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun t _ => ?_
    have := isGeneratingPoly_iff.1 (h (n + K.shift t)) f
    simp only [evalSeq_apply, starProd, Polynomial.sum, add_right_comm n (K.shift t : ℤ)] at this
    simp only [← mul_smul_comm, ← mul_sum, this, mul_zero]

/-- An element commuting with the series and the current commutes with the dressed current. -/
theorem commute_dressed {φ δ y : ℤ → A} {z : A} (h0 : Commute (φ 0) z) (h : ∀ m, Commute (δ m) z)
    (hy : ∀ n, Commute (y n) z) (l : ℤ) : Commute (K.dressed φ δ y l) z := by
  rw [dressed_eq_sum]
  exact Commute.sum_left _ _ _ fun t _ => (K.commute_mode h0 h t).mul_left (hy _)

/-- A current that exchanges with `d` still does so when dressed by a series commuting with `d`. -/
theorem exchanges_dressed_left {φ δ y : ℤ → A} (h : Exchanges a y d)
    (h0 : ∀ n, Commute (φ 0) (d n)) (hd : ∀ m n, Commute (δ m) (d n)) :
    Exchanges a (K.dressed φ δ y) d := fun n l => by
  simp only [dressed_eq_sum, sum_mul, mul_sum, smul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  have hc := fun n => K.commute_mode (h0 n) (hd · n) t
  have := congrArg (K.mode φ δ t * ·) (h (n + K.shift t) l)
  simp only [mul_sub, mul_smul_comm, ← mul_assoc, (hc _).eq] at this ⊢
  rwa [show n + 1 + (K.shift t : ℤ) = n + K.shift t + 1 by ring]

/-- Dressing commutes with differences. -/
theorem dressed_sub (φ δ y y' : ℤ → A) (l : ℤ) :
    K.dressed φ δ (fun n => y n - y' n) l = K.dressed φ δ y l - K.dressed φ δ y' l := by
  simp only [dressed_eq_sum, mul_sub, sum_sub_distrib]

/-- Dressing commutes with scalars. -/
theorem dressed_smul (φ δ y : ℤ → A) (z : ℂ) (l : ℤ) :
    K.dressed φ δ (fun n => z • y n) l = z • K.dressed φ δ y l := by
  simp only [dressed_eq_sum, mul_smul_comm, smul_sum]

/-- Dressing commutes with shifts. -/
theorem dressed_shift (φ δ y : ℤ → A) (m l : ℤ) :
    K.dressed φ δ (fun n => y (n + m)) l = K.dressed φ δ y (l + m) := by
  simp only [dressed_eq_sum, add_right_comm l]

/-- Dressing commutes with multiplications from the right. -/
theorem dressed_mul (φ δ y : ℤ → A) (z : A) (l : ℤ) :
    K.dressed φ δ (fun n => y n * z) l = K.dressed φ δ y l * z := by
  simp only [dressed_eq_sum, ← mul_assoc, sum_mul]

/-- Dressing commutes with multiplications by elements commuting with the series. -/
theorem mul_dressed {φ δ : ℤ → A} {z : A} (h0 : Commute (φ 0) z) (h : ∀ m, Commute (δ m) z)
    (y : ℤ → A) (l : ℤ) : K.dressed φ δ (fun n => z * y n) l = z * K.dressed φ δ y l := by
  simp only [dressed_eq_sum, ← mul_assoc, mul_sum, (K.commute_mode h0 h _).eq]

/-- **Two series dress each other to their product.** -/
theorem dressed_add_dressed {φ φ' θ θ' : ℤ → A} (hφ : ∀ n < 0, φ n = 0) (hφ' : ∀ n > 0, φ' n = 0)
    (hθ : ∀ n < 0, θ n = 0) (hθ' : ∀ n > 0, θ' n = 0)
    (hc : ∀ m n, Commute (φ m - φ' m) (θ n - θ' n)) (hc0 : ∀ n, Commute (θ 0) (φ n - φ' n))
    (hp : ∀ m, IsGeneratingPoly p fun i : ℕ => φ (m + i) - φ' (m + i))
    (hr : ∀ n, IsGeneratingPoly r fun j : ℕ => θ (n + j) - θ' (n + j)) (N : ℤ) :
    K.dressed φ (fun n => φ n - φ' n) (fun n => θ n - θ' n) N +
        K.swap.dressed θ (fun n => θ n - θ' n) (fun n => φ n - φ' n) N =
      seriesMul 1 φ θ N - seriesMul (-1) φ' θ' N := by
  set δ := fun n => φ n - φ' n
  set ε := fun n => θ n - θ' n
  set F := K.sum fun m n => δ m * ε n
  have hstep : ∀ (n : ℕ) (m k : ℤ),
      F m (k + n) = F (m + n) k + ∑ j ∈ range n, δ (m + n - 1 - j) * ε (k + j) :=
    K.sum_add_natCast (b := fun m n => δ m * ε n)
      (fun m n => isGeneratingPoly_map (hp m) (LinearMap.mulRight ℂ (ε n)))
      fun m n => isGeneratingPoly_map (hr n) (LinearMap.mulLeft ℂ (δ m))
  have hsum : K.dressed φ δ ε N + K.swap.dressed θ ε δ N =
      φ 0 * ε N + θ 0 * δ N + (F 1 N - F N 1) := by
    have hc' : ∀ m n, ε n * δ m = δ m * ε n := fun m n => (hc m n).eq.symm
    simp only [dressed, swap_sum, hc']
    abel
  have hc0' : ∀ n, θ 0 * δ n = δ n * θ 0 := fun n => (hc0 n).eq
  rw [hsum, hc0']
  rcases lt_or_ge 0 N with hN | hN
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = n + 1 := ⟨(N - 1).toNat, by omega⟩
    have hδ : ∀ j : ℤ, 0 < j → δ j = φ j := fun j hj => by simp [δ, hφ' j hj]
    have hε : ∀ j : ℤ, 0 < j → ε j = θ j := fun j hj => by simp [ε, hθ' j hj]
    have h0 : seriesMul (-1) φ' θ' (n + 1) = 0 := sum_eq_zero fun j _ => by
      rw [hθ' _ (by simp; omega), mul_zero]
    have h1 := hstep n 1 1
    rw [add_comm (1 : ℤ) n, ← sum_range_reflect] at h1
    rw [h0, sub_zero, h1, add_sub_cancel_left, hδ _ hN, hε _ hN, seriesMul,
      show ((n : ℤ) + 1).natAbs = n + 1 by omega, sum_range_succ, sum_range_succ']
    have h2 : ∀ j ∈ range n, δ (n + 1 - 1 - (n - 1 - j : ℕ)) * ε (1 + (n - 1 - j : ℕ)) =
        φ ((1 : ℤˣ) * (j + 1 : ℕ)) * θ (n + 1 - (1 : ℤˣ) * (j + 1 : ℕ)) := fun j hj => by
      rw [mem_range] at hj
      rw [hδ _ (by omega), hε _ (by omega)]
      congr 2 <;> simp <;> omega
    rw [sum_congr rfl h2]
    simp
    abel
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = -n := ⟨(-N).toNat, by omega⟩
    have h1 := hstep (n + 1) (-n) (-n)
    have hA : ∑ j ∈ range (n + 1), φ (-j) * ε (-n + j) = φ 0 * ε (-n) := by
      rw [sum_eq_single_of_mem 0 (by simp) fun j _ hj => by rw [hφ _ (by omega), zero_mul]]
      simp
    have hB : ∑ j ∈ range (n + 1), φ' (-j) * θ (-n + j) = φ' (-n) * θ 0 := by
      rw [sum_eq_single_of_mem n (by simp) fun j hj hj' => by
        rw [hθ _ (by simp at hj; omega), mul_zero]]
      simp
    have hC : seriesMul 1 φ θ (-n) = φ (-n) * θ 0 := by
      rcases n.eq_zero_or_pos with rfl | hn
      · simp [seriesMul]
      · rw [hφ _ (by omega), zero_mul]
        exact sum_eq_zero fun j _ => by rw [hθ _ (by simp; omega), mul_zero]
    have hD : ∑ j ∈ range (n + 1), δ (-n + (n + 1 : ℕ) - 1 - j) * ε (-n + j) =
        φ 0 * ε (-n) - φ' (-n) * θ 0 + seriesMul (-1) φ' θ' (-n) := by
      rw [← hA, ← hB, seriesMul, Int.natAbs_neg, Int.natAbs_natCast, ← sum_sub_distrib,
        ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [show -(n : ℤ) + (n + 1 : ℕ) - 1 - j = -j by push_cast; ring]
      simp only [δ, ε, Units.val_neg, Units.val_one, neg_one_mul, sub_neg_eq_add]
      noncomm_ring
    rw [hD, show -(n : ℤ) + (n + 1 : ℕ) = 1 by push_cast; ring] at h1
    rw [h1, hC]
    simp only [δ, sub_mul]
    abel

end ShiftKernel

/-- **The commutator of two dressed currents** `D = ∑ M y` and `G = ∑ L x` has two recurrences. -/
theorem commutator_of_exchanges {ι κ : Type*} [Fintype ι] [Fintype κ] {M : ι → A} {L : κ → A}
    {d : ι → ℕ} {e : κ → ℕ} {x y D G : ℤ → A} (ha : a ≠ 0)
    (hD : ∀ k, D k = ∑ s, M s * y (k + d s)) (hG : ∀ l, G l = ∑ t, L t * x (l + e t))
    (hM : ∀ s k, Commute (M s) (y k)) (hL : ∀ t l, Commute (L t) (x l))
    (hML : ∀ s t, Commute (M s) (L t)) (hyx : ∀ k l, Commute (y k) (x l))
    (h₁ : Exchanges a⁻¹ D x) (h₂ : Exchanges a G y) (k l : ℤ) :
    D (k + 1) * G l - G l * D (k + 1) = a • (D k * G (l + 1) - G (l + 1) * D k) ∧
      a • (D (k + 1) * G l - G l * D (k + 1)) = D k * G (l + 1) - G (l + 1) * D k := by
  constructor
  · have hR : ∀ k l, ∑ t, L t * D k * x (l + e t) = ∑ s, M s * G l * y (k + d s) := fun k l => by
      simp only [hD, hG, mul_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
      rw [← mul_assoc (L t), ← (hML s t).eq, mul_assoc, (hyx _ _).eq]
      simp only [mul_assoc]
    have e₁ : ∑ t, L t * D (k + 1) * x (l + e t) - a⁻¹ • (G l * D (k + 1)) =
        a⁻¹ • ∑ t, L t * D k * x (l + 1 + e t) - G (l + 1) * D k := by
      simp only [hG, sum_mul, smul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun t _ => ?_
      have := congrArg (L t * ·) (h₁ k (l + e t))
      simp only [mul_sub, mul_smul_comm, ← mul_assoc] at this
      rwa [show l + 1 + (e t : ℤ) = l + e t + 1 by ring]
    have e₂ : ∑ s, M s * G (l + 1) * y (k + d s) - a • (D k * G (l + 1)) =
        a • ∑ s, M s * G l * y (k + 1 + d s) - D (k + 1) * G l := by
      simp only [hD, sum_mul, smul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun s _ => ?_
      have := congrArg (M s * ·) (h₂ l (k + d s))
      simp only [mul_sub, mul_smul_comm, ← mul_assoc] at this
      rwa [show k + 1 + (d s : ℤ) = k + d s + 1 by ring]
    rw [hR, hR] at e₁
    have e₁' := congrArg (a • ·) e₁
    simp only [smul_sub, smul_smul, mul_inv_cancel₀ ha, one_smul] at e₁'
    linear_combination (norm := module) e₁' + e₂
  · have hR : ∀ k l, ∑ t, x (l + e t) * D k * L t = ∑ s, y (k + d s) * G l * M s := fun k l => by
      simp only [hD, hG, mul_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
      rw [(hM s _).eq, (hL t _).eq, ← mul_assoc, ← (hyx _ _).eq, mul_assoc, (hML s t).eq]
      simp only [mul_assoc]
    have hD' : ∀ k, D k = ∑ s, y (k + d s) * M s := fun k => by simp only [hD, (hM _ _).eq]
    have hG' : ∀ l, G l = ∑ t, x (l + e t) * L t := fun l => by simp only [hG, (hL _ _).eq]
    have e₁ : D (k + 1) * G l - a⁻¹ • ∑ t, x (l + e t) * D (k + 1) * L t =
        a⁻¹ • (D k * G (l + 1)) - ∑ t, x (l + 1 + e t) * D k * L t := by
      simp only [hG', mul_sum, smul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun t _ => ?_
      have := congrArg (· * L t) (h₁ k (l + e t))
      simp only [sub_mul, smul_mul_assoc, ← mul_assoc] at this ⊢
      rwa [show l + 1 + (e t : ℤ) = l + e t + 1 by ring]
    have e₂ : G (l + 1) * D k - a • ∑ s, y (k + d s) * G (l + 1) * M s =
        a • (G l * D (k + 1)) - ∑ s, y (k + 1 + d s) * G l * M s := by
      simp only [hD', mul_sum, smul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun s _ => ?_
      have := congrArg (· * M s) (h₂ l (k + d s))
      simp only [sub_mul, smul_mul_assoc, ← mul_assoc] at this ⊢
      rwa [show k + 1 + (d s : ℤ) = k + d s + 1 by ring]
    rw [hR, hR] at e₁
    have e₁' := congrArg (a • ·) e₁
    simp only [smul_sub, smul_smul, mul_inv_cancel₀ ha, one_smul] at e₁'
    linear_combination (norm := module) e₁' + e₂

end StatementNotions.MeromorphicTensor

end
