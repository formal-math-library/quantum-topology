/-
The Gaussian Fourier transform of the cyclic quantum dilogarithm.
-/
import Canon.Lemmas.SpineCalculus.Dilogarithm.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Vandermonde

/-!
# The Gaussian Fourier transform of the cyclic quantum dilogarithm

For a point `(u, v)` of the curve `u ^ N + v ^ N = 1` the sum of `ω (n) ζ ^ (n ^ 2 / 2 + k n)` is,
as a function of `k`, a Gaussian times the inverse of `ω` at the point `(-u / v, 1 / v)`.  The
product over `k` is the determinant of the circulant matrix of the summand, a Vandermonde
determinant.

## Main results

* `SpineCalculus.Dilogarithm.gaussFourier_mul_omega`: the transform is constant after normalisation.
* `SpineCalculus.Dilogarithm.det_omega_fourier`: the determinant of the summand.
-/

noncomputable section

open Finset QuantumHyperbolic Matrix

namespace SpineCalculus.Dilogarithm

variable {N : ℕ} [NeZero N] {u v : ℂ}

/-- The square sum over the residues is killed by `3`. -/
theorem three_mul_squareSum (hN : Odd N) : 3 * squareSum N = 0 := by
  have h1 : ∑ a : ZMod N, a = 0 := by
    have h := Fintype.sum_equiv (Equiv.neg (ZMod N)) (fun a => a) (fun a => -a) fun a => by simp
    rw [sum_neg_distrib] at h
    linear_combination half N * h - (∑ a : ZMod N, a) * half_mul_two hN
  have h := (Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) (fun a => (a + 1) ^ 3)
    (fun a => a ^ 3) fun a => rfl)
  have e : ∀ a : ZMod N, (a + 1) ^ 3 = a ^ 3 + (3 * a ^ 2 + (3 * a + 1)) := fun a => by ring
  simp only [e, sum_add_distrib, ← mul_sum, sum_const, card_univ, ZMod.card, nsmul_one,
    ZMod.natCast_self, add_zero, add_eq_left] at h
  rw [show ∑ x : ZMod N, (3 : ZMod N) * x = 0 by rw [← mul_sum, h1, mul_zero], add_zero] at h
  exact h

/-- The residues as an indexing by `Fin N`. -/
def residueEquiv (N : ℕ) [NeZero N] : Fin N ≃ ZMod N where
  toFun i := ((i : ℕ) : ZMod N)
  invFun a := ⟨a.val, a.val_lt⟩
  left_inv i := Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt i.2])
  right_inv a := ZMod.natCast_zmod_val a

/-- The discrete Fourier matrix with entries `ζ ^ (-ij)`. -/
def fourier (N : ℕ) [NeZero N] : Matrix (ZMod N) (ZMod N) ℂ :=
  of fun i j => chi N (-(i * j))

/-- A sum of `ζ ^ (x b)` is `N` or `0`. -/
theorem sum_chi_mul (b : ZMod N) :
    ∑ x : ZMod N, chi N (x * b) = if b = 0 then (N : ℂ) else 0 := by
  rw [AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar N), ZMod.card]
  split <;> simp

/-- The square of the Fourier determinant. -/
theorem det_fourier_sq (hN : Odd N) :
    (fourier N).det ^ 2 = (-1) ^ (N / 2) * (N : ℂ) ^ N := by
  have h : fourier N * fourier N =
      (N : ℂ) • (1 : Matrix (ZMod N) (ZMod N) ℂ).submatrix (Equiv.neg _) id := by
    ext i k
    simp only [fourier, mul_apply, of_apply, ← AddChar.map_add_eq_mul, Matrix.smul_apply,
      submatrix_apply, id_eq, Equiv.neg_apply, smul_eq_mul, one_apply]
    rw [sum_congr rfl fun j _ => show chi N (-(i * j) + -(j * k)) = chi N (j * (-i - k)) by
      congr 1; ring, sum_chi_mul]
    simp only [sub_eq_zero, mul_ite, mul_one, mul_zero]
  have hfix : Fintype.card (Function.fixedPoints (Equiv.neg (ZMod N))) = 1 := by
    refine Fintype.card_eq_one_iff.2 ⟨⟨0, neg_zero⟩, fun a => Subtype.ext ?_⟩
    have h2 : -(a : ZMod N) = a := a.2
    linear_combination -half N * h2 - (a : ZMod N) * half_mul_two hN
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hinv : (Equiv.neg (ZMod N)) ^ 2 = 1 := Equiv.ext fun a => by simp [sq]
  have hsign : Equiv.Perm.sign (Equiv.neg (ZMod N)) = (-1) ^ (N / 2) := by
    rw [Equiv.Perm.sign_of_cycleType_eq_replicate two_pos
      (Equiv.Perm.cycleType_of_pow_prime_eq_one hinv), hfix, ZMod.card, if_neg (by decide)]
    congr 1
    obtain ⟨p, hp⟩ := hN
    omega
  rw [sq, ← det_mul, h, det_smul, det_permute, det_one, ZMod.card, hsign]
  simp [mul_comm]

/-- The Fourier determinant does not vanish. -/
theorem det_fourier_ne_zero (hN : Odd N) : (fourier N).det ≠ 0 := fun h => by
  have := det_fourier_sq hN
  rw [h] at this
  simp [NeZero.ne N] at this

/-- The eigenvalues of a circulant multiply to its determinant. -/
theorem det_circulant_eq_prod (hN : Odd N) (c : ZMod N → ℂ) :
    (circulant c).det = ∏ k : ZMod N, ∑ n, c n * chi N (n * k) := by
  have h : circulant c * fourier N =
      fourier N * diagonal fun k => ∑ n, c n * chi N (n * k) := by
    ext i k
    rw [mul_diagonal, mul_apply, fourier, of_apply, mul_sum]
    refine Fintype.sum_equiv (Equiv.subLeft i) _ _ fun j => ?_
    simp only [circulant_apply, of_apply, Equiv.subLeft_apply]
    rw [mul_left_comm, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  have := congrArg det h
  rw [det_mul, det_mul, det_diagonal, mul_comm (fourier N).det] at this
  exact mul_right_cancel₀ (det_fourier_ne_zero hN) this

/-- The descending recursion of `ω`, as a value of a monic polynomial at `ζ ^ (-i)`. -/
theorem omega_sub_natCast (hc : u ^ N + v ^ N = 1) (hv : v ≠ 0) (i : ZMod N) (j : ℕ) :
    omega N u v 1 (i - j) * v ^ j * chi N (-(i * j)) =
      omega N u v 1 i * ∏ t ∈ range j, (chi N (-i) - u * chi N (-(t : ZMod N))) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have r := omega_rec hc hv (i - j)
    rw [show i - (j : ZMod N) - 1 = i - ((j + 1 : ℕ) : ZMod N) by push_cast; ring] at r
    have e : chi N (-(i * ((j + 1 : ℕ) : ZMod N))) = chi N (-(i * j)) * chi N (-i) := by
      rw [← AddChar.map_add_eq_mul]; push_cast; ring_nf
    have e' : (1 - u * chi N (i - (j : ZMod N))) * chi N (-i) =
        chi N (-i) - u * chi N (-(j : ZMod N)) := by
      rw [sub_mul, one_mul, mul_assoc, ← AddChar.map_add_eq_mul]; ring_nf
    rw [prod_range_succ, ← mul_assoc, ← ih, ← e', e, pow_succ]
    linear_combination (-(v ^ j) * chi N (-(i * j)) * chi N (-i)) * r

/-- The Hadamard product of the Fourier matrix and the circulant of `ω` has determinant
`∏ ω` times `det F`, up to a power of `v`. -/
theorem det_omega_fourier (hN : Odd N) (hc : u ^ N + v ^ N = 1) (hv : v ≠ 0) :
    (of fun i j : ZMod N => omega N u v 1 (i - j) * chi N (-(i * j))).det * v ^ (N / 2 * N) =
      (∏ i : ZMod N, omega N u v 1 i) * (fourier N).det := by
  let e := residueEquiv N
  let P : Fin N → Polynomial ℂ := fun j => ∏ t ∈ range (j : ℕ),
    (Polynomial.X - Polynomial.C (u * chi N (-(t : ZMod N))))
  have hmonic : ∀ j, (P j).Monic := fun j =>
    Polynomial.monic_prod_of_monic _ _ fun t _ => Polynomial.monic_X_sub_C _
  have hdeg : ∀ j, (P j).natDegree = j := fun j => by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun t _ => Polynomial.monic_X_sub_C _,
      sum_congr rfl fun t _ => Polynomial.natDegree_X_sub_C _, sum_const, card_range,
      smul_eq_mul, mul_one]
  have hV := det_eval_matrixOfPolynomials_eq_det_vandermonde (fun i => chi N (-e i)) P hdeg hmonic
  have hF : (vandermonde fun i => chi N (-e i)).det = (fourier N).det := by
    rw [← det_submatrix_equiv_self e (fourier N)]
    congr 1
    ext i j
    simp only [vandermonde_apply, submatrix_apply, fourier, of_apply, e, residueEquiv,
      Equiv.coe_fn_mk, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
    ring_nf
  have hvp : ∏ j : ZMod N, v ^ j.val = v ^ (N / 2 * N) := by
    rw [prod_pow_eq_pow_sum, sum_val hN]
  rw [← hvp, mul_comm, ← det_mul_row (fun j : ZMod N => v ^ j.val), ← det_submatrix_equiv_self e,
    ← hF, hV, ← e.prod_comp, ← det_mul_column]
  congr 1
  ext i j
  have := omega_sub_natCast hc hv (e i) (j : ℕ)
  simp only [submatrix_apply, of_apply, P, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]
  rw [← this]
  simp only [e, residueEquiv, Equiv.coe_fn_mk, ZMod.val_natCast, Nat.mod_eq_of_lt j.2]
  ring

/-- The successor lowers the coweight by one away from `0`. -/
theorem coweight_succ {a : ZMod N} (ha : a ≠ 0) : (-a).val = (-(a + 1)).val + 1 := by
  have h0 : (-a).val ≠ 0 := fun e => ha (neg_eq_zero.1 ((ZMod.val_eq_zero _).1 e))
  have h : -(a + 1) = (((-a).val - 1 : ℕ) : ZMod N) := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val, Nat.cast_one]; ring
  rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := (-a).val_lt; omega)]
  omega

/-- The product of all values of `ω`. -/
theorem prod_omega_mul_coweightedProd (hN : Odd N) (hc : u ^ N + v ^ N = 1) (hv : v ≠ 0) :
    (∏ n : ZMod N, omega N u v 1 n) * coweightedProd N u = v ^ (N / 2 * N) := by
  have h1 : ∏ n : ZMod N, (omega N u v 1 n * (1 - u * chi N n)) ^ (-n).val =
      ∏ n : ZMod N, (omega N u v 1 (n - 1) * v) ^ (-n).val :=
    prod_congr rfl fun n _ => by rw [omega_rec hc hv n]
  have h2 : ∏ n : ZMod N, omega N u v 1 (n - 1) ^ (-n).val =
      ∏ n : ZMod N, omega N u v 1 n ^ (-(n + 1)).val :=
    Fintype.prod_equiv (Equiv.subRight 1) _ _ fun n => by simp
  have h3 : ∏ n : ZMod N, omega N u v 1 n ^ (-n).val =
      (∏ n : ZMod N, omega N u v 1 n ^ (-(n + 1)).val) * ∏ n : ZMod N, omega N u v 1 n := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun n _ => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [omega_zero]
    · rw [coweight_succ hn, pow_succ]
  have h4 : ∏ n : ZMod N, v ^ (-n).val = v ^ (N / 2 * N) := by
    rw [prod_pow_eq_pow_sum, ← sum_val hN]
    exact congrArg _ (Equiv.sum_comp (Equiv.neg (ZMod N)) ZMod.val)
  simp only [mul_pow, prod_mul_distrib, h2, h4, h3] at h1
  rw [mul_assoc] at h1
  exact mul_left_cancel₀
    (prod_ne_zero_iff.2 fun n _ => pow_ne_zero _ (omega_ne_zero hc hv _)) h1

/-- Shifting the argument of the coweighted product by `ζ⁻¹`. -/
theorem coweightedProd_shift (x : ℂ) :
    coweightedProd N (x * chi N (-1)) * (∑ k ∈ range N, x ^ k) =
      coweightedProd N x * (1 - x) ^ (N - 1) := by
  have h : coweightedProd N (x * chi N (-1)) =
      ∏ b : ZMod N, (1 - x * chi N b) ^ (-(b + 1)).val :=
    Fintype.prod_equiv (Equiv.subRight 1) _ _ fun a => by
      simp only [Equiv.subRight_apply, sub_add_cancel]
      rw [mul_assoc, ← AddChar.map_add_eq_mul, neg_add_eq_sub]
  rw [h, ← prod_erase_one_sub, coweightedProd,
    ← mul_prod_erase univ _ (mem_univ (0 : ZMod N)),
    ← mul_prod_erase univ _ (mem_univ (0 : ZMod N)), mul_assoc, ← prod_mul_distrib]
  simp only [neg_zero, ZMod.val_zero, pow_zero, one_mul, AddChar.map_zero_eq_one, mul_one,
    zero_add]
  rw [mul_comm]
  congr 1
  · exact prod_congr rfl fun b hb => by rw [coweight_succ (mem_erase.1 hb).1, pow_succ]
  · congr 1
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by have := NeZero.ne N; omega⟩
    simp [ZMod.val_neg_one]

/-- The Gaussian Fourier transform of `ω`. -/
def gaussFourier (N : ℕ) [NeZero N] (u v : ℂ) (k : ZMod N) : ℂ :=
  ∑ n, omega N u v 1 n * chi N (half N * n ^ 2 + k * n)

/-- The transform satisfies a two-term recursion. -/
theorem gaussFourier_rec (hN : Odd N) (hc : u ^ N + v ^ N = 1) (hv : v ≠ 0) (k : ZMod N) :
    gaussFourier N u v (k + 1) * (u + v * chi N (half N + k)) = gaussFourier N u v k := by
  have hh := half_mul_two hN
  have a : gaussFourier N u v k - u * gaussFourier N u v (k + 1) =
      ∑ n, omega N u v 1 (n - 1) * v * chi N (half N * n ^ 2 + k * n) := by
    simp only [gaussFourier, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    rw [← omega_rec hc hv n, show half N * n ^ 2 + (k + 1) * n = n + (half N * n ^ 2 + k * n) by
      ring, AddChar.map_add_eq_mul _ n]
    ring
  have b : ∑ n, omega N u v 1 (n - 1) * v * chi N (half N * n ^ 2 + k * n) =
      gaussFourier N u v (k + 1) * (v * chi N (half N + k)) := by
    rw [gaussFourier, sum_mul]
    refine Fintype.sum_equiv (Equiv.subRight 1) _ _ fun n => ?_
    simp only [Equiv.subRight_apply]
    rw [show half N * n ^ 2 + k * n =
      (half N * (n - 1) ^ 2 + (k + 1) * (n - 1)) + (half N + k) by
        linear_combination (n - 1) * hh, AddChar.map_add_eq_mul]
    ring
  linear_combination -(a.trans b)

omit [NeZero N] in
/-- The curve of the transformed point. -/
theorem curve_dual (hN : Odd N) (hc : u ^ N + v ^ N = 1) (hv : v ≠ 0) :
    (-u / v) ^ N + v⁻¹ ^ N = 1 := by
  rw [div_pow, hN.neg_pow, inv_pow]
  field_simp
  linear_combination -hc

/-- The transform times a Gaussian and `ω` at the transformed point does not depend on `k`. -/
theorem gaussFourier_mul_omega (hN : Odd N) (hc : u ^ N + v ^ N = 1) (hv : v ≠ 0) (k : ZMod N) :
    gaussFourier N u v k * chi N (half N * k ^ 2) *
        omega N (-u / v * chi N (-1)) v⁻¹ 1 (half N - k) =
      gaussFourier N u v 0 * omega N (-u / v * chi N (-1)) v⁻¹ 1 (half N) := by
  induction k using zmod_induction with
  | h0 => simp
  | hs k ih =>
    have hh := half_mul_two hN
    have r := omega_rec (curve_shift (curve_dual hN hc hv)) (inv_ne_zero hv) (half N - k)
    rw [show half N - k - 1 = half N - (k + 1) by ring, mul_assoc (-u / v),
      ← AddChar.map_add_eq_mul,
      show (-1 : ZMod N) + (half N - k) = -(half N + k) by linear_combination hh] at r
    rw [← ih, ← gaussFourier_rec hN hc hv k, show half N * (k + 1) ^ 2 =
      half N * k ^ 2 + (half N + k) by linear_combination k * hh, AddChar.map_add_eq_mul]
    have hx : chi N (-(half N + k)) * chi N (half N + k) = 1 := by
      rw [← AddChar.map_add_eq_mul]; simp
    refine mul_right_cancel₀ (inv_ne_zero hv) ?_
    set W := omega N (-u / v * chi N (-1)) v⁻¹ 1 (half N - k)
    calc _ = gaussFourier N u v (k + 1) * chi N (half N * k ^ 2) * chi N (half N + k) *
          (omega N (-u / v * chi N (-1)) v⁻¹ 1 (half N - (k + 1)) * v⁻¹) := by ring
      _ = gaussFourier N u v (k + 1) * chi N (half N * k ^ 2) * W *
          (chi N (half N + k) + u / v * (chi N (-(half N + k)) * chi N (half N + k))) := by
            rw [← r]; ring
      _ = _ := by rw [hx]; field_simp; ring

end SpineCalculus.Dilogarithm

end
