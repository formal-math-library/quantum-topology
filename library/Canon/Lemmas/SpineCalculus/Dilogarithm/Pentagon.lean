/-
The charged pentagon identity of cyclic quantum dilogarithms.
-/
import Canon.Lemmas.SpineCalculus.Dilogarithm.CyclicDeterminant
import Canon.Lemmas.SpineCalculus.Dilogarithm.Symmetry

/-!
# The pentagon identity

Five tetrahedra, numbered by the omitted vertex of five ordered points, have ratios `u t`, `v t`
of roots with `u t ^ N + v t ^ N = 1` and five monomial relations. A sum over one residue and the
product of two cyclic dilogarithms satisfy the same two first-order recursions; three determinants
give the `N`-th power of their quotient. Charges with equal sums on the common edges only shift
the indices and multiply by a root of unity.

## Main results

* `SpineCalculus.Dilogarithm.exists_pentagon_phase`: the identity in two residues.
* `SpineCalculus.Dilogarithm.exists_dilogEntry_pentagon`: the charged identity, with the
  dependence of its phase on the charges.
* `SpineCalculus.Dilogarithm.dilogEntry_pentagon`: the charged identity.
-/

noncomputable section

open Finset QuantumHyperbolic

namespace SpineCalculus.Dilogarithm

variable {N : ℕ} [NeZero N]

section Recursions

variable {u v : Fin 5 → ℂ} {w : Fin 5 → ZMod N → ℂ}

/-- The sum side of the pentagon satisfies the recursion of `w 1` in the second variable. -/
theorem pentagonSum_rec_snd
    (hw : ∀ t n, w t (n + 1) * (1 - u t * chi N (n + 1)) = v t * w t n) (hv : ∀ t, v t ≠ 0)
    (hu1 : u 1 = u 0 * u 2) (hv0 : v 0 = u 4 * v 1) (hv4 : v 4 = u 0 * v 3)
    (hv2 : v 2 = v 1 * v 3) (i j : ZMod N) :
    (∑ n, chi N (n ^ 2 + n * (j + 1)) * w 4 n * w 2 (i - n) * w 0 (j + 1 + n)) *
        (1 - u 1 * chi N (i + j + 1)) =
      v 1 * ∑ n, chi N (n ^ 2 + n * j) * w 4 n * w 2 (i - n) * w 0 (j + n) := by
  have split : ∀ n, chi N (n ^ 2 + n * (j + 1)) * w 4 n * w 2 (i - n) * w 0 (j + 1 + n) *
      (1 - u 1 * chi N (i + j + 1)) =
      chi N (n ^ 2 + n * j) * chi N n * v 0 * w 4 n * w 2 (i - n) * w 0 (j + n) +
      chi N ((n + 1) ^ 2 + (n + 1) * j) * (u 0 * v 2) * w 4 n * w 2 (i - (n + 1)) *
        w 0 (j + (n + 1)) := fun n => by
    have h0 := hw 0 (j + n)
    have h2 := hw 2 (i - n - 1)
    rw [show j + n + 1 = j + 1 + n by ring] at h0
    rw [sub_add_cancel] at h2
    have e1 : chi N (n ^ 2 + n * (j + 1)) = chi N (n ^ 2 + n * j) * chi N n := by
      rw [← AddChar.map_add_eq_mul]; ring_nf
    have e2 : chi N (i + j + 1) = chi N (j + 1 + n) * chi N (i - n) := by
      rw [← AddChar.map_add_eq_mul]; ring_nf
    have e3 : chi N ((n + 1) ^ 2 + (n + 1) * j) =
        chi N (n ^ 2 + n * j) * chi N n * chi N (j + 1 + n) := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]; ring_nf
    rw [hu1, e1, e2, e3, show i - (n + 1) = i - n - 1 by ring,
      show j + (n + 1) = j + 1 + n by ring]
    linear_combination (chi N (n ^ 2 + n * j) * chi N n * w 4 n * w 2 (i - n)) * h0 +
      (chi N (n ^ 2 + n * j) * chi N n * chi N (j + 1 + n) * u 0 * w 4 n * w 0 (j + 1 + n)) * h2
  rw [sum_mul, sum_congr rfl fun n _ => split n, sum_add_distrib,
    ← Equiv.sum_comp (Equiv.addRight (-1 : ZMod N)) fun n : ZMod N =>
      chi N ((n + 1) ^ 2 + (n + 1) * j) * (u 0 * v 2) * w 4 n * w 2 (i - (n + 1)) *
        w 0 (j + (n + 1)), ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  simp only [Equiv.coe_addRight, neg_add_cancel_right]
  have h4 := hw 4 (n + -1)
  rw [neg_add_cancel_right] at h4
  refine mul_left_cancel₀ (hv 4) ?_
  rw [hv0, hv2]
  rw [hv4] at h4 ⊢
  linear_combination (-(chi N (n ^ 2 + n * j) * (u 0 * v 1 * v 3) * w 2 (i - n) * w 0 (j + n))) * h4

/-- The sum side of the pentagon satisfies the recursion of `w 3` along `i + j` constant. -/
theorem pentagonSum_rec_fst
    (hw : ∀ t n, w t (n + 1) * (1 - u t * chi N (n + 1)) = v t * w t n) (hv : ∀ t, v t ≠ 0)
    (hu3 : u 3 = u 2 * u 4) (hv0 : v 0 = u 4 * v 1) (hv4 : v 4 = u 0 * v 3)
    (hv2 : v 2 = v 1 * v 3) (i j : ZMod N) :
    (∑ n, chi N (n ^ 2 + n * (j - 1)) * w 4 n * w 2 (i + 1 - n) * w 0 (j - 1 + n)) *
        (1 - u 3 * chi N (i + 1)) =
      v 3 * ∑ n, chi N (n ^ 2 + n * j) * w 4 n * w 2 (i - n) * w 0 (j + n) := by
  have split : ∀ n, chi N (n ^ 2 + n * (j - 1)) * w 4 n * w 2 (i + 1 - n) * w 0 (j - 1 + n) *
      (1 - u 3 * chi N (i + 1)) =
      chi N (n ^ 2 + n * j) * (u 4 * v 2) * w 4 n * w 2 (i - n) * w 0 (j + n - 1) +
      v 4 * chi N ((n - 1) ^ 2 + (n - 1) * j) * chi N (n - 1 + j) * w 4 (n - 1) *
        w 2 (i - (n - 1)) * w 0 (j + (n - 1)) := fun n => by
    have h4 := hw 4 (n - 1)
    have h2 := hw 2 (i - n)
    rw [sub_add_cancel] at h4
    rw [show i - n + 1 = i + 1 - n by ring] at h2
    have e1 : chi N (n ^ 2 + n * j) = chi N (n ^ 2 + n * (j - 1)) * chi N n := by
      rw [← AddChar.map_add_eq_mul]; ring_nf
    have e2 : chi N (i + 1) = chi N n * chi N (i + 1 - n) := by
      rw [← AddChar.map_add_eq_mul]; ring_nf
    have e3 : chi N ((n - 1) ^ 2 + (n - 1) * j) * chi N (n - 1 + j) =
        chi N (n ^ 2 + n * (j - 1)) := by
      rw [← AddChar.map_add_eq_mul]; ring_nf
    rw [hu3, e1, e2, mul_assoc (v 4), e3, show i - (n - 1) = i + 1 - n by ring,
      show j + (n - 1) = j - 1 + n by ring, show j + n - 1 = j - 1 + n by ring]
    linear_combination (chi N (n ^ 2 + n * (j - 1)) * w 2 (i + 1 - n) * w 0 (j - 1 + n)) * h4 +
      (chi N (n ^ 2 + n * (j - 1)) * chi N n * u 4 * w 4 n * w 0 (j - 1 + n)) * h2
  rw [sum_mul, sum_congr rfl fun n _ => split n, sum_add_distrib,
    ← Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) fun n : ZMod N =>
      v 4 * chi N ((n - 1) ^ 2 + (n - 1) * j) * chi N (n - 1 + j) * w 4 (n - 1) *
        w 2 (i - (n - 1)) * w 0 (j + (n - 1)), ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  have h0 := hw 0 (j + n - 1)
  rw [sub_add_cancel, show j + n = n + j by ring] at h0
  rw [show j + n = n + j by ring]
  refine mul_left_cancel₀ (hv 0) ?_
  rw [hv4, hv2]
  rw [hv0] at h0 ⊢
  linear_combination (-(chi N (n ^ 2 + n * j) * (u 4 * v 1 * v 3) * w 4 n * w 2 (i - n))) * h0

/-- The sum side of the pentagon is a multiple of the product side. -/
theorem pentagonSum_eq
    (hw : ∀ t n, w t (n + 1) * (1 - u t * chi N (n + 1)) = v t * w t n) (h1 : ∀ t, w t 0 = 1)
    (hne : ∀ t n, 1 - u t * chi N n ≠ 0) (hv : ∀ t, v t ≠ 0)
    (hu1 : u 1 = u 0 * u 2) (hu3 : u 3 = u 2 * u 4) (hv0 : v 0 = u 4 * v 1)
    (hv4 : v 4 = u 0 * v 3) (hv2 : v 2 = v 1 * v 3) (i j : ZMod N) :
    ∑ n, chi N (n ^ 2 + n * j) * w 4 n * w 2 (i - n) * w 0 (j + n) =
      (∑ n, chi N (n ^ 2) * w 4 n * w 2 (-n) * w 0 n) * w 1 (i + j) * w 3 i := by
  let F := fun i j : ZMod N => ∑ n, chi N (n ^ 2 + n * j) * w 4 n * w 2 (i - n) * w 0 (j + n)
  have h0 : ∀ s : ℕ, F 0 s = F 0 0 * w 1 (s : ℕ) := by
    intro s
    induction s with
    | zero => simp [h1]
    | succ s ih =>
      have h := pentagonSum_rec_snd hw hv hu1 hv0 hv4 hv2 0 (s : ℕ)
      rw [zero_add, ← Nat.cast_succ] at h
      have h' := hw 1 (s : ℕ)
      rw [← Nat.cast_succ] at h'
      refine mul_right_cancel₀ (hne 1 _) (h.trans ?_)
      linear_combination (v 1) * ih - F 0 0 * h'
  have hi : ∀ (k : ℕ) (s : ZMod N), F (k : ℕ) (s - (k : ℕ)) = F 0 0 * w 1 s * w 3 (k : ℕ) := by
    intro k
    induction k with
    | zero =>
      intro s
      have := h0 s.val
      rw [ZMod.natCast_zmod_val] at this
      simp [h1, this]
    | succ k ih =>
      intro s
      have h := pentagonSum_rec_fst hw hv hu3 hv0 hv4 hv2 (k : ℕ) (s - (k : ℕ))
      rw [← Nat.cast_succ, show s - (k : ℕ) - 1 = s - ((k + 1 : ℕ) : ZMod N) by push_cast; ring]
        at h
      have h' := hw 3 (k : ℕ)
      rw [← Nat.cast_succ] at h'
      refine mul_right_cancel₀ (hne 3 _) (h.trans ?_)
      linear_combination (v 3) * ih s - F 0 0 * w 1 s * h'
  have h := hi i.val (i + j)
  rw [ZMod.natCast_zmod_val, add_sub_cancel_left] at h
  simpa [F] using h


/-- The `N`-th power of the constant of the pentagon, from three determinants of circulants. -/
theorem pentagon_constant_pow (hN : Odd N) (hc : ∀ t, u t ^ N + v t ^ N = 1)
    (hwdef : ∀ t, w t = omega N (u t) (v t) 1)
    (hw : ∀ t n, w t (n + 1) * (1 - u t * chi N (n + 1)) = v t * w t n) (h1 : ∀ t, w t 0 = 1)
    (hne : ∀ t n, 1 - u t * chi N n ≠ 0) (hu : ∀ t, u t ≠ 0) (hv : ∀ t, v t ≠ 0)
    (hu1 : u 1 = u 0 * u 2) (hu3 : u 3 = u 2 * u 4) (hv0 : v 0 = u 4 * v 1)
    (hv4 : v 4 = u 0 * v 3) (hv2 : v 2 = v 1 * v 3) :
    (∑ n, chi N (n ^ 2) * w 4 n * w 2 (-n) * w 0 n) ^ N * ((∏ n, w 1 n) * ∏ n, w 3 n) *
        (v 4 * v 0) ^ (N / 2 * N) =
      (∏ n, w 4 n) * (∏ n, w 2 n) * (∏ n, w 0 n) *
        ((-1) ^ (N / 2) * chi N (-squareSum N) * weightedProd N 1) := by
  set c := ∑ n, chi N (n ^ 2) * w 4 n * w 2 (-n) * w 0 n
  set B : Matrix (ZMod N) (ZMod N) ℂ := Matrix.of fun i j => w 2 (i - j)
  set C : Matrix (ZMod N) (ZMod N) ℂ :=
    Matrix.of fun i j => w 0 (i - j) * chi N (half N * (i - j) ^ 2)
  set D : Matrix (ZMod N) (ZMod N) ℂ := Matrix.of fun i j => w 1 (i - j)
  have hh := half_mul_two hN
  have hM : B * (Matrix.diagonal fun n => w 4 n * chi N (half N * n ^ 2)) *
        C.submatrix id (Equiv.neg _) * (Matrix.diagonal fun j => chi N (-(half N * j ^ 2))) =
      Matrix.diagonal (fun i => c * w 3 i) * D.submatrix id (Equiv.neg _) := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.submatrix_apply, id_eq, Equiv.neg_apply, B, C, D,
      Matrix.of_apply, sub_neg_eq_add]
    rw [sum_mul, show c * w 3 i * w 1 (i + j) = c * w 1 (i + j) * w 3 i by ring,
      ← pentagonSum_eq hw h1 hne hv hu1 hu3 hv0 hv4 hv2 i j]
    refine sum_congr rfl fun n _ => ?_
    have e : chi N (n ^ 2 + n * j) = chi N (half N * n ^ 2) * chi N (half N * (n + j) ^ 2) *
        chi N (-(half N * j ^ 2)) := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      exact congrArg _ (by linear_combination (-(n ^ 2 + n * j)) * hh)
    rw [e, add_comm j n]
    ring
  have hd := congrArg Matrix.det hM
  simp only [Matrix.det_mul, Matrix.det_diagonal, Matrix.det_permute', prod_mul_distrib,
    prod_const, card_univ, ZMod.card] at hd
  have cancel : (∏ n : ZMod N, chi N (half N * n ^ 2)) *
      ∏ n : ZMod N, chi N (-(half N * n ^ 2)) = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one fun n _ => by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have hs : ((Equiv.Perm.sign (Equiv.neg (ZMod N)) : ℤˣ) : ℂ) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.neg (ZMod N))) with h | h <;> simp [h]
  have hd' : B.det * (∏ n, w 4 n) * C.det = c ^ N * (∏ n, w 3 n) * D.det := by
    refine mul_right_cancel₀ hs ?_
    linear_combination hd - (B.det * (∏ n, w 4 n) * C.det *
      ((Equiv.Perm.sign (Equiv.neg (ZMod N)) : ℤˣ) : ℂ)) * cancel
  obtain ⟨κ, hκ, hdet⟩ := exists_det_circulant (N := N) hN
  have hB : B.det * v 2 ^ (N / 2 * N) = (∏ n, w 2 n) * (-u 2) ^ (N / 2 * N) * κ := by
    simp only [B, hwdef]; exact hdet (hc 2) (hu 2) (hv 2)
  have hD : D.det * v 1 ^ (N / 2 * N) = (∏ n, w 1 n) * (-u 1) ^ (N / 2 * N) * κ := by
    simp only [D, hwdef]; exact hdet (hc 1) (hu 1) (hv 1)
  have hC : C.det * v 0 ^ (N / 2 * N) = (∏ n, w 0 n) *
      ((-1) ^ (N / 2) * chi N (-squareSum N) * weightedProd N 1) := by
    simp only [C, hwdef]; exact det_circulant_gauss hN (hc 0) (hv 0)
  have hmon : (-u 1) ^ (N / 2 * N) * v 2 ^ (N / 2 * N) * v 0 ^ (N / 2 * N) =
      (-u 2) ^ (N / 2 * N) * v 1 ^ (N / 2 * N) * (v 4 * v 0) ^ (N / 2 * N) := by
    simp only [← mul_pow]
    rw [hu1, hv2, hv4]
    ring_nf
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero (N / 2 * N)
    (neg_ne_zero.2 (hu 2))) (pow_ne_zero (N / 2 * N) (hv 1))) hκ) ?_
  set P := N / 2 * N
  linear_combination (-(c ^ N * (∏ n, w 1 n) * (∏ n, w 3 n) * κ)) * hmon -
    (c ^ N * (∏ n, w 3 n) * v 2 ^ P * v 0 ^ P) * hD -
    (v 1 ^ P * v 2 ^ P * v 0 ^ P) * hd' +
    (v 1 ^ P * (∏ n, w 4 n) * C.det * v 0 ^ P) * hB +
    (v 1 ^ P * (∏ n, w 4 n) * (∏ n, w 2 n) * (-u 2) ^ P * κ) * hC

end Recursions

/-- The constant of the pentagon: with the factors `h`, both sides differ by an `N`-th root of
unity. -/
theorem exists_pentagon_phase (hN : Odd N) {u v : Fin 5 → ℂ}
    (hc : ∀ t, u t ^ N + v t ^ N = 1) (hu : ∀ t, u t ≠ 0) (hv : ∀ t, v t ≠ 0)
    (hu1 : u 1 = u 0 * u 2) (hu3 : u 3 = u 2 * u 4) (hv0 : v 0 = u 4 * v 1)
    (hv4 : v 4 = u 0 * v 3) (hv2 : v 2 = v 1 * v 3) :
    ∃ ξ : ℂ, ξ ^ N = 1 ∧ ∀ i j : ZMod N,
      dilogH N (u 4)⁻¹ * dilogH N (u 2)⁻¹ * dilogH N (u 0)⁻¹ *
          (∑ n, chi N (n ^ 2 + n * j) * omega N (u 4) (v 4) 1 n *
            omega N (u 2) (v 2) 1 (i - n) * omega N (u 0) (v 0) 1 (j + n)) =
        ξ * (dilogH N (u 1)⁻¹ * dilogH N (u 3)⁻¹) *
          (omega N (u 1) (v 1) 1 (i + j) * omega N (u 3) (v 3) 1 i) := by
  set w := fun t => omega N (u t) (v t) 1
  have hw : ∀ t n, w t (n + 1) * (1 - u t * chi N (n + 1)) = v t * w t n := fun t n => by
    have h := omega_rec (hc t) (hv t) (n + 1)
    rw [add_sub_cancel_right, mul_comm _ (v t)] at h
    exact h
  have h1 : ∀ t, w t 0 = 1 := fun t => omega_zero _ _ _
  have hne : ∀ t n, 1 - u t * chi N n ≠ 0 := fun t n =>
    one_sub_ne_zero (pow_ne_one (hc t) (hv t)) n
  have hH0 : ∀ t, dilogH N (u t)⁻¹ ≠ 0 := fun t => dilogH_ne_zero (inv_ne_zero (hu t)) (by
    rw [inv_pow, ne_eq, inv_eq_one]; exact pow_ne_one (hc t) (hv t))
  have hW : ∀ t, (∏ n, w t n) ≠ 0 := fun t =>
    prod_ne_zero_iff.2 fun n _ => omega_ne_zero (hc t) (hv t) n
  have hG : weightedProd N (1 : ℂ) ≠ 0 := by
    rw [← dilogG_pow]; exact pow_ne_zero _ dilogG_one_ne_zero
  set σ : ℂ := (-1) ^ (N / 2) * chi N (squareSum N)
  have hσ : σ * ((-1) ^ (N / 2) * chi N (-squareSum N)) = 1 := by
    rw [mul_mul_mul_comm, ← mul_pow, ← AddChar.map_add_eq_mul]
    simp
  have key : ∀ t, dilogH N (u t)⁻¹ ^ N * weightedProd N 1 * (∏ n, w t n) =
      σ * v t ^ (N / 2 * N) := fun t => by
    rw [dilogH_pow, inv_inv, weightedProd_inv hN (hu t), div_mul_cancel₀ _ hG, inv_pow,
      ← prod_omega_mul_coweightedProd hN (hc t) (hv t)]
    field_simp [hu t]
    ring
  set c := ∑ n, chi N (n ^ 2) * w 4 n * w 2 (-n) * w 0 n
  refine ⟨c * (dilogH N (u 4)⁻¹ * dilogH N (u 2)⁻¹ * dilogH N (u 0)⁻¹) /
    (dilogH N (u 1)⁻¹ * dilogH N (u 3)⁻¹), ?_, fun i j => ?_⟩
  · rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (mul_ne_zero (hH0 1) (hH0 3)))]
    have hcN := pentagon_constant_pow hN hc (fun _ => rfl) hw h1 hne hu hv hu1 hu3 hv0 hv4 hv2
    refine mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 3 hG)
      (mul_ne_zero (mul_ne_zero (hW 4) (mul_ne_zero (hW 2) (hW 0)))
        (mul_ne_zero (hW 1) (hW 3)))) ?_
    set P := N / 2 * N
    have hmon : v 4 ^ P * v 2 ^ P * v 0 ^ P = (v 4 * v 0) ^ P * (v 1 ^ P * v 3 ^ P) := by
      simp only [← mul_pow]; rw [hv2]; ring_nf
    set W1 := (∏ n, w 1 n) * ∏ n, w 3 n
    set W2 := (∏ n, w 4 n) * (∏ n, w 2 n) * ∏ n, w 0 n
    calc _ = c ^ N * W1 * ((dilogH N (u 4)⁻¹ ^ N * weightedProd N 1 * ∏ n, w 4 n) *
          (dilogH N (u 2)⁻¹ ^ N * weightedProd N 1 * ∏ n, w 2 n) *
          (dilogH N (u 0)⁻¹ ^ N * weightedProd N 1 * ∏ n, w 0 n)) := by
            simp only [c, W1, mul_pow]; ring
      _ = σ ^ 3 * (c ^ N * W1 * (v 4 * v 0) ^ P) * (v 1 ^ P * v 3 ^ P) := by
            rw [key, key, key]; linear_combination (c ^ N * W1 * σ ^ 3) * hmon
      _ = σ ^ 2 * (σ * ((-1) ^ (N / 2) * chi N (-squareSum N))) * W2 * weightedProd N 1 *
          (v 1 ^ P * v 3 ^ P) := by rw [hcN]; ring
      _ = W2 * weightedProd N 1 * ((dilogH N (u 1)⁻¹ ^ N * weightedProd N 1 * ∏ n, w 1 n) *
          (dilogH N (u 3)⁻¹ ^ N * weightedProd N 1 * ∏ n, w 3 n)) := by
            rw [hσ, key, key]; ring
      _ = _ := by simp only [W2, mul_pow]; ring
  · rw [pentagonSum_eq hw h1 hne hv hu1 hu3 hv0 hv4 hv2 i j]
    field_simp [hH0 1, hH0 3]
    ring

/-- The charged pentagon identity for five positive tetrahedra, the ratios of the roots being in
the five monomial relations and the charges having equal sums on the common edges: the phase is
one root of unity times a character of the charges. -/
theorem exists_dilogEntry_pentagon (hN : Odd N) {q : Fin 5 → Fin 3 → ℂ} {u v : Fin 5 → ℂ}
    (hqu : ∀ t, q t 1 / -(q t 2) = u t) (hqv : ∀ t, q t 0 / -(q t 2) = v t)
    (hc : ∀ t, u t ^ N + v t ^ N = 1) (hu : ∀ t, u t ≠ 0) (hv : ∀ t, v t ≠ 0)
    (hu1 : u 1 = u 0 * u 2) (hu3 : u 3 = u 2 * u 4) (hv0 : v 0 = u 4 * v 1)
    (hv4 : v 4 = u 0 * v 3) (hv2 : v 2 = v 1 * v 3) :
    ∃ η : ℂ, η ^ N = 1 ∧ ∀ a b : Fin 5 → ℤ, a 1 = a 2 + a 0 → a 3 = a 4 + a 2 →
      b 1 = b 0 + a 4 → b 3 = b 4 + a 0 → b 2 = b 1 + b 3 → ∀ α β γ ε φ δ : ZMod N,
      ∑ m, ∑ n, ∑ k, dilogEntry N True (q 4) (a 4) (b 4) α β m n *
          dilogEntry N True (q 2) (a 2) (b 2) m γ ε k *
            dilogEntry N True (q 0) (a 0) (b 0) n k φ δ =
        chi N (-(half N * (a 4 : ZMod N) * (half N * (a 0 : ZMod N)))) * η *
          ∑ g, dilogEntry N True (q 1) (a 1) (b 1) β γ g δ *
            dilogEntry N True (q 3) (a 3) (b 3) α g ε φ := by
  obtain ⟨η, hη, hsum⟩ := exists_pentagon_phase hN hc hu hv hu1 hu3 hv0 hv4 hv2
  refine ⟨η, hη, fun a b ha1 ha3 hb1 hb3 hb2 α β γ ε φ δ => ?_⟩
  set A : Fin 5 → ZMod N := fun t => half N * (a t : ZMod N) with hA
  set B : Fin 5 → ZMod N := fun t => half N * (b t : ZMod N) with hB
  change _ = chi N (-(A 4 * A 0)) * η * _
  set f : Fin 5 → ℂ := fun t => u t ^ (-(b t)) * v t ^ (-(a t)) with hf
  set H : Fin 5 → ℂ := fun t => dilogH N (u t)⁻¹
  set w := fun t => omega N (u t) (v t) 1
  have hS : ∀ t, ∀ x y z z' : ZMod N, dilogEntry N True (q t) (a t) (b t) x y z z' =
      if z + z' = y then f t ^ (N / 2) * H t *
        (chi N (B t * (z - x) + (x * z' + half N * x ^ 2)) * w t (z - x - A t)) else 0 := by
    intro t x y z z'
    rw [dilogEntry_pos_eq trivial, chargeScalar,
      show -(q t 1) / q t 2 = u t by rw [← hqu, neg_div, div_neg],
      show -(q t 0) / q t 2 = v t by rw [← hqv, neg_div, div_neg],
      show -(q t 2) / q t 0 = (v t)⁻¹ by rw [← hqv, inv_div], inv_zpow', sub_right_comm z _ x]
    simp only [f, H, w, A, B, chi, AddChar.map_add_eq_mul]
    split_ifs <;> ring
  simp only [hS]
  by_cases hsupp : ε + φ + δ = γ
  swap
  · rw [sum_eq_zero fun m _ => sum_eq_zero fun n _ => sum_eq_zero fun k _ => ?_,
      sum_eq_zero fun g _ => ?_, mul_zero]
    · split_ifs with h1 h2 h3
      on_goal 1 => exact absurd (by linear_combination h1 + h2) hsupp
      all_goals simp
    · split_ifs with h1 h2 h3
      on_goal 1 => exact absurd (by linear_combination h2 + h3) hsupp
      all_goals simp
  subst hsupp
  conv_rhs => rw [sum_eq_single (ε + φ) (fun g _ h => by rw [if_neg (Ne.symm h), mul_zero])
    (fun h => absurd (mem_univ _) h)]
  simp only [if_true]
  calc _ = ∑ m, f 4 ^ (N / 2) * H 4 * (chi N (B 4 * (m - α) +
          (α * (β - m) + half N * α ^ 2)) * w 4 (m - α - A 4)) *
        (f 2 ^ (N / 2) * H 2 * (chi N (B 2 * (ε - m) + (m * (φ + δ) + half N * m ^ 2)) *
          w 2 (ε - m - A 2))) *
        (f 0 ^ (N / 2) * H 0 * (chi N (B 0 * (φ - (β - m)) + ((β - m) * δ + half N * (β - m) ^ 2)) *
          w 0 (φ - (β - m) - A 0))) := by
        refine sum_congr rfl fun m _ => ?_
        rw [sum_eq_single (β - m) (fun n _ h => sum_eq_zero fun k _ => by
          rw [if_neg fun e => h (by linear_combination e), zero_mul, zero_mul])
          (fun h => absurd (mem_univ _) h),
          sum_eq_single (φ + δ) (fun k _ h => mul_eq_zero_of_right _ (if_neg (Ne.symm h)))
          (fun h => absurd (mem_univ _) h), if_pos (by ring), if_pos (by ring), if_pos rfl]
    _ = (f 4 * f 2 * f 0) ^ (N / 2) * chi N (B 1 * (ε + φ - β) + (β * δ + half N * β ^ 2) +
          (B 3 * (ε - α) + (α * φ + half N * α ^ 2)) + -(A 4 * A 0)) *
        (H 4 * H 2 * H 0 * ∑ s, chi N (s ^ 2 + s * (φ - β + α + A 4 - A 0)) * w 4 s *
          w 2 (ε - α - A 4 - A 2 - s) * w 0 (φ - β + α + A 4 - A 0 + s)) := by
        rw [← Equiv.sum_comp (Equiv.addLeft (α + A 4)), mul_sum, mul_sum]
        refine sum_congr rfl fun s _ => ?_
        simp only [Equiv.coe_addLeft]
        have hB1 : B 1 = B 0 + A 4 := by simp only [hA, hB, hb1, Int.cast_add]; ring
        have hB3 : B 3 = B 4 + A 0 := by simp only [hA, hB, hb3, Int.cast_add]; ring
        have hB2 : B 2 = B 1 + B 3 := by simp only [hB, hb2, Int.cast_add]; ring
        rw [show α + A 4 + s - α - A 4 = s by ring,
          show ε - (α + A 4 + s) - A 2 = ε - α - A 4 - A 2 - s by ring,
          show φ - (β - (α + A 4 + s)) - A 0 = φ - β + α + A 4 - A 0 + s by ring]
        have e : chi N (B 4 * (α + A 4 + s - α) + (α * (β - (α + A 4 + s)) + half N * α ^ 2)) *
            chi N (B 2 * (ε - (α + A 4 + s)) + ((α + A 4 + s) * (φ + δ) +
              half N * (α + A 4 + s) ^ 2)) *
            chi N (B 0 * (φ - (β - (α + A 4 + s))) + ((β - (α + A 4 + s)) * δ +
              half N * (β - (α + A 4 + s)) ^ 2)) =
            chi N (B 1 * (ε + φ - β) + (β * δ + half N * β ^ 2) +
              (B 3 * (ε - α) + (α * φ + half N * α ^ 2)) + -(A 4 * A 0)) *
            chi N (s ^ 2 + s * (φ - β + α + A 4 - A 0)) := by
          simp only [← AddChar.map_add_eq_mul]
          refine congrArg _ ?_
          rw [hB2, hB1, hB3]
          linear_combination ((α + A 4 + s) ^ 2 - β * (α + A 4 + s)) * half_mul_two hN
        rw [mul_pow, mul_pow]
        linear_combination (f 4 ^ (N / 2) * f 2 ^ (N / 2) * f 0 ^ (N / 2) * H 4 * H 2 * H 0 *
          w 4 s * w 2 (ε - α - A 4 - A 2 - s) * w 0 (φ - β + α + A 4 - A 0 + s)) * e
    _ = _ := by
        have hF : f 4 * f 2 * f 0 = f 1 * f 3 := by
          simp only [hf, hv4, hv0, hv2, hu1, hu3, ha1, ha3, hb2, hb1, hb3, neg_add, mul_zpow,
            zpow_add₀ (hu _), zpow_add₀ (hv _)]
          ring
        rw [hF, hsum, mul_pow, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
          show ε + φ - β - A 1 = ε - α - A 4 - A 2 + (φ - β + α + A 4 - A 0) by
            simp only [hA, ha1, Int.cast_add]; ring,
          show ε - α - A 3 = ε - α - A 4 - A 2 by simp only [hA, ha3, Int.cast_add]; ring]
        ring

/-- The charged pentagon identity for five positive tetrahedra up to an `N`-th root of unity. -/
theorem dilogEntry_pentagon (hN : Odd N) {q : Fin 5 → Fin 3 → ℂ} {u v : Fin 5 → ℂ}
    (hqu : ∀ t, q t 1 / -(q t 2) = u t) (hqv : ∀ t, q t 0 / -(q t 2) = v t)
    (hc : ∀ t, u t ^ N + v t ^ N = 1) (hu : ∀ t, u t ≠ 0) (hv : ∀ t, v t ≠ 0)
    (hu1 : u 1 = u 0 * u 2) (hu3 : u 3 = u 2 * u 4) (hv0 : v 0 = u 4 * v 1)
    (hv4 : v 4 = u 0 * v 3) (hv2 : v 2 = v 1 * v 3) {a b : Fin 5 → ℤ}
    (ha1 : a 1 = a 2 + a 0) (ha3 : a 3 = a 4 + a 2) (hb1 : b 1 = b 0 + a 4)
    (hb3 : b 3 = b 4 + a 0) (hb2 : b 2 = b 1 + b 3) :
    ∃ ξ : ℂ, ξ ^ N = 1 ∧ ∀ α β γ ε φ δ : ZMod N,
      ∑ m, ∑ n, ∑ k, dilogEntry N True (q 4) (a 4) (b 4) α β m n *
          dilogEntry N True (q 2) (a 2) (b 2) m γ ε k *
            dilogEntry N True (q 0) (a 0) (b 0) n k φ δ =
        ξ * ∑ g, dilogEntry N True (q 1) (a 1) (b 1) β γ g δ *
          dilogEntry N True (q 3) (a 3) (b 3) α g ε φ := by
  obtain ⟨η, hη, h⟩ := exists_dilogEntry_pentagon hN hqu hqv hc hu hv hu1 hu3 hv0 hv4 hv2
  exact ⟨chi N (-(half N * (a 4 : ZMod N) * (half N * (a 0 : ZMod N)))) * η,
    by rw [mul_pow, chi_pow_card, hη, one_mul], h a b ha1 ha3 hb1 hb3 hb2⟩

end SpineCalculus.Dilogarithm

end
