import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The twist of Chebyshev polynomials in a module

Let three operators `a`, `b`, `c` on a module satisfy two of the commutation relations of the skein
algebra of a punctured torus, and let `e` be a vector with `a e = -(A² + A⁻²) e` and
`c e = -A³ b e`: this is the action of the boundary torus of a solid torus on the empty link, `b`
being the core, `a` the meridian and `c` the core with one twist. Then `Sₙ(b) e` are eigenvectors
of `a`, and `Sₙ(c) e` is `(-1)ⁿ A ^ (n² + 2n)` times `Sₙ(b) e`. When `A ^ (4N) = 1` the same
factor, at `n = N`, relates `C_N(c) e` to `C_N(b) e`.
-/

noncomputable section

open Polynomial

namespace Canon.ChebyshevTwist

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The twist factor `(-1) ^ n x ^ (n ^ 2 + 2 n)`. -/
def twist (x : R) (n : ℕ) : R := (-1) ^ n * x ^ (n ^ 2 + 2 * n)

lemma twist_succ (x : R) (n : ℕ) : twist x (n + 1) = -x ^ (2 * n + 3) * twist x n := by
  simp only [twist]
  rw [show (n + 1) ^ 2 + 2 * (n + 1) = (2 * n + 3) + (n ^ 2 + 2 * n) by ring, pow_add, pow_succ]
  ring

/-- The vectors `S_{k-1}(b) e`. -/
def basisVector (b : Module.End R M) (e : M) (k : ℕ) : M :=
  aeval b (Chebyshev.S R ((k : ℤ) - 1)) e

variable (b : Module.End R M) (e : M)

lemma basisVector_zero : basisVector b e 0 = 0 := by simp [basisVector]

lemma basisVector_one : basisVector b e 1 = e := by simp [basisVector]

lemma basisVector_add_two (k : ℕ) :
    basisVector b e (k + 2) = b (basisVector b e (k + 1)) - basisVector b e k := by
  simp only [basisVector]
  rw [show ((k + 2 : ℕ) : ℤ) - 1 = ((k : ℤ) - 1) + 2 by push_cast; ring,
    show ((k + 1 : ℕ) : ℤ) - 1 = ((k : ℤ) - 1) + 1 by push_cast; ring, Chebyshev.S_add_two]
  simp [Module.End.mul_apply]

variable {b} {a c : Module.End R M} {e} {x y : R}

/-- The meridian is diagonal and the twisted core is tridiagonal on `S_k(b) e`. -/
lemma apply_basisVector (hxy : x * y = 1)
    (h₁ : ∀ m, x • a (b m) - y • b (a m) = (x ^ 2 - y ^ 2) • c m)
    (h₂ : ∀ m, x • b (c m) - y • c (b m) = (x ^ 2 - y ^ 2) • a m)
    (ha : a e = -(x ^ 2 + y ^ 2) • e) (hc : c e = -x ^ 3 • b e) (k : ℕ) :
    a (basisVector b e k) = -(x ^ (2 * k) + y ^ (2 * k)) • basisVector b e k ∧
    c (basisVector b e (k + 1)) = -x ^ (2 * k + 3) • basisVector b e (k + 2)
      - y ^ (2 * k + 1) • basisVector b e k := by
  have ha' : ∀ m, a (b m) = y ^ 2 • b (a m) + (x - y ^ 3) • c m := fun m => by
    have h := congrArg (y • ·) (h₁ m)
    simp only [smul_sub, smul_smul, mul_comm y x, hxy, one_smul, sub_eq_iff_eq_add] at h
    rw [h, add_comm]
    congr 1
    · rw [sq]
    · congr 1; linear_combination x * hxy
  have hc' : ∀ m, c (b m) = x ^ 2 • b (c m) - (x ^ 3 - y) • a m := fun m => by
    have h := congrArg (x • ·) (h₂ m)
    simp only [smul_sub, smul_smul, hxy, one_smul, sub_eq_iff_eq_add] at h
    rw [← pow_two] at h
    rw [h]
    match_scalars <;> first | ring1 | linear_combination y * hxy
  have key : ∀ n, (a (basisVector b e n) = -(x ^ (2 * n) + y ^ (2 * n)) • basisVector b e n) ∧
      (a (basisVector b e (n + 1)) =
        -(x ^ (2 * (n + 1)) + y ^ (2 * (n + 1))) • basisVector b e (n + 1)) ∧
      (c (basisVector b e (n + 1)) = -x ^ (2 * n + 3) • basisVector b e (n + 2)
        - y ^ (2 * n + 1) • basisVector b e n) ∧
      (c (basisVector b e (n + 2)) = -x ^ (2 * (n + 1) + 3) • basisVector b e (n + 3)
        - y ^ (2 * (n + 1) + 1) • basisVector b e (n + 1)) := by
    intro n
    induction n with
    | zero =>
      have hbe : basisVector b e 2 = b e := by
        simp [basisVector_add_two, basisVector_one, basisVector_zero]
      refine ⟨by simp [basisVector_zero], by simp [basisVector_one, ha],
        by simp [basisVector_one, basisVector_zero, hbe, hc], ?_⟩
      rw [basisVector_add_two b e 1, show (1 : ℕ) + 1 = 2 from rfl]
      simp only [basisVector_one, hbe, hc', hc, ha, map_smul, zero_add]
      match_scalars
      · ring
      · linear_combination x ^ 2 * y * hxy
    | succ n ih =>
      obtain ⟨ih₀, ih₁, ih₂, ih₃⟩ := ih
      have hw : b (basisVector b e (n + 1)) = basisVector b e (n + 2) + basisVector b e n := by
        rw [basisVector_add_two]; abel
      have hw' : b (basisVector b e (n + 2)) =
          basisVector b e (n + 3) + basisVector b e (n + 1) := by
        rw [basisVector_add_two b e (n + 1)]; abel
      have hw'' : b (basisVector b e (n + 3)) =
          basisVector b e (n + 4) + basisVector b e (n + 2) := by
        rw [basisVector_add_two b e (n + 2)]; abel
      have hlast : a (basisVector b e (n + 2)) =
          -(x ^ (2 * (n + 2)) + y ^ (2 * (n + 2))) • basisVector b e (n + 2) := by
        have h := eq_sub_of_add_eq (map_add a _ _ ▸ congrArg a hw.symm)
        rw [h, ha', ih₀, ih₁, ih₂]
        simp only [map_smul, hw]
        match_scalars
        · simp only [mul_add, pow_add]
          linear_combination x ^ (2 * n) * x ^ 2 * y ^ 2 * hxy
        · simp only [mul_add, pow_add]
          linear_combination (-y ^ (2 * n) - x ^ (2 * n) * (x * y + 1)) * hxy
      refine ⟨ih₁, hlast, ih₃, ?_⟩
      have h := eq_sub_of_add_eq (map_add c _ _ ▸ congrArg c hw'.symm)
      rw [h, hc', hlast, ih₂, ih₃]
      simp only [map_sub, map_smul, hw'', hw]
      match_scalars
      · simp only [mul_add, pow_add]; ring
      · simp only [mul_add, pow_add]
        linear_combination (y ^ (2 * n) * x ^ 2 * y ^ 3 - x ^ (2 * n) * x ^ 3) * hxy
      · simp only [mul_add, pow_add]
        linear_combination -(y ^ (2 * n) * (x * y ^ 2 + y)) * hxy
  exact ⟨(key k).1, (key k).2.2.1⟩

/-- `S_n` of the twisted core is the twist factor times `S_n` of the core, on the empty link. -/
theorem aeval_S_apply (hxy : x * y = 1)
    (h₁ : ∀ m, x • a (b m) - y • b (a m) = (x ^ 2 - y ^ 2) • c m)
    (h₂ : ∀ m, x • b (c m) - y • c (b m) = (x ^ 2 - y ^ 2) • a m)
    (ha : a e = -(x ^ 2 + y ^ 2) • e) (hc : c e = -x ^ 3 • b e) (n : ℕ) :
    aeval c (Chebyshev.S R n) e = twist x n • aeval b (Chebyshev.S R n) e := by
  suffices ∀ k, basisVector c e (k + 1) = twist x k • basisVector b e (k + 1) ∧
      basisVector c e (k + 2) = twist x (k + 1) • basisVector b e (k + 2) by
    simpa [basisVector] using (this n).1
  intro k
  induction k with
  | zero => simp [twist, basisVector_one, basisVector_zero, basisVector_add_two, hc]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [basisVector_add_two, ih.2, ih.1, map_smul,
      (apply_basisVector hxy h₁ h₂ ha hc (k + 1)).2, twist_succ x (k + 1)]
    match_scalars
    · ring
    · rw [twist_succ x k]
      simp only [mul_add, pow_add, pow_mul]
      have hp : (x ^ 2) ^ k * (y ^ 2) ^ k = 1 := by rw [← mul_pow, ← mul_pow, hxy]; simp
      linear_combination twist x k * x ^ 3 * y ^ 3 * hp +
        twist x k * (x ^ 2 * y ^ 2 + x * y + 1) * hxy

/-- At `x ^ (4 N) = 1` the same factor relates the Chebyshev polynomials of the first kind. -/
theorem aeval_C_apply (hxy : x * y = 1)
    (h₁ : ∀ m, x • a (b m) - y • b (a m) = (x ^ 2 - y ^ 2) • c m)
    (h₂ : ∀ m, x • b (c m) - y • c (b m) = (x ^ 2 - y ^ 2) • a m)
    (ha : a e = -(x ^ 2 + y ^ 2) • e) (hc : c e = -x ^ 3 • b e) {N : ℕ} (hN : x ^ (4 * N) = 1) :
    aeval c (Chebyshev.C R N) e = twist x N • aeval b (Chebyshev.C R N) e := by
  match N, hN with
  | 0, _ => simp [twist, Chebyshev.C_zero, map_ofNat, Module.End.ofNat_apply]
  | 1, _ => simp [twist, hc, Chebyshev.C_one]
  | n + 2, hN =>
    have hC : Chebyshev.C R ((n + 2 : ℕ) : ℤ) =
        Chebyshev.S R ((n + 2 : ℕ) : ℤ) - Chebyshev.S R (n : ℤ) := by
      rw [Chebyshev.C_eq_S_sub_X_mul_S, show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; rfl,
        show (n : ℤ) + 2 - 1 = n + 1 by ring, Chebyshev.S_add_two]
      ring
    have hpow : twist x (n + 2) = twist x n := by
      simp only [twist]
      rw [show (n + 2) ^ 2 + 2 * (n + 2) = 4 * (n + 2) + (n ^ 2 + 2 * n) by ring, pow_add x, hN,
        pow_add]
      simp
    simp only [hC, map_sub, LinearMap.sub_apply, aeval_S_apply hxy h₁ h₂ ha hc, hpow, smul_sub]

end Canon.ChebyshevTwist

end
