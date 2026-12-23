/-
The roots of the brackets of an idealization.
-/
import Canon.QuantumHyperbolic.StateSum
import Canon.Lemmas.SpineCalculus.Dilogarithm.Pentagon
import Canon.Lemmas.SpineCalculus.MoveVec

/-!
# Roots of brackets

Every bracket `b` of two points has a distinguished `N`-th root, an odd function of `b`.  The
roots of the numerators of an idealized tetrahedron are products of those of opposite edges, up to
signs, and the symmetrised dilogarithm does not see a common factor of the three roots.

## Main definitions

* `SpineCalculus.Dilogarithm.edgeRoot N b`: the root of a bracket.
* `SpineCalculus.Dilogarithm.quadRoot N x`: the three roots of the numerators of four points.

## Main results

* `SpineCalculus.Dilogarithm.rootOfFactors_eq`: the roots built from two factors.
* `SpineCalculus.Dilogarithm.dilogEntry_smul`: homogeneity.
-/

noncomputable section

open scoped Classical
open Finset QuantumHyperbolic Matrix

namespace SpineCalculus.Dilogarithm

variable (N : ℕ)

/-- The `N`-th root of a bracket which changes its sign with the bracket: the principal `2N`-th
root of the square, with the sign that makes it a root. -/
def edgeRoot (b : ℂ) : ℂ :=
  if ((b ^ 2) ^ ((1 : ℂ) / (2 * N))) ^ N = b then (b ^ 2) ^ ((1 : ℂ) / (2 * N))
  else -((b ^ 2) ^ ((1 : ℂ) / (2 * N)))

/-- The roots of the three numerators of four ordered points of the projective line, given by
lifts to `ℂ²`: the products of the roots of the brackets of opposite edges. -/
def quadRoot (x : Fin 4 → Fin 2 → ℂ) : Fin 3 → ℂ :=
  ![edgeRoot N (det2 (x 0) (x 1)) * edgeRoot N (det2 (x 2) (x 3)),
    edgeRoot N (det2 (x 1) (x 2)) * edgeRoot N (det2 (x 0) (x 3)),
    -(edgeRoot N (det2 (x 0) (x 2)) * edgeRoot N (det2 (x 1) (x 3)))]

variable {N}

/-- Multiplying by a sign commutes with taking odd powers. -/
theorem sign_mul_pow (hN : Odd N) {ε : ℂ} (hε : ε = 1 ∨ ε = -1) (b : ℂ) :
    (ε * b) ^ N = ε * b ^ N := by
  rcases hε with rfl | rfl <;> simp [hN.neg_pow]

/-- The root of a bracket is a root. -/
theorem edgeRoot_pow (hN : Odd N) (b : ℂ) : edgeRoot N b ^ N = b := by
  have hN0 : (2 * N : ℕ) ≠ 0 := by have := hN.pos; omega
  have e : ((1 : ℂ) / (2 * N)) = ((2 * N : ℕ) : ℂ)⁻¹ := by push_cast; simp
  have hr : (((b ^ 2) ^ ((1 : ℂ) / (2 * N))) ^ N) ^ 2 = b ^ 2 := by
    rw [← pow_mul, e, mul_comm N 2, Complex.cpow_nat_inv_pow _ hN0]
  rw [edgeRoot]
  split_ifs with h
  · exact h
  · rw [hN.neg_pow, (sq_eq_sq_iff_eq_or_eq_neg.1 hr).resolve_left h, neg_neg]

/-- The root of a bracket vanishes only with it. -/
theorem edgeRoot_ne_zero (hN : Odd N) {b : ℂ} (hb : b ≠ 0) : edgeRoot N b ≠ 0 := fun h =>
  hb (by rw [← edgeRoot_pow hN b, h, zero_pow hN.pos.ne'])

/-- Two numbers equal up to sign with equal odd powers are equal. -/
theorem eq_of_sq_eq_of_pow_eq (hN : Odd N) {a b : ℂ} (h2 : a ^ 2 = b ^ 2) (h : a ^ N = b ^ N) :
    a = b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with rfl | rfl
  · rfl
  · rw [hN.neg_pow, neg_eq_self] at h
    have hb : b = 0 := pow_eq_zero_iff hN.pos.ne' |>.1 h
    simp [hb]

/-- The square of the root of a bracket depends on the square of the bracket alone. -/
theorem edgeRoot_sq (b : ℂ) :
    edgeRoot N b ^ 2 = ((b ^ 2) ^ ((1 : ℂ) / (2 * N))) ^ 2 := by
  rw [edgeRoot]; split_ifs <;> simp

/-- The root of `± b c` built from its two factors is the product of their roots with that
sign. -/
theorem rootOfFactors_eq (hN : Odd N) {ε : ℂ} (hε : ε = 1 ∨ ε = -1) (b c : ℂ) :
    rootOfFactors N (ε * (b * c)) b c = ε * (edgeRoot N b * edgeRoot N c) := by
  have h2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hp : (ε * (edgeRoot N b * edgeRoot N c)) ^ N = ε * (b * c) := by
    rw [sign_mul_pow hN hε, mul_pow, edgeRoot_pow hN, edgeRoot_pow hN]
  set r := (b ^ 2) ^ ((1 : ℂ) / (2 * N)) * (c ^ 2) ^ ((1 : ℂ) / (2 * N)) with hr
  have hsq : (ε * (edgeRoot N b * edgeRoot N c)) ^ 2 = r ^ 2 := by
    rw [mul_pow, mul_pow, edgeRoot_sq, edgeRoot_sq, h2, one_mul, hr, mul_pow]
  simp only [rootOfFactors, ← hr]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with e | e
  · rw [if_pos (e ▸ hp), e]
  · split_ifs with h h'
    · exact eq_of_sq_eq_of_pow_eq hN hsq.symm (h.trans hp.symm)
    · exact e.symm
    · exact absurd (e ▸ hp) h'

/-- The root of a bracket is an odd function of it. -/
theorem edgeRoot_neg (hN : Odd N) (b : ℂ) : edgeRoot N (-b) = -edgeRoot N b :=
  eq_of_sq_eq_of_pow_eq hN (by rw [neg_sq, edgeRoot_sq, edgeRoot_sq, neg_sq])
    (by rw [hN.neg_pow, edgeRoot_pow hN, edgeRoot_pow hN])

/-- The powers of the roots of the numerators have sum zero: the relation of Plücker. -/
theorem quadRoot_pow_sum (hN : Odd N) (x : Fin 4 → Fin 2 → ℂ) :
    quadRoot N x 0 ^ N + quadRoot N x 1 ^ N + quadRoot N x 2 ^ N = 0 := by
  simp only [quadRoot, Matrix.cons_val, hN.neg_pow, mul_pow, edgeRoot_pow hN]
  linear_combination det2_plucker (x 0) (x 1) (x 2) (x 3)

/-- The roots of the numerators of four points in general position are not zero. -/
theorem quadRoot_ne_zero (hN : Odd N) {x : Fin 4 → Fin 2 → ℂ}
    (hx : ∀ a b, a ≠ b → det2 (x a) (x b) ≠ 0) (i : Fin 3) : quadRoot N x i ≠ 0 := by
  have h : ∀ a b, a ≠ b → edgeRoot N (det2 (x a) (x b)) ≠ 0 := fun a b hab =>
    edgeRoot_ne_zero hN (hx a b hab)
  fin_cases i <;> simp [quadRoot, h]

variable [NeZero N]

/-- The symmetrised dilogarithm is homogeneous of degree zero in the roots. -/
theorem dilogEntry_smul (P : Prop) [Decidable P] {l : ℂ} (hl : l ≠ 0) (q : Fin 3 → ℂ) (c₀ c₁ : ℤ)
    (α β γ δ : ZMod N) :
    dilogEntry N P (fun i => l * q i) c₀ c₁ α β γ δ = dilogEntry N P q c₀ c₁ α β γ δ := by
  have hr : ∀ a b : ℂ, l * a / (l * b) = a / b := fun a b => mul_div_mul_left a b hl
  have hω : ∀ a b c : ℂ, ∀ n : ZMod N, omega N (l * a) (l * b) (l * c) n = omega N a b c n :=
    fun a b c n => by rw [omega_eq_ratio, omega_eq_ratio a b c, hr, hr]
  have hneg : ∀ a : ℂ, -(l * a) = l * -a := fun a => (mul_neg l a).symm
  simp only [dilogEntry, chargeScalar, chargeKernel, matrixDilog, matrixDilogInv, hneg, hr, hω,
    mul_div_assoc l]

end SpineCalculus.Dilogarithm

end
