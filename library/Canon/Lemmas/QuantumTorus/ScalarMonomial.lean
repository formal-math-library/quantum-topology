/-
Non-zero multiples of generators of a quantum torus.
-/
import Canon.Lemmas.Skein.QuantumTorus
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Field.Basic

/-!
# Scalar monomials

An element of a quantum torus is a scalar monomial of exponent `a` if it is a non-zero multiple
of `e a`.  These are units, exponents add under multiplication and change sign under inversion, so
an algebra map that sends units to scalar monomials does so for their products of powers.
-/

namespace Skein.QuantumTorus

variable {k : Type*} [Field k] {q : kˣ} {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ}

/-- The element is a non-zero multiple of `e a`. -/
def IsScalarMonomial (x : QuantumTorus k q ω) (a : Λ) : Prop :=
  ∃ c : k, c ≠ 0 ∧ x = c • e q ω a

/-- The unit is the monomial of exponent `0`. -/
theorem isScalarMonomial_one : IsScalarMonomial (1 : QuantumTorus k q ω) 0 :=
  ⟨1, one_ne_zero, by rw [e_zero, one_smul]⟩

/-- Exponents add under multiplication. -/
theorem IsScalarMonomial.mul {x y : QuantumTorus k q ω} {a b : Λ} (hx : IsScalarMonomial x a)
    (hy : IsScalarMonomial y b) : IsScalarMonomial (x * y) (a + b) := by
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨d, hd, rfl⟩ := hy
  refine ⟨c * d * ((q ^ ω a b : kˣ) : k), mul_ne_zero (mul_ne_zero hc hd) (Units.ne_zero _), ?_⟩
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, e_mul_e, smul_smul]

/-- The inverse of a unit that is a scalar monomial is one of the opposite exponent. -/
theorem IsScalarMonomial.inv {u : (QuantumTorus k q ω)ˣ} {a : Λ}
    (hu : IsScalarMonomial (u : QuantumTorus k q ω) a) :
    IsScalarMonomial ((u⁻¹ : (QuantumTorus k q ω)ˣ) : QuantumTorus k q ω) (-a) := by
  obtain ⟨c, hc, hu⟩ := hu
  refine ⟨c⁻¹ * ((q ^ ω a a : kˣ) : k), mul_ne_zero (inv_ne_zero hc) (Units.ne_zero _), ?_⟩
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [hu, smul_mul_assoc, mul_smul_comm, e_mul_e_neg, smul_smul, smul_smul,
    ← mul_assoc c, mul_inv_cancel₀ hc, one_mul, ← Units.val_mul, ← zpow_add, add_neg_cancel,
    zpow_zero, Units.val_one, one_smul]

/-- Exponents multiply under integer powers. -/
theorem IsScalarMonomial.zpow {u : (QuantumTorus k q ω)ˣ} {a : Λ}
    (hu : IsScalarMonomial (u : QuantumTorus k q ω) a) (m : ℤ) :
    IsScalarMonomial ((u ^ m : (QuantumTorus k q ω)ˣ) : QuantumTorus k q ω) (m • a) := by
  induction m using Int.induction_on with
  | zero => simpa using isScalarMonomial_one (q := q) (ω := ω)
  | succ m ih => rw [zpow_add_one, add_smul, one_smul, Units.val_mul]; exact ih.mul hu
  | pred m ih =>
    rw [zpow_sub_one, sub_smul, one_smul, sub_eq_add_neg, Units.val_mul]
    exact ih.mul hu.inv

/-- An algebra map that sends units to scalar monomials sends an ordered product of their powers
to the scalar monomial of the combination. -/
theorem isScalarMonomial_map_prod {A : Type*} [Ring A] [Algebra k A]
    (g : A →ₐ[k] QuantumTorus k q ω) {N : ℕ} {U : Fin N → Aˣ} {x : Fin N → Λ}
    (hU : ∀ i, IsScalarMonomial (g (U i : A)) (x i)) (a : Fin N → ℤ) :
    IsScalarMonomial (g (((List.ofFn fun i => U i ^ a i).prod : Aˣ) : A)) (∑ i, a i • x i) := by
  induction N with
  | zero => simpa using isScalarMonomial_one (q := q) (ω := ω)
  | succ N ih =>
    rw [List.ofFn_succ, List.prod_cons, Units.val_mul, map_mul, Fin.sum_univ_succ]
    refine IsScalarMonomial.mul ?_ (ih (fun i => hU i.succ) fun i => a i.succ)
    have h : IsScalarMonomial
        ((Units.map (g : A →* QuantumTorus k q ω) (U 0) : (QuantumTorus k q ω)ˣ) :
          QuantumTorus k q ω) (x 0) := hU 0
    have h' := h.zpow (a 0)
    rw [← map_zpow] at h'
    exact h'

end Skein.QuantumTorus
