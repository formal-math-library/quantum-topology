/-
The quantum torus of the ideal triangle: generators, relations and presentation.
-/
import Canon.Skein.TriangleQuantumTorus
import Canon.Lemmas.QuantumTorus.Presentation
import Mathlib.LinearAlgebra.Basis.SMul

/-!
# The presentation of the quantum torus of the ideal triangle

The quantum torus of the ideal triangle is `Skein.QuantumTorus R q Skein.triangleTorusForm`, the
quantum torus of `ℤ³` for the form `-(k₀ l₁ + k₁ l₂ + k₂ l₀)`.  Its elements `α`, `β`, `γ`, the
monomials of the three basis vectors, are invertible and satisfy `q αβ = βα`, `q βγ = γβ`,
`q γα = αγ`, and the algebra is presented by these generators and relations.

## Main results

* `Skein.TriangleQuantumTorus.smul_e_single_mul_e_single`: the three relations.
* `Skein.TriangleQuantumTorus.e_eq_smul_zpow`: the monomial of `k` is
  `q ^ (k₀ k₁ + k₁ k₂) • α ^ k₀ β ^ k₁ γ ^ k₂`.
* `Skein.TriangleQuantumTorus.lift`, `lift_e_single`: the algebra map given by three units
  with the three relations; with `Skein.QuantumTorus.algHom_ext_single` this is the universal
  property of the presentation.
-/

namespace Skein

/-- The value of the form of the triangle torus. -/
theorem triangleTorusForm_apply (k l : Fin 3 → ℤ) :
    triangleTorusForm k l = -(k 0 * l 1 + k 1 * l 2 + k 2 * l 0) :=
  rfl

/-- The form of the triangle torus on multiples of basis vectors: the vector `i` is paired with
the vector `i + 1` only. -/
theorem triangleTorusForm_single_single (i j : Fin 3) (a b : ℤ) :
    triangleTorusForm (Pi.single i a) (Pi.single j b) = if j = i + 1 then -(a * b) else 0 := by
  rw [triangleTorusForm_apply]
  fin_cases i <;> fin_cases j <;> simp

namespace TriangleQuantumTorus

open QuantumTorus

variable {R : Type*} [CommRing R] {q : Rˣ}

/-- The three relations of the triangle torus: `q • (x i * x (i + 1)) = x (i + 1) * x i` for the
monomials `x i` of the basis vectors, that is `q αβ = βα`, `q βγ = γβ` and `q γα = αγ`. -/
theorem smul_e_single_mul_e_single (i : Fin 3) :
    (q : R) • (e q triangleTorusForm (Pi.single i 1) *
        e q triangleTorusForm (Pi.single (i + 1) 1)) =
      e q triangleTorusForm (Pi.single (i + 1) 1) * e q triangleTorusForm (Pi.single i 1) := by
  have hi : ¬ i = i + 1 + 1 := by revert i; decide
  rw [e_mul_e, e_mul_e, triangleTorusForm_single_single, triangleTorusForm_single_single,
    if_pos rfl, if_neg hi, zpow_zero, Units.val_one, one_smul, smul_smul, mul_one,
    ← Units.val_mul, zpow_neg, zpow_one, mul_inv_cancel, Units.val_one, one_smul, add_comm]

/-- The form of the triangle torus vanishes on the pairs of equal multiples of a basis
vector. -/
theorem triangleTorusForm_single_self (i : Fin 3) (a b : ℤ) :
    triangleTorusForm (Pi.single i a) (Pi.single i b) = 0 := by
  rw [triangleTorusForm_single_single, if_neg (by revert i; decide)]

/-- The powers of the monomial of a basis vector are the monomials of its multiples. -/
theorem eUnit_single_zpow (i : Fin 3) (n : ℤ) :
    eUnit (R := R) q triangleTorusForm (Pi.single i 1) ^ n =
      eUnit q triangleTorusForm (Pi.single i n) := by
  rw [eUnit_zpow _ (triangleTorusForm_single_self i 1 1)]
  congr 1
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- The monomial of `k` in the generators:
`e k = q ^ (k₀ k₁ + k₁ k₂) • α ^ k₀ β ^ k₁ γ ^ k₂`. -/
theorem e_eq_smul_zpow (k : Fin 3 → ℤ) :
    e q triangleTorusForm k = ((q ^ (k 0 * k 1 + k 1 * k 2) : Rˣ) : R) •
      ((eUnit q triangleTorusForm (Pi.single 0 1) ^ k 0 *
          eUnit q triangleTorusForm (Pi.single 1 1) ^ k 1 *
          eUnit q triangleTorusForm (Pi.single 2 1) ^ k 2 : (QuantumTorus R q triangleTorusForm)ˣ) :
        QuantumTorus R q triangleTorusForm) := by
  have hk : (Pi.single 0 (k 0) + Pi.single 1 (k 1) + Pi.single 2 (k 2) : Fin 3 → ℤ) = k := by
    funext j
    fin_cases j <;> simp
  have hform : triangleTorusForm (Pi.single 0 (k 0) + Pi.single 1 (k 1)) (Pi.single 2 (k 2)) =
      -(k 1 * k 2) := by
    rw [triangleTorusForm_apply]
    simp
  have hform' : triangleTorusForm (Pi.single 0 (k 0)) (Pi.single 1 (k 1)) = -(k 0 * k 1) := by
    rw [triangleTorusForm_single_single, if_pos (by decide)]
  rw [eUnit_single_zpow, eUnit_single_zpow, eUnit_single_zpow, Units.val_mul, Units.val_mul,
    coe_eUnit, coe_eUnit, coe_eUnit, e_mul_e, smul_mul_assoc, e_mul_e, hk, hform', hform,
    zpow_smul_zpow_smul, zpow_smul_zpow_smul]
  have h0 : k 0 * k 1 + k 1 * k 2 + -(k 0 * k 1) + -(k 1 * k 2) = 0 := by ring
  rw [h0, zpow_zero, Units.val_one, one_smul]

section Lift

variable {B : Type*} [Ring B] [Algebra R B]

/-- The product of two ordered monomials in three units `u 0`, `u 1`, `u 2` of an algebra that
satisfy the relations of the triangle torus, `q • (u i * u (i + 1)) = u (i + 1) * u i`. -/
theorem zpow_mul_zpow_mul_zpow_mul (u : Fin 3 → Bˣ)
    (h : ∀ i, (q : R) • ((u i : B) * u (i + 1)) = (u (i + 1) : B) * u i) (k l : Fin 3 → ℤ) :
    ((u 0 ^ k 0 * u 1 ^ k 1 * u 2 ^ k 2 : Bˣ) : B) *
        ((u 0 ^ l 0 * u 1 ^ l 1 * u 2 ^ l 2 : Bˣ) : B) =
      ((q ^ (k 1 * l 0 + k 2 * l 1 - k 2 * l 0) : Rˣ) : R) •
        ((u 0 ^ (k 0 + l 0) * u 1 ^ (k 1 + l 1) * u 2 ^ (k 2 + l 2) : Bˣ) : B) := by
  have h10 : (u 1 : B) * u 0 = ((q ^ (1 : ℤ) : Rˣ) : R) • ((u 0 : B) * u 1) := by
    rw [zpow_one]
    exact (h 0).symm
  have h21 : (u 2 : B) * u 1 = ((q ^ (1 : ℤ) : Rˣ) : R) • ((u 1 : B) * u 2) := by
    rw [zpow_one]
    exact (h 1).symm
  have h20 : (u 2 : B) * u 0 = ((q ^ (-1 : ℤ) : Rˣ) : R) • ((u 0 : B) * u 2) := by
    have h2 : (q : R) • ((u 2 : B) * u 0) = (u 0 : B) * u 2 := h 2
    rw [← h2, smul_smul, zpow_neg_one, Units.inv_mul, one_smul]
  have hyx := zpow_mul_zpow_of_mul q (u 1) (u 0) 1 h10 (k 1) (l 0)
  have hzy := zpow_mul_zpow_of_mul q (u 2) (u 1) 1 h21 (k 2) (l 1)
  have hzx := zpow_mul_zpow_of_mul q (u 2) (u 0) (-1) h20 (k 2) (l 0)
  simp only [Units.val_mul, zpow_add]
  generalize ((u 0 ^ k 0 : Bˣ) : B) = x at *
  generalize ((u 1 ^ k 1 : Bˣ) : B) = y at *
  generalize ((u 2 ^ k 2 : Bˣ) : B) = z at *
  generalize ((u 0 ^ l 0 : Bˣ) : B) = x' at *
  generalize ((u 1 ^ l 1 : Bˣ) : B) = y' at *
  generalize ((u 2 ^ l 2 : Bˣ) : B) = z' at *
  calc x * y * z * (x' * y' * z') = x * y * (z * x') * y' * z' := by simp only [mul_assoc]
    _ = ((q ^ (k 2 * l 0 * -1) : Rˣ) : R) • (x * (y * x') * (z * y') * z') := by
        rw [hzx]
        simp only [mul_assoc, smul_mul_assoc, mul_smul_comm]
    _ = ((q ^ (k 1 * l 0 + k 2 * l 1 - k 2 * l 0) : Rˣ) : R) • (x * x' * (y * y') * (z * z')) := by
        rw [hyx, hzy]
        simp only [mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
        congr 1
        rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
        congr 2
        ring

/-- The triangle torus is presented by its three invertible generators and the three relations:
units `u 0`, `u 1`, `u 2` of an `R`-algebra with `q • (u i * u (i + 1)) = u (i + 1) * u i`
define an algebra map that sends the monomial of `k` to
`q ^ (k₀ k₁ + k₁ k₂) • u 0 ^ k₀ * u 1 ^ k₁ * u 2 ^ k₂`. -/
noncomputable def lift (u : Fin 3 → Bˣ)
    (h : ∀ i, (q : R) • ((u i : B) * u (i + 1)) = (u (i + 1) : B) * u i) :
    QuantumTorus R q triangleTorusForm →ₐ[R] B :=
  QuantumTorus.lift
    (fun k => ((q ^ (k 0 * k 1 + k 1 * k 2) : Rˣ) : R) •
      ((u 0 ^ k 0 * u 1 ^ k 1 * u 2 ^ k 2 : Bˣ) : B))
    (fun k l => by
      rw [smul_mul_smul_comm, zpow_mul_zpow_mul_zpow_mul u h, smul_smul, smul_smul,
        triangleTorusForm_apply]
      simp only [Pi.add_apply]
      congr 1
      rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add, ← zpow_add]
      congr 2
      ring)
    (by simp)

/-- `lift u h` sends the monomial of `k` to
`q ^ (k₀ k₁ + k₁ k₂) • u 0 ^ k₀ * u 1 ^ k₁ * u 2 ^ k₂`. -/
theorem lift_e (u : Fin 3 → Bˣ)
    (h : ∀ i, (q : R) • ((u i : B) * u (i + 1)) = (u (i + 1) : B) * u i) (k : Fin 3 → ℤ) :
    lift u h (e q triangleTorusForm k) = ((q ^ (k 0 * k 1 + k 1 * k 2) : Rˣ) : R) •
      ((u 0 ^ k 0 * u 1 ^ k 1 * u 2 ^ k 2 : Bˣ) : B) :=
  QuantumTorus.lift_e _ _ _ k

/-- `lift u h` sends the generator `i` to `u i`. -/
theorem lift_e_single (u : Fin 3 → Bˣ)
    (h : ∀ i, (q : R) • ((u i : B) * u (i + 1)) = (u (i + 1) : B) * u i) (i : Fin 3) :
    lift u h (e q triangleTorusForm (Pi.single i 1)) = u i := by
  rw [lift_e]
  fin_cases i <;> simp

/-- The rotation of the triangle torus: the algebra map that sends the generator `i` to the
generator `i + 1`, that is `α ↦ β ↦ γ ↦ α`. -/
noncomputable def rotation (q : Rˣ) :
    QuantumTorus R q triangleTorusForm →ₐ[R] QuantumTorus R q triangleTorusForm :=
  lift (fun i => eUnit q triangleTorusForm (Pi.single (i + 1) 1))
    fun i => smul_e_single_mul_e_single (i + 1)

/-- The rotation sends the generator `i` to the generator `i + 1`. -/
theorem rotation_e_single (i : Fin 3) :
    rotation q (e q triangleTorusForm (Pi.single i 1)) =
      e q triangleTorusForm (Pi.single (i + 1) 1) :=
  lift_e_single _ _ i

/-- The rotation of the triangle torus has order three. -/
theorem rotation_comp_rotation_comp_rotation :
    (rotation q).comp ((rotation q).comp (rotation q)) =
      AlgHom.id R (QuantumTorus R q triangleTorusForm) := by
  refine algHom_ext_single q triangleTorusForm fun i => ?_
  have hi : i + 1 + 1 + 1 = i := by revert i; decide
  rw [AlgHom.comp_apply, AlgHom.comp_apply, rotation_e_single, rotation_e_single,
    rotation_e_single, hi, AlgHom.id_apply]

end Lift

/-- The basis of the triangle torus formed by the ordered monomials `α ^ k₀ β ^ k₁ γ ^ k₂`. -/
noncomputable def monomialBasis (q : Rˣ) :
    Module.Basis (Fin 3 → ℤ) R (QuantumTorus R q triangleTorusForm) :=
  (basis q triangleTorusForm).unitsSMul fun k => q ^ (-(k 0 * k 1 + k 1 * k 2))

/-- The vectors of `monomialBasis` are the ordered monomials in the generators. -/
theorem monomialBasis_apply (k : Fin 3 → ℤ) :
    monomialBasis q k =
      ((eUnit q triangleTorusForm (Pi.single 0 1) ^ k 0 *
          eUnit q triangleTorusForm (Pi.single 1 1) ^ k 1 *
          eUnit q triangleTorusForm (Pi.single 2 1) ^ k 2 : (QuantumTorus R q triangleTorusForm)ˣ) :
        QuantumTorus R q triangleTorusForm) := by
  rw [monomialBasis, Module.Basis.unitsSMul_apply, basis_apply, e_eq_smul_zpow, Units.smul_def,
    zpow_smul_zpow_smul, neg_add_cancel, zpow_zero, Units.val_one, one_smul]

/-- Two different generators of the triangle torus do not commute, unless `q = 1`. -/
theorem e_single_mul_e_single_ne (hq : (q : R) ≠ 1) {i j : Fin 3} (hij : i ≠ j) :
    e q triangleTorusForm (Pi.single i 1) * e q triangleTorusForm (Pi.single j 1) ≠
      e q triangleTorusForm (Pi.single j 1) * e q triangleTorusForm (Pi.single i 1) := by
  intro h
  rw [e_mul_e, e_mul_e, add_comm (Pi.single j 1), triangleTorusForm_single_single,
    triangleTorusForm_single_single] at h
  have h1 := congrArg
    (fun x => (basis q triangleTorusForm).repr x (Pi.single i 1 + Pi.single j 1)) h
  simp only [map_smul, repr_e, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul,
    mul_one] at h1
  have hinv : ((q ^ (-((1 : ℤ) * 1)) : Rˣ) : R) ≠ 1 := fun h2 => hq (by
    have h3 : (q : R) * ((q ^ (-((1 : ℤ) * 1)) : Rˣ) : R) = 1 := by
      rw [← Units.val_mul, mul_one, zpow_neg, zpow_one, mul_inv_cancel, Units.val_one]
    rw [h2, mul_one] at h3
    exact h3)
  have hcases : ∀ i j : Fin 3, i ≠ j →
      (j = i + 1 ∧ ¬ i = j + 1) ∨ (¬ j = i + 1 ∧ i = j + 1) := by decide
  rcases hcases i j hij with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · rw [if_pos h2, if_neg h3, zpow_zero, Units.val_one] at h1
    exact hinv h1
  · rw [if_neg h2, if_pos h3, zpow_zero, Units.val_one] at h1
    exact hinv h1.symm

end TriangleQuantumTorus

end Skein
