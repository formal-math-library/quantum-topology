/-
The presentation of the quantum group of `sl₂`: relations and universal property.
-/
import Canon.QuantumGroup.QuantumSlTwo
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The presentation of `U_q(sl₂)`

The relations between the generators of `QuantumGroup.QuantumSlTwo q`, in the form of the
definition and in the form without inverses that is used in computations, and its universal
property: algebra maps out of it are the quadruples of elements that satisfy the relations.

## Main definitions and results

* `QuantumGroup.QuantumSlTwo.lift`: the algebra map that a quadruple satisfying the relations
  defines.
* `QuantumGroup.QuantumSlTwo.algHom_ext`: two algebra maps agreeing on `E`, `F`, `K` are equal.
* `QuantumGroup.QuantumSlTwo.adjoin_eq_top`: the four generators generate the algebra.
* `QuantumGroup.QuantumSlTwo.commute_of_generators`: an element commuting with `E`, `F`, `K` is
  central.
-/

universe u v

namespace QuantumGroup

namespace QuantumSlTwo

variable {k : Type u} [Field k] (q : kˣ)

/-- The quotient map onto the quantum group is surjective. -/
theorem mk_surjective : Function.Surjective (mk q) :=
  RingQuot.mkAlgHom_surjective k (rel q)

/-- The quotient map identifies the two sides of each relation. -/
theorem mk_rel {a b : FreeAlgebra k (Fin 4)} (h : rel q a b) : mk q a = mk q b :=
  RingQuot.mkAlgHom_rel k h

/-- `K K⁻¹ = 1` in the quantum group of `sl₂`. -/
theorem K_mul_Kinv : K q * Kinv q = 1 := by
  simpa [K, Kinv] using mk_rel q (Or.inl ⟨rfl, rfl⟩)

/-- `K⁻¹ K = 1` in the quantum group of `sl₂`. -/
theorem Kinv_mul_K : Kinv q * K q = 1 := by
  simpa [K, Kinv] using mk_rel q (Or.inr (Or.inl ⟨rfl, rfl⟩))

/-- `K E K⁻¹ = q² E` in the quantum group of `sl₂`. -/
theorem K_mul_E_mul_Kinv : K q * E q * Kinv q = (q : k) ^ 2 • E q := by
  simpa [K, Kinv, E] using mk_rel q (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

/-- `K F K⁻¹ = q⁻² F` in the quantum group of `sl₂`. -/
theorem K_mul_F_mul_Kinv : K q * F q * Kinv q = (q : k) ^ (-2 : ℤ) • F q := by
  simpa [K, Kinv, F] using mk_rel q (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))

/-- `E F - F E = (K - K⁻¹) / (q - q⁻¹)` in the quantum group of `sl₂`. -/
theorem E_mul_F_sub_F_mul_E :
    E q * F q - F q * E q = ((q : k) - (q : k)⁻¹)⁻¹ • (K q - Kinv q) := by
  simpa [K, Kinv, E, F] using mk_rel q (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))

/-- `K E = q² E K` in the quantum group of `sl₂`. -/
theorem K_mul_E : K q * E q = (q : k) ^ 2 • (E q * K q) := by
  have h := congrArg (· * K q) (K_mul_E_mul_Kinv q)
  simpa only [mul_assoc, Kinv_mul_K, mul_one, smul_mul_assoc] using h

/-- `K F = q⁻² F K` in the quantum group of `sl₂`. -/
theorem K_mul_F : K q * F q = (q : k) ^ (-2 : ℤ) • (F q * K q) := by
  have h := congrArg (· * K q) (K_mul_F_mul_Kinv q)
  simpa only [mul_assoc, Kinv_mul_K, mul_one, smul_mul_assoc] using h

variable {q} in
/-- For `q` other than `1` and `-1`, the scalar `q - q⁻¹` is not zero. -/
theorem sub_inv_ne_zero (h₁ : q ≠ 1) (h₂ : q ≠ -1) : (q : k) - (q : k)⁻¹ ≠ 0 := by
  intro h
  have hq : (q : k) ≠ 0 := q.ne_zero
  have h' : ((q : k) - 1) * ((q : k) + 1) = 0 := by
    field_simp at h
    linear_combination h
  rcases mul_eq_zero.mp h' with h | h
  · exact h₁ (Units.ext (by simpa using sub_eq_zero.mp h))
  · exact h₂ (Units.ext (by simpa using eq_neg_of_add_eq_zero_left h))

variable {q} in
/-- For `q` other than `1` and `-1`, the commutator relation without a denominator:
`(q - q⁻¹) (E F - F E) = K - K⁻¹`. -/
theorem sub_inv_smul_commutator (h₁ : q ≠ 1) (h₂ : q ≠ -1) :
    ((q : k) - (q : k)⁻¹) • (E q * F q - F q * E q) = K q - Kinv q := by
  rw [E_mul_F_sub_F_mul_E, smul_smul, mul_inv_cancel₀ (sub_inv_ne_zero h₁ h₂), one_smul]

section lift

variable {A : Type v} [Ring A] [Algebra k A]

/-- The universal property of the quantum group of `sl₂`: elements `e`, `f`, `κ`, `κ'` of a
`k`-algebra that satisfy its defining relations are the images of `E`, `F`, `K`, `K⁻¹` under an
algebra map. -/
noncomputable def lift (e f κ κ' : A) (h₁ : κ * κ' = 1) (h₂ : κ' * κ = 1)
    (h₃ : κ * e * κ' = (q : k) ^ 2 • e) (h₄ : κ * f * κ' = (q : k) ^ (-2 : ℤ) • f)
    (h₅ : e * f - f * e = ((q : k) - (q : k)⁻¹)⁻¹ • (κ - κ')) : QuantumSlTwo q →ₐ[k] A :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k ![e, f, κ, κ'], by
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simpa using h₁
    · simpa using h₂
    · simpa using h₃
    · simpa using h₄
    · simpa using h₅⟩

variable (e f κ κ' : A) (h₁ : κ * κ' = 1) (h₂ : κ' * κ = 1)
  (h₃ : κ * e * κ' = (q : k) ^ 2 • e) (h₄ : κ * f * κ' = (q : k) ^ (-2 : ℤ) • f)
  (h₅ : e * f - f * e = ((q : k) - (q : k)⁻¹)⁻¹ • (κ - κ'))

/-- The lift, on the class of an element of the free algebra. -/
theorem lift_mk (x : FreeAlgebra k (Fin 4)) :
    lift q e f κ κ' h₁ h₂ h₃ h₄ h₅ (mk q x) = FreeAlgebra.lift k ![e, f, κ, κ'] x :=
  RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ x

/-- The lift sends `E` to `e`. -/
@[simp]
theorem lift_E : lift q e f κ κ' h₁ h₂ h₃ h₄ h₅ (E q) = e := by
  simp [E, lift_mk]

/-- The lift sends `F` to `f`. -/
@[simp]
theorem lift_F : lift q e f κ κ' h₁ h₂ h₃ h₄ h₅ (F q) = f := by
  simp [F, lift_mk]

/-- The lift sends `K` to `κ`. -/
@[simp]
theorem lift_K : lift q e f κ κ' h₁ h₂ h₃ h₄ h₅ (K q) = κ := by
  simp [K, lift_mk]

/-- The lift sends `K⁻¹` to `κ'`. -/
@[simp]
theorem lift_Kinv : lift q e f κ κ' h₁ h₂ h₃ h₄ h₅ (Kinv q) = κ' := by
  simp [Kinv, lift_mk]

variable {q} in
/-- Two algebra maps out of the quantum group of `sl₂` that agree on `E`, `F` and `K` are
equal. -/
theorem algHom_ext {φ ψ : QuantumSlTwo q →ₐ[k] A} (hE : φ (E q) = ψ (E q))
    (hF : φ (F q) = ψ (F q)) (hK : φ (K q) = ψ (K q)) : φ = ψ := by
  have hKinv : φ (Kinv q) = ψ (Kinv q) := by
    calc φ (Kinv q) = φ (Kinv q) * (ψ (K q) * ψ (Kinv q)) := by
          rw [← map_mul, K_mul_Kinv, map_one, mul_one]
      _ = φ (Kinv q) * φ (K q) * ψ (Kinv q) := by rw [hK, mul_assoc]
      _ = ψ (Kinv q) := by rw [← map_mul, Kinv_mul_K, map_one, one_mul]
  apply RingQuot.ringQuot_ext' k (s := rel q)
  apply FreeAlgebra.hom_ext
  funext i
  fin_cases i
  · exact hE
  · exact hF
  · exact hK
  · exact hKinv

end lift

/-- The four generators generate the quantum group of `sl₂` as an algebra. -/
theorem adjoin_eq_top :
    Algebra.adjoin k {E q, F q, K q, Kinv q} = (⊤ : Subalgebra k (QuantumSlTwo q)) := by
  refine top_unique fun x _ => ?_
  obtain ⟨y, rfl⟩ := mk_surjective q x
  clear * -
  induction y using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
  | grade1 i =>
    refine Algebra.subset_adjoin ?_
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  | mul a b ha hb => rw [map_mul]; exact Subalgebra.mul_mem _ ha hb
  | add a b ha hb => rw [map_add]; exact Subalgebra.add_mem _ ha hb

/-- An element that commutes with `E`, `F` and `K` is central in the quantum group of `sl₂`. -/
theorem commute_of_generators {z : QuantumSlTwo q} (hE : Commute z (E q))
    (hF : Commute z (F q)) (hK : Commute z (K q)) (x : QuantumSlTwo q) : Commute z x := by
  have hKinv : Commute z (Kinv q) := by
    have h : Kinv q * (z * K q) * Kinv q = Kinv q * (K q * z) * Kinv q := by rw [hK.eq]
    have h' : Kinv q * z = z * Kinv q := by
      simpa only [mul_assoc, K_mul_Kinv, mul_one, ← mul_assoc (Kinv q) (K q), Kinv_mul_K,
        one_mul] using h
    exact h'.symm
  obtain ⟨y, rfl⟩ := mk_surjective q x
  induction y using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right r z
  | grade1 i =>
    fin_cases i
    · exact hE
    · exact hF
    · exact hK
    · exact hKinv
  | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb
  | add a b ha hb => rw [map_add]; exact ha.add_right hb

end QuantumSlTwo

end QuantumGroup
