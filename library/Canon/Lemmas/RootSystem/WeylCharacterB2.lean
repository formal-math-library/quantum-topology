/-
The Weyl group, the Weyl alternants and the characters of the fundamental weights in type `B₂`.
-/
import Canon.Lemmas.RootSystem.WeylCharacter
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Ring

/-!
# Weyl alternants and Weyl characters in type `B₂`

Let `C` be a Cartan datum on `Fin 2` with Cartan matrix `!![2, -2; -1, 2]`, the type `B₂` of
`𝔰𝔬₅` with the first simple root short: in the coordinates of the fundamental weights the simple
roots are `α₀ = (2, -1)` and `α₁ = (-2, 2)`.  The Weyl group consists of the eight words
`weylEltOfTypeB2 C k` (`card_weylGroup_of_typeB2`), the alternants are given by
`weylAlternant_of_typeB2`, and the characters of the two fundamental weights are those of the
spin representation, with the four weights `(1, 0)`, `(-1, 1)`, `(1, -1)`, `(-1, 0)`, and of the
vector representation, with the five weights `(0, 1)`, `(2, -1)`, `(0, 0)`, `(-2, 1)`, `(0, -1)`
(`weylCharacter_spin_of_typeB2`, `weylCharacter_vector_of_typeB2`).
-/

namespace QuantumGroup

namespace CartanDatum

section TypeB2

variable (C : CartanDatum (Fin 2))

/-- The first simple reflection of type `B₂` in coordinates: `(a, b) ↦ (-a, a + b)`. -/
theorem simpleReflection_zero_of_typeB2 (hC : C.cartan = !![2, -2; -1, 2]) (x : Fin 2 → ℤ) :
    C.simpleReflection 0 x = ![-x 0, x 0 + x 1] := by
  funext j
  fin_cases j <;> simp [simpleReflection, simpleRoot, hC] <;> ring

/-- The second simple reflection of type `B₂` in coordinates: `(a, b) ↦ (a + 2 b, -b)`. -/
theorem simpleReflection_one_of_typeB2 (hC : C.cartan = !![2, -2; -1, 2]) (x : Fin 2 → ℤ) :
    C.simpleReflection 1 x = ![x 0 + 2 * x 1, -x 1] := by
  funext j
  fin_cases j <;> simp [simpleReflection, simpleRoot, hC] <;> ring

/-- Eight words in the simple reflections `s₀` and `s₁` of a Cartan datum of rank two: `1`,
`s₀`, `s₁`, `s₀ s₁`, `s₁ s₀`, `s₀ s₁ s₀`, `s₁ s₀ s₁` and `s₀ s₁ s₀ s₁`.  In type `B₂` they are
the elements of the Weyl group. -/
noncomputable def weylEltOfTypeB2 : Fin 8 → (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) :=
  ![1, C.simpleReflectionEquiv 0, C.simpleReflectionEquiv 1,
    C.simpleReflectionEquiv 0 * C.simpleReflectionEquiv 1,
    C.simpleReflectionEquiv 1 * C.simpleReflectionEquiv 0,
    C.simpleReflectionEquiv 0 * C.simpleReflectionEquiv 1 * C.simpleReflectionEquiv 0,
    C.simpleReflectionEquiv 1 * C.simpleReflectionEquiv 0 * C.simpleReflectionEquiv 1,
    C.simpleReflectionEquiv 0 * C.simpleReflectionEquiv 1 * C.simpleReflectionEquiv 0 *
      C.simpleReflectionEquiv 1]

/-- In type `B₂` the eight words act on a weight `(a, b)` by `(a, b)`, `(-a, a + b)`,
`(a + 2 b, -b)`, `(-a - 2 b, a + b)`, `(a + 2 b, -a - b)`, `(-a - 2 b, b)`, `(a, -a - b)` and
`(-a, -b)`. -/
theorem weylEltOfTypeB2_apply (hC : C.cartan = !![2, -2; -1, 2]) (k : Fin 8) (x : Fin 2 → ℤ) :
    C.weylEltOfTypeB2 k x = ![![x 0, x 1], ![-x 0, x 0 + x 1], ![x 0 + 2 * x 1, -x 1],
      ![-x 0 - 2 * x 1, x 0 + x 1], ![x 0 + 2 * x 1, -x 0 - x 1], ![-x 0 - 2 * x 1, x 1],
      ![x 0, -x 0 - x 1], ![-x 0, -x 1]] k := by
  funext j
  fin_cases k <;> fin_cases j <;>
    simp [weylEltOfTypeB2, LinearEquiv.mul_apply, C.simpleReflection_zero_of_typeB2 hC,
      C.simpleReflection_one_of_typeB2 hC] <;> ring

/-- The eight words lie in the Weyl group. -/
theorem weylEltOfTypeB2_mem (k : Fin 8) : C.weylEltOfTypeB2 k ∈ C.weylGroup := by
  have h0 := C.simpleReflectionEquiv_mem 0
  have h1 := C.simpleReflectionEquiv_mem 1
  fin_cases k
  · exact one_mem _
  · exact h0
  · exact h1
  · exact mul_mem h0 h1
  · exact mul_mem h1 h0
  · exact mul_mem (mul_mem h0 h1) h0
  · exact mul_mem (mul_mem h1 h0) h1
  · exact mul_mem (mul_mem (mul_mem h0 h1) h0) h1

/-- In type `B₂`, left multiplication by a simple reflection permutes the eight words. -/
theorem simpleReflectionEquiv_mul_weylEltOfTypeB2 (hC : C.cartan = !![2, -2; -1, 2])
    (i : Fin 2) (k : Fin 8) :
    C.simpleReflectionEquiv i * C.weylEltOfTypeB2 k = C.weylEltOfTypeB2
      ((![![1, 0, 3, 2, 5, 4, 7, 6], ![2, 4, 0, 6, 1, 7, 3, 5]] : Fin 2 → Fin 8 → Fin 8) i k) := by
  refine LinearEquiv.ext fun x => ?_
  rw [LinearEquiv.mul_apply, simpleReflectionEquiv_apply, C.weylEltOfTypeB2_apply hC,
    C.weylEltOfTypeB2_apply hC]
  funext j
  fin_cases i <;> fin_cases k <;> fin_cases j <;>
    simp [C.simpleReflection_zero_of_typeB2 hC, C.simpleReflection_one_of_typeB2 hC] <;> ring

/-- In type `B₂` every element of the Weyl group is one of the eight words. -/
theorem exists_weylEltOfTypeB2_eq (hC : C.cartan = !![2, -2; -1, 2])
    {w : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ)} (hw : w ∈ C.weylGroup) :
    ∃ k, C.weylEltOfTypeB2 k = w := by
  refine C.weylGroup_induction (p := fun w => ∃ k, C.weylEltOfTypeB2 k = w) ⟨0, rfl⟩ ?_ hw
  rintro i w - ⟨k, rfl⟩
  exact ⟨_, (C.simpleReflectionEquiv_mul_weylEltOfTypeB2 hC i k).symm⟩

/-- In type `B₂` the eight words move `ρ = (1, 1)` to `(1, 1)`, `(-1, 2)`, `(3, -1)`, `(-3, 2)`,
`(3, -2)`, `(-3, 1)`, `(1, -2)` and `(-1, -1)`. -/
theorem weylEltOfTypeB2_apply_rho (hC : C.cartan = !![2, -2; -1, 2]) (k : Fin 8) :
    C.weylEltOfTypeB2 k C.rho =
      ![![1, 1], ![-1, 2], ![3, -1], ![-3, 2], ![3, -2], ![-3, 1], ![1, -2], ![-1, -1]] k := by
  rw [C.weylEltOfTypeB2_apply hC]
  funext j
  fin_cases k <;> fin_cases j <;> simp [rho]

/-- In type `B₂` the eight words are different: they move `ρ` to eight different weights. -/
theorem weylEltOfTypeB2_injective (hC : C.cartan = !![2, -2; -1, 2]) :
    Function.Injective C.weylEltOfTypeB2 := by
  intro k k' h
  have h2 : Function.Injective (![![1, 1], ![-1, 2], ![3, -1], ![-3, 2], ![3, -2], ![-3, 1],
      ![1, -2], ![-1, -1]] : Fin 8 → Fin 2 → ℤ) := by decide
  refine h2 ?_
  rw [← C.weylEltOfTypeB2_apply_rho hC, ← C.weylEltOfTypeB2_apply_rho hC, h]

/-- In type `B₂` the eight words list the Weyl group without repetition. -/
noncomputable def weylEquivOfTypeB2 (hC : C.cartan = !![2, -2; -1, 2]) : Fin 8 ≃ C.weylGroup :=
  Equiv.ofBijective (fun k => ⟨C.weylEltOfTypeB2 k, C.weylEltOfTypeB2_mem k⟩)
    ⟨fun _ _ h => C.weylEltOfTypeB2_injective hC (congrArg Subtype.val h),
      fun w => (C.exists_weylEltOfTypeB2_eq hC w.2).imp fun _ hk => Subtype.ext hk⟩

/-- The Weyl group of type `B₂` has eight elements. -/
theorem card_weylGroup_of_typeB2 (hC : C.cartan = !![2, -2; -1, 2]) :
    Nat.card C.weylGroup = 8 := by
  rw [← Nat.card_congr (C.weylEquivOfTypeB2 hC), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The signs of the eight words are `1, -1, -1, 1, 1, -1, -1, 1`. -/
theorem det_weylEltOfTypeB2 (k : Fin 8) :
    ((LinearEquiv.det (C.weylEltOfTypeB2 k) : ℤˣ) : ℤ) = ![1, -1, -1, 1, 1, -1, -1, 1] k := by
  fin_cases k <;> simp [weylEltOfTypeB2, det_simpleReflectionEquiv]

/-- The Weyl alternant of type `B₂` at the weight `(a, b)` is
`e^(a, b) - e^(-a, a + b) - e^(a + 2 b, -b) + e^(-a - 2 b, a + b) + e^(a + 2 b, -a - b)
  - e^(-a - 2 b, b) - e^(a, -a - b) + e^(-a, -b)`. -/
theorem weylAlternant_of_typeB2 (hC : C.cartan = !![2, -2; -1, 2]) (x : Fin 2 → ℤ) :
    C.weylAlternant x =
      AddMonoidAlgebra.single ![x 0, x 1] 1 - AddMonoidAlgebra.single ![-x 0, x 0 + x 1] 1 -
        AddMonoidAlgebra.single ![x 0 + 2 * x 1, -x 1] 1 +
        AddMonoidAlgebra.single ![-x 0 - 2 * x 1, x 0 + x 1] 1 +
        AddMonoidAlgebra.single ![x 0 + 2 * x 1, -x 0 - x 1] 1 -
        AddMonoidAlgebra.single ![-x 0 - 2 * x 1, x 1] 1 -
        AddMonoidAlgebra.single ![x 0, -x 0 - x 1] 1 +
        AddMonoidAlgebra.single ![-x 0, -x 1] 1 := by
  rw [weylAlternant, ← finsum_comp_equiv (C.weylEquivOfTypeB2 hC), finsum_eq_sum_of_fintype]
  have h : ∀ k : Fin 8, AddMonoidAlgebra.single
      (((C.weylEquivOfTypeB2 hC k : C.weylGroup) : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ)) x)
      ((LinearEquiv.det ((C.weylEquivOfTypeB2 hC k : C.weylGroup) :
        (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ)) : ℤˣ) : ℤ) =
      AddMonoidAlgebra.single ((![![x 0, x 1], ![-x 0, x 0 + x 1], ![x 0 + 2 * x 1, -x 1],
        ![-x 0 - 2 * x 1, x 0 + x 1], ![x 0 + 2 * x 1, -x 0 - x 1], ![-x 0 - 2 * x 1, x 1],
        ![x 0, -x 0 - x 1], ![-x 0, -x 1]] : Fin 8 → Fin 2 → ℤ) k)
        ((![1, -1, -1, 1, 1, -1, -1, 1] : Fin 8 → ℤ) k) := fun k => by
    rw [← C.det_weylEltOfTypeB2, ← C.weylEltOfTypeB2_apply hC]
    rfl
  simp only [h]
  rw [Fin.sum_univ_eight]
  change AddMonoidAlgebra.single ![x 0, x 1] 1 +
    AddMonoidAlgebra.single ![-x 0, x 0 + x 1] (-1) +
    AddMonoidAlgebra.single ![x 0 + 2 * x 1, -x 1] (-1) +
    AddMonoidAlgebra.single ![-x 0 - 2 * x 1, x 0 + x 1] 1 +
    AddMonoidAlgebra.single ![x 0 + 2 * x 1, -x 0 - x 1] 1 +
    AddMonoidAlgebra.single ![-x 0 - 2 * x 1, x 1] (-1) +
    AddMonoidAlgebra.single ![x 0, -x 0 - x 1] (-1) +
    AddMonoidAlgebra.single ![-x 0, -x 1] 1 = _
  simp only [AddMonoidAlgebra.single_neg]
  abel

/-- The Weyl alternant of `ρ` in type `B₂`. -/
theorem weylAlternant_rho_of_typeB2 (hC : C.cartan = !![2, -2; -1, 2]) :
    C.weylAlternant C.rho =
      AddMonoidAlgebra.single ![1, 1] 1 - AddMonoidAlgebra.single ![-1, 2] 1 -
        AddMonoidAlgebra.single ![3, -1] 1 + AddMonoidAlgebra.single ![-3, 2] 1 +
        AddMonoidAlgebra.single ![3, -2] 1 - AddMonoidAlgebra.single ![-3, 1] 1 -
        AddMonoidAlgebra.single ![1, -2] 1 + AddMonoidAlgebra.single ![-1, -1] 1 := by
  rw [C.weylAlternant_of_typeB2 hC]
  simp [rho]

/-- The Weyl alternant of `ρ` in type `B₂` is not zero. -/
theorem weylAlternant_rho_ne_zero_of_typeB2 (hC : C.cartan = !![2, -2; -1, 2]) :
    C.weylAlternant C.rho ≠ 0 := by
  intro h
  have h1 := congrArg (fun a : AddMonoidAlgebra ℤ (Fin 2 → ℤ) => a.coeff ![1, 1]) h
  rw [C.weylAlternant_rho_of_typeB2 hC] at h1
  simp [AddMonoidAlgebra.coeff_single] at h1

/-- In type `B₂` the Weyl character of the first fundamental weight `ϖ₀ = (1, 0)`, the one paired
with the short simple root, is `e^(1, 0) + e^(-1, 1) + e^(1, -1) + e^(-1, 0)`: the four weights
of the spin representation of `𝔰𝔬₅`. -/
theorem weylCharacter_spin_of_typeB2 (hC : C.cartan = !![2, -2; -1, 2]) :
    C.weylCharacter ![1, 0] =
      AddMonoidAlgebra.single ![1, 0] 1 + AddMonoidAlgebra.single ![-1, 1] 1 +
        AddMonoidAlgebra.single ![1, -1] 1 + AddMonoidAlgebra.single ![-1, 0] 1 := by
  refine C.weylCharacter_eq_of_weylAlternant_mul_eq (C.weylAlternant_rho_ne_zero_of_typeB2 hC) ?_
  rw [C.weylAlternant_rho_of_typeB2 hC, C.weylAlternant_of_typeB2 hC]
  simp only [mul_add, sub_mul, add_mul, AddMonoidAlgebra.single_mul_single, Pi.add_apply, rho,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_add_cons, Matrix.empty_add_empty,
    mul_one]
  norm_num
  abel

/-- In type `B₂` the Weyl character of the second fundamental weight `ϖ₁ = (0, 1)`, the one
paired with the long simple root, is `e^(0, 1) + e^(2, -1) + e^(0, 0) + e^(-2, 1) + e^(0, -1)`:
the five weights of the vector representation of `𝔰𝔬₅`. -/
theorem weylCharacter_vector_of_typeB2 (hC : C.cartan = !![2, -2; -1, 2]) :
    C.weylCharacter ![0, 1] =
      AddMonoidAlgebra.single ![0, 1] 1 + AddMonoidAlgebra.single ![2, -1] 1 +
        AddMonoidAlgebra.single ![0, 0] 1 + AddMonoidAlgebra.single ![-2, 1] 1 +
        AddMonoidAlgebra.single ![0, -1] 1 := by
  refine C.weylCharacter_eq_of_weylAlternant_mul_eq (C.weylAlternant_rho_ne_zero_of_typeB2 hC) ?_
  rw [C.weylAlternant_rho_of_typeB2 hC, C.weylAlternant_of_typeB2 hC]
  simp only [mul_add, sub_mul, add_mul, AddMonoidAlgebra.single_mul_single, Pi.add_apply, rho,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_add_cons, Matrix.empty_add_empty,
    mul_one]
  norm_num
  abel

end TypeB2

end CartanDatum

end QuantumGroup
