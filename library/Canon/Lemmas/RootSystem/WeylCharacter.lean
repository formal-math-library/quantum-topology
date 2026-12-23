/-
Weyl alternants and Weyl characters: alternation, walls, uniqueness of the quotient, and the
values in type `A₂`.
-/
import Canon.Lemmas.RootSystem.WeylFacts
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Ring

/-!
# Weyl alternants and Weyl characters: walls and type `A₂`

Let `C` be a Cartan datum, with Weyl alternants `A_x = C.weylAlternant x` and Weyl characters
`χ_x = C.weylCharacter x` in the group ring of the weight lattice.

* `weylAlternant_apply_of_mem`: `A_(w x) = det w • A_x` for `w` in the Weyl group, hence
  `A_x = 0` for `x` on the wall of a simple reflection (`weylAlternant_eq_zero_of_apply_eq_zero`).
* `weylCharacter_eq_of_weylAlternant_mul_eq`: when `A_ρ ≠ 0`, the character `χ_x` is the only
  solution of `A_ρ * χ = A_(x + ρ)`.
* `weylCharacter_eq_zero_of_wall`: `χ_x = 0` when `x + ρ` is fixed by a simple reflection.
* `weylAlternant_ne_zero`: under the lowering hypothesis `WeylLowers`, the alternant of a
  strictly dominant weight of a datum of finite type is not zero.

The last part computes everything for a Cartan datum `C` on `Fin 2` with Cartan matrix
`!![2, -1; -1, 2]`, the type `A₂` of `𝔰𝔩₃`: the Weyl group consists of the six words
`weylEltOfTypeA2 C k` (`card_weylGroup_of_typeA2`), the alternants are given by
`weylAlternant_of_typeA2`, and the characters of the two fundamental weights and of `ρ` are those
of the vector representation, of its dual and of the adjoint representation
(`weylCharacter_fundamental_of_typeA2`, `weylCharacter_fundamental_dual_of_typeA2`,
`weylCharacter_adjoint_of_typeA2`).
-/

namespace QuantumGroup

namespace CartanDatum

section Quotient

variable {I : Type*} (C : CartanDatum I)

/-- The Weyl alternant of `w x` is the alternant of `x` times the determinant of `w`, for every
element `w` of the Weyl group. -/
theorem weylAlternant_apply_of_mem {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ C.weylGroup)
    (x : I → ℤ) :
    C.weylAlternant (w x) = ((LinearEquiv.det w : ℤˣ) : ℤ) • C.weylAlternant x := by
  unfold weylAlternant
  rw [← finsum_comp_equiv (Equiv.mulRight (⟨w, hw⟩ : C.weylGroup))
    (f := fun u : C.weylGroup => AddMonoidAlgebra.single ((u : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) x)
      ((LinearEquiv.det (u : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ))]
  simp only [Equiv.coe_mulRight, Subgroup.coe_mul, LinearEquiv.mul_apply, map_mul,
    Units.val_mul]
  rcases Int.units_eq_one_or (LinearEquiv.det w) with h | h
  · simp [h]
  · rw [h]
    simp only [Units.val_neg, Units.val_one, mul_neg, mul_one, neg_smul, one_smul]
    rw [← finsum_neg_distrib]
    refine finsum_congr fun u => ?_
    simp

/-- When the alternant `A_ρ` of `ρ` is not zero, the Weyl character of `x` is the only solution
`χ` of `A_ρ * χ = A_(x + ρ)`. -/
theorem weylCharacter_eq_of_weylAlternant_mul_eq {x : I → ℤ} {χ : AddMonoidAlgebra ℤ (I → ℤ)}
    (hρ : C.weylAlternant C.rho ≠ 0)
    (h : C.weylAlternant C.rho * χ = C.weylAlternant (x + C.rho)) : C.weylCharacter x = χ := by
  have hex : C.weylAlternant C.rho ≠ 0 ∧
      ∃ χ, C.weylAlternant C.rho * χ = C.weylAlternant (x + C.rho) := ⟨hρ, χ, h⟩
  rw [weylCharacter, dif_pos hex]
  exact mul_left_cancel₀ hρ (hex.2.choose_spec.trans h.symm)

/-- The Weyl characters are zero when the alternant of `ρ` is zero. -/
theorem weylCharacter_of_weylAlternant_rho_eq_zero (hρ : C.weylAlternant C.rho = 0)
    (x : I → ℤ) : C.weylCharacter x = 0 := by
  rw [weylCharacter, dif_neg fun h => h.1 hρ]

end Quotient

section Walls

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- The Weyl alternant changes sign when a simple reflection is applied to the weight. -/
theorem weylAlternant_simpleReflection_apply (i : I) (x : I → ℤ) :
    C.weylAlternant (C.simpleReflection i x) = -C.weylAlternant x := by
  rw [← simpleReflectionEquiv_apply, C.weylAlternant_apply_of_mem (C.simpleReflectionEquiv_mem i),
    det_simpleReflectionEquiv]
  simp

/-- The Weyl alternant of a weight fixed by a simple reflection is zero. -/
theorem weylAlternant_eq_zero_of_fixed {x : I → ℤ} {i : I} (h : C.simpleReflection i x = x) :
    C.weylAlternant x = 0 := by
  have h2 := C.weylAlternant_simpleReflection_apply i x
  rw [h] at h2
  apply AddMonoidAlgebra.coeff_injective
  ext z
  have h3 := congrArg (fun a : AddMonoidAlgebra ℤ (I → ℤ) => a.coeff z) h2
  simp only [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply] at h3
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  omega

/-- The Weyl alternant of a weight `x` with `⟨x, α_i^∨⟩ = 0` for some `i` is zero: such a
weight lies on the wall of the simple reflection `s_i`. -/
theorem weylAlternant_eq_zero_of_apply_eq_zero {x : I → ℤ} {i : I} (h : x i = 0) :
    C.weylAlternant x = 0 :=
  C.weylAlternant_eq_zero_of_fixed (i := i) (by rw [simpleReflection, h, zero_smul, sub_zero])

/-- The Weyl character of `x` is zero when `x + ρ` is fixed by a simple reflection. -/
theorem weylCharacter_eq_zero_of_wall {x : I → ℤ} {i : I}
    (h : C.simpleReflection i (x + C.rho) = x + C.rho) : C.weylCharacter x = 0 := by
  by_cases hρ : C.weylAlternant C.rho = 0
  · exact C.weylCharacter_of_weylAlternant_rho_eq_zero hρ x
  · refine C.weylCharacter_eq_of_weylAlternant_mul_eq hρ ?_
    rw [mul_zero, C.weylAlternant_eq_zero_of_fixed h]

variable {C}

/-- Under the lowering hypothesis, the Weyl alternant of a strictly dominant weight `z` of a
Cartan datum of finite type has coefficient `1` at `z`. -/
theorem coeff_weylAlternant_self (hC : C.IsFiniteType) (H : C.WeylLowers) {z : I → ℤ}
    (hz : ∀ i, 0 < z i) : (C.weylAlternant z).coeff z = 1 := by
  classical
  have := finite_weylGroup hC H
  have : Fintype C.weylGroup := Fintype.ofFinite _
  rw [weylAlternant, finsum_eq_sum_of_fintype, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_eq_single (1 : C.weylGroup)]
  · simp
  · intro w _ hne
    rw [if_neg fun h => hne (Subtype.ext (eq_one_of_apply_eq hC H w.2 hz h))]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Under the lowering hypothesis, the Weyl alternant of a strictly dominant weight of a Cartan
datum of finite type is not zero. -/
theorem weylAlternant_ne_zero (hC : C.IsFiniteType) (H : C.WeylLowers) {z : I → ℤ}
    (hz : ∀ i, 0 < z i) : C.weylAlternant z ≠ 0 := by
  intro h0
  have h1 := coeff_weylAlternant_self hC H hz
  rw [h0] at h1
  simp at h1

end Walls

/-! ### Type `A₂` -/

section TypeA2

variable (C : CartanDatum (Fin 2))

/-- The first simple reflection of type `A₂` in coordinates: `(a, b) ↦ (-a, a + b)`. -/
theorem simpleReflection_zero_of_typeA2 (hC : C.cartan = !![2, -1; -1, 2]) (x : Fin 2 → ℤ) :
    C.simpleReflection 0 x = ![-x 0, x 0 + x 1] := by
  funext j
  fin_cases j <;> simp [simpleReflection, simpleRoot, hC] <;> ring

/-- The second simple reflection of type `A₂` in coordinates: `(a, b) ↦ (a + b, -b)`. -/
theorem simpleReflection_one_of_typeA2 (hC : C.cartan = !![2, -1; -1, 2]) (x : Fin 2 → ℤ) :
    C.simpleReflection 1 x = ![x 0 + x 1, -x 1] := by
  funext j
  fin_cases j <;> simp [simpleReflection, simpleRoot, hC]
  ring

/-- Six words in the simple reflections `s₀` and `s₁` of a Cartan datum of rank two: `1`, `s₀`,
`s₁`, `s₀ s₁`, `s₁ s₀` and `s₀ s₁ s₀`.  In type `A₂` they are the elements of the Weyl group. -/
noncomputable def weylEltOfTypeA2 : Fin 6 → (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) :=
  ![1, C.simpleReflectionEquiv 0, C.simpleReflectionEquiv 1,
    C.simpleReflectionEquiv 0 * C.simpleReflectionEquiv 1,
    C.simpleReflectionEquiv 1 * C.simpleReflectionEquiv 0,
    C.simpleReflectionEquiv 0 * C.simpleReflectionEquiv 1 * C.simpleReflectionEquiv 0]

/-- In type `A₂` the six words act on a weight `(a, b)` by `(a, b)`, `(-a, a + b)`,
`(a + b, -b)`, `(-a - b, a)`, `(b, -a - b)` and `(-b, -a)`. -/
theorem weylEltOfTypeA2_apply (hC : C.cartan = !![2, -1; -1, 2]) (k : Fin 6) (x : Fin 2 → ℤ) :
    C.weylEltOfTypeA2 k x = ![![x 0, x 1], ![-x 0, x 0 + x 1], ![x 0 + x 1, -x 1],
      ![-x 0 - x 1, x 0], ![x 1, -x 0 - x 1], ![-x 1, -x 0]] k := by
  funext j
  fin_cases k <;> fin_cases j <;>
    simp [weylEltOfTypeA2, LinearEquiv.mul_apply, C.simpleReflection_zero_of_typeA2 hC,
      C.simpleReflection_one_of_typeA2 hC] <;> ring

/-- The six words lie in the Weyl group. -/
theorem weylEltOfTypeA2_mem (k : Fin 6) : C.weylEltOfTypeA2 k ∈ C.weylGroup := by
  have h0 := C.simpleReflectionEquiv_mem 0
  have h1 := C.simpleReflectionEquiv_mem 1
  fin_cases k
  · exact one_mem _
  · exact h0
  · exact h1
  · exact mul_mem h0 h1
  · exact mul_mem h1 h0
  · exact mul_mem (mul_mem h0 h1) h0

/-- In type `A₂`, left multiplication by a simple reflection permutes the six words. -/
theorem simpleReflectionEquiv_mul_weylEltOfTypeA2 (hC : C.cartan = !![2, -1; -1, 2])
    (i : Fin 2) (k : Fin 6) :
    C.simpleReflectionEquiv i * C.weylEltOfTypeA2 k = C.weylEltOfTypeA2
      ((![![1, 0, 3, 2, 5, 4], ![2, 4, 0, 5, 1, 3]] : Fin 2 → Fin 6 → Fin 6) i k) := by
  refine LinearEquiv.ext fun x => ?_
  rw [LinearEquiv.mul_apply, simpleReflectionEquiv_apply, C.weylEltOfTypeA2_apply hC,
    C.weylEltOfTypeA2_apply hC]
  funext j
  fin_cases i <;> fin_cases k <;> fin_cases j <;>
    simp [C.simpleReflection_zero_of_typeA2 hC, C.simpleReflection_one_of_typeA2 hC] <;> ring

/-- In type `A₂` every element of the Weyl group is one of the six words. -/
theorem exists_weylEltOfTypeA2_eq (hC : C.cartan = !![2, -1; -1, 2])
    {w : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ)} (hw : w ∈ C.weylGroup) :
    ∃ k, C.weylEltOfTypeA2 k = w := by
  refine C.weylGroup_induction (p := fun w => ∃ k, C.weylEltOfTypeA2 k = w) ⟨0, rfl⟩ ?_ hw
  rintro i w - ⟨k, rfl⟩
  exact ⟨_, (C.simpleReflectionEquiv_mul_weylEltOfTypeA2 hC i k).symm⟩

/-- In type `A₂` the six words move `ρ = (1, 1)` to `(1, 1)`, `(-1, 2)`, `(2, -1)`, `(-2, 1)`,
`(1, -2)` and `(-1, -1)`. -/
theorem weylEltOfTypeA2_apply_rho (hC : C.cartan = !![2, -1; -1, 2]) (k : Fin 6) :
    C.weylEltOfTypeA2 k C.rho =
      ![![1, 1], ![-1, 2], ![2, -1], ![-2, 1], ![1, -2], ![-1, -1]] k := by
  rw [C.weylEltOfTypeA2_apply hC]
  funext j
  fin_cases k <;> fin_cases j <;> simp [rho]

/-- In type `A₂` the six words are different: they move `ρ` to six different weights. -/
theorem weylEltOfTypeA2_injective (hC : C.cartan = !![2, -1; -1, 2]) :
    Function.Injective C.weylEltOfTypeA2 := by
  intro k k' h
  have h2 : Function.Injective (![![1, 1], ![-1, 2], ![2, -1], ![-2, 1], ![1, -2], ![-1, -1]] :
      Fin 6 → Fin 2 → ℤ) := by decide
  refine h2 ?_
  rw [← C.weylEltOfTypeA2_apply_rho hC, ← C.weylEltOfTypeA2_apply_rho hC, h]

/-- In type `A₂` the six words list the Weyl group without repetition. -/
noncomputable def weylEquivOfTypeA2 (hC : C.cartan = !![2, -1; -1, 2]) : Fin 6 ≃ C.weylGroup :=
  Equiv.ofBijective (fun k => ⟨C.weylEltOfTypeA2 k, C.weylEltOfTypeA2_mem k⟩)
    ⟨fun _ _ h => C.weylEltOfTypeA2_injective hC (congrArg Subtype.val h),
      fun w => (C.exists_weylEltOfTypeA2_eq hC w.2).imp fun _ hk => Subtype.ext hk⟩

/-- The Weyl group of type `A₂` has six elements. -/
theorem card_weylGroup_of_typeA2 (hC : C.cartan = !![2, -1; -1, 2]) :
    Nat.card C.weylGroup = 6 := by
  rw [← Nat.card_congr (C.weylEquivOfTypeA2 hC), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The signs of the six words are `1, -1, -1, 1, 1, -1`. -/
theorem det_weylEltOfTypeA2 (k : Fin 6) :
    ((LinearEquiv.det (C.weylEltOfTypeA2 k) : ℤˣ) : ℤ) = ![1, -1, -1, 1, 1, -1] k := by
  fin_cases k <;> simp [weylEltOfTypeA2, det_simpleReflectionEquiv]

/-- The Weyl alternant of type `A₂` at the weight `(a, b)` is
`e^(a, b) - e^(-a, a + b) - e^(a + b, -b) + e^(-a - b, a) + e^(b, -a - b) - e^(-b, -a)`. -/
theorem weylAlternant_of_typeA2 (hC : C.cartan = !![2, -1; -1, 2]) (x : Fin 2 → ℤ) :
    C.weylAlternant x =
      AddMonoidAlgebra.single ![x 0, x 1] 1 - AddMonoidAlgebra.single ![-x 0, x 0 + x 1] 1 -
        AddMonoidAlgebra.single ![x 0 + x 1, -x 1] 1 +
        AddMonoidAlgebra.single ![-x 0 - x 1, x 0] 1 +
        AddMonoidAlgebra.single ![x 1, -x 0 - x 1] 1 -
        AddMonoidAlgebra.single ![-x 1, -x 0] 1 := by
  rw [weylAlternant, ← finsum_comp_equiv (C.weylEquivOfTypeA2 hC), finsum_eq_sum_of_fintype]
  have h : ∀ k : Fin 6, AddMonoidAlgebra.single
      (((C.weylEquivOfTypeA2 hC k : C.weylGroup) : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ)) x)
      ((LinearEquiv.det ((C.weylEquivOfTypeA2 hC k : C.weylGroup) :
        (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ)) : ℤˣ) : ℤ) =
      AddMonoidAlgebra.single ((![![x 0, x 1], ![-x 0, x 0 + x 1], ![x 0 + x 1, -x 1],
        ![-x 0 - x 1, x 0], ![x 1, -x 0 - x 1], ![-x 1, -x 0]] : Fin 6 → Fin 2 → ℤ) k)
        ((![1, -1, -1, 1, 1, -1] : Fin 6 → ℤ) k) := fun k => by
    rw [← C.det_weylEltOfTypeA2, ← C.weylEltOfTypeA2_apply hC]
    rfl
  simp only [h]
  rw [Fin.sum_univ_six]
  change AddMonoidAlgebra.single ![x 0, x 1] 1 +
    AddMonoidAlgebra.single ![-x 0, x 0 + x 1] (-1) +
    AddMonoidAlgebra.single ![x 0 + x 1, -x 1] (-1) +
    AddMonoidAlgebra.single ![-x 0 - x 1, x 0] 1 +
    AddMonoidAlgebra.single ![x 1, -x 0 - x 1] 1 +
    AddMonoidAlgebra.single ![-x 1, -x 0] (-1) = _
  simp only [AddMonoidAlgebra.single_neg]
  abel

/-- The Weyl alternant of `ρ` in type `A₂`. -/
theorem weylAlternant_rho_of_typeA2 (hC : C.cartan = !![2, -1; -1, 2]) :
    C.weylAlternant C.rho =
      AddMonoidAlgebra.single ![1, 1] 1 - AddMonoidAlgebra.single ![-1, 2] 1 -
        AddMonoidAlgebra.single ![2, -1] 1 + AddMonoidAlgebra.single ![-2, 1] 1 +
        AddMonoidAlgebra.single ![1, -2] 1 - AddMonoidAlgebra.single ![-1, -1] 1 := by
  rw [C.weylAlternant_of_typeA2 hC]
  simp [rho]

/-- The Weyl alternant of `ρ` in type `A₂` is not zero. -/
theorem weylAlternant_rho_ne_zero_of_typeA2 (hC : C.cartan = !![2, -1; -1, 2]) :
    C.weylAlternant C.rho ≠ 0 := by
  intro h
  have h1 := congrArg (fun a : AddMonoidAlgebra ℤ (Fin 2 → ℤ) => a.coeff ![1, 1]) h
  rw [C.weylAlternant_rho_of_typeA2 hC] at h1
  simp [AddMonoidAlgebra.coeff_single] at h1

/-- In type `A₂` the Weyl character of the first fundamental weight `ϖ₁ = (1, 0)` is
`e^(1, 0) + e^(-1, 1) + e^(0, -1)`: the three weights of the vector representation of `𝔰𝔩₃`. -/
theorem weylCharacter_fundamental_of_typeA2 (hC : C.cartan = !![2, -1; -1, 2]) :
    C.weylCharacter ![1, 0] =
      AddMonoidAlgebra.single ![1, 0] 1 + AddMonoidAlgebra.single ![-1, 1] 1 +
        AddMonoidAlgebra.single ![0, -1] 1 := by
  refine C.weylCharacter_eq_of_weylAlternant_mul_eq (C.weylAlternant_rho_ne_zero_of_typeA2 hC) ?_
  rw [C.weylAlternant_rho_of_typeA2 hC, C.weylAlternant_of_typeA2 hC]
  simp only [mul_add, sub_mul, add_mul, AddMonoidAlgebra.single_mul_single, Pi.add_apply, rho,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_add_cons, Matrix.empty_add_empty,
    mul_one]
  norm_num
  abel

/-- In type `A₂` the Weyl character of the second fundamental weight `ϖ₂ = (0, 1)` is
`e^(0, 1) + e^(1, -1) + e^(-1, 0)`: the three weights of the dual of the vector representation
of `𝔰𝔩₃`, the negatives of the weights of `ϖ₁`. -/
theorem weylCharacter_fundamental_dual_of_typeA2 (hC : C.cartan = !![2, -1; -1, 2]) :
    C.weylCharacter ![0, 1] =
      AddMonoidAlgebra.single ![0, 1] 1 + AddMonoidAlgebra.single ![1, -1] 1 +
        AddMonoidAlgebra.single ![-1, 0] 1 := by
  refine C.weylCharacter_eq_of_weylAlternant_mul_eq (C.weylAlternant_rho_ne_zero_of_typeA2 hC) ?_
  rw [C.weylAlternant_rho_of_typeA2 hC, C.weylAlternant_of_typeA2 hC]
  simp only [mul_add, sub_mul, add_mul, AddMonoidAlgebra.single_mul_single, Pi.add_apply, rho,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_add_cons, Matrix.empty_add_empty,
    mul_one]
  norm_num
  abel

/-- In type `A₂` the Weyl character of `ρ = ϖ₁ + ϖ₂ = (1, 1)` is the character of the adjoint
representation of `𝔰𝔩₃`: the six roots `±(2, -1)`, `±(-1, 2)`, `±(1, 1)` with multiplicity one
and the weight `0` with multiplicity two, the rank. -/
theorem weylCharacter_adjoint_of_typeA2 (hC : C.cartan = !![2, -1; -1, 2]) :
    C.weylCharacter ![1, 1] =
      AddMonoidAlgebra.single ![1, 1] 1 + AddMonoidAlgebra.single ![2, -1] 1 +
        AddMonoidAlgebra.single ![-1, 2] 1 + AddMonoidAlgebra.single ![0, 0] 2 +
        AddMonoidAlgebra.single ![1, -2] 1 + AddMonoidAlgebra.single ![-2, 1] 1 +
        AddMonoidAlgebra.single ![-1, -1] 1 := by
  refine C.weylCharacter_eq_of_weylAlternant_mul_eq (C.weylAlternant_rho_ne_zero_of_typeA2 hC) ?_
  rw [C.weylAlternant_rho_of_typeA2 hC, C.weylAlternant_of_typeA2 hC]
  have h2 : (AddMonoidAlgebra.single ![0, 0] 2 : AddMonoidAlgebra ℤ (Fin 2 → ℤ)) =
      AddMonoidAlgebra.single ![0, 0] 1 + AddMonoidAlgebra.single ![0, 0] 1 := by
    rw [← AddMonoidAlgebra.single_add]
    rfl
  rw [h2]
  simp only [mul_add, sub_mul, add_mul, AddMonoidAlgebra.single_mul_single, Pi.add_apply, rho,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_add_cons, Matrix.empty_add_empty,
    mul_one]
  norm_num
  abel

end TypeA2

end CartanDatum

end QuantumGroup
