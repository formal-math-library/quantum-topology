/-
The multiplicity of a Weyl character in an element of the group ring of the weight lattice.
-/
import Canon.Lemmas.RootSystem.WeylMultiplicity
import Canon.RootSystem.Multiplicity

/-!
# The multiplicity of a Weyl character

In finite type the Weyl characters `χ_y` of the dominant weights are linearly independent in the
group ring of the weight lattice: by Weyl's formula `χ_y * A_ρ = A_(y + ρ)`, and the alternant
of a strictly dominant weight `ν` has, among the strictly dominant weights, its only nonzero
coefficient at `ν`.  So the coefficient of `E * A_ρ` at `κ + ρ` reads off the multiplicity of
`χ_κ` in a combination `E` of Weyl characters of dominant weights.

* `QuantumGroup.CartanDatum.weylMultiplicity C E κ`: the coefficient of `E * A_ρ` at `κ + ρ`
  for a dominant weight `κ`, and `0` for the other weights.
* `QuantumGroup.CartanDatum.weylMultiplicity_sum_weylCharacter`: on a sum of Weyl characters
  of dominant weights it counts the terms equal to `χ_κ`.
* `QuantumGroup.CartanDatum.weylMultiplicity_weylCharacter_mul`: on the product `χ_x * χ_y` it
  is the multiplicity `m_{xy}^κ` of the classical Racah formula.
-/

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- The multiplicity of the Weyl character of `κ` in an element `E` of the group ring of the
weight lattice that is a combination of Weyl characters of dominant weights: the coefficient
of `E * A_ρ` at `κ + ρ` for a dominant weight `κ`, and `0` for the other weights. -/
noncomputable def weylMultiplicity (E : AddMonoidAlgebra ℤ (I → ℤ)) (κ : I → ℤ) : ℤ :=
  if C.IsDominant κ then (E * C.weylAlternant C.rho).coeff (κ + C.rho) else 0

/-- The multiplicity is additive. -/
theorem weylMultiplicity_add (E E' : AddMonoidAlgebra ℤ (I → ℤ)) (κ : I → ℤ) :
    C.weylMultiplicity (E + E') κ = C.weylMultiplicity E κ + C.weylMultiplicity E' κ := by
  unfold weylMultiplicity
  split_ifs
  · rw [add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  · rw [add_zero]

/-- The multiplicity of `0` is `0`. -/
@[simp]
theorem weylMultiplicity_zero (κ : I → ℤ) : C.weylMultiplicity 0 κ = 0 := by
  unfold weylMultiplicity
  split_ifs
  · rw [zero_mul, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  · rfl

/-- The multiplicity of a finite sum is the sum of the multiplicities. -/
theorem weylMultiplicity_sum {ι : Type*} (s : Finset ι) (E : ι → AddMonoidAlgebra ℤ (I → ℤ))
    (κ : I → ℤ) : C.weylMultiplicity (∑ j ∈ s, E j) κ = ∑ j ∈ s, C.weylMultiplicity (E j) κ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, weylMultiplicity_add, ih]

variable {C}

/-- In finite type, the multiplicity of `χ_κ` in the Weyl character of a dominant weight `y` is
`1` if `y = κ` and `0` otherwise. -/
theorem IsFiniteType.weylMultiplicity_weylCharacter (hC : C.IsFiniteType) {y : I → ℤ}
    (hy : C.IsDominant y) (κ : I → ℤ) [Decidable (y = κ)] :
    C.weylMultiplicity (C.weylCharacter y) κ = if y = κ then 1 else 0 := by
  classical
  unfold weylMultiplicity
  by_cases hκ : C.IsDominant κ
  · rw [if_pos hκ, mul_comm, hC.weylAlternant_rho_mul_weylCharacter_of_isDominant hy,
      hC.coeff_weylAlternant_of_pos (fun i => by have := hy i; simp only [Pi.add_apply, rho]; omega)
        (fun i => by have := hκ i; simp only [Pi.add_apply, rho]; omega)]
    simp only [add_left_inj]
  · rw [if_neg hκ, if_neg]
    rintro rfl
    exact hκ hy

variable (C)

/-- The multiplicity of `χ_κ` in a finite sum of Weyl characters of dominant weights is the
number of terms equal to `χ_κ`. -/
theorem weylMultiplicity_sum_weylCharacter [DecidableEq I] (hC : C.IsFiniteType) {n : ℕ}
    (y : Fin n → I → ℤ) (hy : ∀ j, C.IsDominant (y j)) (κ : I → ℤ) :
    C.weylMultiplicity (∑ j, C.weylCharacter (y j)) κ =
      (Finset.univ.filter fun j => y j = κ).card := by
  rw [weylMultiplicity_sum, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hC.weylMultiplicity_weylCharacter (hy j) κ]
  split_ifs <;> simp

/-- The multiplicity of `χ_κ` in `χ_x * χ_y` is the multiplicity `m_{xy}^κ` of the classical
Racah formula. -/
theorem weylMultiplicity_weylCharacter_mul (hC : C.IsFiniteType) {x y : I → ℤ}
    (hx : C.IsDominant x) (hy : C.IsDominant y) (κ : I → ℤ) :
    C.weylMultiplicity (C.weylCharacter x * C.weylCharacter y) κ =
      C.tensorMultiplicity x y κ := by
  classical
  unfold weylMultiplicity tensorMultiplicity
  by_cases hκ : C.IsDominant κ
  · have := hC.finite_weylGroup
    have : Fintype C.weylGroup := Fintype.ofFinite _
    rw [if_pos hκ, if_pos ⟨hx, hy, hκ⟩, mul_assoc, mul_comm (C.weylCharacter y),
      hC.weylAlternant_rho_mul_weylCharacter_of_isDominant hy,
      coeff_weylCharacter_mul_weylAlternant, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [dotAction, sub_sub, add_comm C.rho y]
  · rw [if_neg hκ, if_neg fun h => hκ h.2.2]

end QuantumGroup.CartanDatum
