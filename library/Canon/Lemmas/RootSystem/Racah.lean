/-
The classical Racah sum of a Cartan datum of type `A₂`.
-/
import Canon.Lemmas.RootSystem.WeylCharacter
import Canon.RootSystem.Alcove
import Mathlib.Tactic.Linarith

/-!
# The classical Racah sum in type `A₂`

Let `C` be a Cartan datum on `Fin 2` with Cartan matrix `!![2, -1; -1, 2]`, the type `A₂` of
`𝔰𝔩₃`, whose Weyl group consists of the six words `C.weylEltOfTypeA2 k`.

* `finsum_weylGroup_of_typeA2`: a sum over the Weyl group is the sum over the six words.
* `dotAction_weylEltOfTypeA2`: the dot action of the six words in coordinates.
* `finsum_det_mul_coeff_dotAction_of_typeA2`: the six terms of the alternating sum
  `∑ w, sgn(w) χ(w · z - y)` of coefficients of an element `χ` of the group ring of the weight
  lattice.
* `coeff_weylCharacter_fundamental_of_typeA2`, `coeff_weylCharacter_fundamental_dual_of_typeA2`,
  `coeff_weylCharacter_adjoint_of_typeA2`: the weight multiplicities of the vector
  representation, of its dual and of the adjoint representation.
-/

namespace QuantumGroup

namespace CartanDatum

variable (C : CartanDatum (Fin 2))

/-- In type `A₂` a sum over the Weyl group is the sum over the six words. -/
theorem finsum_weylGroup_of_typeA2 {M : Type*} [AddCommMonoid M]
    (hC : C.cartan = !![2, -1; -1, 2]) (f : ((Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ)) → M) :
    ∑ᶠ w : C.weylGroup, f w = ∑ k : Fin 6, f (C.weylEltOfTypeA2 k) := by
  rw [← finsum_comp_equiv (C.weylEquivOfTypeA2 hC), finsum_eq_sum_of_fintype]
  rfl

/-- In type `A₂` the six words act on a weight `(c, d)` through the dot action by `(c, d)`,
`(-c - 2, c + d + 1)`, `(c + d + 1, -d - 2)`, `(-c - d - 3, c)`, `(d, -c - d - 3)` and
`(-d - 2, -c - 2)`. -/
theorem dotAction_weylEltOfTypeA2 (hC : C.cartan = !![2, -1; -1, 2]) (k : Fin 6) (c d : ℤ) :
    C.dotAction (C.weylEltOfTypeA2 k) ![c, d] = ![![c, d], ![-c - 2, c + d + 1],
      ![c + d + 1, -d - 2], ![-c - d - 3, c], ![d, -c - d - 3], ![-d - 2, -c - 2]] k := by
  rw [dotAction, C.weylEltOfTypeA2_apply hC]
  funext j
  fin_cases k <;> fin_cases j <;> simp [rho] <;> ring

/-- In type `A₂` the alternating sum `∑ w, sgn(w) χ(w · (c, d) - (a, b))` over the Weyl group
of the coefficients of an element `χ` of the group ring of the weight lattice has six terms. -/
theorem finsum_det_mul_coeff_dotAction_of_typeA2 (hC : C.cartan = !![2, -1; -1, 2])
    (χ : AddMonoidAlgebra ℤ (Fin 2 → ℤ)) (a b c d : ℤ) :
    ∑ᶠ w : C.weylGroup, ((LinearEquiv.det (w : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ)) : ℤˣ) : ℤ) *
        χ.coeff (C.dotAction (w : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ)) ![c, d] - ![a, b]) =
      χ.coeff ![c - a, d - b] - χ.coeff ![-c - 2 - a, c + d + 1 - b] -
        χ.coeff ![c + d + 1 - a, -d - 2 - b] + χ.coeff ![-c - d - 3 - a, c - b] +
        χ.coeff ![d - a, -c - d - 3 - b] - χ.coeff ![-d - 2 - a, -c - 2 - b] := by
  rw [C.finsum_weylGroup_of_typeA2 hC (fun w => ((LinearEquiv.det w : ℤˣ) : ℤ) *
    χ.coeff (C.dotAction w ![c, d] - ![a, b])), Fin.sum_univ_six]
  have e : ∀ p q : ℤ, (![p, q] : Fin 2 → ℤ) - ![a, b] = ![p - a, q - b] := by
    intro p q
    funext j
    fin_cases j <;> rfl
  simp only [C.det_weylEltOfTypeA2, C.dotAction_weylEltOfTypeA2 hC]
  simp only [Matrix.cons_val, e]
  ring

/-- Two weights of rank two are equal when their coordinates are. -/
private theorem vec2_eq_iff (a b p q : ℤ) : (![a, b] : Fin 2 → ℤ) = ![p, q] ↔ a = p ∧ b = q := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- In type `A₂` the weights of the Weyl character of the first fundamental weight `(1, 0)` are
`(1, 0)`, `(-1, 1)` and `(0, -1)`, with multiplicity one. -/
theorem coeff_weylCharacter_fundamental_of_typeA2 (hC : C.cartan = !![2, -1; -1, 2])
    (p q : ℤ) :
    (C.weylCharacter ![1, 0]).coeff ![p, q] =
      if (p = 1 ∧ q = 0) ∨ (p = -1 ∧ q = 1) ∨ (p = 0 ∧ q = -1) then 1 else 0 := by
  rw [C.weylCharacter_fundamental_of_typeA2 hC]
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, Finsupp.add_apply,
    Finsupp.single_apply, vec2_eq_iff]
  split_ifs <;> omega

/-- In type `A₂` the weights of the Weyl character of the second fundamental weight `(0, 1)`
are `(0, 1)`, `(1, -1)` and `(-1, 0)`, with multiplicity one. -/
theorem coeff_weylCharacter_fundamental_dual_of_typeA2 (hC : C.cartan = !![2, -1; -1, 2])
    (p q : ℤ) :
    (C.weylCharacter ![0, 1]).coeff ![p, q] =
      if (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = -1) ∨ (p = -1 ∧ q = 0) then 1 else 0 := by
  rw [C.weylCharacter_fundamental_dual_of_typeA2 hC]
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, Finsupp.add_apply,
    Finsupp.single_apply, vec2_eq_iff]
  split_ifs <;> omega

/-- In type `A₂` the weights of the Weyl character of `ρ = (1, 1)` are the weight `0`, with
multiplicity two, and the six roots `±(1, 1)`, `±(2, -1)`, `±(-1, 2)`, with multiplicity one. -/
theorem coeff_weylCharacter_adjoint_of_typeA2 (hC : C.cartan = !![2, -1; -1, 2]) (p q : ℤ) :
    (C.weylCharacter ![1, 1]).coeff ![p, q] =
      if p = 0 ∧ q = 0 then 2
      else if (p = 1 ∧ q = 1) ∨ (p = 2 ∧ q = -1) ∨ (p = -1 ∧ q = 2) ∨ (p = 1 ∧ q = -2) ∨
        (p = -2 ∧ q = 1) ∨ (p = -1 ∧ q = -1) then 1 else 0 := by
  rw [C.weylCharacter_adjoint_of_typeA2 hC]
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, Finsupp.add_apply,
    Finsupp.single_apply, vec2_eq_iff]
  split_ifs <;> omega

end CartanDatum

end QuantumGroup
