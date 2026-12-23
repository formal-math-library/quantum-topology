/-
Values of the elements of the group ring of the weight lattice at the characters given by the
root lattice.
-/
import Canon.Lemmas.RootSystem.EvalWeight
import Canon.Lemmas.RootSystem.LongestWordWeights
import Canon.Lemmas.RootSystem.WeightReflection
import Canon.Lemmas.RootSystem.WeylMultiplicity

/-!
# Values of formal characters

Let `C` be a Cartan datum and `ζ` a unit of a field.  An element `ν` of the root lattice gives the
character `μ ↦ ζ ^ (μ | ν)` of the weight lattice, `(μ | ν) = C.weight μ ν`.  For `ν = 2ρ` the value
of the formal character of a module is its quantum dimension.

* `CartanDatum.weight_weightWord`: the pairing of the two lattices is invariant under the
  action of a word.
* `CartanDatum.finsum_coeff_weylCharacter_neg_twoRho`: the values of a Weyl character at `-2ρ`
  and at `2ρ` agree.
-/

namespace QuantumGroup

namespace CartanDatum

section Eval

variable {I : Type*} (C : CartanDatum I)

/-- The pairing of the weight lattice with the root lattice is invariant under the action of a
word: `(w x | ν) = (x | w⁻¹ ν)`. -/
theorem weight_weightWord (w : List I) (x : I → ℤ) (ν : I →₀ ℤ) :
    C.weight (C.weightWord w x) ν = C.weight x (C.wordProd w.reverse ν) := by
  induction w generalizing ν with
  | nil => rfl
  | cons i w ih =>
    rw [weightWord_cons, weight_simpleReflection, ih, List.reverse_cons,
      wordProd_append_singleton, AddMonoidHom.comp_apply]

/-- The coefficients of a Weyl character are invariant under the action of a word. -/
theorem coeff_weylCharacter_weightWord (w : List I) (x η : I → ℤ) :
    (C.weylCharacter x).coeff (C.weightWord w η) = (C.weylCharacter x).coeff η := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [weightWord_cons, ← simpleReflectionEquiv_apply]
    exact (coeff_weylCharacter_apply ⟨C.simpleReflectionEquiv i, C.simpleReflectionEquiv_mem i⟩
      x _).trans ih

end Eval

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type*} [Field k] (ζ : kˣ)

/-- The value of a Weyl character of a datum of finite type at `e^μ ↦ ζ ^ (μ | -2ρ)` is its
value at `e^μ ↦ ζ ^ (μ | 2ρ)`: the character is invariant under the Weyl group, and the longest
element sends `2ρ` to `-2ρ`. -/
theorem finsum_coeff_weylCharacter_neg_twoRho (hC : C.IsFiniteType) (x : I → ℤ) :
    ∑ᶠ μ : I → ℤ, ((C.weylCharacter x).coeff μ : k) * ((ζ ^ C.weight μ (-C.twoRho) : kˣ) : k) =
      ∑ᶠ μ : I → ℤ, ((C.weylCharacter x).coeff μ : k) * ((ζ ^ C.weight μ C.twoRho : kˣ) : k) := by
  obtain ⟨w, hw⟩ := IsFiniteType.exists_isLongestWord C hC
  let e : (I → ℤ) ≃ (I → ℤ) :=
    { toFun := C.weightWord w
      invFun := C.weightWord w.reverse
      left_inv := C.weightWord_reverse_weightWord w
      right_inv := C.weightWord_weightWord_reverse w }
  rw [← finsum_comp_equiv e (f := fun μ => ((C.weylCharacter x).coeff μ : k) *
    ((ζ ^ C.weight μ C.twoRho : kˣ) : k))]
  refine finsum_congr fun μ => ?_
  show _ = ((C.weylCharacter x).coeff (C.weightWord w μ) : k) *
    ((ζ ^ C.weight (C.weightWord w μ) C.twoRho : kˣ) : k)
  rw [coeff_weylCharacter_weightWord, weight_weightWord,
    IsLongestWord.wordProd_twoRho C (IsLongestWord.reverse C hw)]

end CartanDatum

end QuantumGroup
