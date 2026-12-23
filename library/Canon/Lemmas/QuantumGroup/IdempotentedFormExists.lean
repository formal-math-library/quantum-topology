/-
Lusztig's form on the idempotented quantum group is the form through `f ⊗ f`.
-/
import Canon.Lemmas.QuantumGroup.IdempotentedForm

/-!
# Lusztig's form on the idempotented quantum group and the form through `f ⊗ f`

For a Cartan datum with simple roots `α i` and simple coroots `h i` such that
`⟨h_i, α_j⟩ = a_ij`, the pull-back `Udot.lusztigForm` of the product form of `f ⊗ f` along
`u ↦ u (1 ⊗ 1)` is Lusztig's form of `U̇` (Lusztig, *Introduction to quantum groups*,
Theorem 26.1.2), and the values of Lusztig's form are those of `Udot.lusztigForm`.

## Main results

* `QuantumGroup.Udot.isLusztigForm_lusztigForm`: the form satisfies `Udot.IsLusztigForm`.
* `QuantumGroup.Udot.IsLusztigForm.eq_lusztigForm`: every Lusztig form is this one.
* `QuantumGroup.Udot.isLusztigForm_form`, `QuantumGroup.Udot.form_eq_lusztigForm`: the form
  `Udot.form` satisfies `Udot.IsLusztigForm` and is this one.
* `QuantumGroup.Udot.IsLusztigForm.F_words`, `QuantumGroup.Udot.IsLusztigForm.EF_EF`,
  `QuantumGroup.Udot.IsLusztigForm.FE_FE`: values of a Lusztig form.
-/

namespace QuantumGroup

namespace Udot

open UdotOver

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ)

/-- The form `lusztigForm` satisfies the conditions of `IsLusztigForm`. -/
theorem isLusztigForm_lusztigForm (hα : ∀ i j, h i (α j) = C.cartan i j) :
    IsLusztigForm C α h (lusztigForm C α h hα) :=
  (isLusztigFormCore_lusztigForm C α h hα).isLusztigForm_of_symm
    (lusztigForm_symm C α h hα)

variable {C α h}

/-- Every Lusztig form is the form `lusztigForm`. -/
theorem IsLusztigForm.eq_lusztigForm (hα : ∀ i j, h i (α j) = C.cartan i j)
    {B : ∀ lam mu : X,
      Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hB : IsLusztigForm C α h B) : B = lusztigForm C α h hα :=
  hB.eq (isLusztigForm_lusztigForm C α h hα)

/-- The value `(1_lam, 1_lam) = 1` of a family of forms with the properties of
`IsLusztigForm`. -/
theorem IsLusztigForm.one_one {B : ∀ lam mu : X,
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hB : IsLusztigForm C α h B) (lam : X) (hw : lam + wt α ([] : List (ℤˣ × I)) = lam) :
    B lam lam (wordClass C α h lam lam [] hw) (wordClass C α h lam lam [] hw) = 1 := by
  have h1 := hB.restrict_pos lam lam [] [] hw hw
  rw [LusztigFree.word_nil, LusztigFree.form_one, map_one] at h1
  exact h1

/-- A family of forms with the properties of `IsLusztigForm` restricts on the products of the
`F_i` to the form of `f`: `(F_w 1_lam, F_{w'} 1_lam) = (θ_w, θ_{w'})`. -/
theorem IsLusztigForm.F_words (hα : ∀ i j, h i (α j) = C.cartan i j) {B : ∀ lam mu : X,
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hB : IsLusztigForm C α h B) (lam mu : X) (w w' : List I)
    (hw : lam + wt α (w.map fun i => ((-1 : ℤˣ), i)) = mu)
    (hw' : lam + wt α (w'.map fun i => ((-1 : ℤˣ), i)) = mu) :
    B lam mu (wordClass C α h lam mu (w.map fun i => ((-1 : ℤˣ), i)) hw)
        (wordClass C α h lam mu (w'.map fun i => ((-1 : ℤˣ), i)) hw') =
      LusztigFree.form C (LusztigFree.word w) (LusztigFree.word w') := by
  rw [hB.eq_lusztigForm hα]
  exact lusztigForm_wordClass_neg C α h hα lam mu w w' hw hw'

/-- The square length of `E_i F_i 1_lam` for a family of forms with the properties of
`IsLusztigForm`: `(1 + q_i^(2 - 2 ⟨h_i, lam⟩)) / (1 - q_i²)²`. -/
theorem IsLusztigForm.EF_EF (hα : ∀ i j, h i (α j) = C.cartan i j) {B : ∀ lam mu : X,
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hB : IsLusztigForm C α h B) (i : I) (lam : X)
    (hw : lam + wt α [((1 : ℤˣ), i), ((-1 : ℤˣ), i)] = lam) :
    B lam lam (wordClass C α h lam lam [(1, i), (-1, i)] hw)
        (wordClass C α h lam lam [(1, i), (-1, i)] hw) =
      (1 + (RatFunc.X : RatFunc ℚ) ^ (2 * (C.d i : ℤ) * (1 - h i lam))) *
        ((1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹) ^ 2 := by
  rw [hB.eq_lusztigForm hα]
  exact lusztigForm_EF C α h hα i lam hw

/-- The square length of `F_i E_i 1_lam` for a family of forms with the properties of
`IsLusztigForm`: `(1 + q_i^(2 + 2 ⟨h_i, lam⟩)) / (1 - q_i²)²`. -/
theorem IsLusztigForm.FE_FE (hα : ∀ i j, h i (α j) = C.cartan i j) {B : ∀ lam mu : X,
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hB : IsLusztigForm C α h B) (i : I) (lam : X)
    (hw : lam + wt α [((-1 : ℤˣ), i), ((1 : ℤˣ), i)] = lam) :
    B lam lam (wordClass C α h lam lam [(-1, i), (1, i)] hw)
        (wordClass C α h lam lam [(-1, i), (1, i)] hw) =
      (1 + (RatFunc.X : RatFunc ℚ) ^ (2 * (C.d i : ℤ) * (1 + h i lam))) *
        ((1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹) ^ 2 := by
  rw [hB.eq_lusztigForm hα]
  exact lusztigForm_FE C α h hα i lam hw

/-- The form `form` of `U̇` has the properties of `IsLusztigForm` when the simple coroots and the
simple roots pair to the Cartan matrix. -/
theorem isLusztigForm_form (hα : ∀ i j, h i (α j) = C.cartan i j) :
    IsLusztigForm C α h (form C α h) :=
  isLusztigForm_form_of_exists (exists_isLusztigForm C α h hα)

/-- The form `form` of `U̇` is the form `lusztigForm` constructed on the tensor square of `f`. -/
theorem form_eq_lusztigForm (hα : ∀ i j, h i (α j) = C.cartan i j) :
    form C α h = lusztigForm C α h hα :=
  ((isLusztigForm_lusztigForm C α h hα).eq_form).symm

end Udot

end QuantumGroup
