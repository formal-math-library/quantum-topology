/-
The torsion of a based complex with one basis vector in each of two consecutive degrees.
-/
import Mathlib.Algebra.Group.Int.Even
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Based complexes with two basis vectors

A based complex over a commutative ring `R` with one basis vector `x₀` of even degree and one
basis vector `x₁` of the next degree is a map `R → R`, the multiplication by the entry
`D x₀ x₁` of the matrix of its differential.  A chain contraction `s` is an inverse of this
entry, and the determinant of `D + s` from odd to even degrees is the entry itself.

## Main results

* `Matrix.det_submatrix_of_forall_eq`: a determinant with one row and one column.
* `Matrix.mul_eq_one_of_two`: a chain contraction inverts the entry of the differential.
* `Matrix.exists_contraction_of_two`: if the entry is a unit, there is a chain contraction,
  and the determinant of `D + s` from odd to even degrees is the entry.
-/

namespace Matrix

variable {ι R : Type*} [CommRing R]

/-- The determinant of a matrix with one row and one column, cut out of a matrix `M` by a
bijection between two subtypes with one element each, `x₀` and `x₁`: the entry of `M` in the
row of `x₀` and the column of `x₁`. -/
theorem det_submatrix_of_forall_eq {P Q : ι → Prop} [Fintype {i // P i}]
    [DecidableEq {i // P i}] (M : Matrix ι ι R) (e : {i // P i} ≃ {i // Q i}) {x₀ x₁ : ι}
    (h₀ : ∀ i, P i → i = x₀) (h₁ : ∀ i, Q i → i = x₁) (hx₀ : P x₀) :
    (M.submatrix Subtype.val fun i => (e i).val).det = M x₀ x₁ := by
  have : Unique {i // P i} := ⟨⟨⟨x₀, hx₀⟩⟩, fun i => Subtype.ext (h₀ i.1 i.2)⟩
  rw [det_unique, submatrix_apply, h₁ _ (e default).2, h₀ _ (default : {i // P i}).2]

section TwoPoint

variable [Fintype ι] [DecidableEq ι] {x₀ x₁ : ι} {D : Matrix ι ι R}

/-- For a based complex with two basis vectors `x₀` and `x₁`, whose differential has the only
entry `D x₀ x₁`, a chain contraction `s` has `D x₀ x₁ * s x₁ x₀ = 1`. -/
theorem mul_eq_one_of_two (hne : x₀ ≠ x₁) (hx : ∀ x, x = x₀ ∨ x = x₁)
    (hD : ∀ x y, D x y ≠ 0 → x = x₀ ∧ y = x₁) {s : Matrix ι ι R} (h : D * s + s * D = 1) :
    D x₀ x₁ * s x₁ x₀ = 1 := by
  have h00 : D x₀ x₀ = 0 := by
    by_contra h0
    exact hne (hD _ _ h0).2
  have h10 : D x₁ x₀ = 0 := by
    by_contra h0
    exact hne (hD _ _ h0).2
  have hsum : ∀ f : ι → R, ∑ x, f x = f x₀ + f x₁ := fun f =>
    Fintype.sum_eq_add x₀ x₁ hne fun x hx' => by
      rcases hx x with h' | h'
      · exact absurd h' hx'.1
      · exact absurd h' hx'.2
  have h1 := congrFun (congrFun h x₀) x₀
  rw [add_apply, mul_apply, mul_apply, one_apply_eq, hsum, hsum, h00, h10] at h1
  rw [← h1]
  ring

/-- A based complex with two basis vectors `x₀`, of even degree, and `x₁`, of the next degree,
whose differential has the only entry `D x₀ x₁`, a unit `u`, has a chain contraction, and the
determinant of `D + s` from odd to even degrees is `u`. -/
theorem exists_contraction_of_two (deg : ι → ℤ) (hx : ∀ x, x = x₀ ∨ x = x₁)
    (h₀ : Even (deg x₀)) (h₁ : deg x₁ = deg x₀ + 1) (hD : ∀ x y, D x y ≠ 0 → x = x₀ ∧ y = x₁)
    (u : Rˣ) (hu : (u : R) = D x₀ x₁) [Fintype {i // Even (deg i)}]
    [DecidableEq {i // Even (deg i)}] :
    ∃ (s : Matrix ι ι R) (e : {i // Even (deg i)} ≃ {i // ¬ Even (deg i)}),
      (∀ i j, s i j ≠ 0 → deg i = deg j + 1) ∧ D * s + s * D = 1 ∧
        (u : R) = ((D + s).submatrix Subtype.val fun i => (e i).val).det := by
  have hodd : ¬ Even (deg x₁) := by
    rw [h₁, Int.even_add_one]
    exact not_not.2 h₀
  have hne : x₀ ≠ x₁ := by
    rintro h
    rw [← h] at hodd
    exact hodd h₀
  have hE : ∀ i, Even (deg i) → i = x₀ := fun i hi => by
    rcases hx i with h | h
    · exact h
    · rw [h] at hi
      exact absurd hi hodd
  have hO : ∀ i, ¬ Even (deg i) → i = x₁ := fun i hi => by
    rcases hx i with h | h
    · rw [h] at hi
      exact absurd h₀ hi
    · exact h
  have hD0 : ∀ x y, ¬ (x = x₀ ∧ y = x₁) → D x y = 0 := fun x y hxy => by
    by_contra h0
    exact hxy (hD x y h0)
  have hsum : ∀ f : ι → R, ∑ x, f x = f x₀ + f x₁ := fun f =>
    Fintype.sum_eq_add x₀ x₁ hne fun x hx' => by
      rcases hx x with h' | h'
      · exact absurd h' hx'.1
      · exact absurd h' hx'.2
  let s : Matrix ι ι R := of fun i j => if i = x₁ ∧ j = x₀ then ((u⁻¹ : Rˣ) : R) else 0
  have hs : ∀ i j, s i j = if i = x₁ ∧ j = x₀ then ((u⁻¹ : Rˣ) : R) else 0 := fun _ _ => rfl
  let e : {i // Even (deg i)} ≃ {i // ¬ Even (deg i)} :=
    { toFun := fun _ => ⟨x₁, hodd⟩
      invFun := fun _ => ⟨x₀, h₀⟩
      left_inv := fun i => Subtype.ext (hE i.1 i.2).symm
      right_inv := fun i => Subtype.ext (hO i.1 i.2).symm }
  refine ⟨s, e, ?_, ?_, ?_⟩
  · intro i j hij
    rw [hs] at hij
    have h' : i = x₁ ∧ j = x₀ := by
      by_contra h'
      rw [if_neg h'] at hij
      exact hij rfl
    rw [h'.1, h'.2, h₁]
  · have h1 : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := u.mul_inv
    have h2 : ((u⁻¹ : Rˣ) : R) * (u : R) = 1 := u.inv_mul
    ext x y
    rw [add_apply, mul_apply, mul_apply, hsum, hsum, hs, hs, hs, hs]
    rcases hx x with hx' | hx' <;> rcases hx y with hy' | hy' <;> rw [hx', hy']
    · rw [hD0 x₀ x₀ (fun h => hne h.2), ← hu, one_apply_eq]
      simp [hne, hne.symm, h1]
    · rw [hD0 x₁ x₁ (fun h => hne h.1.symm), one_apply_ne hne]
      simp [hne, hne.symm]
    · rw [hD0 x₁ x₁ (fun h => hne h.1.symm), hD0 x₀ x₀ (fun h => hne h.2),
        one_apply_ne hne.symm]
      simp [hne, hne.symm]
    · rw [hD0 x₁ x₁ (fun h => hne h.1.symm), ← hu, one_apply_eq]
      simp [hne, hne.symm, h2]
  · rw [det_submatrix_of_forall_eq _ e hE hO h₀, add_apply, hs, if_neg (fun h => hne h.1), add_zero,
      hu]

end TwoPoint

end Matrix
