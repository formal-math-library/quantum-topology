import Canon.Surface.IdealTriangulation.Flip
import Canon.Surface.IdealTriangulation.Balanced
import Canon.Lemmas.Surface.EdgeForm
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Lemmas on the diagonal exchange of a side labelling

Let `side' = Surface.flipSide side f₁ k₁ f₂ k₂` be the labelling after the diagonal exchange at
the edge `i = side f₁ k₁ = side f₂ k₂`, where the faces `f₁ ≠ f₂` have the sides `i, a, b` and
`i, c, d` counterclockwise.  This file gives the values of `side'`, and the exponent map

`μ x = x` except at `i`, where `μ x i = x b + x d - x i`,

which carries the edge form and the balanced weights of `side'` to those of `side`.  It is the
monomial part of the coordinate changes of quantum Teichmüller theory.

## Main definitions and results

* `Surface.flipExponent`: the additive map `μ`.
* `Surface.edgeForm_flipSide`: `edgeForm side' x y = edgeForm side (μ x) (μ y)`.
* `Surface.flipExponent_mem_balancedExponents_iff`: `μ x` is balanced for `side` exactly when
  `x` is balanced for `side'`.
-/

namespace Surface

variable {F E : Type*}

/-- In `Fin 3`, a sum is the sum of the three terms read from any starting index. -/
theorem sum_fin_three_from (g : Fin 3 → ℤ) (k : Fin 3) :
    ∑ j, g j = g k + g (k + 1) + g (k + 2) := by
  fin_cases k <;> simp [Fin.sum_univ_three] <;> ring

/-- In `Fin 3`, adding `1` changes the index. -/
theorem fin_three_add_one_ne (k : Fin 3) : k + 1 ≠ k := by
  fin_cases k <;> decide

/-- In `Fin 3`, adding `2` changes the index. -/
theorem fin_three_add_two_ne (k : Fin 3) : k + 2 ≠ k := by
  fin_cases k <;> decide

/-- In `Fin 3`, adding `1` and adding `2` give different indices. -/
theorem fin_three_add_two_ne_add_one (k : Fin 3) : k + 2 ≠ k + 1 := by
  fin_cases k <;> decide

/-- In `Fin 3`, adding `1` twice is adding `2`. -/
theorem fin_three_add_one_add_one (k : Fin 3) : k + 1 + 1 = k + 2 := by
  fin_cases k <;> decide

/-- In `Fin 3`, adding `2` and then `1` gives back the index. -/
theorem fin_three_add_two_add_one (k : Fin 3) : k + 2 + 1 = k := by
  fin_cases k <;> decide

/-- An index of `Fin 3` is `k`, `k + 1` or `k + 2`. -/
theorem fin_three_cases (k j : Fin 3) : j = k ∨ j = k + 1 ∨ j = k + 2 := by
  fin_cases k <;> fin_cases j <;> decide

section Values

variable [DecidableEq F] (side : F → Fin 3 → E) (f₁ : F) (k₁ : Fin 3) (f₂ : F) (k₂ : Fin 3)

/-- After the diagonal exchange the side of `f₁` following the diagonal is the old side `b`. -/
theorem flipSide_fst_add_one (hf : f₁ ≠ f₂) :
    flipSide side f₁ k₁ f₂ k₂ f₁ (k₁ + 1) = side f₁ (k₁ + 2) := by
  simp [flipSide, hf]

/-- After the diagonal exchange the side of `f₁` preceding the diagonal is the old side `c`. -/
theorem flipSide_fst_add_two (hf : f₁ ≠ f₂) :
    flipSide side f₁ k₁ f₂ k₂ f₁ (k₁ + 2) = side f₂ (k₂ + 1) := by
  simp [flipSide, hf]

/-- The diagonal keeps its position and its label in `f₁`. -/
theorem flipSide_fst (hf : f₁ ≠ f₂) : flipSide side f₁ k₁ f₂ k₂ f₁ k₁ = side f₁ k₁ := by
  simp [flipSide, hf, (fin_three_add_one_ne k₁).symm, (fin_three_add_two_ne k₁).symm]

/-- After the diagonal exchange the side of `f₂` following the diagonal is the old side `d`. -/
theorem flipSide_snd_add_one (hf : f₁ ≠ f₂) :
    flipSide side f₁ k₁ f₂ k₂ f₂ (k₂ + 1) = side f₂ (k₂ + 2) := by
  simp [flipSide, hf, hf.symm]

/-- After the diagonal exchange the side of `f₂` preceding the diagonal is the old side `a`. -/
theorem flipSide_snd_add_two (hf : f₁ ≠ f₂) :
    flipSide side f₁ k₁ f₂ k₂ f₂ (k₂ + 2) = side f₁ (k₁ + 1) := by
  simp [flipSide, hf, hf.symm]

/-- The diagonal keeps its position and its label in `f₂`. -/
theorem flipSide_snd (hf : f₁ ≠ f₂) : flipSide side f₁ k₁ f₂ k₂ f₂ k₂ = side f₂ k₂ := by
  simp [flipSide, hf, hf.symm, (fin_three_add_one_ne k₂).symm, (fin_three_add_two_ne k₂).symm]

/-- The diagonal exchange does not change the sides of the faces outside the square. -/
theorem flipSide_of_ne {f : F} (h₁ : f ≠ f₁) (h₂ : f ≠ f₂) (k : Fin 3) :
    flipSide side f₁ k₁ f₂ k₂ f k = side f k := by
  simp [flipSide, h₁, h₂]

end Values

section Exponent

variable [DecidableEq E] (side : F → Fin 3 → E) (f₁ : F) (k₁ : Fin 3) (f₂ : F) (k₂ : Fin 3)

/-- The exponent map of the diagonal exchange in the square of the faces `f₁ = (i, a, b)` and
`f₂ = (i, c, d)`: a weight `x` on the edges is sent to the weight with the same values away from
the diagonal `i` and the value `x b + x d - x i` at `i`. -/
def flipExponent : (E → ℤ) →+ (E → ℤ) where
  toFun x := Function.update x (side f₁ k₁)
    (x (side f₁ (k₁ + 2)) + x (side f₂ (k₂ + 2)) - x (side f₁ k₁))
  map_zero' := by
    ext e
    by_cases h : e = side f₁ k₁ <;> simp [h]
  map_add' x y := by
    ext e
    by_cases h : e = side f₁ k₁
    · simp only [Function.update_apply, h, if_true, Pi.add_apply]
      ring
    · simp [h]

/-- The value of the exponent map at the diagonal. -/
theorem flipExponent_apply_diag (x : E → ℤ) :
    flipExponent side f₁ k₁ f₂ k₂ x (side f₁ k₁) =
      x (side f₁ (k₁ + 2)) + x (side f₂ (k₂ + 2)) - x (side f₁ k₁) := by
  simp [flipExponent]

/-- The exponent map does not change the values away from the diagonal. -/
theorem flipExponent_apply_of_ne (x : E → ℤ) {e : E} (h : e ≠ side f₁ k₁) :
    flipExponent side f₁ k₁ f₂ k₂ x e = x e := by
  simp [flipExponent, h]

/-- The exponent map as an update of the weight at the diagonal. -/
theorem flipExponent_apply (x : E → ℤ) :
    flipExponent side f₁ k₁ f₂ k₂ x = Function.update x (side f₁ k₁)
      (x (side f₁ (k₁ + 2)) + x (side f₂ (k₂ + 2)) - x (side f₁ k₁)) :=
  rfl

/-- The exponent map is an involution when the sides `b` and `d` of the square do not carry the
label of the diagonal. -/
theorem flipExponent_flipExponent (hb : side f₁ (k₁ + 2) ≠ side f₁ k₁)
    (hd : side f₂ (k₂ + 2) ≠ side f₁ k₁) (x : E → ℤ) :
    flipExponent side f₁ k₁ f₂ k₂ (flipExponent side f₁ k₁ f₂ k₂ x) = x := by
  ext e
  by_cases h : e = side f₁ k₁
  · subst h
    rw [flipExponent_apply_diag, flipExponent_apply_diag, flipExponent_apply_of_ne _ _ _ _ _ _ hb,
      flipExponent_apply_of_ne _ _ _ _ _ _ hd]
    ring
  · rw [flipExponent_apply_of_ne _ _ _ _ _ _ h, flipExponent_apply_of_ne _ _ _ _ _ _ h]

/-- The exponent map of the diagonal exchange adds to a weight `x` the multiple
`x b + x d - 2 * x i` of the basis weight of the diagonal `i`. -/
theorem flipExponent_eq_add_smul (x : E → ℤ) :
    flipExponent side f₁ k₁ f₂ k₂ x =
      x + (x (side f₁ (k₁ + 2)) + x (side f₂ (k₂ + 2)) - 2 * x (side f₁ k₁)) •
        Pi.single (side f₁ k₁) 1 := by
  ext e
  by_cases h : e = side f₁ k₁
  · subst h
    rw [flipExponent_apply_diag, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
      mul_one]
    ring
  · rw [flipExponent_apply_of_ne _ _ _ _ _ _ h, Pi.add_apply, Pi.smul_apply,
      Pi.single_eq_of_ne h, smul_eq_mul, mul_zero, add_zero]

end Exponent

section Isometry

variable (side : F → Fin 3 → E) (f₁ : F) (k₁ : Fin 3) (f₂ : F) (k₂ : Fin 3)

/-- If the diagonal is a side only at the two given places, no other side of the two faces of
the square and no side of another face carries its label. -/
theorem side_ne_diag_of_only (hf : f₁ ≠ f₂)
    (hi : ∀ f k, side f k = side f₁ k₁ → (f = f₁ ∧ k = k₁) ∨ (f = f₂ ∧ k = k₂)) :
    side f₁ (k₁ + 1) ≠ side f₁ k₁ ∧ side f₁ (k₁ + 2) ≠ side f₁ k₁ ∧
      side f₂ (k₂ + 1) ≠ side f₁ k₁ ∧ side f₂ (k₂ + 2) ≠ side f₁ k₁ ∧
      ∀ f, f ≠ f₁ → f ≠ f₂ → ∀ k, side f k ≠ side f₁ k₁ := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun f h₁ h₂ k h => ?_⟩
  · rcases hi _ _ h with ⟨-, h'⟩ | ⟨h', -⟩
    · exact fin_three_add_one_ne k₁ h'
    · exact hf h'
  · rcases hi _ _ h with ⟨-, h'⟩ | ⟨h', -⟩
    · exact fin_three_add_two_ne k₁ h'
    · exact hf h'
  · rcases hi _ _ h with ⟨h', -⟩ | ⟨-, h'⟩
    · exact hf h'.symm
    · exact fin_three_add_one_ne k₂ h'
  · rcases hi _ _ h with ⟨h', -⟩ | ⟨-, h'⟩
    · exact hf h'.symm
    · exact fin_three_add_two_ne k₂ h'
  · rcases hi _ _ h with ⟨h', -⟩ | ⟨h', -⟩
    · exact h₁ h'
    · exact h₂ h'

/-- **The diagonal exchange is an isometry of edge forms.** Let the diagonal
`i = side f₁ k₁ = side f₂ k₂` of the square of two different faces be a side at these two places
only. Then the edge form of the labelling after the diagonal exchange is the pull-back of the
edge form of `side` by the exponent map `flipExponent`. -/
theorem edgeForm_flipSide [DecidableEq F] [DecidableEq E] [Fintype F] (hf : f₁ ≠ f₂)
    (h₁₂ : side f₁ k₁ = side f₂ k₂)
    (hi : ∀ f k, side f k = side f₁ k₁ → (f = f₁ ∧ k = k₁) ∨ (f = f₂ ∧ k = k₂))
    (x y : E → ℤ) :
    edgeForm (flipSide side f₁ k₁ f₂ k₂) x y =
      edgeForm side (flipExponent side f₁ k₁ f₂ k₂ x) (flipExponent side f₁ k₁ f₂ k₂ y) := by
  obtain ⟨ha, hb, hc, hd, hrest⟩ := side_ne_diag_of_only side f₁ k₁ f₂ k₂ hf hi
  rw [edgeForm_apply, edgeForm_apply]
  have hmem₂ : f₂ ∈ (Finset.univ : Finset F).erase f₁ :=
    Finset.mem_erase.mpr ⟨hf.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ f₁), ← Finset.add_sum_erase _ _ hmem₂,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ f₁), ← Finset.add_sum_erase _ _ hmem₂]
  have hrest' : ∀ f ∈ ((Finset.univ : Finset F).erase f₁).erase f₂,
      ∑ k : Fin 3, (x (flipSide side f₁ k₁ f₂ k₂ f (k + 1)) * y (flipSide side f₁ k₁ f₂ k₂ f k) -
        x (flipSide side f₁ k₁ f₂ k₂ f k) * y (flipSide side f₁ k₁ f₂ k₂ f (k + 1))) =
      ∑ k : Fin 3, (flipExponent side f₁ k₁ f₂ k₂ x (side f (k + 1)) *
          flipExponent side f₁ k₁ f₂ k₂ y (side f k) -
        flipExponent side f₁ k₁ f₂ k₂ x (side f k) *
          flipExponent side f₁ k₁ f₂ k₂ y (side f (k + 1))) := by
    intro f hfm
    have h₂ : f ≠ f₂ := (Finset.mem_erase.mp hfm).1
    have h₁ : f ≠ f₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hfm).2).1
    have hz : ∀ (z : E → ℤ) (k : Fin 3),
        flipExponent side f₁ k₁ f₂ k₂ z (side f k) = z (side f k) :=
      fun z k => flipExponent_apply_of_ne _ _ _ _ _ _ (hrest f h₁ h₂ k)
    simp only [hz, flipSide_of_ne side f₁ k₁ f₂ k₂ h₁ h₂]
  rw [Finset.sum_congr rfl hrest', ← add_assoc, ← add_assoc]
  congr 1
  rw [sum_fin_three_from _ k₁, sum_fin_three_from _ k₂, sum_fin_three_from _ k₁,
    sum_fin_three_from _ k₂]
  simp only [fin_three_add_one_add_one, fin_three_add_two_add_one]
  rw [flipSide_fst side f₁ k₁ f₂ k₂ hf, flipSide_fst_add_one side f₁ k₁ f₂ k₂ hf,
    flipSide_fst_add_two side f₁ k₁ f₂ k₂ hf, flipSide_snd side f₁ k₁ f₂ k₂ hf,
    flipSide_snd_add_one side f₁ k₁ f₂ k₂ hf, flipSide_snd_add_two side f₁ k₁ f₂ k₂ hf]
  rw [← h₁₂]
  rw [flipExponent_apply_diag, flipExponent_apply_diag,
    flipExponent_apply_of_ne _ _ _ _ _ _ ha, flipExponent_apply_of_ne _ _ _ _ _ _ ha,
    flipExponent_apply_of_ne _ _ _ _ _ _ hb, flipExponent_apply_of_ne _ _ _ _ _ _ hb,
    flipExponent_apply_of_ne _ _ _ _ _ _ hc, flipExponent_apply_of_ne _ _ _ _ _ _ hc,
    flipExponent_apply_of_ne _ _ _ _ _ _ hd, flipExponent_apply_of_ne _ _ _ _ _ _ hd]
  ring

end Isometry

section Balanced

/-- The parity of the sum of the weights of the three sides of a face can be read from any
starting side. -/
theorem even_sum_sides_iff (x : E → ℤ) (s : Fin 3 → E) (k : Fin 3) :
    Even (x (s 0) + x (s 1) + x (s 2)) ↔ Even (x (s k) + x (s (k + 1)) + x (s (k + 2))) := by
  have h1 : (1 : Fin 3) + 1 = 2 := by decide
  have h2 : (1 : Fin 3) + 2 = 0 := by decide
  have h3 : (2 : Fin 3) + 1 = 0 := by decide
  have h4 : (2 : Fin 3) + 2 = 1 := by decide
  rcases fin_three_cases 0 k with rfl | rfl | rfl
  · rw [zero_add, zero_add]
  · rw [zero_add, h1, h2, Int.even_iff, Int.even_iff]
    omega
  · rw [zero_add, h3, h4, Int.even_iff, Int.even_iff]
    omega

variable [DecidableEq F] [DecidableEq E] (side : F → Fin 3 → E) (f₁ : F) (k₁ : Fin 3) (f₂ : F)
  (k₂ : Fin 3)

/-- **The diagonal exchange preserves balanced weights.** Under the hypotheses of
`edgeForm_flipSide`, the exponent map sends a weight `x` to a balanced weight of `side` exactly
when `x` is a balanced weight of the labelling after the diagonal exchange. -/
theorem flipExponent_mem_balancedExponents_iff (hf : f₁ ≠ f₂) (h₁₂ : side f₁ k₁ = side f₂ k₂)
    (hi : ∀ f k, side f k = side f₁ k₁ → (f = f₁ ∧ k = k₁) ∨ (f = f₂ ∧ k = k₂))
    (x : E → ℤ) :
    flipExponent side f₁ k₁ f₂ k₂ x ∈ balancedExponents side ↔
      x ∈ balancedExponents (flipSide side f₁ k₁ f₂ k₂) := by
  obtain ⟨ha, hb, hc, hd, hrest⟩ := side_ne_diag_of_only side f₁ k₁ f₂ k₂ hf hi
  have key₁ : Even (flipExponent side f₁ k₁ f₂ k₂ x (side f₁ 0) +
        flipExponent side f₁ k₁ f₂ k₂ x (side f₁ 1) +
        flipExponent side f₁ k₁ f₂ k₂ x (side f₁ 2)) ↔
      Even (x (flipSide side f₁ k₁ f₂ k₂ f₂ 0) + x (flipSide side f₁ k₁ f₂ k₂ f₂ 1) +
        x (flipSide side f₁ k₁ f₂ k₂ f₂ 2)) := by
    rw [even_sum_sides_iff _ (side f₁) k₁, even_sum_sides_iff _ (flipSide side f₁ k₁ f₂ k₂ f₂) k₂,
      flipSide_snd side f₁ k₁ f₂ k₂ hf, flipSide_snd_add_one side f₁ k₁ f₂ k₂ hf,
      flipSide_snd_add_two side f₁ k₁ f₂ k₂ hf, flipExponent_apply_diag,
      flipExponent_apply_of_ne _ _ _ _ _ _ ha, flipExponent_apply_of_ne _ _ _ _ _ _ hb, ← h₁₂,
      Int.even_iff, Int.even_iff]
    omega
  have key₂ : Even (flipExponent side f₁ k₁ f₂ k₂ x (side f₂ 0) +
        flipExponent side f₁ k₁ f₂ k₂ x (side f₂ 1) +
        flipExponent side f₁ k₁ f₂ k₂ x (side f₂ 2)) ↔
      Even (x (flipSide side f₁ k₁ f₂ k₂ f₁ 0) + x (flipSide side f₁ k₁ f₂ k₂ f₁ 1) +
        x (flipSide side f₁ k₁ f₂ k₂ f₁ 2)) := by
    rw [even_sum_sides_iff _ (side f₂) k₂, even_sum_sides_iff _ (flipSide side f₁ k₁ f₂ k₂ f₁) k₁,
      flipSide_fst side f₁ k₁ f₂ k₂ hf, flipSide_fst_add_one side f₁ k₁ f₂ k₂ hf,
      flipSide_fst_add_two side f₁ k₁ f₂ k₂ hf, ← h₁₂,
      flipExponent_apply_diag, flipExponent_apply_of_ne _ _ _ _ _ _ hc,
      flipExponent_apply_of_ne _ _ _ _ _ _ hd, Int.even_iff, Int.even_iff]
    omega
  have key₃ : ∀ f, f ≠ f₁ → f ≠ f₂ →
      (Even (flipExponent side f₁ k₁ f₂ k₂ x (side f 0) +
        flipExponent side f₁ k₁ f₂ k₂ x (side f 1) +
        flipExponent side f₁ k₁ f₂ k₂ x (side f 2)) ↔
      Even (x (flipSide side f₁ k₁ f₂ k₂ f 0) + x (flipSide side f₁ k₁ f₂ k₂ f 1) +
        x (flipSide side f₁ k₁ f₂ k₂ f 2))) := by
    intro f h₁ h₂
    rw [flipSide_of_ne side f₁ k₁ f₂ k₂ h₁ h₂, flipSide_of_ne side f₁ k₁ f₂ k₂ h₁ h₂,
      flipSide_of_ne side f₁ k₁ f₂ k₂ h₁ h₂, flipExponent_apply_of_ne _ _ _ _ _ _ (hrest f h₁ h₂ 0),
      flipExponent_apply_of_ne _ _ _ _ _ _ (hrest f h₁ h₂ 1),
      flipExponent_apply_of_ne _ _ _ _ _ _ (hrest f h₁ h₂ 2)]
  constructor
  · intro h f
    by_cases h₁ : f = f₁
    · subst h₁
      exact key₂.mp (h f₂)
    · by_cases h₂ : f = f₂
      · subst h₂
        exact key₁.mp (h f₁)
      · exact (key₃ f h₁ h₂).mp (h f)
  · intro h f
    by_cases h₁ : f = f₁
    · subst h₁
      exact key₁.mpr (h f₂)
    · by_cases h₂ : f = f₂
      · subst h₂
        exact key₂.mpr (h f₁)
      · exact (key₃ f h₁ h₂).mpr (h f)

end Balanced

end Surface
