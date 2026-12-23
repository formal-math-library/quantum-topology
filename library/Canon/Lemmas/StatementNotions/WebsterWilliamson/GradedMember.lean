import Canon.StatementNotions.WebsterWilliamson.GradedComplex
import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Subcategories that contain an object with a filtration

A triangulated subcategory contains every object with a finite filtration whose graded pieces lie in
the subcategory.
-/

open CategoryTheory Limits Pretriangulated

namespace WebsterWilliamson

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

theorem IsGradedComplex.prop {E : C} {K : CochainComplex C ℤ} (h : IsGradedComplex E K)
    {P : ObjectProperty C} [P.ContainsZero] [P.IsTriangulatedClosed₂] [P.IsClosedUnderIsomorphisms]
    (hK : ∀ p, P ((K.X p)⟦-p⟧)) : P E := by
  obtain ⟨T, i, g, δ, hT, -, a, b, -, hb, ⟨e⟩⟩ := h
  have key (p : ℤ) : P (T p) := by
    obtain h | h := le_total b p
    · exact P.prop_of_isZero (hb p h)
    · induction p, h using Int.leInductionDown with
      | base => exact P.prop_of_isZero (hb b le_rfl)
      | pred p _ hp =>
        exact P.ext_of_isTriangulatedClosed₂ _ (hT (p - 1)) (by simpa using hp) (hK _)
  exact P.prop_of_iso e (key a)

end WebsterWilliamson
