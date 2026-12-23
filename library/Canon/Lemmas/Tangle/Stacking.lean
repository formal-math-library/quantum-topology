/-
The product of isotopy classes of tangles exists and is unique.
-/
import Canon.Lemmas.Tangle.ProductClass
import Canon.Lemmas.Tangle.ProductCongruence
import Canon.Tangle.Stacking

/-!
# Stacking isotopy classes of tangles

The product of two tangles is a relation between tangles.  It gives a product of isotopy classes:
this exists exactly when the signs of the end points on the common face agree, and it is unique.

## Main results

* `TangleB.exists_isStacking_iff`: two classes have a product exactly when the signs agree.
* `TangleB.IsStacking.freeEndIsotopic`: the product of two classes is unique.
-/

namespace TangleB

variable {a₁ c₁ a₂ c₂ a c : ℕ} {T₁ S₁ : TangleB a₁ c₁} {T₂ S₂ : TangleB a₂ c₂} {T S : TangleB a c}

/-- **The product of two isotopy classes** exists exactly when the signs of the end points of the
upper tangle on its bottom line are those of the lower tangle on its top line. -/
theorem exists_isStacking_iff : (∃ (S₁ : TangleB a₁ c₁) (S₂ : TangleB a₂ c₂) (a c : ℕ)
    (T : TangleB a c), T₁.IsotopicB S₁ ∧ T₂.IsotopicB S₂ ∧ S₁.IsStacking S₂ T) ↔
      T₁.botWord = T₂.topWord := by
  refine ⟨fun ⟨S₁, S₂, a, c, T, h₁, h₂, hT⟩ => ?_, exists_isotopic_isProduct⟩
  rw [h₁.botWord_eq, h₂.topWord_eq]
  exact IsProduct.botWord_eq_topWord hT

/-- **The product of two isotopy classes is unique.**  The end points may move along the top and
bottom lines, and the boxes may be rescaled. -/
theorem IsStacking.freeEndIsotopic (h : T₁.IsStacking T₂ T) (h' : S₁.IsStacking S₂ S)
    (h₁ : T₁.FreeEndIsotopic S₁) (h₂ : T₂.FreeEndIsotopic S₂) : T.FreeEndIsotopic S :=
  IsProduct.freeEndIsotopic_congr h h' h₁ h₂

end TangleB
