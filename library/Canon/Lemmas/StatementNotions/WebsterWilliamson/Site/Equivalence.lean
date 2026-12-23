import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.DirectImage

/-!
# Equivalent presentations of a quotient stack

A map of quotient stacks is an equivalence if it is one for the groupoids of the points with values
in any algebra.

## Main definitions

* `WebsterWilliamson.QuotientStack.Map.IsEquivalence`: the equivalences.
-/

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [CommRing k] {S T : QuotientStack k}

/-- A map of quotient stacks is an equivalence if the groupoids of the points with values in any
algebra are equivalent. -/
def Map.IsEquivalence (φ : Map S T) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra k A],
    (∀ (x y : S.Points A) (h : T.Group A), h • φ.onPoints x = φ.onPoints y →
      ∃! g : S.Group A, g • x = y ∧ φ.onGroup A g = h) ∧
    ∀ y : T.Points A, ∃ (x : S.Points A) (h : T.Group A), h • φ.onPoints x = y

variable {φ : Map S T} (hφ : φ.IsEquivalence)
include hφ

theorem Map.IsEquivalence.isUniversal {A : Type} [CommRing A] [Algebra k A] {x : S.Points A}
    {y : T.Points A} {h : T.Group A} (hx : h • φ.onPoints x = y) : φ.IsUniversal y x h where
  smul_onPoints := hx.trans (mapPoint_id y).symm
  existsUnique {C} _ _ f x' h' hx' := by
    obtain ⟨g, ⟨h₁, h₂⟩, h₃⟩ := (hφ C).1 x' (mapPoint f x) ((mapGroup f h)⁻¹ * h') (by
      rw [mul_smul, hx', ← hx, mapPoint_smul, inv_smul_smul, φ.onPoints_mapPoint])
    refine ⟨(f, g), ⟨rfl, h₁, by rw [h₂, mul_inv_cancel_left]⟩, ?_⟩
    rintro ⟨σ, g'⟩ ⟨rfl, e₂, e₃⟩
    exact Prod.ext rfl (h₃ g' ⟨e₂, eq_inv_mul_of_mul_eq e₃⟩)

theorem Map.IsEquivalence.isSmooth : φ.IsSmooth :=
  Map.IsSmooth.of_isUniversal fun A _ _ y ↦ by
    obtain ⟨x, h, hx⟩ := (hφ A).2 y
    exact ⟨A, _, _, _, inferInstance, x, h, inferInstance, hφ.isUniversal hx⟩

end WebsterWilliamson.QuotientStack
