import Canon.Lemmas.Homology.EvaluationCone
import Canon.Zigzag.TwistFunctor

/-!
# The twist functors of the zigzag algebra are exact

`R_i ⊗ -` commutes with shifts and carries distinguished triangles to distinguished triangles.
-/

universe u

open CategoryTheory

noncomputable section

namespace ZigzagAlgebra

variable {k : Type u} [Field k] {m : ℕ}

/-- `twist i` can be given the structure of a triangulated functor. -/
theorem exists_twist_isTriangulated (i : Fin m) :
    ∃ _ : (twist (k := k) i).CommShift ℤ, (twist (k := k) i).IsTriangulated := by
  obtain ⟨_, _⟩ := CochainComplex.evaluationCone.exists_isTriangulated_of_factors
    (projectiveTensor (k := k) i) (evaluation i) (twistDerived i) (twistDerivedFactors i)
  exact ⟨inferInstanceAs ((ObjectProperty.lift _ (DerivedCategory.Bounded.ι ⋙ twistDerived i)
      fun X => bounded_twistDerived i X.obj X.2).CommShift ℤ),
    ObjectProperty.isTriangulated_lift _ _ _⟩

end ZigzagAlgebra
