import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.NilpotentCone.FaithfulComodule
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.ReductiveGroup.Borel.TorusWeights

/-!
# Root-spanned tori

The tangent vectors of a torus `T = Spec k[X]` at the unit are the additive maps `X → k`.  A root
decomposition of `Lie G` for `T` makes the image of `Lie T` a root-spanned subspace, with the
differentials of the roots as roots.

## Main results

* `HopfAlgebra.exists_torusVector_eq`: the Lie algebra of the torus itself.
-/

noncomputable section

open Module

universe u v w

namespace SatakeTheory.RankOne.HopfAlgebra

open _root_.HopfAlgebra

section Torus

variable {k : Type u} [Field k] {X : Type w} [AddCommGroup X]

variable (k X) in
/-- The tangent vector at the unit of the torus given by an additive map on its characters. -/
def torusVector : (X →+ k) →ₗ[k] PointDerivation k (AddMonoidAlgebra k X) :=
  torusLieHom (BialgHom.id k (AddMonoidAlgebra k X))

/-- The differential of a character at a tangent vector of the torus. -/
@[simp]
theorem characterDifferential_torusVector (χ : X) (l : X →+ k) :
    characterDifferential χ (torusVector k X l) = l χ := by
  rw [characterDifferential_apply, torusVector, torusLieHom_apply, toForm_torusLie]
  simp [characterForm_single]

/-- Every tangent vector at the unit of the torus comes from an additive map. -/
theorem exists_torusVector_eq (x : PointDerivation k (AddMonoidAlgebra k X)) :
    ∃ l, torusVector k X l = x := by
  have hmap : ∀ y, PointDerivation.map (BialgHom.id k (AddMonoidAlgebra k X)) y = y := fun y =>
    PointDerivation.ext fun _ => rfl
  have h : x ∈ LinearMap.range (torusLieHom (BialgHom.id k (AddMonoidAlgebra k X))) := by
    rw [range_torusLieHom]
    exact ⟨x, hmap x⟩
  exact h

/-- Tangent vectors of the torus with equal differentials of all characters are equal. -/
theorem eq_of_forall_characterDifferential {x y : PointDerivation k (AddMonoidAlgebra k X)}
    (h : ∀ χ, characterDifferential χ x = characterDifferential χ y) : x = y := by
  obtain ⟨l, rfl⟩ := exists_torusVector_eq x
  obtain ⟨l', rfl⟩ := exists_torusVector_eq y
  exact congrArg _ (AddMonoidHom.ext fun χ => by simpa using h χ)

end Torus

end SatakeTheory.RankOne.HopfAlgebra
