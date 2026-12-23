/-
The double mate of a morphism between objects with two-sided duals, and the twisted cyclicity
of the traces of `Canon.Lemmas.Pivotal.Trace`.
-/
import Canon.Lemmas.Center.Mate
import Canon.Lemmas.Pivotal.Linear
import Canon.Lemmas.Pivotal.Rotation

/-!
# The double mate and twisted cyclicity of traces

Let `X'` be a two-sided dual of `X` and `Y'` one of `Y` (exact pairings `(X, X')`, `(X', X)`,
`(Y, Y')`, `(Y', Y)`). A morphism `f : X ⟶ Y` has a mate `Y' ⟶ X'` for the first pairings, and
that morphism has a mate `X ⟶ Y` for the second ones. The result, `SquaredNorm.twist f`, is
the morphism `a_Y⁻¹ ∘ f** ∘ a_X` when the second pairings are read as isomorphisms
`a : X ≅ X**`. It is functorial and linear in `f`, and it measures the failure of the traces
to be cyclic: `tr⁺ (v ≫ u) = tr⁺ (u ≫ twist v)` and `tr⁻ (v ≫ u) = tr⁻ (twist u ≫ v)`.

No pivotal structure is assumed: the two pairings of an object are unrelated.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace SquaredNorm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section twist

variable (X X' Y Y' Z Z' : C) [ExactPairing X X'] [ExactPairing X' X] [ExactPairing Y Y']
  [ExactPairing Y' Y] [ExactPairing Z Z'] [ExactPairing Z' Z]

/-- The double mate of `f : X ⟶ Y` with respect to two-sided duals `X'` of `X` and `Y'` of
`Y`: the mate `Y' ⟶ X'` for the pairings `(X, X')`, `(Y, Y')`, followed by the mate `X ⟶ Y`
for the pairings `(Y', Y)`, `(X', X)`. -/
def twist (f : X ⟶ Y) : X ⟶ Y :=
  Pivotal.rightMate Y' Y X' X (Pivotal.rightMate X X' Y Y' f)

/-- The double mate of an identity is an identity. -/
theorem twist_id : twist X X' X X' (𝟙 X) = 𝟙 X := by
  rw [twist, CenterInduction.rightMate_id, CenterInduction.rightMate_id]

/-- The double mate is functorial. -/
theorem twist_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    twist X X' Z Z' (f ≫ g) = twist X X' Y Y' f ≫ twist Y Y' Z Z' g := by
  rw [twist, twist, twist, CenterInduction.rightMate_comp (Y' := Y'),
    CenterInduction.rightMate_comp (Y' := Y)]

/-- Twisted cyclicity of the right trace: for `u : X ⟶ Y` and `v : Y ⟶ X`, the trace of
`v ≫ u` on `Y` is the trace of `u ≫ twist v` on `X`. -/
theorem rightTrace_comp (u : X ⟶ Y) (v : Y ⟶ X) :
    Pivotal.rightTrace Y Y' (v ≫ u) = Pivotal.rightTrace X X' (u ≫ twist Y Y' X X' v) := by
  dsimp only [Pivotal.rightTrace, twist]
  calc
    _ = (η_ Y Y' ≫ v ▷ Y') ≫ u ▷ Y' ≫ ε_ Y' Y := by simp
    _ = η_ X X' ≫ (X ◁ Pivotal.rightMate Y Y' X X' v ≫ u ▷ Y') ≫ ε_ Y' Y := by
      rw [← Pivotal.coevaluation_rightMate Y Y' X X' v]; simp
    _ = η_ X X' ≫ u ▷ X' ≫ (Y ◁ Pivotal.rightMate Y Y' X X' v ≫ ε_ Y' Y) := by
      rw [whisker_exchange]; simp
    _ = _ := by
      rw [← Pivotal.rightMate_evaluation X' X Y' Y (Pivotal.rightMate Y Y' X X' v)]; simp

/-- Twisted cyclicity of the left trace: for `u : X ⟶ Y` and `v : Y ⟶ X`, the trace of
`v ≫ u` on `Y` is the trace of `twist u ≫ v` on `X`. -/
theorem leftTrace_comp (u : X ⟶ Y) (v : Y ⟶ X) :
    Pivotal.leftTrace Y Y' (v ≫ u) = Pivotal.leftTrace X X' (twist X X' Y Y' u ≫ v) := by
  dsimp only [Pivotal.leftTrace, twist]
  calc
    _ = η_ Y' Y ≫ Y' ◁ v ≫ (Y' ◁ u ≫ ε_ Y Y') := by simp
    _ = η_ Y' Y ≫ (Y' ◁ v ≫ Pivotal.rightMate X X' Y Y' u ▷ X) ≫ ε_ X X' := by
      rw [← Pivotal.rightMate_evaluation X X' Y Y' u]; simp
    _ = (η_ Y' Y ≫ Pivotal.rightMate X X' Y Y' u ▷ Y) ≫ X' ◁ v ≫ ε_ X X' := by
      rw [whisker_exchange]; simp
    _ = _ := by
      rw [← Pivotal.coevaluation_rightMate Y' Y X' X (Pivotal.rightMate X X' Y Y' u)]; simp

end twist

section additive

variable [Preadditive C] [MonoidalPreadditive C]
variable (X X' Y Y' : C) [ExactPairing X X'] [ExactPairing X' X] [ExactPairing Y Y']
  [ExactPairing Y' Y]

/-- The double mate is additive. -/
theorem twist_add (f g : X ⟶ Y) :
    twist X X' Y Y' (f + g) = twist X X' Y Y' f + twist X X' Y Y' g := by
  rw [twist, twist, twist, CenterInduction.rightMate_add, CenterInduction.rightMate_add]

/-- The double mate of zero is zero. -/
theorem twist_zero : twist X X' Y Y' (0 : X ⟶ Y) = 0 := by
  rw [twist, CenterInduction.rightMate_zero, CenterInduction.rightMate_zero]

/-- The double mate commutes with finite sums. -/
theorem twist_sum {J : Type*} (s : Finset J) (f : J → (X ⟶ Y)) :
    twist X X' Y Y' (∑ j ∈ s, f j) = ∑ j ∈ s, twist X X' Y Y' (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [twist_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, twist_add, ih]

end additive

section linear

variable {k : Type*} [Semiring k] [Preadditive C] [MonoidalPreadditive C] [Linear k C]
  [MonoidalLinear k C]
variable (X X' Y Y' : C) [ExactPairing X X'] [ExactPairing X' X] [ExactPairing Y Y']
  [ExactPairing Y' Y]

/-- The double mate is linear. -/
theorem twist_smul (a : k) (f : X ⟶ Y) :
    twist X X' Y Y' (a • f) = a • twist X X' Y Y' f := by
  rw [twist, twist, CenterInduction.rightMate_smul, CenterInduction.rightMate_smul]

end linear

end SquaredNorm
