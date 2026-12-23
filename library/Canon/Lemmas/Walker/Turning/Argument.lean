/-
Continuous arguments of the determinants of Lagrangian subspaces.
-/
import Canon.Lemmas.Walker.Turning.Frame

/-!
# The argument of a family of Lagrangian subspaces

A Lagrangian subspace of the normal vectors at a character is the graph of a unitary matrix in the
coordinates of the frame.  We follow the argument of its determinant along families of characters,
and we define the angle between two Lagrangian subspaces.

## Main definitions

* `ComparisonTheorems.Walker.IsArgument`
* `ComparisonTheorems.Walker.meetingAngle`
-/

open Complex Set Matrix
open scoped ComplexConjugate Real

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ} {F : Type*} [Group F] {a b : Fin g → F} {S : Type*} [TopologicalSpace S]

/-- The function `θ` is a continuous argument, in turns, of the determinants of the spaces `L p` at
the characters with logarithms `v p`. -/
def IsArgument (a b : Fin g → F) (v : S → Additive F →+ ℝ) (L : S → Set (F → ℂ)) (θ : S → ℝ) :
    Prop :=
  Continuous θ ∧ ∀ p, ∃ V : Matrix (Fin g) (Fin g) ℂ, HasMatrix a b (v p) V (L p) ∧
    V.det = exp (2 * π * θ p * I)

/-- The argument belongs to the matrices of the spaces. -/
lemma IsArgument.det_eq {v : S → Additive F →+ ℝ} {L : S → Set (F → ℂ)} {θ : S → ℝ}
    (h : IsArgument a b v L θ) {p : S} {V : Matrix (Fin g) (Fin g) ℂ}
    (hV : HasMatrix a b (v p) V (L p)) : V.det = exp (2 * π * θ p * I) := by
  obtain ⟨V', h1, h2⟩ := h.2 p
  rw [hV.unique h1, h2]

/-- The angle between two spaces `L` and `L'` at the character with logarithm `v`, in turns. -/
def meetingAngle (a b : Fin g → F) (v : Additive F →+ ℝ) (L L' : Set (F → ℂ)) : ℝ :=
  Classical.epsilon fun r => ∃ V W : Matrix (Fin g) (Fin g) ℂ, HasMatrix a b v V L ∧
    HasMatrix a b v W L' ∧ r = phase (1 - Wᴴ * V) / π

/-- The angle is computed with the matrices of the two spaces. -/
lemma HasMatrix.meetingAngle_eq {v : Additive F →+ ℝ} {L L' : Set (F → ℂ)}
    {V W : Matrix (Fin g) (Fin g) ℂ} (hV : HasMatrix a b v V L) (hW : HasMatrix a b v W L') :
    meetingAngle a b v L L' = phase (1 - Wᴴ * V) / π := by
  obtain ⟨V', W', h1, h2, h3⟩ := Classical.epsilon_spec (p := fun r =>
    ∃ V W : Matrix (Fin g) (Fin g) ℂ, HasMatrix a b v V L ∧ HasMatrix a b v W L' ∧
      r = phase (1 - Wᴴ * V) / π) ⟨_, V, W, hV, hW, rfl⟩
  rw [hV.unique h1, hW.unique h2]
  exact h3

end ComparisonTheorems.Walker
