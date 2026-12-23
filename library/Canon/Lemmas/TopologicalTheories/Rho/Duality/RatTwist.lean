/-
Twists of rational matrices by a local cocycle.
-/
import Canon.Lemmas.TopologicalFour.LTwoSignature.Local
import Mathlib.Data.Rat.Cast.CharZero

/-!
# Twists of rational matrices

A rational matrix with rows and columns at points of a metric space twists to one over the
complex group algebra; this is additive, and multiplicative on local matrices.

## Main definitions

* `FarTopology.Rho.ratTwist`: the twist of a rational matrix.
-/

open Matrix TopologicalFour TopologicalFour.LTwo

noncomputable section

namespace FarTopology.Rho

variable {X : Type} {Γ : Type} {c : X → X → Γ} {J : Type} {p : J → X}

/-- The twist of a rational matrix. -/
def ratTwist (c : X → X → Γ) (p : J → X) (A : Matrix J J ℚ) :
    Matrix J J (MonoidAlgebra ℂ Γ) :=
  twist c p p (A.map (algebraMap ℚ ℂ))

/-- Twisting rational matrices is additive. -/
theorem ratTwist_add (A B : Matrix J J ℚ) :
    ratTwist c p (A + B) = ratTwist c p A + ratTwist c p B :=
  Matrix.ext fun i j => by simp [ratTwist, twist, MonoidAlgebra.single_add]

/-- Twisting rational matrices respects differences. -/
theorem ratTwist_sub (A B : Matrix J J ℚ) :
    ratTwist c p (A - B) = ratTwist c p A - ratTwist c p B :=
  eq_sub_of_add_eq (by rw [← ratTwist_add, sub_add_cancel])

/-- The twist of zero. -/
theorem ratTwist_zero : ratTwist c p (0 : Matrix J J ℚ) = 0 :=
  Matrix.ext fun i j => by simp [ratTwist, twist]

/-- A rational matrix stays local over the complex numbers. -/
theorem isLocal_map_algebraMap [PseudoMetricSpace X] {r : ℝ} {A : Matrix J J ℚ}
    (hA : IsLocal p p r A) : IsLocal p p r (A.map (algebraMap ℚ ℂ)) :=
  fun i j h => hA i j fun h0 => h (by simp [h0])

/-- The twist of a product of local matrices. -/
theorem ratTwist_mul [PseudoMetricSpace X] [Group Γ] [Fintype J] {ρ : ℝ}
    (hc : IsLocalCocycle ρ c) {A B : Matrix J J ℚ} {r s : ℝ}
    (hA : IsLocal p p r A) (hB : IsLocal p p s B) (hr : 0 ≤ r) (hs : 0 ≤ s) (hρ : r + s ≤ ρ) :
    ratTwist c p (A * B) = ratTwist c p A * ratTwist c p B := by
  rw [ratTwist, Matrix.map_mul, twist_mul hc (isLocal_map_algebraMap hA)
    (isLocal_map_algebraMap hB) hr hs hρ]
  rfl

end FarTopology.Rho

end
