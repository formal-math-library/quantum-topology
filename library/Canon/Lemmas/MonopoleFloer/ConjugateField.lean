/-
Pairs of a connection and a spinor for two fields which give the same spin-c structure.
-/
import Canon.Lemmas.SeibergWitten.SpinorConjugation
import Canon.MonopoleFloer.Configuration

/-!
# Conjugate pairs

Two vector fields without zeros give the same spin-c structure if a map `g` to the unit quaternions
conjugates their directions. Then right multiplication of the spinors by `g` carries the pairs for
one field to those for the other.

## Main definition

* `MonopoleFloer.conjugateField`: the pair for the conjugate field.
-/

open Manifold SeibergWitten
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
  {u u' : (y : Y) → TangentSpace (𝓡 3) y} {g : Y → ℍ[ℝ]} {x : Field Y}

/-- The pair `x` for the field `u` as a pair for the field with the direction `g⁻¹ n g`. -/
def conjugateField (u : (y : Y) → TangentSpace (𝓡 3) y) (g : Y → ℍ[ℝ]) (x : Field Y) : Field Y :=
  (x.1 + conjugationForm he u g, fun y => x.2 y * g y)

variable {he}

theorem IsSmoothField.conjugateField (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) (hx : IsSmoothField x) :
    IsSmoothField (conjugateField he u g x) :=
  ⟨hx.1.add (contMDiff_conjugationForm hu hg),
    contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hx.2 hg⟩

/-- The conjugate map carries the pair back. -/
theorem conjugateField_star (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g)
    (hg1 : ∀ y, Quaternion.normSq (g y) = 1)
    (h : ∀ y, imQ (direction he u' y) = star (g y) * imQ (direction he u y) * g y) (x : Field Y) :
    conjugateField he u' (fun y => star (g y)) (conjugateField he u g x) = x := by
  refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
  · show x.1 y + conjugationForm he u g y + conjugationForm he u' (fun y => star (g y)) y = x.1 y
    rw [conjugationForm_star hg hg1 h, add_neg_cancel_right]
  · show x.2 y * g y * star (g y) = x.2 y
    rw [mul_assoc, Quaternion.self_mul_star, hg1, Quaternion.coe_one, mul_one]

end MonopoleFloer
