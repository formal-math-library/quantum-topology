/-
Isometric copies of an exact field.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Field

/-!
# Isometric copies of an exact field

A diffeomorphism carries the metric, the one-form and the field of an exact field to those of
another one.

## Main definition

* `SeibergWitten.HeegaardPlug.ExactField.IsCopy`
-/

open Manifold
open scoped ContDiff Manifold Matrix

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The diffeomorphism `Φ` carries the lengths, the one-form and the field of `G` to those of `G'`. -/
structure ExactField.IsCopy (G G' : ExactField o) (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) : Prop where
  dotProduct_eq (x : M) (u v : Fin 3 → ℝ)
    (h : mfderiv (𝓡 3) (𝓡 3) Φ x (G.vector u x) = G'.vector v (Φ x)) : u ⬝ᵥ u = v ⬝ᵥ v
  form_apply (x : M) (u : TangentSpace (𝓡 3) x) :
    G'.form (Φ x) (fun _ => mfderiv (𝓡 3) (𝓡 3) Φ x u) = G.form x fun _ => u
  mfderiv_field (x : M) : mfderiv (𝓡 3) (𝓡 3) Φ x (G.vector (G.field x) x) =
    G'.vector (G'.field (Φ x)) (Φ x)

end SeibergWitten.HeegaardPlug
