/-
The powers of a holomorphic 2-form as complex valued forms on the underlying real manifold.
-/
import Canon.Manifold.Dolbeault
import Canon.Manifold.HolomorphicSymplecticForm

/-!
# Powers of a form of type `(2, 0)`

## Main definitions

* `Manifold.twoFormPower σ j`: the form `σ ∧ ⋯ ∧ σ` of degree `2 j`.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X]

/-- The power `σ^j` of a form `σ` of type `(2, 0)` on a complex manifold: the wedge product of `j`
copies of `σ`, read as a complex valued form of degree `2 j` on the underlying real manifold; for
`j = 0` it is the constant `1`.

See more: standard textbooks
Convention: the iterated product of `Manifold.wedgeForms`, so without further factors: for `σ = dz₁ ∧ dz₂ + dz₃ ∧ dz₄`, `σ^2 = 2 dz₁ ∧ dz₂ ∧ dz₃ ∧ dz₄`. -/
def twoFormPower (σ : (x : X) → TangentSpace 𝓘(ℂ, E) x [⋀^Fin 2]→L[ℂ] ℂ) :
    (j : ℕ) → (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * j)]→L[ℝ] ℂ
  | 0 => fun _ => show E [⋀^Fin (2 * 0)]→L[ℝ] ℂ from
      ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1
  | j + 1 => wedgeForms (twoFormPower σ j) fun x =>
      show E [⋀^Fin 2]→L[ℝ] ℂ from
        (show E [⋀^Fin 2]→L[ℂ] ℂ from σ x).restrictScalars ℝ

end Manifold

end
