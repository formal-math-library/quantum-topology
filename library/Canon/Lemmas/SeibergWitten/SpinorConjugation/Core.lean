/-
The triple product as a real part.
-/
import Canon.Lemmas.SeibergWitten.SpinorConjugation.Basic

/-!
# Change of the nowhere vanishing field inside one spin-c structure: basic lemmas

In the frame model the spinor bundle of every nowhere vanishing field `u` is trivial with fibre
the quaternions, and the complex structure is right multiplication by minus the direction `n` of
`u`.  Two fields `u`, `u'` give isomorphic structures exactly when a map `g` to the unit
quaternions conjugates one direction into the other, `n' = star g * n * g`: the isomorphism is
then `ψ ↦ ψ * g`, which commutes with Clifford multiplication.  With `r i` the vector of
`(e i g) * star g` and `θ i = 2 (n · r i)`, it carries the connection of `A₀ + i a` to that of
`A₀' + i (a + θ)`; the change of the base curvature is the exterior derivative of `θ`.

## Main definitions

* `SeibergWitten.conjugationForm`: the one-form `θ i = 2 ((e i g) star g · n)` by which conjugation
  by `g` moves the base gauge field.
-/

open Set Quaternion Manifold MeasureTheory Matrix
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace SeibergWitten

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The one-form `θ i = 2 ((e i g) star g · n)` by which conjugation by `g` moves the base gauge
field. -/
def conjugationForm (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (g : M → ℍ[ℝ]) (x : M) (i : Fin 3) : ℝ :=
  2 * (mulFrameVec e g i x ⬝ᵥ direction he u x)

end Pointwise

end SeibergWitten
