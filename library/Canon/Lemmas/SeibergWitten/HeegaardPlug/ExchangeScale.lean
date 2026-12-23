/-
The scales of a fine field where two lines can be exchanged.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangeSides

/-!
# Scales for an exchange

Two lines in a plug exchange the fields in the handles, where their wide strips are the same. For
this the barriers of all handles end at the same place of the strips, and the exchange is slow.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.IsExchangeScale`: the conditions on the scale.
-/

open Manifold SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {w d : ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
  {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
  {ε δ μ B : ℝ}

/-- **The lines over `N` can be exchanged** at the scale `s`, with the numbers `Z` of their strips:
on all components of the strip the barriers end at the same place, far from the edges, and the
exchange is slow. -/
structure AlignedField.IsExchangeScale (N : AlignedField F A H P ν ε δ μ B) (s : FineScale w d)
    (Z : StripSize g) : Prop where
  μ_pos : 0 < μ
  ε_mem : ε ∈ Ioc 0 (1 / 4)
  right_add_le : s.right + s.room ≤ B
  isStripSize : N.IsStripSize s Z
  rayPlace_eq (j : Fin g ⊕ Fin g) {r : ℝ} (hr : r ≤ s.right + s.room) :
    N.rayPlace s r j = N.barrierPlace s + (r - s.right) / ((1 - 2 * ε) / μ)
  room_le : s.room ≤ -((1 - 2 * ε) / μ * N.barrierPlace s)
  norm_gradient_le (y : M) : ‖pathGradient N.frame (fun _ => N.exchangeAngle s) 0 y‖ ≤
    Z.exchange / (8 * Z.r)
  abs_deriv_le (x : ℝ) : |deriv (s.stripAngle ((1 - 2 * ε) / μ) (N.barrierPlace s)) x| ≤
    Z.exchange / (8 * Z.r)

end SeibergWitten.HeegaardPlug
