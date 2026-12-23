/-
The sheets of a holomorphic curve along the rays behind the edges.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.EdgeSheets

/-!
# Sheets along rays

Behind the barriers the sheets of a holomorphic curve over a wide strip run along rays, to zeros of
the field. There fields along the curve are functions on the strip, with a bound that does not
depend on the curve.

## Main definition

* `SeibergWitten.VortexSurface.EdgeSheets.HasRays`
-/

open Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Behind the numbers `p'` the sheets `X` run along rays, where their charts have the bound `Λ`.
The time along the sheets is that of the strip, in the unit `k`. Near the ends `q` they lie in `S`.
The zeros of `σ` where `ψ` is not zero are on these parts of the sheets, and those where `θ` is not
zero are near the edges or behind them, up to the numbers `p₁`. -/
structure EdgeSheets.HasRays {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ) (σ P B : ℝ → Y → ℍ[ℝ]) (d : ℝ)
    (foot : ℝ × Y → ℝ × Y) (Λ r ℓ k : ℝ) (p₁ p' q : Fin g → Bool → ℝ) (S : Set Y) (ψ θ : Y → ℝ)
    (X : EdgeSheets Y g) : Prop where
  fst_eq (i : Fin g) (s : Bool) (z : ℂ) (hz : z ∈ sheetPart r ℓ q i s) :
    (X.point i s z).1 = k * z.im
  exists_isCurveChart (i : Fin g) (s : Bool) : ∃ (U : Set ℂ) (A A' C : ℂ → ℂ →L[ℝ] ℂ),
    sheetPart r ℓ q i s \ {z | z.re ∈ Ioo (p' i false) (p' i true)} ⊆ interior U ∧
      IsCurveChart he u v σ P B d foot Λ U (X.point i s) (X.field i s) (X.value i s) A A' C
  mem (i : Fin g) (s : Bool) (z : ℂ) (hz : z ∈ sheetPart r ℓ q i s)
    (h : z.re ∉ Icc (q i false + r) (q i true - r)) : (X.point i s z).2 ∈ S
  exists_end (t : ℝ) (y : Y) (h0 : σ t y = 0) (h : ψ y ≠ 0) :
    ∃ i s, ∃ z ∈ sheetPart r ℓ q i s, X.point i s z = (t, y) ∧
      z.re ∈ Icc (q i false + r) (p' i false - r) ∪ Icc (p' i true + r) (q i true - r)
  exists_edge (t : ℝ) (y : Y) (h0 : σ t y = 0) (h : θ y ≠ 0) :
    ∃ i s, ∃ z ∈ sheetPart r ℓ q i s, X.point i s z = (t, y) ∧
      z.re ∈ Icc (p₁ i false) (p₁ i true) \ Ioo (ℓ / 8) (1 - ℓ / 8)

end SeibergWitten.VortexSurface
