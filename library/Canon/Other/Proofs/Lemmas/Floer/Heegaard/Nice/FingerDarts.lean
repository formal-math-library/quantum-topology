import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.EdgeInsert
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.FingerRegions

/-!
# The frame and darts of a fingered system

The finger meets the alpha line at two crossings, the right one (`true`) and the left one. Their
darts are named by the crossing, by whether they are beyond the alpha line and by whether they
are inside the finger. A frame of the fingered system keeps the old times and has two new ones in
the gap of either edge of the chart, at which these darts have the times, directions and sides
below.

## Main definitions

* `Canon.Floer.Heegaard.CurveSystem.FingerChart.FingerFrame`: such a frame, with the old and new
  darts.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.Floer.Heegaard.CurveSystem.FingerChart

open Nice

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {m k : ℕ} {H : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S}

/-- A frame of the system `H'` fingered in `c`, with its old and new darts. The chart meets the
beta circle `i` at the time `u₁` with the side `v` upward, and the alpha circle `j` at the time
`u₂` with the side `v'` downward. -/
structure FingerFrame (c : H.FingerChart o) (F : H.CurveFrame o) (H' : CurveSystem S m k)
    (i j : Fin m) (u₁ u₂ : ℝ) (v v' : Bool) where
  /-- The frame. -/
  frame : H'.CurveFrame o
  /-- The old darts. -/
  old : H.Dart → H'.Dart
  /-- The new darts: right crossing or left, beyond the alpha line or not, inside or not. -/
  new : Bool × Bool × Bool → H'.Dart
  /-- The new times on the alpha circle. -/
  timeA : Bool → ℝ
  /-- The new times on the beta circle. -/
  timeB : Bool → ℝ
  coe_old : ∀ d, ((old d).1 : S) = d.1
  old_flipDart : ∀ a d, old (H.flipDart a d) = H'.flipDart a (old d)
  bijective : Bijective (Sum.elim old new)
  frequently_region : ∀ d : H.Dart, ∃ᶠ z in 𝓝 (d.1 : S),
    z ∈ H.regionSet (dartRegion F.isTransverse d) ∧
      z ∈ H'.regionSet (dartRegion frame.isTransverse (old d))
  exists_mem_tip : ∀ r : Bool, ∃ z ∈ c.tip,
    z ∈ H'.regionSet (dartRegion frame.isTransverse (new (r, true, true)))
  insertion_alpha : F.IsInsertion frame old true j u₂ timeA
  insertion_beta : F.IsInsertion frame old false i u₁ timeB
  ordered_alpha : 0 < sgn v' * (timeA false - timeA true)
  ordered_beta : 0 < sgn v * (timeB true - timeB false)
  dartAt_alpha : ∀ r f l : Bool,
    frame.DartAt true j (timeA r) ((r == l) == v') (f == !v') (new (r, f, l))
  dartAt_beta : ∀ r f l : Bool,
    frame.DartAt false i (timeB r) ((r == f) == !v) (l == !v) (new (r, f, l))

end Canon.Floer.Heegaard.CurveSystem.FingerChart

end
