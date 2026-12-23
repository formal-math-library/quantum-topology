/-
Sequences of stationary solutions for one exact field.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugSequence

/-!
# Stationary solutions

For larger and larger multiples of one exact field we look at stationary solutions, as paths that
do not depend on the time.

## Main definitions

* `SeibergWitten.HeegaardPlug.PathSequence.IsStationary`: sequences of stationary solutions.
* `SeibergWitten.HeegaardPlug.PathSequence.HasScreenLimit`: convergence of the zeros on the screen
  of a plug.
-/

open Complex Filter Manifold MeasureTheory Set Topology
open SeibergWitten.LargeField (IsPath spinorVector)
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug.PathSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]

/-- The constant paths `x n` solve the equations for larger and larger multiples of the field `G`,
and their masses are bounded. -/
structure IsStationary (P : PathSequence o) (G : ExactField o) (x : ℕ → MonopoleFloer.Field M) :
    Prop where
  field_eq (n : ℕ) : P.field n = G
  path_eq (n : ℕ) : P.path n = fun _ => x n
  isPath (n : ℕ) : IsPath G.isFrame (fun y => G.vector (P.direction y) y) G.field 0
    (P.strength n) fun _ => x n
  exists_integral_le : ∃ C, ∀ n, ∫ y, P.strength n *
    ‖spinorVector (P.direction y) ((x n).2 y) - G.field y‖ ∂frameVolume G.frame ≤ C

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {g : ℕ}
  {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)}
  {T L : ℝ}

/-- At the points of the screen of the plug `F` the fields of the sequence are steady and have
holomorphic coordinates, and the zeros of the spinors tend to the holomorphic curves `N` over the
pages, `B` outside the plug, and `E` near the short orbit. -/
structure HasScreenLimit (P : PathSequence o) (F : PlugField o ι a b c thin T L) (D : ℝ)
    (N : ℂ → S → ℕ∞) (B E : ℂ → ℂ → ℕ∞) : Prop where
  page (q : ℂ × S) (hq : (q.2, 2 - q.1.re) ∈ F.page.source)
    (ht : 2 - q.1.re ∈ Icc (11 / 8) (13 / 8)) : P.IsSteadyAt D (F.pageMap q).2 ∧
      P.IsBoxAt F.pageMap q ∧ P.TendstoAt F.pageMap N q
  back (q : ℂ × ℂ) (hq : (q.2, 2 - q.1.re) ∈ F.back.source)
    (ht : 2 - q.1.re ∈ Icc (11 / 4) (13 / 4)) : P.IsSteadyAt D (F.backMap q).2 ∧
      P.IsBoxAt F.backMap q ∧ P.TendstoAt F.backMap B q
  short (q : ℂ × ℂ) (hq : ‖q.2‖ ≤ F.short.radius / 2) : P.IsSteadyAt D (F.tubeMap q).2 ∧
    P.IsBoxAt F.tubeMap q ∧ P.TendstoAt F.tubeMap E q

end SeibergWitten.HeegaardPlug.PathSequence
