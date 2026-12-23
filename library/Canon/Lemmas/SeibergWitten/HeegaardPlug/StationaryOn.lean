/-
Sequences of stationary solutions over an open set.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PathSequence

/-!
# Stationary solutions over an open set

If the exact fields change along a sequence in a closed set only, the stationary solutions solve the
equations for one field off this set. For many limits this is enough.

## Main definition

* `SeibergWitten.HeegaardPlug.PathSequence.IsStationaryOn`: these sequences.
-/

open Filter Manifold MeasureTheory Set
open SeibergWitten.LargeField (IsPathAt spinorVector)
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug.PathSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]

/-- Over the open set `V` the constant paths `x n` solve the equations for larger and larger
multiples of the field `G`. Their spinors and their masses over `V` are bounded. -/
structure IsStationaryOn (P : PathSequence o) (G : ExactField o) (V : Set M)
    (x : ℕ → MonopoleFloer.Field M) : Prop where
  isOpen : IsOpen V
  field_eq (n : ℕ) : P.field n = G
  path_eq (n : ℕ) : P.path n = fun _ => x n
  isPathAt (n : ℕ) (t : ℝ) (y : M) (hy : y ∈ V) : IsPathAt G.isFrame
    (fun y => G.vector (P.direction y) y) G.field 0 (P.strength n) (fun _ => x n) t y
  eventually_norm_sq_le : ∀ᶠ n in atTop, ∀ y ∈ V,
    ‖(x n).2 y‖ ^ 2 ≤ √(G.field y ⬝ᵥ G.field y) + 1
  exists_integral_le : ∃ C, ∀ n, ∫ y in V, P.strength n *
    ‖spinorVector (P.direction y) ((x n).2 y) - G.field y‖ ∂frameVolume G.frame ≤ C

/-- Subsequences of stationary solutions. -/
theorem IsStationaryOn.comp {P : PathSequence o} {G : ExactField o} {V : Set M}
    {x : ℕ → MonopoleFloer.Field M} (h : P.IsStationaryOn G V x) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    (P.comp hφ).IsStationaryOn G V (x ∘ φ) :=
  ⟨h.isOpen, fun n => h.field_eq (φ n), fun n => h.path_eq (φ n), fun n => h.isPathAt (φ n),
    hφ.tendsto_atTop.eventually h.eventually_norm_sq_le,
    h.exists_integral_le.imp fun _ hC n => hC (φ n)⟩

end SeibergWitten.HeegaardPlug.PathSequence
