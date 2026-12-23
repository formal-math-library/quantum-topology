/-
Sequences of solutions whose zeros stay near a holomorphic disc.
-/
import Canon.FloerAnalysis.DiskRegularity
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Subsequences

/-!
# Zeros that stay near a disc

The zeros of solutions of the Seiberg-Witten equations with growing perturbations tend to points of
the pages of a plug. We ask that they stay near those of a holomorphic disc, at all times.

## Main definition

* `SeibergWitten.HeegaardPlug.PathSequence.StaysNear P F u δ ρ s₀ O W Z`: the zeros of the paths of
  `P` stay near the disc `u`.
-/

open Filter FloerAnalysis HeegaardFloer Manifold Metric Set SymmetricProductSpace
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ω S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}

open Classical in
/-- Over the set `Z` the spinors do not vanish. On the pages between the times `1 + δ` and `2 - δ`
the limits of the zeros, also at times that move, are the points of tuples, off a disc of radius `ρ`
about the basepoint. At a distance of `s₀` from the edges they are near those of the disc `u` in the
sense of `O`, and nearer to the edges they have one point in each of the sets `W`. -/
structure PathSequence.StaysNear (P : PathSequence o) (F : PlugField o ι a b c thin T L)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)) (δ ρ s₀ : ℝ)
    (O : Set (SymmetricProductSpace S g × SymmetricProductSpace S g)) (W : Fin g ⊕ Fin g → Set S)
    (Z : Set M) : Prop where
  eventually_notMem : ∀ᶠ n in atTop, ∀ t, ∀ x ∈ Z, (t, x) ∉ P.smallSet n
  exists_tuple (φ : ℕ → ℕ) (hφ : StrictMono φ) (s : ℕ → ℝ) (N : ℂ → S → ℕ∞)
    (hN : ∀ x : ℂ × S, x.2 ≠ c.symm 0 → x.1.re ∈ Ioo δ (1 - δ) →
      ((P.comp hφ).shift s).TendstoAt F.pageMap N x) (ζ : ℂ) (hζ : ζ.re ∈ Ioo δ (1 - δ)) :
    ∃ w, (∀ p ∉ c.symm '' closedBall 0 ρ, N ζ p = (points w).count p) ∧
      (ζ.re ∈ Icc s₀ (1 - s₀) → ∀ᶠ n in atTop, (w, stripForm u (ζ.re, ζ.im + s n)) ∈ O) ∧
      (ζ.re < s₀ → w ∈ SymmetricProductSpace.mk '' univ.pi fun j => W (.inr j)) ∧
      (1 - s₀ < ζ.re → w ∈ SymmetricProductSpace.mk '' univ.pi fun j => W (.inl j))

end SeibergWitten.HeegaardPlug
