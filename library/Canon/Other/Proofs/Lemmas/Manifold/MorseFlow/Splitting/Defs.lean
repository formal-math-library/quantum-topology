import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Basic
import Canon.Other.Proofs.Manifold.Morse

/-!
# Splittings by a function and a field

A splitting of a function on a three-manifold is a cut of a pseudo-gradient which has the critical
points of index at most one below and the others above.

## Main definitions

* `IsPseudoGradient f X`: `f` increases along `X` off the critical points, where `X` vanishes;
* `HasNoConnection X φ L`: no orbit runs from a zero outside `L` into one in `L`;
* `IsLowCritical f p`: the second derivative at `p` is positive on a plane;
* `IsSplittingSet f U`: `U` is the lower side of a splitting of `f`.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- A smooth field which vanishes at the critical points of `f` and along which `f` increases
everywhere else. -/
structure IsPseudoGradient (f : M → ℝ) (X : M → EuclideanSpace ℝ (Fin n)) : Prop where
  contMDiff_field :
    ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M)
  eq_zero : ∀ p, IsCriticalPoint (𝓡 n) f p → X p = 0
  pos : ∀ x, ¬IsCriticalPoint (𝓡 n) f x → 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) f x (X x)

/-- No orbit of `φ` comes from a zero of `X` outside `L` and tends to a zero in `L`. -/
def HasNoConnection (X : M → EuclideanSpace ℝ (Fin n)) (φ : ℝ → M → M) (L : Set M) : Prop :=
  ∀ x a b, X a = 0 → X b = 0 → a ∉ L → b ∈ L → Tendsto (fun t => φ t x) atBot (𝓝 a) →
    ¬Tendsto (fun t => φ t x) atTop (𝓝 b)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- A critical point with second derivative positive on a plane: for a non-degenerate one, of
index at most one. -/
def IsLowCritical (f : M → ℝ) (p : M) : Prop :=
  IsCriticalPoint (𝓡 3) f p ∧ ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3),
    ∀ v, v ≠ 0 → 0 < chartHessian (𝓡 3) f p (L v) (L v)

/-- The field `X` is a pseudo-gradient of `f` and `h` a cut of it with the critical points of
index at most one exactly below. -/
structure IsSplitting (f : M → ℝ) (X : M → EuclideanSpace ℝ (Fin 3)) (h : M → ℝ) : Prop where
  pseudoGradient : IsPseudoGradient f X
  cut : IsFlowCut X h
  neg_iff : ∀ p, IsCriticalPoint (𝓡 3) f p → (h p < 0 ↔ IsLowCritical f p)

/-- `U` is the lower side of some splitting of `f`. -/
def IsSplittingSet (f : M → ℝ) (U : Set M) : Prop :=
  ∃ X h, IsSplitting f X h ∧ {x | h x < 0} = U

end Canon
