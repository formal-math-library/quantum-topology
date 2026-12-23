import Canon.Lemmas.Skein.SLnCut.SweepEvents
import Canon.Lemmas.Skein.SLnCut.SweepValue

/-!
# The two moves of a sweep

Along the parameters of a window two things happen to a generic web: at a regular level `x = -w`
the heights `h + ε y` of two crossings are exchanged, and at an event the crossings near one point
appear, disappear or pass a vertex.  Invariance under a move says that the sums just before and
just after it are equal.

## Main definitions

* `Skein.SLnCut.levelPoints ψ U F w`: the crossings at the parameter `w`, in coordinates.
* `Skein.SLnCut.IsExchangeInvariant`, `Skein.SLnCut.IsEventInvariant`: the two moves keep sums.
-/

open scoped Manifold ContDiff Topology
open Set

universe u

noncomputable section

namespace Skein.SLnCut

open Fibred

section Points

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The points of the window on the level `x = -w` which are points of the framed points `F`. -/
def levelPoints (ψ : Coords → S × ℝ) (U : Set Coords)
    (F : Set (TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))) (w : ℝ) : Set Coords :=
  {q | q ∈ U ∧ ψ q ∈ Sigma.fst '' F ∧ q 0 + w = 0}

/-- The height at the parameter `ε` of the point with the coordinates `q`. -/
def levelHeight (ε : ℝ) (q : Coords) : ℝ :=
  q 2 + ε * q 1

end Points

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n : ℕ} {M : Type*} [AddCommMonoid M]

/-- The exchange of the heights of two crossings keeps the sum: for the parameters in `T`, if at
`(w, ε)` exactly the crossings `p` and `q` have one height and the parameters `(w, ε')` with `ε'`
near `ε` are otherwise good, then the sums at some arbitrarily near parameters on the two sides
are equal. -/
def IsExchangeInvariant (pr : S₀ → S) (A : Set S) (ψ : Coords → S × ℝ) (χ : Coords → ℝ)
    (U : Set Coords) (f : FramedWeb (𝓡∂ 2) S₀ n → M) (Kc : Set (S × ℝ)) (T : Set (ℝ × ℝ)) :
    Prop :=
  ∀ ⦃nC nE : ℕ⦄ ⦃c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)⦄
    ⦃e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)⦄
    ⦃W : FramedWeb (𝓡∂ 2) S n⦄, IsWebParam n c e → W.frames = webFrames c e →
    W.vertices = webVertices e → Sigma.fst '' W.frames ⊆ interior Kc →
    ∀ ⦃w ε η₀ : ℝ⦄, 0 < η₀ → (∀ η : ℝ, |η| < η₀ → (w, ε + η) ∈ T) →
    (∀ η : ℝ, η ≠ 0 → |η| < η₀ → IsSweepGood n A ψ χ Kc {(w, ε + η)} c e) →
    ∀ ⦃p q : Coords⦄, p ∈ levelPoints ψ U W.frames w → q ∈ levelPoints ψ U W.frames w → p ≠ q →
    levelHeight ε p = levelHeight ε q →
    (∀ r ∈ levelPoints ψ U W.frames w, ∀ r' ∈ levelPoints ψ U W.frames w, r ≠ r' →
      levelHeight ε r = levelHeight ε r' → (r = p ∧ r' = q) ∨ (r = q ∧ r' = p)) →
    ∃ η ∈ Ioo (0 : ℝ) η₀, ∀ ⦃m m' : M⦄, HasSweepSum pr A ψ χ f (w, ε - η) W m →
      HasSweepSum pr A ψ χ f (w, ε + η) W m' → m = m'

/-- An event keeps the sum: for the parameters in `T`, if the web is generic for the sweep of the
levels `|x| ≤ δ`, the point `q` is an event on one of these levels and at the parameter `ε` all
crossings on this level have different heights, then the sums at some arbitrarily near parameters
on the two sides are equal. -/
def IsEventInvariant (pr : S₀ → S) (A : Set S) (ψ : Coords → S × ℝ) (χ : Coords → ℝ)
    (U : Set Coords) (f : FramedWeb (𝓡∂ 2) S₀ n → M) (Kc : Set (S × ℝ)) (T : Set (ℝ × ℝ)) :
    Prop :=
  ∀ ⦃nC nE : ℕ⦄ ⦃c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)⦄
    ⦃e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)⦄
    ⦃W : FramedWeb (𝓡∂ 2) S n⦄, IsWebParam n c e → W.frames = webFrames c e →
    W.vertices = webVertices e → Sigma.fst '' W.frames ⊆ interior Kc →
    ∀ ⦃δ : ℝ⦄, IsSweepGeneric ψ U δ c e → ∀ ⦃q : Coords⦄, q ∈ sweepEvents ψ U δ c e →
    ∀ ⦃ε η₀ : ℝ⦄, 0 < η₀ → (∀ η : ℝ, |η| < η₀ → (-q 0 + η, ε) ∈ T) → |q 0| + η₀ ≤ δ →
    InjOn (levelHeight ε) (levelPoints ψ U W.frames (-q 0)) →
    (∀ η : ℝ, η ≠ 0 → |η| < η₀ → IsSweepGood n A ψ χ Kc {(-q 0 + η, ε)} c e) →
    ∃ η ∈ Ioo (0 : ℝ) η₀, ∀ ⦃m m' : M⦄, HasSweepSum pr A ψ χ f (-q 0 - η, ε) W m →
      HasSweepSum pr A ψ χ f (-q 0 + η, ε) W m' → m = m'

end Skein.SLnCut
