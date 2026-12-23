/-
Singular four-chains that look like rays near a Lagrangian.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.FourChain
import Canon.Lemmas.SkeinCount.InducedMetric
import Canon.Lemmas.SkeinCount.SingularBrane

/-!
# Radial four-chains

Let `L` be a Lagrangian with a vector field `v` without zeros, and `J` an almost complex structure.
The four-chains that link curves with `L` are singular chains `C` with `∂C = 2L` that look near `L`
like the lines through `v`, multiplied by `±J`.  A `SkeinCount.FourChain` is a map of an oriented
manifold.  It presents such a singular chain if it has the same class in the homology of the pair of
the ambient manifold and `L`.

## Main definitions

* `SkeinsOnBranes.IsRadialChain`: the singular chains.
* `SkeinsOnBranes.rayForm`: the covectors of the lines through `Jv`.
* `SkeinCount.FourChain.Presents`: the singular chains that a four-chain presents.
-/

open AlgebraicTopology Set SkeinsOnBranes
open scoped Manifold ContDiff

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : SymplecticForm 𝓘(ℝ, E) X}

namespace SkeinsOnBranes

/-- The chain `c` is a **four-chain with boundary `2L` that looks near `L` like the rays** through
the covectors `±α`: it is the sum of chains of these rays and of a chain off `L`. -/
def IsRadialChain [FiniteDimensional ℝ F] {i : C(M, X)} (T : CotangentTube σ IM i)
    (hi : IsProperMap i) (o : Manifold.Orientation IM M) (α : ∀ m : M, TangentSpace IM m →L[ℝ] ℝ)
    (c : locallyFiniteChains X 4) : Prop :=
  ∃ (l : locallyFiniteChains M 3) (d₁ d₂ t : locallyFiniteChains X 4),
    Manifold.IsFundamentalChain o 1 l ∧ IsRayChain T hi α l d₁ ∧
    IsRayChain T hi (fun m => -α m) l d₂ ∧ t ∈ locallyFiniteChainsIn (range i)ᶜ 4 ∧
    c = d₁ + d₂ + t ∧ locallyFiniteBoundary 3 c = 2 • locallyFinitePush 3 hi l

/-- The covectors `ω(·, Jv)` on `L` of the rays through `Jv`. -/
def rayForm (σ : SymplecticForm 𝓘(ℝ, E) X)
    (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (i : M → X)
    (v : ∀ m : M, TangentSpace IM m) (m : M) : TangentSpace IM m →L[ℝ] ℝ :=
  (σ.inducedForm (I := IM) J i m).flip (v m)

end SkeinsOnBranes

namespace SkeinCount.FourChain

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {i : C(M, X)}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {o : Manifold.Orientation IM M} {v : ∀ m : M, TangentSpace IM m} (C : FourChain J i o v)

/-- The map of a four-chain. -/
def chainMap : C(C.carrier, X) :=
  ⟨C.toFun, C.isProperMap.continuous⟩

/-- The four-chain `C`, an oriented manifold in `X`, **presents the singular chain** `c`: it differs
from it by a boundary and a chain in `L`. -/
def Presents (hi : IsProperMap i) (c : locallyFiniteChains X 4) : Prop :=
  ∃ (w : locallyFiniteChains C.carrier 4) (b : locallyFiniteChains X 5)
    (e : locallyFiniteChains M 4), Manifold.IsFundamentalChain C.orientation 1 w ∧
      c = locallyFinitePush 4 (f := C.chainMap) C.isProperMap w + locallyFiniteBoundary 4 b +
        locallyFinitePush 4 hi e

end SkeinCount.FourChain
