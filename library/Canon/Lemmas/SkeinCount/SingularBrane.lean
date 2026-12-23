/-
Lagrangian branes with singular four-chains.
-/
import Canon.Geometry.Manifold.CotangentBundle
import Canon.Lemmas.Manifold.LocallyFiniteFundamental
import Canon.Lemmas.Manifold.TransverseSimplices
import Canon.Lemmas.SkeinCount.BraneFamily

/-!
# Lagrangian branes with singular chains

The four-chain of a Lagrangian brane `(L, ξ, g, C)` is a singular chain `C` with boundary `2L`.  In
a neighbourhood of `L` identified with one of the zero section of `T*L` it is the sum of the chain
`Δ_{±ξ}` of the rays through `±ξ*` and of a chain transverse to `L`.  If `L` or `C` is not compact,
the chain is locally finite: its support is closed.

The chain of a `SkeinsOnBranes.BraneFamily` over a point is a map of an oriented manifold with
multiplicities.  It presents such a brane if it has the same class in the homology of the pair of
the manifold and `L`.

## Main definitions

* `SkeinsOnBranes.SingularBrane`: the branes.
* `SkeinsOnBranes.BraneFamily.Presents`: the branes that a family over a point presents.
-/

open AlgebraicTopology Set
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]

/-- An **identification of a neighbourhood of the Lagrangian** `i` with a neighbourhood `domain` of
the zero section of `T*M`.  It is `i` on the zero section, and it sends a covector `α` to the vector
normal to `L` which the form pairs with the vectors tangent to `L` as `α` does. -/
structure CotangentTube (σ : SymplecticForm 𝓘(ℝ, E) X) (IM : ModelWithCorners ℝ F HM)
    [IsManifold IM ∞ M] (i : M → X) where
  toFun : Manifold.CotangentBundle IM M → X
  domain : Set (Manifold.CotangentBundle IM M)
  isOpen_domain : IsOpen domain
  zero_mem_domain : ∀ m, ⟨m, 0⟩ ∈ domain
  injOn : InjOn toFun domain
  isLocalDiffeomorphOn :
    IsLocalDiffeomorphOn (IM.prod 𝓘(ℝ, F →L[ℝ] ℝ)) 𝓘(ℝ, E) ∞ toFun domain
  apply_zero : ∀ m, toFun ⟨m, 0⟩ = i m
  pairing : ∀ (m : M) (α : TangentSpace IM m →L[ℝ] ℝ) (w : TangentSpace IM m),
    σ.toFun (i m) ![mfderiv IM 𝓘(ℝ, E) i m w,
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => toFun ⟨m, t • α⟩) 0 (1 : ℝ)] = α w

/-- The rays through the covectors `α`, and the whole fibres where `α` vanishes. -/
def rays (α : ∀ m : M, TangentSpace IM m →L[ℝ] ℝ) : Set (Manifold.CotangentBundle IM M) :=
  {p | SameRay ℝ (α p.1) p.2}

/-- The chain `d` is a **chain of the rays** through the covectors `α` near `L`: it lies in the
rays, and its boundary is `L`, with the fundamental cycle `l`, up to a chain which meets `L` in the
fibres over the zeros of `α` only. -/
def IsRayChain {σ : SymplecticForm 𝓘(ℝ, E) X} {i : C(M, X)} (T : CotangentTube σ IM i)
    (hi : IsProperMap i) (α : ∀ m : M, TangentSpace IM m →L[ℝ] ℝ) (l : locallyFiniteChains M 3)
    (d : locallyFiniteChains X 4) : Prop :=
  d ∈ locallyFiniteChainsIn (T.toFun '' (T.domain ∩ rays α)) 4 ∧
    locallyFiniteBoundary 3 d - locallyFinitePush 3 hi l ∈
      locallyFiniteChainsIn ((range i)ᶜ ∪ T.toFun '' {p ∈ T.domain | α p.1 = 0}) 3

/-- A **Lagrangian brane** `(L, ξ, g, C)` whose four-chain is a singular chain: a closed Lagrangian
submanifold `L`, a vector field `ξ` with transverse zeros, a metric `g` and a locally finite chain
`C` with `∂C = 2L` which is `Δ_{±ξ} + T`.  Here `Δ_{±ξ}` is the sum `d₁ + d₂` of the chains of the
rays through `ξ*` and `-ξ*`, in whose boundary the fibres over the zeros of `ξ` cancel, and the
simplices of `T` that meet `L` are smooth and transverse to it.

See more: ekholm-shende-skeins-branes p.19 -/
structure SingularBrane (σ : SymplecticForm 𝓘(ℝ, E) X) (IM : ModelWithCorners ℝ F HM) (M : Type)
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] where
  map : C(M, X)
  isClosedEmbedding_map : Topology.IsClosedEmbedding map
  isLagrangian : σ.IsLagrangianEmbedding IM map
  orientation : Manifold.Orientation IM M
  metric : Bundle.ContMDiffRiemannianMetric IM ∞ F fun m : M => TangentSpace IM m
  vectorField : ∀ m : M, TangentSpace IM m
  contMDiff_vectorField : ContMDiff IM IM.tangent ∞ fun m : M =>
    (⟨m, vectorField m⟩ : TangentBundle IM M)
  transverse_vectorField : Manifold.Transverse IM IM IM.tangent
    (fun m => (⟨m, vectorField m⟩ : TangentBundle IM M)) fun m => ⟨m, 0⟩
  /-- The neighbourhood of `L` in which the rays are taken. -/
  tube : CotangentTube σ IM map
  chain : locallyFiniteChains X 4
  exists_eq_add : ∃ (l : locallyFiniteChains M 3) (d₁ d₂ t : locallyFiniteChains X 4),
    Manifold.IsFundamentalChain orientation 1 l ∧
    IsRayChain tube isClosedEmbedding_map.isProperMap
      (fun m => metric.inner m (vectorField m)) l d₁ ∧
    IsRayChain tube isClosedEmbedding_map.isProperMap
      (fun m => -metric.inner m (vectorField m)) l d₂ ∧
    locallyFiniteBoundary 3 (d₁ + d₂) -
      2 • locallyFinitePush 3 isClosedEmbedding_map.isProperMap l ∈
        locallyFiniteChainsIn (range map)ᶜ 3 ∧
    (∀ s, t.1 s ≠ 0 → SimplexMeets s (range map) →
      Manifold.IsTransverseSimplex E IM map (SingularSimplex.toMap s)) ∧
    chain = d₁ + d₂ + t ∧
    locallyFiniteBoundary 3 chain = 2 • locallyFinitePush 3 isClosedEmbedding_map.isProperMap l

namespace BraneFamily

variable {σ : SymplecticForm 𝓘(ℝ, E) X} (B : BraneFamily (fun _ : Unit => σ) IM M)

/-- The map of the four-chain of a family over a point. -/
def singleChainMap : C(B.Chain, X) :=
  ⟨B.chainMap (), (isProperMap_slice B.isProperMap_chainMap ()).continuous⟩

/-- The family `B` over a point **presents the brane** `S`: the Lagrangian, its orientation, the
metric and the vector field are the same, and the chain of `B`, an oriented manifold with
multiplicities in `X`, differs from that of `S` by a boundary and a chain in `L`. -/
structure Presents (S : SingularBrane σ IM M) : Prop where
  map_eq : B.map () = S.map
  orientation_eq : B.orientation = S.orientation
  metric_eq : B.metric () = S.metric
  vectorField_eq : B.vectorField () = S.vectorField
  exists_chain_eq : ∃ (c : locallyFiniteChains B.Chain 4) (b : locallyFiniteChains X 5)
    (e : locallyFiniteChains M 4),
    Manifold.IsFundamentalChain B.chainOrientation B.chainWeight c ∧
      S.chain = locallyFinitePush 4 (f := B.singleChainMap)
        (isProperMap_slice B.isProperMap_chainMap ()) c + locallyFiniteBoundary 4 b +
          locallyFinitePush 4 S.isClosedEmbedding_map.isProperMap e

end BraneFamily

end SkeinsOnBranes
