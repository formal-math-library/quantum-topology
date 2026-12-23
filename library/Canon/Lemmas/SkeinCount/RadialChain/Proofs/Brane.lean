/-
Brane data and the singular four-chains of the source.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Brane
import Canon.Lemmas.SkeinCount.RadialChain.OfFourChain
import Canon.Lemmas.SkeinCount.RadialChain.Proofs.ToFourChain

/-!
# Brane data with singular four-chains

A brane is a vector field `v` without zeros on a Lagrangian `L` with a singular four-chain `C` whose
boundary is `2L` and which looks near `L` like the lines through `v`, multiplied by `±J`.  In
`SkeinCount.Brane` the chain is a map of an oriented manifold.  Up to boundaries and chains in `L`
this is the same.

## Main results

* `SkeinCount.Brane.exists_isRadialChain`, `SkeinsOnBranes.IsRadialChain.exists_brane`: for branes.
* `SkeinCount.IsFourChain.exists_isRadialChain`, `SkeinsOnBranes.IsRadialChain.exists_isFourChain`:
  for maps.
-/

open AlgebraicTopology Set SkeinCount Topology
open scoped Manifold ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  [T2Space X] [SigmaCompactSpace X]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : C(M, X)}
  {o : Manifold.Orientation (𝓡 3) M} {v : ∀ m : M, TangentSpace (𝓡 3) m}

namespace SkeinCount

open SkeinsOnBranes

/-- **The map of an oriented manifold that leaves `L` along `±Jv` presents a singular four-chain**
that looks near `L` like these rays. -/
theorem IsFourChain.exists_isRadialChain {W : Type} [TopologicalSpace W] [T2Space W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    {w : Manifold.Orientation (𝓡∂ 4) W} {f : C(W, X)} {e : M ⊕ M → W}
    (hf : IsFourChain J i o v w f e) (hJ : σ.IsTamed J) (hi : IsClosedEmbedding i)
    (h : σ.IsLagrangianEmbedding (𝓡 3) i) (T : CotangentTube σ (𝓡 3) i) :
    ∃ (c : locallyFiniteChains W 4) (b : locallyFiniteChains X 5) (d : locallyFiniteChains M 4),
      Manifold.IsFundamentalChain w 1 c ∧ IsRadialChain T hi.isProperMap o (rayForm σ J i v)
        (locallyFinitePush 4 hf.isProperMap c + locallyFiniteBoundary 4 b +
          locallyFinitePush 4 hi.isProperMap d) := by
  let C : FourChain J i o v := { hf with
    carrier := W
    orientation := w
    toFun := f
    edge := e }
  obtain ⟨c, hc, z, b, d, hz, rfl⟩ := C.exists_isRadialChain hJ hi h T
  exact ⟨z, b, d, hz, hc⟩

variable [ConnectedSpace M] {p₀ : Manifold.OrientedFrameBundle o}
  {𝔰 : Manifold.SpinStructureB o p₀}

/-- **The four-chain of a brane presents a singular four-chain** with boundary `2L` that looks near
`L` like the lines through the vector field, multiplied by `±J`. -/
theorem Brane.exists_isRadialChain (B : Brane J i 𝔰) (hJ : σ.IsTamed J) (hi : IsClosedEmbedding i)
    (h : σ.IsLagrangianEmbedding (𝓡 3) i) (T : CotangentTube σ (𝓡 3) i) :
    ∃ c, IsRadialChain T hi.isProperMap o (rayForm σ J i B.field) c ∧
      B.chain.Presents hi.isProperMap c :=
  B.chain.exists_isRadialChain hJ hi h T

end SkeinCount

namespace SkeinsOnBranes.IsRadialChain

variable {hi : IsClosedEmbedding i} {T : CotangentTube σ (𝓡 3) i} {c : locallyFiniteChains X 4}
  (hc : IsRadialChain T hi.isProperMap o (rayForm σ J i v) c) (hJ : σ.IsTamed J)
  (h : σ.IsLagrangianEmbedding (𝓡 3) i)
  (hv : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun m => (⟨m, v m⟩ : TangentBundle (𝓡 3) M))
  (hv0 : ∀ m, v m ≠ 0)

include hc hJ h hv hv0

/-- **Every singular four-chain that looks near `L` like the rays along `±Jv` is presented by the
map of an oriented manifold** that leaves `L` along them. -/
theorem exists_isFourChain : ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W)
    (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) ∞ W)
    (w : Manifold.Orientation (𝓡∂ 4) W) (f : C(W, X)) (e : M ⊕ M → W)
    (hf : IsFourChain J i o v w f e) (z : locallyFiniteChains W 4) (b : locallyFiniteChains X 5)
    (d : locallyFiniteChains M 4), Manifold.IsFundamentalChain w 1 z ∧
      c = locallyFinitePush 4 hf.isProperMap z + locallyFiniteBoundary 4 b +
        locallyFinitePush 4 hi.isProperMap d := by
  obtain ⟨C, z, b, d, hz, hcz⟩ := hc.exists_fourChain hJ hi h hv hv0
  exact ⟨C.carrier, _, inferInstance, _, inferInstance, C.orientation, C.chainMap, C.edge,
    C.isFourChain, z, b, d, hz, hcz⟩

/-- **Every singular four-chain with boundary `2L` that looks near `L` like the lines through `v`,
multiplied by `±J`, is presented by a brane** with the vector field `v`. -/
theorem exists_brane [ConnectedSpace M] {p₀ : Manifold.OrientedFrameBundle o}
    (𝔰 : Manifold.SpinStructureB o p₀) :
    ∃ B : Brane J i 𝔰, B.field = v ∧ B.chain.Presents hi.isProperMap c := by
  obtain ⟨C, hC⟩ := hc.exists_fourChain hJ hi h hv hv0
  exact ⟨⟨v, C⟩, rfl, hC⟩

end SkeinsOnBranes.IsRadialChain
