/-
A proper map of a four-manifold with boundary two copies of a Lagrangian gives a brane.
-/
import Canon.Lemmas.AlgebraicTopology.LocallyFiniteEmbedding
import Canon.Lemmas.SkeinCount.SingularBrane.BraneHomotopy
import Canon.Lemmas.SkeinCount.SymplecticOrientation

/-!
# Branes from proper maps of four-manifolds

Let `L` be a closed Lagrangian with an orientation, a metric and a vector field with transverse
zeros, and `W` an oriented four-manifold whose boundary is two copies of `L`.  A proper map of `W`
that is the inclusion of `L` on the boundary is, up to a boundary and a chain in `L`, the chain of a
brane.

## Main results

* `SkeinsOnBranes.exists_braneFamily`: the brane.
-/

open AlgebraicTopology Function Manifold Set Topology
open scoped ContDiff

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  [T2Space X] [SigmaCompactSpace X]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {σ : SymplecticForm 𝓘(ℝ, E) X}

/-- **Branes from proper maps of four-manifolds**: a proper map `F` of an oriented four-manifold `W`
that is the inclusion of the Lagrangian on the two copies of it in the boundary is the chain of a
brane, up to a boundary and a chain in the Lagrangian. -/
theorem exists_braneFamily {i : C(M, X)} (hi : IsClosedEmbedding i)
    (h : σ.IsLagrangianEmbedding (𝓡 3) i) (o : Manifold.Orientation (𝓡 3) M)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      fun m : M => TangentSpace (𝓡 3) m) {ξ : ∀ m : M, TangentSpace (𝓡 3) m}
    (hξ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun m : M => (⟨m, ξ m⟩ : TangentBundle (𝓡 3) M))
    (hξ' : Transverse (𝓡 3) (𝓡 3) (𝓡 3).tangent
      (fun m => (⟨m, ξ m⟩ : TangentBundle (𝓡 3) M)) fun m => ⟨m, 0⟩)
    (T : CotangentTube σ (𝓡 3) i)
    {W : Type} [TopologicalSpace W] [T2Space W] [SigmaCompactSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    {oW : Manifold.Orientation (𝓡∂ 4) W} {oN : Manifold.Orientation (𝓡 3) (M ⊕ M)}
    (h₁ : o.Preserves oN Sum.inl) (h₂ : o.Preserves oN Sum.inr) {j : M ⊕ M → W}
    (hj : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j) (hjW : oN.IsBoundary j oW)
    {F : C(W, X)} (hF : IsProperMap F) (hFj : ∀ m, F (j m) = i (Sum.elim id id m))
    {w : locallyFiniteChains W 4} (hw : Manifold.IsFundamentalChain oW 1 w) :
    ∃ (B : BraneFamily (fun _ : Unit => σ) (𝓡 3) M) (c : locallyFiniteChains B.Chain 4)
      (b : locallyFiniteChains X 5) (e : locallyFiniteChains M 4),
      B.map () = i ∧ B.orientation = o ∧ B.metric () = g ∧ B.vectorField () = ξ ∧
      Manifold.IsFundamentalChain B.chainOrientation B.chainWeight c ∧
      locallyFinitePush 4 hF w = locallyFinitePush 4 (f := B.singleChainMap)
        (isProperMap_slice B.isProperMap_chainMap ()) c + locallyFiniteBoundary 4 b +
          locallyFinitePush 4 hi.isProperMap e := by
  obtain ⟨G, hG, hG0, hGj, hs, hG₁, hG₂, hG₃⟩ :=
    exists_braneHomotopy hi h T g hξ hξ' hj hjW.2.1 hjW.2.2.2.1 hjW.2.2.1 hF hFj
  obtain ⟨oX, hoX⟩ := σ.exists_isPositiveOrientation
  let B : BraneFamily (fun _ : Unit => σ) (𝓡 3) M := {
    contDiffAt_form := fun _ x => by
      have h := σ.contDiffWithinAt x
      rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at h
      exact h.comp ((), extChartAt 𝓘(ℝ, E) x x) contDiffAt_snd
    ambientOrientation := oX
    isPositive_ambientOrientation := fun _ => hoX
    map := fun _ => i
    contMDiff_map := h.1.contMDiff.comp contMDiff_snd
    isClosedEmbedding_map := IsClosedEmbedding.id.prodMap hi
    isLagrangian := fun _ => h
    orientation := o
    metric := fun _ => g
    contMDiff_metric := g.contMDiff.comp contMDiff_snd
    vectorField := fun _ => ξ
    contMDiff_vectorField := hξ.comp contMDiff_snd
    transverse_vectorField := fun _ => surjective_sumDeriv_field (ξ := fun _ : Unit => ξ)
      (hξ.comp contMDiff_snd) hξ'
    Chain := W
    chainOrientation := oW
    chainWeight := LocallyConstant.const _ 1
    chainMap := fun _ w => G (1, w)
    contMDiff_chainMap := hs.comp contMDiff_snd
    isProperMap_chainMap := isProperMap_id.prodMap (isProperMap_homotopySlice hG 1)
    boundaryParam := j
    boundaryOrientation := oN
    preserves_inl := h₁
    preserves_inr := h₂
    contMDiff_boundaryParam := hj
    isBoundary := hjW
    chainWeight_boundaryParam := fun _ => rfl
    chainMap_boundaryParam := fun _ => hGj 1
    startsAlongCovectors := fun _ => hG₁
    isTransverse := fun _ w hw m hm => surjective_sumDeriv_track
      (f := fun (_ : Unit) w => G (1, w)) (g := fun _ : Unit => i)
      ((hs.comp contMDiff_snd).mdifferentiable (by simp) _)
      ((h.1.contMDiff.comp contMDiff_snd).mdifferentiable (by simp) _) (hG₂ w hw m hm)
    eventually_vectorField_eq_zero := fun _ => hG₃ }
  obtain rfl : F = homotopySlice G 0 := ContinuousMap.ext fun w => (hG0 w).symm
  -- the prism over the boundary lies in `L`
  have h1 : -locallyFinitePrism 3 hG (locallyFiniteBoundary 3 w) ∈
      locallyFiniteChainsIn (range i) 4 := by
    refine neg_mem (extendChainMap_mem (isProperChainMap_prismOperator 3 hG) (fun z hz =>
      prismOperator_mem_singularChainsIn G 3 (fun x hx t => ?_) hz) hw.1)
    obtain ⟨b, rfl⟩ := hjW.2.2.1.symm ▸ hx
    exact ⟨_, (hGj t b).symm⟩
  obtain ⟨e, he⟩ := exists_locallyFinitePush_eq hi h1
  have h2 : locallyFinitePush 4 hF w = locallyFinitePush 4 (isProperMap_homotopySlice hG 1) w +
      locallyFiniteBoundary 4 (-locallyFinitePrism 4 hG w) +
        locallyFinitePush 4 hi.isProperMap e := by
    rw [he, map_neg, add_assoc, ← neg_add, ← sub_eq_add_neg, eq_sub_iff_add_eq',
      ← eq_sub_iff_add_eq]
    exact locallyFiniteBoundary_prism 3 hG w
  exact ⟨B, w, -locallyFinitePrism 4 hG w, e, rfl, rfl, rfl, rfl, hw, h2⟩

end SkeinsOnBranes
