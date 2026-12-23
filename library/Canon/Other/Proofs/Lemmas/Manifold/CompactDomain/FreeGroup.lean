import Canon.Other.Proofs.Lemmas.Manifold.CompactDomain.Basic
import Canon.Other.Proofs.Lemmas.Manifold.FinitePuncturesGroup
import Canon.Other.Proofs.Lemmas.Manifold.Recharting
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceCells.FundamentalGroup
import Canon.Other.Proofs.Lemmas.Skein.ModelReduction

/-!
# The fundamental group of a surface of finite type

The fundamental group of a non-compact connected surface that deforms into a compact set embeds in
that of a compact surface with boundary, so it is free. Hence the fundamental group of a connected
oriented surface of finite type is free or an orientable surface group.

## Main results

* `isFreeGroup_of_homotopic_isCompact`: non-compact surfaces that deform into compact sets have
  free fundamental groups.
* `IsFiniteTypeSurface.isFreeGroup_or_orientableWord`: the groups of surfaces of finite type.
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Canon

/-- The fundamental group of a non-compact connected surface whose identity is homotopic to a map
into a compact set is free. -/
theorem isFreeGroup_of_homotopic_isCompact {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M] [ConnectedSpace M] [NoncompactSpace M] {C : Set M}
    (hC : IsCompact C) {r : C(M, M)} (hrC : range r ⊆ C)
    (hr : (ContinuousMap.id M).Homotopic r) (x : M) :
    IsFreeGroup (FundamentalGroup M x) := by
  obtain ⟨L, hL, hL', hCL, cs, hLm, y, hy⟩ := exists_compactDomain
    (hC.closure_of_subset hrC) (isConnected_range r.continuous).closure
  have : CompactSpace L := isCompact_iff_compactSpace.1 hL
  have : ConnectedSpace L := isConnected_iff_connectedSpace.1 hL'
  have hrL : ∀ z, r z ∈ L := fun z => hCL (subset_closure (mem_range_self z))
  let j : C(M, L) := ⟨fun z => ⟨r z, hrL z⟩, r.continuous.subtype_mk _⟩
  let ι : C(L, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hι : ι.comp j = r := rfl
  let e : ContinuousMap.HomotopyEquiv M M :=
    ⟨r, ContinuousMap.id M, by simpa using hr.symm, by simpa using hr.symm⟩
  have hrinj : Function.Injective (FundamentalGroup.map r x) :=
    ((FundamentalGroupoidFunctor.equivOfHomotopyEquiv e).fullyFaithfulFunctor.map_bijective _ _).1
  have hjinj : Function.Injective (FundamentalGroup.map j x) := fun a b hab => hrinj (by
    show Path.Homotopic.Quotient.map a r = Path.Homotopic.Quotient.map b r
    rw [← hι, Path.Homotopic.Quotient.map_comp, Path.Homotopic.Quotient.map_comp]
    exact congrArg (Path.Homotopic.Quotient.map · ι) hab)
  have : IsFreeGroup (FundamentalGroup L (j x)) :=
    SurfaceCells.isFreeGroup_of_not_mem_interior (I := 𝓡∂ 2) finrank_euclideanSpace_fin hy _
  exact IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective hjinj).symm

variable {E H F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F] [ConnectedSpace F]

/-- The fundamental group of a connected oriented surface of finite type is free or is presented
by a product of commutators. -/
theorem IsFiniteTypeSurface.isFreeGroup_or_orientableWord (hF : IsFiniteTypeSurface I F)
    (o : ManifoldOrientation I F) (x : F) :
    IsFreeGroup (FundamentalGroup F x) ∨
      ∃ g, Nonempty (FundamentalGroup F x ≃* PresentedGroup {SurfaceWord.orientableWord g}) := by
  have := hF.t2Space
  by_cases hc : CompactSpace F
  · exact SurfaceCells.isFreeGroup_or_orientableWord hF.1 ⟨o⟩ x
  have hint := hF.isInteriorPoint
  obtain ⟨hE, S, _, _, _, _, -, ho, V, ⟨e⟩⟩ := hF
  have : NoncompactSpace F := not_compactSpace_iff.1 hc
  have : SecondCountableTopology S := ho.1.secondCountable
  have : SecondCountableTopology F :=
    e.isInducing.secondCountableTopology
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearEquiv.ofFinrankEq (by simp [hE])
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) F := rechartedSpace (Homeomorph.refl F) hint L
  have : IsManifold (𝓡 2) ∞ F := isManifold_rechartedSpace (Homeomorph.refl F) hint L
  obtain ⟨r, C, hC, hrC, hr⟩ :=
    exists_homotopic_isCompact_of_finite (EuclideanSpace ℝ (Fin 2)) (S := S) V.finite_toSet
  refine Or.inl (isFreeGroup_of_homotopic_isCompact (e.isCompact_preimage.2 hC)
    (r := (e.symm : C(_, F)).comp (r.comp (e : C(F, _))))
    (range_subset_iff.2 fun z => by simpa using hrC (mem_range_self (e z))) ?_ x)
  have := (ContinuousMap.Homotopic.refl (e.symm : C(_, F))).comp
    (hr.comp (ContinuousMap.Homotopic.refl (e : C(F, _))))
  convert this using 1
  ext z
  simp

end Canon
