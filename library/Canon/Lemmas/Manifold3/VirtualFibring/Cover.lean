/-
Finite regular covers of compact 3-manifolds with toroidal boundary.
-/
import Canon.Lemmas.Covering.FiniteCoveringManifold
import Canon.Lemmas.Covering.KernelCovering
import Canon.Lemmas.Bordism.Covering.Charts
import Canon.Lemmas.FiniteGauge.BoundaryFiniteness
import Canon.Lemmas.Manifold3.MoebiusInessential
import Canon.Lemmas.Manifold3.ToroidalBoundaryComponents
import Canon.Lemmas.Topology.TorusFiniteCover
import Canon.Manifold.Orientation.Pullback

/-!
# Finite covers of compact 3-manifolds

A normal subgroup of finite index of the fundamental group of a compact smooth 3-manifold is that
of a compact smooth cover with finitely many sheets.  A finite cover is orientable when the base
is, and has empty or toroidal boundary when the base has.

## Main results

* `Manifold3.exists_finite_cover_of_normal`
* `Manifold.nonempty_orientation_of_isLocalDiffeomorph`
* `Manifold3.hasToroidalBoundary_of_isCoveringMap`
-/

open scoped Manifold ContDiff
open Set Topology

/-- A manifold that maps to an oriented one by a local diffeomorphism is orientable. -/
theorem Manifold.nonempty_orientation_of_isLocalDiffeomorph {n : ℕ} [NeZero n]
    {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
    [ChartedSpace (EuclideanHalfSpace n) M] [ChartedSpace (EuclideanHalfSpace n) M']
    [IsManifold (𝓡∂ n) ∞ M] [IsManifold (𝓡∂ n) ∞ M'] {p : M' → M}
    (hp : IsLocalDiffeomorph (𝓡∂ n) (𝓡∂ n) ∞ p) (o : Manifold.Orientation (𝓡∂ n) M) :
    Nonempty (Manifold.Orientation (𝓡∂ n) M') :=
  ⟨o.comap p (hp.contMDiff.of_le (by norm_num)) fun x =>
    ((hp x).mfderivToContinuousLinearEquiv (by norm_num)).bijective⟩

namespace Manifold3

/-- **Finite regular covers.**  A normal subgroup `K` of finite index of the fundamental group of
a compact connected smooth 3-manifold is the image of the fundamental group of a compact
connected smooth cover with finitely many sheets, which it maps injectively. -/
theorem exists_finite_cover_of_normal {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] (x₀ : M)
    (K : Subgroup (FundamentalGroup M x₀)) [K.Normal] [K.FiniteIndex] :
    ∃ (M' : Type) (_ : TopologicalSpace M') (_ : ChartedSpace (EuclideanHalfSpace 3) M')
      (_ : IsManifold (𝓡∂ 3) ∞ M') (p : C(M', M)) (y : M') (hy : p y = x₀),
      ConnectedSpace M' ∧ CompactSpace M' ∧ T2Space M' ∧ SecondCountableTopology M' ∧
        IsCoveringMap p ∧ Function.Surjective p ∧ (∀ x, (p ⁻¹' {x}).Finite) ∧
        IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ p ∧
        (FundamentalGroup.mapOfEq p hy).range = K ∧
        Function.Injective (FundamentalGroup.mapOfEq p hy) := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  obtain ⟨E, _, _, p, hp, e, hx, φ, hE, hφ⟩ :=
    exists_isQuotientCoveringMap_fundamentalGroup_mulEquiv_ker
      (ChartedSpace.semilocallySimplyConnected_halfSpace 3 M) x₀ (QuotientGroup.mk' K)
      (QuotientGroup.mk'_surjective K)
  have : Finite (FundamentalGroup M x₀ ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
  let _ : ChartedSpace (EuclideanHalfSpace 3) E :=
    hp.isCoveringMap.isLocalHomeomorph.pullbackChartedSpace
  have hEc : CompactSpace E := hp.compactSpace_of_finite
  have hEt : T2Space E := hp.isCoveringMap.t2Space
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology { x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0 })
  refine ⟨E, inferInstance, hp.isCoveringMap.isLocalHomeomorph.pullbackChartedSpace,
    hp.isCoveringMap.isLocalHomeomorph.isManifold_pullbackChartedSpace _ _,
    ⟨p, hp.continuous⟩, e.1, hx, inferInstance, hEc, hEt,
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) E, hp.isCoveringMap,
    hp.surjective, fun x => ?_,
    hp.isCoveringMap.isLocalHomeomorph.isLocalDiffeomorph_pullbackChartedSpace _ _, ?_,
    hp.injective_mapOfEq hx⟩
  · obtain ⟨a, rfl⟩ := hp.surjective x
    refine (finite_range fun g : FundamentalGroup M x₀ ⧸ K => g • a).subset fun b hb => ?_
    exact hp.apply_eq_iff_mem_orbit.1 hb
  · ext γ
    constructor
    · rintro ⟨δ, rfl⟩
      rw [← hφ δ]
      exact (QuotientGroup.eq_one_iff _).1 (φ δ).2
    · intro hγ
      obtain ⟨δ, hδ⟩ := φ.surjective ⟨γ, (QuotientGroup.eq_one_iff _).2 hγ⟩
      exact ⟨δ, by rw [← hφ δ, hδ]⟩

/-- A finite cover of a compact 3-manifold with empty or toroidal boundary has empty or toroidal
boundary. -/
theorem hasToroidalBoundary_of_isCoveringMap {M M' : Type*} [TopologicalSpace M]
    [TopologicalSpace M'] [CompactSpace M'] [T2Space M'] [SecondCountableTopology M']
    [ChartedSpace (EuclideanHalfSpace 3) M] [ChartedSpace (EuclideanHalfSpace 3) M'] {p : M' → M}
    (hp : IsCoveringMap p) (hfin : ∀ x, (p ⁻¹' {x}).Finite) (hbd : HasToroidalBoundary M) :
    HasToroidalBoundary M' := by
  have hM' : TopManifold.IsTopologicalManifold 3 M' :=
    TopManifold.IsTopologicalManifold.of_chartedSpace
  refine hasToroidalBoundary_of_forall_component hM' fun x hx => ?_
  obtain ⟨k, ⟨h⟩⟩ := hbd
  have hpre : p ⁻¹' TopManifold.boundary 3 M = TopManifold.boundary 3 M' :=
    Set.ext fun x => TopManifold.mem_boundary_iff_of_isLocalHomeomorph hp.isLocalHomeomorph x
  rw [← hpre] at hx ⊢
  set S := p ⁻¹' TopManifold.boundary 3 M with hS
  let q : S → Fin k × (Circle × Circle) :=
    h ∘ (TopManifold.boundary 3 M).restrictPreimage p
  have hq : IsLocalHomeomorph q :=
    h.isLocalHomeomorph.comp (hp.restrictPreimage _).isLocalHomeomorph
  -- the boundary of the cover is locally connected and compact
  have := hM'.isTopologicalManifold_boundary (n := 2)
  rw [← hpre] at this
  obtain ⟨-, hT, ⟨cs⟩⟩ := TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.1 this
  have : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) _
  have : CompactSpace S := isCompact_iff_compactSpace.1 <| by
    rw [hpre]
    exact (TopManifold.isClosed_boundary_of_forall_exists_chart
      hM'.exists_halfSpace_chart).isCompact
  let C : Set S := connectedComponent ⟨x, hx⟩
  have hC : IsClopen C := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC.isClosed.isCompact
  have : ConnectedSpace C := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have : LocallyPathConnectedSpace C := hC.isOpen.locallyPathConnectedSpace
  have : PathConnectedSpace C := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  obtain ⟨i, hi⟩ : ∃ i, ∀ c : C, (q c).1 = i :=
    ⟨(q (⟨_, mem_connectedComponent⟩ : C)).1, fun c =>
      PreconnectedSpace.constant ‹ConnectedSpace C›.toPreconnectedSpace
        (continuous_fst.comp (hq.continuous.comp continuous_subtype_val))⟩
  have hfib : ∀ z : Circle × Circle, {c : C | (q c).2 = z}.Finite := fun z => by
    refine (((hfin (h.symm (i, z) : M)).preimage Subtype.val_injective.injOn).preimage
      Subtype.val_injective.injOn).subset fun c hc => ?_
    show p c.1.1 = h.symm (i, z)
    rw [show (i, z) = q c from Prod.ext (hi c).symm hc.symm]
    simp [q]
  have hsnd : IsLocalHomeomorph (Prod.snd : Fin k × (Circle × Circle) → Circle × Circle) := by
    refine IsLocalHomeomorph.mk _ fun a => ?_
    refine ⟨{ toFun := Prod.snd, invFun := fun z => (a.1, z), source := {a.1} ×ˢ univ,
              target := univ, map_source' := fun _ _ => trivial,
              map_target' := fun _ _ => ⟨rfl, trivial⟩,
              left_inv' := fun b hb => Prod.ext hb.1.symm rfl, right_inv' := fun _ _ => rfl,
              open_source := (isOpen_discrete _).prod isOpen_univ, open_target := isOpen_univ,
              continuousOn_toFun := by fun_prop, continuousOn_invFun := by fun_prop },
      ⟨rfl, trivial⟩, fun _ _ => rfl⟩
  have hf : IsCoveringMap fun c : C => (q c).2 := isLocalHomeomorph_iff_isCoveringMap.1
    (hsnd.comp (hq.comp hC.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph))
  obtain ⟨g⟩ := hf.nonempty_homeomorph_torus hfib
  exact ⟨(Homeomorph.setCongr (connectedComponentIn_eq_image hx)).trans
    ((IsEmbedding.subtypeVal.homeomorphImage C).symm.trans g)⟩

end Manifold3
