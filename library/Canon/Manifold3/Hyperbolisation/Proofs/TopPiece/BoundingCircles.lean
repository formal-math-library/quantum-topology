/-
Circles that bound, and surfaces whose rims run to an end carrying the group.
-/
import Canon.Manifold3.Fibration.Proofs.Side
import Canon.Manifold3.TorusDecomposition.Proofs.Commensurable
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.BoundingClass
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.DeformToSubspace

/-!
# Surfaces whose rims run to an end carrying the group

Cycles of degree one in a subspace carrying the fundamental group that bound in the space bound
in the subspace, with any coefficients.  In a connected surface circles that bound modulo two,
counted once, take up the whole boundary.

So let a connected compact surface with boundary be mapped to a manifold, its boundary carried
homotopically and injectively into that of a surface carrying the group.  Then it is onto on
fundamental groups: in the cover of its image the carried boundary would be circles of the
connected preimage that bound and miss other points of its boundary.

## Main results

* `Canon.exists_boundary_eq_of_bijective`
* `Canon.IsTopologicalManifoldWithBoundary.isRelAcyclic_boundary_two`
* `Canon.surjective_map_of_rims`
-/

noncomputable section

open Finsupp Set Function Filter Topology

namespace Canon

/-- A cycle of degree one in a subspace with the same fundamental group that bounds in the space
bounds in the subspace. -/
theorem exists_boundary_eq_of_bijective {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    {R : Type} [CommRing R] {A : Set X} (hA : IsPathConnected A) (a : A)
    (hπ : Bijective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)) a))
    {c : TwistedChains X R 2} (hc : chainBoundary X R 1 c ∈ twistedWithin R A 1) :
    ∃ d ∈ twistedWithin R A 2, chainBoundary X R 1 d = chainBoundary X R 1 c := by
  classical
  obtain ⟨c₁, hv, hc₁, w₁, hw₁⟩ := exists_deformed_corners hA a.2 hc
  obtain ⟨c₂, he, w₂, hw₂⟩ := exists_deformed_edges hπ.2 hc₁ hv
  have key : ∀ σ : SingularSimplex X 2, ∃ τ : SingularSimplex X 2,
      ((∀ i, σ (simplexVertex i) = a) ∧ ∀ i, range (σ.face i) ⊆ A) →
        range τ ⊆ A ∧ ∀ i, σ.face i = τ.face i := fun σ => by
    by_cases h : (∀ i, σ (simplexVertex i) = a) ∧ ∀ i, range (σ.face i) ⊆ A
    · obtain ⟨τ, hτ⟩ := exists_filling hπ.1 h.1 h.2
      exact ⟨τ, fun _ => hτ⟩
    · exact ⟨σ, fun h' => absurd h' h⟩
  choose T hT using key
  set d₂ := linearCombination R (fun σ => single (T σ) (1 : R)) c₂ with hd₂
  have hd₂A : d₂ ∈ twistedWithin R A 2 := by
    rw [hd₂, linearCombination_apply]
    exact Submodule.sum_mem _ fun σ hσ =>
      Submodule.smul_mem _ _ (single_mem_supported R 1 (hT σ (he hσ)).1)
  have hd₂b : chainBoundary X R 1 d₂ = chainBoundary X R 1 c₂ := by
    rw [hd₂, linearCombination_apply, Finsupp.sum, map_sum]
    conv_rhs => rw [← sum_single c₂, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [← smul_single_one σ (c₂ σ), map_smul, map_smul]
    simp only [chainBoundary, EdgeTwist.boundary, linearCombination_single, one_smul,
      trivial_height, (hT σ (he hσ)).2]
  refine ⟨d₂ + (chainBoundary X R 2 w₂ - (c₂ - c₁)) + (chainBoundary X R 2 w₁ - (c₁ - c)),
    add_mem (add_mem hd₂A hw₂) hw₁, ?_⟩
  simp only [map_add, map_sub, EdgeTwist.boundary_boundary, hd₂b]
  abel

/-- The two ends of a cylinder on a cycle differ by a boundary. -/
theorem exists_boundary_eq_sub_cylinder {X : Type} [TopologicalSpace X] {R : Type} [CommRing R]
    {n : ℕ} {μ : TwistedChains X R (n + 1)} (hμ : chainBoundary X R n μ = 0) :
    ∃ w, chainBoundary (X × unitInterval) R (n + 1) w =
      pushTwisted R ((ContinuousMap.id X).prodMk (ContinuousMap.const X 1)) (n + 1) μ -
        pushTwisted R ((ContinuousMap.id X).prodMk (ContinuousMap.const X 0)) (n + 1) μ := by
  classical
  set i₀ : C(X, X × unitInterval) := (ContinuousMap.id X).prodMk (ContinuousMap.const X 0)
  set i₁ : C(X, X × unitInterval) := (ContinuousMap.id X).prodMk (ContinuousMap.const X 1)
  let G : ∀ {k : ℕ}, SingularSimplex (X × unitInterval) k → C(ClosedSimplex k × unitInterval, X × unitInterval) := fun σ =>
    ⟨fun q => ((σ q.1).1, max (σ q.1).2 q.2), by fun_prop⟩
  obtain ⟨w, hw⟩ := exists_boundary_eq_deformed_sub (R := R) G G
    (fun σ t => Prod.ext rfl (max_eq_left (σ t).2.2.1)) (fun σ i s u => rfl) (B := ∅)
    (fun p hp => (hp (mem_range_self (simplexVertex 0))).elim)
    (c := pushTwisted R i₀ (n + 1) μ) (by rw [← chainBoundary_pushTwisted, hμ, map_zero];
                                          exact zero_mem _)
  rw [twistedWithin_empty, Submodule.mem_bot, sub_eq_zero] at hw
  refine ⟨w, hw.trans (congrArg (· - _) ?_)⟩
  clear hw hμ
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ r =>
    rw [pushTwisted_single, pushTwisted_single, linearCombination_single, smul_single_one]
    congr 1
    exact ContinuousMap.ext fun t => Prod.ext rfl (max_eq_right (show (0 : unitInterval) ≤ 1 from zero_le_one))

/-- At a boundary point of a surface every chain that is a cycle modulo the chains missing the
point is null. -/
theorem IsTopologicalManifoldWithBoundary.isRelAcyclic_boundary_two {Y : Type}
    [TopologicalSpace Y] (hY : IsTopologicalManifoldWithBoundary 2 Y) {y : Y}
    (hy : y ∈ manifoldBoundary 2 Y) : IsRelAcyclicAbove (ZMod 2) ∅ {y} 1 := by
  have := hY.t2Space
  obtain ⟨χ, hχ⟩ := hY.exists_chart y
  let f : C(χ.source, EuclideanHalfSpace 2) :=
    ⟨χ.source.domRestrict χ, χ.continuousOn.domRestrict⟩
  refine IsRelAcyclicAbove.of_isOpenEmbedding (subtypeInclusion χ.source)
    χ.open_source.isOpenEmbedding_subtypeVal f (B' := ∅)
    (χ.open_target.isOpenEmbedding_subtypeVal.comp χ.toHomeomorphSourceTarget.isOpenEmbedding)
    (by simp) (p := ⟨y, hχ⟩) fun c hc ↦ ?_
  have h0 : (χ y).1 0 = 0 := mem_manifoldBoundary_halfSpace_iff.1
    ((OpenPartialHomeomorph.mem_manifoldBoundary_iff χ hχ).1 hy)
  rw [IsRelCycle, awayChains_empty_left] at hc
  obtain ⟨w, -, hw⟩ := (isRelAcyclic_compl_of_eq_zero (m := 0) h0).succ 1 c
    (by rw [twistedWithin_univ]; trivial) hc
  exact ⟨w, by rwa [awayChains_empty_left]⟩

/-- **Surfaces whose rims run to an end carrying the group.**  A compact connected surface with
boundary in a 3-manifold, whose boundary moves injectively into that of a connected surface
carrying the group, is onto on fundamental groups. -/
theorem surjective_map_of_rims {X Q : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (hX : IsTopologicalManifoldWithBoundary 3 X) {S : Set X}
    (hS : IsTopologicalManifoldWithBoundary 2 S) (hSc : IsConnected S)
    (hπ : ∀ x : S, Bijective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X)) x))
    [TopologicalSpace Q] [CompactSpace Q] [ConnectedSpace Q]
    (hQ : IsTopologicalManifoldWithBoundary 2 Q) (f : C(Q, X))
    (g : C(manifoldBoundary 2 Q, manifoldBoundary 2 S)) (hg : Injective g)
    (H : C(unitInterval × manifoldBoundary 2 Q, X)) (hH₀ : ∀ z, H (0, z) = f z)
    (hH₁ : ∀ z, H (1, z) = (g z : S)) (y₀ : manifoldBoundary 2 Q) (q : Q) :
    Surjective (FundamentalGroup.map f q) := by
  classical
  by_contra hns
  set G := (FundamentalGroup.map f q).range
  obtain ⟨γ, hγ⟩ : ∃ γ, γ ∉ G := by
    by_contra h
    exact hns fun γ => not_not.1 fun hγ => h ⟨γ, hγ⟩
  have := hX.t2Space
  have := hX.secondCountable
  have := hX.locallyPathConnectedSpace
  have := hQ.locallyPathConnectedSpace
  have : PathConnectedSpace Q := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨W, _, u, hu⟩ := hX.exists_isUniversalCover
  obtain ⟨X', _, p, hp, e, _, hG⟩ := hu.exists_isCoveringMap_range_eq (f q) G
  obtain ⟨f', ⟨hf'q, hpf⟩, -⟩ :=
    hp.existsUnique_continuousMap_lifts_of_range_le (f := f) (a₀ := q) e.2 hG.ge
  have hL₀ : ∀ z : manifoldBoundary 2 Q, H (0, z) = p (f' z) := fun z =>
    (hH₀ z).trans (congrFun hpf z).symm
  set L : C(unitInterval × manifoldBoundary 2 Q, X') :=
    hp.liftHomotopy H (f'.comp ⟨Subtype.val, continuous_subtype_val⟩) hL₀
  have hpL : ∀ w, p (L w) = H w := congrFun (hp.liftHomotopy_lifts _ _ hL₀)
  have hLz : ∀ z, L (0, z) = f' z := hp.liftHomotopy_zero _ _ hL₀
  -- the preimage of the surface
  set S' := p ⁻¹' S
  have hq' : IsCoveringMap (S.restrictPreimage p) := hp.restrictPreimage S
  have := hS.locallyPathConnectedSpace
  have : ConnectedSpace S := isConnected_iff_connectedSpace.1 hSc
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hS'c : IsPathConnected S' := hp.isPathConnected_preimage_of_surjective_map
    hp.surjective_of_pathConnectedSpace (isPathConnected_iff_pathConnectedSpace.2 inferInstance)
    fun x => (hπ x).2
  have : PathConnectedSpace S' := isPathConnected_iff_pathConnectedSpace.1 hS'c
  have := hS.t2Space
  have := hS.secondCountable
  have : T2Space S' := t2Space_of_isCoveringMap hq'
  have : SecondCountableTopology S' := secondCountableTopology_of_isCoveringMap hq'
  have hS'm : IsTopologicalManifoldWithBoundary 2 S' := ⟨inferInstance, inferInstance, fun z => by
    obtain ⟨φ, hz, hφ⟩ := hq'.isLocalHomeomorph z
    obtain ⟨ψ, hψ⟩ := hS.exists_chart (S.restrictPreimage p z)
    exact ⟨φ.trans ψ, hz, show φ z ∈ ψ.source from mem_of_eq_of_mem (congrFun hφ z).symm hψ⟩⟩
  have hpre := preimage_manifoldBoundary (n := 2) hq'.isLocalHomeomorph
  have hmem : ∀ z, L (1, z) ∈ S' := fun z => by
    show p (L (1, z)) ∈ S
    rw [hpL, hH₁]
    exact (g z : S).2
  have hproj : ∀ z, S.restrictPreimage p ⟨L (1, z), hmem z⟩ = (g z : S) := fun z =>
    Subtype.ext ((hpL _).trans (hH₁ z))
  let g' : C(manifoldBoundary 2 Q, manifoldBoundary 2 S') :=
    ⟨fun z => ⟨⟨L (1, z), hmem z⟩, hpre.le (show _ ∈ manifoldBoundary 2 S from
      (hproj z).symm ▸ (g z).2)⟩, by fun_prop⟩
  have hg' : Injective g' := fun z w h => hg (Subtype.ext ((hproj z).symm.trans
    ((congrArg (fun v : manifoldBoundary 2 S' => S.restrictPreimage p v) h).trans (hproj w))))
  have hopen : IsOpenEmbedding g' := .of_continuous_injective_isOpenMap g'.continuous hg'
    (isOpenMap_of_injective_interior
      (fun z => hQ.manifoldInterior_boundary_eq_univ.ge (mem_univ z))
      (fun z => hS'm.manifoldInterior_boundary_eq_univ.ge (mem_univ z)) g'.continuous hg')
  -- a second point over the image of the base point
  obtain ⟨δ⟩ : Nonempty (Path.Homotopic.Quotient (f q) ((g y₀ : S) : X)) :=
    ⟨.mk (PathConnectedSpace.somePath _ _)⟩
  obtain ⟨y', hy', hpy'⟩ : ∃ y' : X', y' ≠ L (1, y₀) ∧ p y' = ((g y₀ : S) : X) := by
    have hne : hp.monodromy γ e ≠ e := fun h =>
      hγ (by rw [← hG]; exact (hp.mem_range_mapOfEq_iff_o e γ).2 h)
    by_cases h1 : (hp.monodromy δ e : X') = L (1, y₀)
    · exact ⟨hp.monodromy δ (hp.monodromy γ e), fun h => hne ((hp.monodromy_bijective δ).1
        (Subtype.ext (h.trans h1.symm))), (hp.monodromy δ _).2⟩
    · exact ⟨_, h1, (hp.monodromy δ e).2⟩
  let y'' : S' := ⟨y', show p y' ∈ S from hpy'.symm ▸ (g y₀ : S).2⟩
  have hy''b : y'' ∈ manifoldBoundary 2 S' := hpre.le (show S.restrictPreimage p y'' ∈ _ from
    (show S.restrictPreimage p y'' = (g y₀ : S) from Subtype.ext hpy').symm ▸ (g y₀).2)
  have hy''r : ∀ z, (g' z : S') ≠ y'' := fun z h => by
    obtain rfl : z = y₀ := hg (Subtype.ext ((hproj z).symm.trans
      ((congrArg (S.restrictPreimage p) h).trans (Subtype.ext hpy'))))
    exact hy' (congrArg Subtype.val h).symm
  -- the fundamental chain of the source
  obtain ⟨c, -, hcb, hcn⟩ :=
    hQ.exists_relCycle_of_isClopen (m := 0) isClopen_univ isCompact_univ
  rw [univ_inter] at hcb
  set bQ := subtypeInclusion (manifoldBoundary 2 Q)
  obtain ⟨μ, hμ⟩ := exists_pushTwisted_eq hcb
  have hμ0 : chainBoundary _ (ZMod 2) 0 μ = 0 :=
    pushTwisted_subtype_injective (manifoldBoundary 2 Q) (by
      rw [map_zero, chainBoundary_pushTwisted, hμ, EdgeTwist.boundary_boundary])
  -- the carried rims bound in the preimage
  obtain ⟨w, hw⟩ := exists_boundary_eq_sub_cylinder hμ0
  let K : C(manifoldBoundary 2 Q × unitInterval, X') := L.comp (ContinuousMap.snd.prodMk ContinuousMap.fst)
  set vS := subtypeInclusion S'
  set bS := subtypeInclusion (manifoldBoundary 2 S')
  have hbound : chainBoundary X' (ZMod 2) 1
      (pushTwisted (ZMod 2) f' 2 c + pushTwisted (ZMod 2) K 2 w) =
      pushTwisted (ZMod 2) (vS.comp (bS.comp g')) 1 μ := by
    rw [map_add, ← chainBoundary_pushTwisted, ← chainBoundary_pushTwisted, hw, map_sub, ← hμ,
      pushTwisted_pushTwisted, pushTwisted_pushTwisted, pushTwisted_pushTwisted,
      show K.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)) =
        vS.comp (bS.comp g') from rfl,
      show K.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) = f'.comp bQ from
        ContinuousMap.ext hLz]
    abel
  have : LocallyPathConnectedSpace X' :=
    locallyPathConnectedSpace_of_isLocalHomeomorph hp.isLocalHomeomorph
  obtain ⟨d₀, hd₀, hd₀b⟩ := exists_boundary_eq_of_bijective (R := ZMod 2) hS'c
    (⟨L (1, y₀), hmem y₀⟩ : S') (hp.bijective_map_val_preimage hπ _)
    (c := pushTwisted (ZMod 2) f' 2 c + pushTwisted (ZMod 2) K 2 w) (by
      rw [hbound]
      exact pushTwisted_mem_within _ (A := univ) (fun z _ => hmem z)
        (by rw [twistedWithin_univ]; trivial))
  obtain ⟨d, rfl⟩ := exists_pushTwisted_eq hd₀
  have hdb : chainBoundary S' (ZMod 2) 1 d = pushTwisted (ZMod 2) (bS.comp g') 1 μ :=
    pushTwisted_subtype_injective S' (by
      rw [chainBoundary_pushTwisted, pushTwisted_pushTwisted, hd₀b, hbound])
  -- its class is null at no point, but null at the second point
  have hdB : chainBoundary S' (ZMod 2) 1 d ∈ twistedWithin (ZMod 2) (manifoldBoundary 2 S') 1 := by
    rw [hdb]
    exact pushTwisted_mem_within _ (A := univ) (fun z _ => (g' z).2)
      (by rw [twistedWithin_univ]; trivial)
  have hcyc : ∀ x, IsRelCycle (manifoldBoundary 2 S') {x} d := fun x => Submodule.mem_sup_right hdB
  have hnull : IsRelNull (manifoldBoundary 2 S') {y''} d := by
    refine ((hS'm.isRelAcyclic_boundary_two hy''b d ?_)).of_empty
    rw [IsRelCycle, awayChains_empty_left, hdb]
    exact pushTwisted_mem_within _ (A := univ) (fun z _ => hy''r z)
      (by rw [twistedWithin_univ]; trivial)
  have hnully : IsRelNull (manifoldBoundary 2 S') {(g' y₀ : S')} d := by
    have hl : IsLocallyConstant fun x => IsRelNull (manifoldBoundary 2 S') {x} d :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
        (hS'm.eventually_isRelNull_iff (m := 0) (hcyc x)).mono fun _ h => propext h
    exact (hl.apply_eq_of_preconnectedSpace y'' (g' y₀ : S')) ▸ hnull
  obtain ⟨v, hv⟩ := hnully
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hv
  obtain ⟨b₀, rfl⟩ := exists_pushTwisted_eq hb
  have hkey : pushTwisted (ZMod 2) bS 1 (pushTwisted (ZMod 2) g' 1 μ -
      chainBoundary _ (ZMod 2) 1 b₀) ∈ twistedWithin (ZMod 2) {(g' y₀ : S')}ᶜ 1 := by
    have := congrArg (chainBoundary S' (ZMod 2) 1) hab
    rw [map_add, map_sub, EdgeTwist.boundary_boundary, sub_zero] at this
    rw [map_sub, chainBoundary_pushTwisted, pushTwisted_pushTwisted, ← hdb, ← this,
      add_sub_cancel_right]
    exact (EdgeTwist.trivial S' (ZMod 2)).boundary_mem_within ha
  have hμnull : IsRelNull (g' ⁻¹' ∅) {y₀} μ := by
    refine isRelNull_of_pushTwisted g' hopen (by rw [image_singleton]; exact isClosed_singleton)
      (by rw [IsRelCycle, hμ0]; exact zero_mem _) ⟨b₀, ?_⟩
    rw [image_singleton, awayChains_empty_left]
    refine twistedWithin_mono (fun z hz => ?_)
      (mem_twistedWithin_of_pushTwisted Subtype.val_injective hkey)
    exact fun h : z = g' y₀ => hz (congrArg Subtype.val h)
  obtain ⟨u₀, hu₀⟩ := hμnull
  rw [preimage_empty, awayChains_empty_left] at hu₀
  refine hcn y₀ (mem_univ _) ?_
  have hc' : IsRelNull ∅ {(y₀ : Q)} (c - pushTwisted (ZMod 2) bQ 2 u₀) := by
    refine hQ.isRelAcyclic_boundary_two y₀.2 _ ?_
    rw [IsRelCycle, awayChains_empty_left, map_sub, ← chainBoundary_pushTwisted, ← hμ, ← map_sub]
    exact pushTwisted_mem_within bQ (A := ({y₀} : Set (manifoldBoundary 2 Q))ᶜ)
      (B := ({(y₀ : Q)} : Set Q)ᶜ)
      (fun z hz (h : (z : Q) = y₀) => hz (Subtype.ext h)) hu₀
  have := hc'.of_empty.add (isRelNull_of_mem (B := manifoldBoundary 2 Q) (K := {(y₀ : Q)})
    (c := pushTwisted (ZMod 2) bQ 2 u₀) (Submodule.mem_sup_right
      (pushTwisted_mem_within bQ (A := univ) (fun z _ => z.2)
        (by rw [twistedWithin_univ]; trivial))))
  rwa [sub_add_cancel] at this

end Canon

end
