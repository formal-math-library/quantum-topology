/-
Near the Lagrangian the chain of a brane is that of a family which presents it.
-/
import Canon.Lemmas.Manifold.LocallyFiniteSum
import Canon.Lemmas.SkeinCount.SingularBrane.DualField
import Canon.Lemmas.SkeinCount.SingularBrane.GeneralPosition
import Canon.Lemmas.SkeinCount.SingularBrane.NearBoundary

/-!
# The germ of the chain of a brane at the Lagrangian

Let a family over a point present a brane.  Near the Lagrangian both chains lie in thin cones round
the rays.  So they differ there by the boundary of a chain in such cones.

## Main results

* `SkeinsOnBranes.IsRayChain.exists_eq_push_add`: the comparison on one side of the Lagrangian.
* `SkeinsOnBranes.BraneFamily.Presents.exists_eq_add_transverse`: the difference of the chains is
  the boundary of a chain in the cones and a chain transverse to the Lagrangian.
-/

open AlgebraicTopology Function Manifold Set Topology
open scoped ContDiff

noncomputable section

namespace AlgebraicTopology

open scoped Simplicial in
/-- A chain in the union of two disjoint open sets is a sum of chains in them. -/
theorem exists_eq_add_of_disjoint {X : Type} [TopologicalSpace X] {k : ℕ} {O O' : Set X}
    (hO : IsOpen O) (hO' : IsOpen O') (hd : Disjoint O O') {c : locallyFiniteChains X k}
    (hc : c ∈ locallyFiniteChainsIn (O ∪ O') k) :
    ∃ a ∈ locallyFiniteChainsIn O k, ∃ b ∈ locallyFiniteChainsIn O' k, c = a + b := by
  have hs (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌) :
      IsPreconnected (range (SingularSimplex.toMap s)) := by
    have : PreconnectedSpace (stdSimplex ℝ (Fin (k + 1))) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ _).isPreconnected
    exact isPreconnected_range (SingularSimplex.toMap s).continuous
  obtain ⟨a, b, h, ha, hb⟩ := exists_eq_add_of_locallyFiniteChain c fun s =>
    SingularSimplex.toMap s (stdSimplex.vertex 0) ∈ O
  refine ⟨a, fun s h t => ?_, b, fun s h t => ?_, h⟩
  · exact (hs s).subset_left_of_subset_union hO hO' hd (range_subset_iff.2 (hc s (ha s h).1))
      ⟨_, mem_range_self _, (ha s h).2⟩ (mem_range_self t)
  · exact (hs s).subset_right_of_subset_union hO hO' hd (range_subset_iff.2 (hc s (hb s h).1))
      ⟨_, mem_range_self _, (hc s (hb s h).1 _).resolve_left (hb s h).2⟩ (mem_range_self t)

/-- The simplices of a chain in `O` do not cancel those of a chain in a disjoint set. -/
theorem mem_of_add_mem_of_disjoint {X : Type} [TopologicalSpace X] {k : ℕ} {O O' A : Set X}
    (hd : Disjoint O O') {e e' : locallyFiniteChains X k} (he : e ∈ locallyFiniteChainsIn O k)
    (he' : e' ∈ locallyFiniteChainsIn O' k) (h : e + e' ∈ locallyFiniteChainsIn A k) :
    e ∈ locallyFiniteChainsIn A k := fun s hs =>
  h s fun h0 => disjoint_left.1 hd (he s hs (stdSimplex.vertex 0)) (he' s (fun h1 => hs (by
    change e.1 s + e'.1 s = 0 at h0
    rwa [h1, add_zero] at h0)) (stdSimplex.vertex 0))

end AlgebraicTopology

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : SymplecticForm 𝓘(ℝ, E) X} {V : Set (CotangentBundle IM M)}
  {α : ∀ m : M, TangentSpace IM m →L[ℝ] ℝ}

/-- The rays through covectors in an open cone lie in its inner cone. -/
theorem rays_subset (hV : IsOpen V) (hV' : IsCone V) (hαV : ∀ m, ⟨m, α m⟩ ∈ V) :
    rays α ⊆ {p | p.2 = 0 ∨ p ∈ innerCone V α} := by
  rintro ⟨m, v⟩ (h : SameRay ℝ (α m) v)
  refine or_iff_not_imp_left.2 fun (hv : v ≠ 0) => ?_
  by_cases h0 : α m = 0
  · exact fun a b _ _ _ => mem_of_zero_mem hV hV' (h0 ▸ hαV m) _
  · obtain ⟨r, hr, rfl⟩ := h.exists_pos_left h0 hv
    exact smul_mem_innerCone hαV hV' m hr

/-- **A chain of the rays and another chain that starts at the Lagrangian near the rays**: let a
proper map `f` send `Z` to the Lagrangian and the rest of `O` to the inner cone, and let the
boundary of the chain `u` in `O` be the Lagrangian up to a chain off `Z`.  The image of `u` is the
chain of the rays up to a chain in the cone and the boundary of one in the cone and the
Lagrangian. -/
theorem IsRayChain.exists_eq_push_add [T2Space X] [SigmaCompactSpace X] {i : C(M, X)}
    {T : CotangentTube σ IM i} {hi : IsProperMap i} {l : locallyFiniteChains M 3}
    {d : locallyFiniteChains X 4} (hd : IsRayChain T hi α l d)
    (hα : Continuous fun m => (⟨m, α m⟩ : CotangentBundle IM M)) (hV : IsOpen V) (hV' : IsCone V)
    (hαV : ∀ m, ⟨m, α m⟩ ∈ V) {W : Type} [TopologicalSpace W] {f : C(W, X)} (hf : IsProperMap f)
    {j : C(M, W)} (hj : IsProperMap j) (hji : ∀ m, f (j m) = i m) {O Z : Set W}
    (hZ : ∀ w ∈ Z, f w ∈ range i)
    (hO : ∀ w ∈ O, w ∉ Z → f w ∈ T.toFun '' (T.domain ∩ innerCone V α))
    {u : locallyFiniteChains W 4} (hu : u ∈ locallyFiniteChainsIn O 4)
    (hu' : locallyFinitePush 3 hj l - locallyFiniteBoundary 3 u ∈ locallyFiniteChainsIn (O \ Z) 3) :
    ∃ y ∈ locallyFiniteChainsIn (T.toFun '' (T.domain ∩ V)) 4,
      ∃ b ∈ locallyFiniteChainsIn (T.toFun '' {p ∈ T.domain | p.2 = 0 ∨ p ∈ V}) 5,
        d = locallyFinitePush 4 hf u + y + locallyFiniteBoundary 4 b := by
  have h1 : locallyFiniteBoundary 3 (d - locallyFinitePush 4 hf u) =
      locallyFiniteBoundary 3 d - locallyFinitePush 3 hi l +
        locallyFinitePush 3 hf (locallyFinitePush 3 hj l - locallyFiniteBoundary 3 u) := by
    rw [map_sub, map_sub, locallyFiniteBoundary_push,
      ← locallyFinitePush_comp 3 hj hf hi (ContinuousMap.ext fun m => (hji m).symm)]
    abel
  obtain ⟨y, hy, b, hb, h⟩ := T.exists_eq_add_boundary hi.isClosedMap.isClosed_range hα hV hV' hαV
    (z := d - locallyFinitePush 4 hf u) (sub_mem (fun s hs t => by
      obtain ⟨p, ⟨hp, hpα⟩, h⟩ := hd.1 s hs t
      exact ⟨p, ⟨hp, rays_subset hV hV' hαV hpα⟩, h⟩) (locallyFinitePush_mem hf (fun w hw => by
        by_cases hwZ : w ∈ Z
        · obtain ⟨m, hm⟩ := hZ w hwZ
          exact ⟨⟨m, 0⟩, ⟨T.zero_mem_domain m, .inl rfl⟩, (T.apply_zero m).trans hm⟩
        · obtain ⟨p, hp, h⟩ := hO w hw hwZ
          exact ⟨p, ⟨hp.1, .inr hp.2⟩, h⟩) hu)) (h1 ▸ add_mem
      (fun s hs t => (hd.2 s hs t).imp_right (by
        rintro ⟨⟨m, v⟩, ⟨hp, h0⟩, h⟩
        exact ⟨_, ⟨hp, mem_of_zero_mem hV hV' (h0 ▸ hαV m) _⟩, h⟩))
      (locallyFinitePush_mem hf (fun w hw => by
        obtain ⟨p, hp, h⟩ := hO w hw.1 hw.2
        exact .inr ⟨p, ⟨hp.1, innerCone_subset hp.2⟩, h⟩) hu'))
  exact ⟨y, hy, b, hb, by rw [add_assoc, ← h, add_sub_cancel]⟩

namespace BraneFamily

variable [FiniteDimensional ℝ F] (B : BraneFamily (fun _ : Unit => σ) IM M)

theorem isClosedEmbedding_boundaryParam : IsClosedEmbedding B.boundaryParam :=
  ⟨B.isBoundary.2.1,
    B.isBoundary.2.2.1 ▸ (𝓡∂ 4).isClosed_boundary (M := B.Chain) (n := ∞) (by simp)⟩

theorem isProperMap_singleChainMap : IsProperMap B.singleChainMap :=
  isProperMap_slice B.isProperMap_chainMap ()

/-- The domain of the chain of a family over a point is σ-compact. -/
theorem sigmaCompactSpace_chain [SigmaCompactSpace X] : SigmaCompactSpace B.Chain :=
  ⟨⟨fun n => B.singleChainMap ⁻¹' compactCovering X n,
    fun n => B.isProperMap_singleChainMap.isCompact_preimage (isCompact_compactCovering X n), by
      rw [← preimage_iUnion, iUnion_compactCovering, preimage_univ]⟩⟩

/-- **The two sheets of the chain near the Lagrangian** have disjoint neighbourhoods in which the
chain lies in given cones round the rays. -/
theorem exists_isOpen_sheets [SigmaCompactSpace X] {i : M → X} (T : CotangentTube σ IM i)
    (hi : B.map () = i) {V V' : Set (CotangentBundle IM M)} (hV : IsOpen V) (hVc : IsCone V)
    (hV' : IsOpen V') (hVc' : IsCone V')
    (hξ : ∀ m, ⟨m, (B.metric ()).inner m (B.vectorField () m)⟩ ∈ V)
    (hξ' : ∀ m, ⟨m, -(B.metric ()).inner m (B.vectorField () m)⟩ ∈ V') :
    ∃ O O' : Set B.Chain, IsOpen O ∧ IsOpen O' ∧ Disjoint O O' ∧
      (∀ m, B.boundaryParam (.inl m) ∈ O) ∧ (∀ m, B.boundaryParam (.inr m) ∈ O') ∧
      (∀ w ∈ O, w ∉ range B.boundaryParam → B.singleChainMap w ∈ T.toFun '' (T.domain ∩ V)) ∧
      ∀ w ∈ O', w ∉ range B.boundaryParam → B.singleChainMap w ∈ T.toFun '' (T.domain ∩ V') := by
  have := B.sigmaCompactSpace_chain
  have : LocallyCompactSpace B.Chain := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 4)
  have hj := B.isClosedEmbedding_boundaryParam
  obtain ⟨N, N', hN, hN', hNm, hNm', hd⟩ := normal_separation
    (hj.comp .inl).isClosed_range (hj.comp .inr).isClosed_range (disjoint_range_iff.2
      fun m m' h => Sum.inl_ne_inr (hj.injective h))
  let U (V : Set (CotangentBundle IM M)) : Set B.Chain := interior
    {w | w ∉ range B.boundaryParam → B.singleChainMap w ∈ T.toFun '' (T.domain ∩ V)}
  refine ⟨N ∩ U V, N' ∩ U V', hN.inter isOpen_interior, hN'.inter isOpen_interior,
    hd.mono inter_subset_left inter_subset_left,
    fun m => ⟨hNm (mem_range_self m), mem_interior_iff_mem_nhds.2 ?_⟩,
    fun m => ⟨hNm' (mem_range_self m), mem_interior_iff_mem_nhds.2 ?_⟩,
    fun w hw => interior_subset hw.2, fun w hw => interior_subset hw.2⟩
  · exact B.eventually_mem_cone T hi hV hVc (.inl m) ((congrArg (fun v : F →L[ℝ] ℝ =>
      (⟨m, v⟩ : CotangentBundle IM M) ∈ V) (one_smul ℝ _)).mpr (hξ m))
  · exact B.eventually_mem_cone T hi hV' hVc' (.inr m) ((congrArg (fun v : F →L[ℝ] ℝ =>
      (⟨m, v⟩ : CotangentBundle IM M) ∈ V') (neg_one_smul ℝ _)).mpr (hξ' m))

end BraneFamily

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {B : BraneFamily (fun _ : Unit => σ) (𝓡 3) N}
  {U : Set (CotangentBundle (𝓡 3) N)}

/-- **Near the Lagrangian the chain of a brane is that of a family which presents it**: the
difference is a chain transverse to the Lagrangian, up to the boundary of a chain in the Lagrangian
and a given open cone round the rays. -/
theorem BraneFamily.Presents.exists_eq_add_transverse [T2Space X] [SigmaCompactSpace X]
    {S : SingularBrane σ (𝓡 3) N} (h : B.Presents S) (hU : IsOpen U) (hU' : IsCone U)
    (hξ : ∀ m, ⟨m, S.metric.inner m (S.vectorField m)⟩ ∈ U)
    (hξ' : ∀ m, ⟨m, -S.metric.inner m (S.vectorField m)⟩ ∈ U) :
    ∃ (c : locallyFiniteChains B.Chain 4) (b : locallyFiniteChains X 5)
      (t : locallyFiniteChains X 4),
      IsFundamentalChain B.chainOrientation B.chainWeight c ∧
      b ∈ locallyFiniteChainsIn (S.tube.toFun '' {p ∈ S.tube.domain | p.2 = 0 ∨ p ∈ U}) 5 ∧
      (∀ s, t.1 s ≠ 0 → SimplexMeets s (range S.map) →
        IsTransverseSimplex E (𝓡 3) S.map (SingularSimplex.toMap s)) ∧
      S.chain = locallyFinitePush 4 B.isProperMap_singleChainMap c +
        locallyFiniteBoundary 4 b + t := by
  obtain ⟨l, d, d', t, hl, hd, hd', -, ht, hS, hSl⟩ := S.exists_eq_add
  have hi := S.isClosedEmbedding_map
  have hj := B.isClosedEmbedding_boundaryParam
  have hF := B.isProperMap_singleChainMap
  have hα : Continuous fun m =>
      (⟨m, S.metric.inner m (S.vectorField m)⟩ : CotangentBundle (𝓡 3) N) :=
    (contMDiff_dualField S.metric S.contMDiff_vectorField).continuous
  have hα' : Continuous fun m =>
      (⟨m, -S.metric.inner m (S.vectorField m)⟩ : CotangentBundle (𝓡 3) N) :=
    ((Bundle.continuous_smul_add_smul hα).comp
      ((continuous_const (y := ((-1 : ℝ), (0 : ℝ)))).prodMk hα)).congr fun m => by simp
  obtain ⟨O, O', hO, hO', hOO', hjO, hjO', hOV, hOV'⟩ := B.exists_isOpen_sheets S.tube h.map_eq
    (isOpen_innerCone hU hU' hα) isCone_innerCone (isOpen_innerCone hU hU' hα') isCone_innerCone
    (by simpa only [h.metric_eq, h.vectorField_eq] using mem_innerCone hξ hU')
    (by simpa only [h.metric_eq, h.vectorField_eq] using mem_innerCone hξ' hU')
  -- the two sheets of the fundamental chain
  let j : C(N ⊕ N, B.Chain) := ⟨B.boundaryParam, hj.continuous⟩
  let κ : C(N, B.Chain) := j.comp .sumInl
  let κ' : C(N, B.Chain) := j.comp .sumInr
  have hκ : IsProperMap κ := (hj.comp .inl).isProperMap
  have hκ' : IsProperMap κ' := (hj.comp .inr).isProperMap
  obtain ⟨c₁, hc₁, c₂, hc₂, hc, hcl, hct⟩ := B.exists_transverse_fundamentalChain
    (IsFundamentalChain.sum B.finrank_eq_three B.preserves_inl B.preserves_inr
      (h.orientation_eq ▸ hl) (h.orientation_eq ▸ hl)) (j := j) rfl hj.isProperMap
    (hO.union hO') (range_subset_iff.2 fun m => m.casesOn (fun m => .inl (hjO m))
      fun m => .inr (hjO' m))
  obtain ⟨u, hu, u', hu', rfl⟩ := exists_eq_add_of_disjoint hO hO' hOO' hc₁
  rw [map_add (locallyFinitePush 3 _), ← locallyFinitePush_comp 3 _ _ hκ rfl,
    ← locallyFinitePush_comp 3 _ _ hκ' rfl] at hcl
  have he := locallyFiniteBoundary_mem hc₂
  rw [← add_sub_cancel_left (u + u') c₂, map_sub, hcl, map_add, ← sub_add_sub_comm] at he
  have h1 : locallyFinitePush 3 hκ l - locallyFiniteBoundary 3 u ∈ locallyFiniteChainsIn O 3 :=
    sub_mem (locallyFinitePush_mem hκ (S := univ) (fun m _ => hjO m) fun _ _ _ => mem_univ _)
      (locallyFiniteBoundary_mem hu)
  have h1' : locallyFinitePush 3 hκ' l - locallyFiniteBoundary 3 u' ∈ locallyFiniteChainsIn O' 3 :=
    sub_mem (locallyFinitePush_mem hκ' (S := univ) (fun m _ => hjO' m) fun _ _ _ => mem_univ _)
      (locallyFiniteBoundary_mem hu')
  have hFj (b : N ⊕ N) : B.singleChainMap (B.boundaryParam b) = S.map (Sum.elim id id b) :=
    (B.chainMap_boundaryParam () b).trans (congrFun h.map_eq _)
  have hFj' : ∀ w ∈ range B.boundaryParam, B.singleChainMap w ∈ range S.map :=
    forall_mem_range.2 fun b => ⟨_, (hFj b).symm⟩
  obtain ⟨y, hy, b, hb, h2⟩ := hd.exists_eq_push_add hα hU hU' hξ hF hκ
    (fun m => hFj (.inl m)) hFj' hOV hu fun s hs t =>
      ⟨h1 s hs t, mem_of_add_mem_of_disjoint hOO' h1 h1' he s hs t⟩
  obtain ⟨y', hy', b', hb', h2'⟩ := hd'.exists_eq_push_add hα' hU hU' hξ' hF hκ'
    (fun m => hFj (.inr m)) hFj' hOV' hu' fun s hs t =>
      ⟨h1' s hs t, mem_of_add_mem_of_disjoint hOO'.symm h1' h1 (by rwa [add_comm]) s hs t⟩
  -- the rest is put in general position
  let r : locallyFiniteChains X 4 := y + y' + (t - locallyFinitePush 4 hF c₂)
  have hr : S.chain = locallyFinitePush 4 hF (u + u' + c₂) +
      locallyFiniteBoundary 4 (b + b') + r := by
    rw [hS, h2, h2', map_add, map_add, map_add]
    simp only [r]
    abel
  have hr0 : locallyFiniteBoundary 3 r = 0 := by
    have h3 := congrArg (locallyFiniteBoundary 3) hr
    rw [hSl, map_add, map_add, locallyFiniteBoundary_boundary, add_zero, locallyFiniteBoundary_push,
      hcl, map_add, ← locallyFinitePush_comp 3 hκ hF hi.isProperMap
        (ContinuousMap.ext fun m => (hFj (.inl m)).symm),
      ← locallyFinitePush_comp 3 hκ' hF hi.isProperMap
        (ContinuousMap.ext fun m => (hFj (.inr m)).symm), ← two_smul ℕ] at h3
    exact left_eq_add.1 h3
  have : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact E X
  have : SecondCountableTopology N := hi.isEmbedding.secondCountableTopology
  obtain ⟨r', D, hD, hr', -, hDr⟩ := exists_transverse_locallyFiniteChain_of_isOpen
    (i := S.map) S.isLagrangian.1.contMDiff hi.isClosed_range (S.tube.isOpen_image hU) (c := r)
    (fun s hs hsO hsi => by
      obtain ⟨q, hq⟩ := hsO
      have h3 : y.1 s = 0 := by_contra fun h => hq (hy s h q)
      have h4 : y'.1 s = 0 := by_contra fun h => hq (hy' s h q)
      by_cases h5 : t.1 s = 0
      · obtain ⟨q, hq⟩ := hsi
        obtain ⟨s, hs', rfl⟩ := exists_of_locallyFinitePush_ne_zero
          (f := B.singleChainMap) (hf := hF) (c := c₂) (t := s) fun h6 => hs (by
            change y.1 s + y'.1 s + (t.1 s - (locallyFinitePush 4 hF c₂).1 s) = 0
            rw [h3, h4, h5, h6]
            simp)
        exact h.map_eq ▸ hct s hs' ⟨q, h.map_eq ▸ hq⟩
      · exact ht s h5 hsi) (by simp [hr0])
  refine ⟨_, b + b' - D, r', hc, sub_mem (add_mem hb hb') fun s hs q => by
    obtain ⟨p, hp, hq⟩ := hD s hs q
    exact ⟨p, ⟨hp.1, .inr hp.2⟩, hq⟩, hr', ?_⟩
  rw [hr, map_sub, hDr]
  abel

end SkeinsOnBranes
