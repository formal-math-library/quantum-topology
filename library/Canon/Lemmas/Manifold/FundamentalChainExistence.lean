/-
The locally finite fundamental chain of an oriented manifold with boundary.
-/
import Canon.Lemmas.Manifold.FundamentalChainBoundary

/-!
# Fundamental chains of manifolds with boundary

An oriented manifold with boundary, which need not be compact, has a locally finite fundamental
chain.  Over a compact set off a collar the orientation is represented by a finite chain.  For the
members of an exhaustion these chains have a limit, up to boundaries and chains in the collar, whose
boundary lies in the collar.  The collapse of the collar moves it to the boundary of the manifold.

## Main results

* `Manifold.exists_locallyFinite_isLocalCycleAt`: the chain off an open set.
* `Manifold.exists_isFundamentalChain_of_boundary`: the fundamental chain.
-/

open AlgebraicTopology Function Module Set Topology
open scoped ContDiff

noncomputable section

namespace AlgebraicTopology

universe u

variable {X : Type u} [TopologicalSpace X] {k : ℕ}

/-- Boundaries, and chains that miss the point, do not count for the part at a point. -/
theorem HomologousAt.add_boundary_add {c : locallyFiniteChains X k} {z : singularChain X k} {x : X}
    (h : HomologousAt c z x) (D : locallyFiniteChains X (k + 1)) {e : locallyFiniteChains X k}
    (he : e ∈ locallyFiniteChainsIn {x}ᶜ k) :
    HomologousAt (c + locallyFiniteBoundary k D + e) z x := by
  obtain ⟨z', h1, h2⟩ := h
  let D' := partOver D (isCompact_singleton (x := x))
  refine ⟨z' + succBoundary X k D', fun s hs => ?_, ?_⟩
  · have h0 : e.1 s = 0 := by
      by_contra h0
      obtain ⟨t, ht⟩ := hs
      exact he s h0 t ht
    change z' s + succBoundary X k D' s = c.1 s + (locallyFiniteBoundary k D).1 s + e.1 s
    rw [h0, add_zero, h1 s hs,
      locallyFiniteBoundary_apply_eq (fun s hs => partOver_apply D _ hs) hs]
  · rw [← add_zero z]
    refine h2.add ⟨-D', 0, zero_mem _, ?_⟩
    rw [map_neg, sub_zero, zero_sub]
    rfl

end AlgebraicTopology

namespace Manifold

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M] {k : ℕ}

/-- A chain represents the orientation at all points or at none of a connected set of interior
points which its boundary misses. -/
theorem IsLocalCycleAt.of_isPreconnected_compl [LocallyConnectedSpace M] {o : Orientation I M}
    {n : ℕ} (hn : finrank ℝ E = n) {A : Set M} (hA : IsPreconnected A)
    (hAi : ∀ x ∈ A, I.IsInteriorPoint x) {z : singularChain M n}
    (hz : singularChainBoundary M n z ∈ singularChainsIn M Aᶜ (n - 1)) {x₁ x₂ : M} (h₁ : x₁ ∈ A)
    (h₂ : x₂ ∈ A) (h : IsLocalCycleAt o z x₁) : IsLocalCycleAt o z x₂ := by
  let S : Set M := ⋃ s ∈ (singularChainBoundary M n z).support, range (SingularSimplex.toMap s)
  have hS : IsClosed S := (Finset.finite_toSet _).isClosed_biUnion fun s _ =>
    (isCompact_range (SingularSimplex.toMap s).continuous).isClosed
  have hAS : A ⊆ I.interior M ∩ Sᶜ := fun x hx => ⟨hAi x hx, fun h => by
    obtain ⟨s, hs, t, rfl⟩ := mem_iUnion₂.1 h
    exact (mem_singularChainsIn_iff _).1 hz s hs t hx⟩
  refine of_isPreconnected hn (((ModelWithCorners.isOpen_interior (n := 1) one_ne_zero).inter
    hS.isOpen_compl).connectedComponentIn (x := x₁)) isPreconnected_connectedComponentIn
    (fun x hx => (connectedComponentIn_subset _ _ hx).1)
    ((mem_singularChainsIn_iff _).2 fun s hs t ht => (connectedComponentIn_subset _ _ ht).2
      (mem_iUnion₂.2 ⟨s, hs, t, rfl⟩)) (mem_connectedComponentIn (hAS h₁))
      (hA.subset_connectedComponentIn h₁ hAS h₂) h

/-- The orientation of a manifold is represented off an open set `V`, whose complement consists of
interior points, by a locally finite chain with its boundary in `V`. -/
theorem exists_locallyFinite_isLocalCycleAt [SigmaCompactSpace M] (hk : finrank ℝ E = k + 2)
    (o : Orientation I M) {V : Set M} (hV : IsOpen V) (hVi : ∀ x ∉ V, I.IsInteriorPoint x) :
    ∃ c : locallyFiniteChains M (k + 2), locallyFiniteBoundary (k + 1) c ∈
      locallyFiniteChainsIn V (k + 1) ∧
        ∀ x ∉ V, ∃ z, IsLocalCycleAt o z x ∧ HomologousAt c z x := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let K : CompactExhaustion M := CompactExhaustion.choice M
  have hA (N : ℕ) : IsCompact (K N ∩ Vᶜ) := (K.isCompact N).inter_right hV.isClosed_compl
  have hAc (N : ℕ) : (K N ∩ Vᶜ)ᶜ = (K N)ᶜ ∪ V := by rw [compl_inter, compl_compl]
  have hKo (N : ℕ) : IsOpen (K N)ᶜ := (K.isCompact N).isClosed.isOpen_compl
  choose z hz hzl using fun N => exists_forall_isLocalCycleAt o hk (hA N) fun x hx => hVi x hx.2
  have hsplit (N : ℕ) : ∃ e ∈ singularChainsIn M (K N ∩ Vᶜ)ᶜ (k + 2),
      succBoundary M (k + 1) (z N - e) ∈
        singularChainsIn M (K N)ᶜ (k + 1) ⊔ singularChainsIn M V (k + 1) := by
    obtain ⟨e, he, u, hu, v, hv, h⟩ := exists_add_add_boundary_of_mem_singularChainsIn_union (hKo N)
      hV (n := k + 1) (c := succBoundary M (k + 1) (z N)) (hAc N ▸ hz N) (by
        have h : singularChainBoundary M (k + 1) (succBoundary M (k + 1) (z N)) = 0 :=
          singularChainBoundary_singularChainBoundary k (z N)
        rw [h]
        exact zero_mem _)
    refine ⟨e, hAc N ▸ he, ?_⟩
    have h' : succBoundary M (k + 1) e = succBoundary M (k + 1) (z N) - u - v := h
    rw [map_sub, h']
    convert Submodule.add_mem_sup hu hv using 1
    abel
  choose e he hez using hsplit
  have hze (N : ℕ) {x : M} (hx : x ∈ K N ∩ Vᶜ) : HomologousRel {x}ᶜ (z N - e N) (z N) :=
    .of_sub (.of_mem (by
      rw [sub_sub_cancel]
      exact singularChainsIn_mono (compl_subset_compl.2 (singleton_subset_iff.2 hx)) _ (he N)))
  let R := LinearMap.range (succBoundary M (k + 2)) ⊔ singularChainsIn M V (k + 2)
  have hD (N : ℕ) :
      z (N + 1) - e (N + 1) - (z N - e N) ∈ R ⊔ singularChainsIn M (K N)ᶜ (k + 2) := by
    have hb : succBoundary M (k + 1) (z (N + 1) - e (N + 1) - (z N - e N)) ∈
        singularChainsIn M (K N)ᶜ (k + 1) ⊔ singularChainsIn M V (k + 1) := by
      rw [map_sub]
      exact Submodule.sub_mem _ (sup_le_sup_right (singularChainsIn_mono
        (compl_subset_compl.2 (K.subset_succ N)) _) _ (hez (N + 1))) (hez N)
    have hle : singularChainsIn M (K N)ᶜ (k + 1) ⊔ singularChainsIn M V (k + 1) ≤
        singularChainsIn M (K N ∩ Vᶜ)ᶜ (k + 1) :=
      sup_le (singularChainsIn_mono (hAc N ▸ subset_union_left) _)
        (singularChainsIn_mono (hAc N ▸ subset_union_right) _)
    obtain ⟨w, u, hu, hw⟩ := (isLocallyDetected_of_isInteriorPoint (I := I) hk (hA N)
      fun x hx => hVi x hx.2).2 _ (hle hb) fun x hx => by
        have hx' : x ∈ K (N + 1) ∩ Vᶜ := ⟨K.subset_succ N hx.1, hx.2⟩
        have h := ((hze _ hx').trans ((hzl _ x hx').homologousRel hk (hVi x hx.2)
          (hzl N x hx))).add (hze N hx).neg
        rwa [← sub_eq_add_neg, ← sub_eq_add_neg, sub_self] at h
    replace hw : succBoundary M (k + 2) w = 0 - (z (N + 1) - e (N + 1) - (z N - e N)) - u := hw
    obtain ⟨e', -, cU, hcU, cV, hcV, h⟩ := exists_add_add_boundary_of_mem_singularChainsIn_union
      (hKo N) hV (n := k + 2) (c := u) (hAc N ▸ hu) (by
        have h1 : succBoundary M (k + 1) (succBoundary M (k + 2) w) = 0 :=
          singularChainBoundary_singularChainBoundary (k + 1) w
        rw [hw, map_sub, map_sub, map_zero, zero_sub] at h1
        exact (sub_eq_zero.1 h1) ▸ Submodule.neg_mem _ hb)
    replace h : succBoundary M (k + 2) e' = u - cU - cV := h
    refine Submodule.mem_sup.2 ⟨_, Submodule.add_mem_sup ⟨-(w + e'), rfl⟩ (Submodule.neg_mem _ hcV),
      _, Submodule.neg_mem _ hcU, ?_⟩
    rw [map_neg, map_add, hw, h]
    abel
  obtain ⟨c, hc⟩ := exists_locallyFinite_limit K _ _ hD
  refine ⟨c, fun t ht => ?_, fun x hxV => ?_⟩
  · obtain ⟨N, hN⟩ := K.exists_mem (SingularSimplex.toMap t (stdSimplex.vertex 0))
    obtain ⟨r, hr, hrc⟩ := hc N
    obtain ⟨_, ⟨f, rfl⟩, v, hv, rfl⟩ := Submodule.mem_sup.1 hr
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (hez N)
    have h1 : succBoundary M (k + 1) (succBoundary M (k + 2) f) = 0 :=
      singularChainBoundary_singularChainBoundary (k + 1) f
    have hN' : SimplexMeets t (K N) := ⟨_, hN⟩
    rw [locallyFiniteBoundary_apply_eq hrc hN', map_add, map_add, h1, zero_add, ← hab, add_assoc,
      Finsupp.add_apply, apply_eq_zero_of_mem_compl ha hN', zero_add] at ht
    exact (mem_singularChainsIn_iff _).1 (Submodule.add_mem _ hb (succBoundary_mem hv)) t
      (Finsupp.mem_support_iff.2 ht)
  · obtain ⟨N, hN⟩ := K.exists_mem x
    obtain ⟨r, hr, hrc⟩ := hc N
    obtain ⟨_, ⟨f, rfl⟩, v, hv, rfl⟩ := Submodule.mem_sup.1 hr
    refine ⟨z N, hzl N x ⟨hN, hxV⟩, _, fun s hs => hrc s (hs.mono (singleton_subset_iff.2 hN)), ?_⟩
    have h := (hze N ⟨hN, hxV⟩).add (⟨-f, -v, Submodule.neg_mem _ (singularChainsIn_mono
      (subset_compl_singleton_iff.2 hxV) _ hv), ?_⟩ :
        HomologousRel {x}ᶜ (succBoundary M (k + 2) f + v) 0)
    · rwa [add_zero] at h
    · change succBoundary M (k + 2) (-f) = _
      rw [map_neg]
      abel

end General

variable {d : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) N]
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (d + 1 + 1)) W]
  [IsManifold (𝓡 (d + 1)) ∞ N] [IsManifold (𝓡∂ (d + 1 + 1)) ∞ W] [T2Space W] {j : N → W}

/-- **An oriented manifold with boundary has a fundamental chain.** -/
theorem exists_isFundamentalChain_of_boundary [SigmaCompactSpace W]
    (hj : ContMDiff (𝓡 (d + 1)) (𝓡∂ (d + 1 + 1)) ∞ j) (hje : IsEmbedding j)
    (hjd : ∀ x, Injective (mfderiv (𝓡 (d + 1)) (𝓡∂ (d + 1 + 1)) j x))
    (hjr : range j = (𝓡∂ (d + 1 + 1)).boundary W) (o : Orientation (𝓡∂ (d + 1 + 1)) W) :
    ∃ c : locallyFiniteChains W (d + 1 + 1), IsFundamentalChain o 1 c := by
  have : LocallyCompactSpace W := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (d + 1 + 1))
  have : LocallyConnectedSpace W :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (d + 1 + 1)) W
  obtain ⟨κ, hκ, hi, hκ0, hcl⟩ :=
    exists_collar_of_sigmaCompact finrank_euclideanSpace_fin hj hje hjd hjr
  have hκo := hκ.isLocalHomeomorph.isOpenEmbedding_of_injective hi
  let V : Set W := κ '' {p | halfLineCoord p.1 < 1}
  have hV : IsOpen V := hκo.isOpenMap _ (isOpen_lt
    (continuous_halfLineCoord.comp continuous_fst) continuous_const)
  have hjV (x : N) : j x ∈ V := ⟨_, (halfLineCoord_mk_of_nonneg le_rfl).trans_lt one_pos, hκ0 x⟩
  have hVi (x : W) (hx : x ∉ V) : (𝓡∂ (d + 1 + 1)).IsInteriorPoint x := by
    refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h => hx ?_
    obtain ⟨y, rfl⟩ := hjr.ge h
    exact hjV y
  obtain ⟨c, hc, hcV⟩ :=
    exists_locallyFinite_isLocalCycleAt finrank_euclideanSpace_fin o hV hVi
  -- the collapse of the collar
  have hH : IsProperMap fun p : unitInterval × W => collarTwist κ (collapseProfile p.1) p.2 :=
    isProperMap_collarTwist hκo hcl (φ := fun τ : unitInterval => collapseProfile τ) (R := 2)
      (continuous_collapseProfile.comp (continuous_subtype_val.prodMap continuous_id))
      fun τ t => collapseProfile_of_two_le τ
  let H : C(unitInterval × W, W) := ⟨_, hH.continuous⟩
  have hH' : IsProperMap H := hH
  have hHκ (τ : unitInterval) (p : EuclideanHalfSpace 1 × N) :
      H (τ, κ p) = κ (halfLineMk (collapseProfile τ (halfLineCoord p.1)), p.2) :=
    collarTwist_apply hi _ p
  set c' := locallyFinitePush (d + 1 + 1) (isProperMap_homotopySlice hH' 1) c
  have hc' : locallyFiniteBoundary (d + 1) c' ∈
      locallyFiniteChainsIn ((𝓡∂ (d + 1 + 1)).boundary W) (d + 1) := by
    rw [locallyFiniteBoundary_push]
    refine locallyFinitePush_mem _ ?_ hc
    rintro _ ⟨p, hp, rfl⟩
    refine hjr.le ⟨p.2, ?_⟩
    refine (hκ0 _).symm.trans (Eq.trans ?_ (hHκ 1 p).symm)
    rw [Icc.coe_one, collapseProfile_one_of_le (le_of_lt hp)]
  have hoff (x : W) (hx : x ∉ V) : ∃ z, IsLocalCycleAt o z x ∧ HomologousAt c' z x := by
    obtain ⟨z, hz, h⟩ := hcV x hx
    refine ⟨z, hz, ?_⟩
    have h1 := locallyFiniteBoundary_prism (d + 1) hH' c
    rw [locallyFinitePush_eq_self (isProperMap_homotopySlice hH' 0) fun w => ?_,
      eq_sub_iff_add_eq', ← add_assoc] at h1
    · change HomologousAt (locallyFinitePush (d + 1 + 1) (isProperMap_homotopySlice hH' 1) c) z x
      rw [← h1]
      refine h.add_boundary_add _ (extendChainMap_mem _ (S := V) (fun z hz =>
        prismOperator_mem_singularChainsIn H _ ?_ hz) hc)
      rintro _ ⟨p, hp, rfl⟩ τ h'
      refine hx (h' ▸ ⟨_, ?_, (hHκ τ p).symm⟩)
      have h0 := halfLineCoord_nonneg p.1
      have hp1 : halfLineCoord p.1 < 1 := hp
      change halfLineCoord (halfLineMk _) < 1
      rw [halfLineCoord_mk, collapseProfile, max_eq_left ((min_le_left _ _).trans (by linarith)),
        mul_zero, add_zero]
      exact max_lt ((mul_le_of_le_one_left h0 (by linarith [τ.2.1])).trans_lt hp1) one_pos
    · exact congrFun ((collarTwist_congr hi fun t _ => collapseProfile_zero t).trans
        (collarTwist_id hi)) w
  refine ⟨c', hc', fun x hx => ?_⟩
  rw [Pi.one_apply]
  by_cases hxV : x ∈ V
  · obtain ⟨⟨r, q⟩, hr, rfl⟩ := hxV
    have hr0 : 0 < halfLineCoord r := (halfLineCoord_nonneg r).lt_of_ne' fun h => by
      refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hx (hjr.le ⟨q, ?_⟩)
      rw [← hκ0, ← h, halfLineMk_coord]
    let B : Set W := (fun r => κ (halfLineMk r, q)) '' Icc (halfLineCoord r) 1
    have hf : Continuous fun r => κ (halfLineMk r, q) :=
      hκo.continuous.comp (continuous_halfLineMk.prodMk continuous_const)
    have hB : IsCompact B := isCompact_Icc.image hf
    have hBi (x : W) (hx : x ∈ B) : (𝓡∂ (d + 1 + 1)).IsInteriorPoint x := by
      obtain ⟨s, hs, rfl⟩ := hx
      exact isInteriorPoint_collar hκ (hr0.trans_le hs.1) q
    have h1 : κ (halfLineMk 1, q) ∈ B := ⟨1, ⟨le_of_lt hr, le_rfl⟩, rfl⟩
    have hrB : κ (r, q) ∈ B :=
      ⟨_, ⟨le_rfl, le_of_lt hr⟩, congrArg (fun r => κ (r, q)) (halfLineMk_coord r)⟩
    obtain ⟨z, hz, h⟩ := hoff (κ (halfLineMk 1, q)) fun ⟨p, hp, h⟩ => by
      rw [hi h] at hp
      exact hp.ne (halfLineCoord_mk_of_nonneg zero_le_one)
    have hpart (s) (hs : SimplexMeets s B) : partOver c' hB s = c'.1 s := partOver_apply c' hB hs
    refine ⟨partOver c' hB, ?_, _, fun s hs => hpart s (hs.mono (singleton_subset_iff.2 hrB)), ?_⟩
    · refine (hz.of_homologousRel (h.homologousRel h1 hpart).symm).of_isPreconnected_compl
        finrank_euclideanSpace_fin (isPreconnected_Icc.image _ hf.continuousOn) hBi
        ((mem_singularChainsIn_iff _).2 fun s hs t ht => ?_) h1 hrB
      have h' : succBoundary W (d + 1) (partOver c' hB) s ≠ 0 := Finsupp.mem_support_iff.1 hs
      rw [← locallyFiniteBoundary_apply_eq hpart ⟨t, ht⟩] at h'
      exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hBi _ ht) (hc' s h' t)
    · rw [one_smul]
      exact .refl _ _
  · obtain ⟨z, hz, h⟩ := hoff x hxV
    exact ⟨z, hz, (one_smul ℤ z).symm ▸ h⟩

end Manifold
