/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.FundamentalChainSplit
import Canon.Lemmas.Manifold.LocallyFiniteSum
import Canon.Lemmas.SkeinCount.ChainBrane
import Canon.Lemmas.SkeinCount.RadialChain.OneSide
import Canon.Lemmas.SkeinCount.RadialChain.RayForm
import Canon.Lemmas.SkeinCount.RadialChain.RayHomotopy
import Canon.Lemmas.SkeinCount.RadialChain.Side

/-!
# The singular chain of a four-chain

A `SkeinCount.FourChain` is a map of an oriented manifold whose boundary is two copies of the
Lagrangian `L`.  It presents a singular chain with boundary `2L` that near `L` is the chain of the
rays along `±Jv`.

## Main results

* `SkeinsOnBranes.CotangentTube.exists_isRayChain_add`: the chains on one side of a Lagrangian.
* `SkeinCount.FourChain.exists_isRadialChain`: the singular chain.
-/

open AlgebraicTopology Filter Function Manifold Set SkeinsOnBranes Topology
open scoped ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  [T2Space X] [SigmaCompactSpace X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : SymplecticForm 𝓘(ℝ, E) X}

/-- **One side of a radial chain**: a chain on one side of the Lagrangian whose boundary is the
Lagrangian, up to a chain off it, is the chain of short rays, up to a chain off the Lagrangian and a
boundary. -/
theorem CotangentTube.exists_isRayChain_add {i : C(M, X)} (T : CotangentTube σ IM i)
    (hi : IsClosedEmbedding i) {v : ∀ m : M, TangentSpace IM m}
    (hv : ContMDiff IM IM.tangent ∞ fun m => (⟨m, v m⟩ : TangentBundle IM M)) (hv0 : ∀ m, v m ≠ 0)
    {α : ∀ m : M, TangentSpace IM m →L[ℝ] ℝ} (hα : ∀ m, 0 < α m (v m)) {δ : M → ℝ}
    (hδ : ∀ m, 0 < δ m)
    (hδT : ∀ m (t : ℝ), |t| ≤ δ m → (⟨m, t • α m⟩ : CotangentBundle IM M) ∈ T.domain)
    {H : C(unitInterval × M, X)} (hH : IsProperMap H)
    (hHT : ∀ t m, H (t, m) = T.toFun ⟨m, min (1 - t : ℝ) (δ m) • α m⟩)
    {l : locallyFiniteChains M 3} (hl : locallyFiniteBoundary 2 l = 0) {a : locallyFiniteChains X 4}
    (ha : a ∈ locallyFiniteChainsIn (T.toFun '' {p ∈ T.domain | 0 < p.2 (v p.1) ∨ p.2 = 0}) 4)
    (hal : locallyFiniteBoundary 3 a - locallyFinitePush 3 hi.isProperMap l ∈
      locallyFiniteChainsIn (range i)ᶜ 3) :
    ∃ d, IsRayChain T hi.isProperMap α l d ∧ ∃ t ∈ locallyFiniteChainsIn (range i)ᶜ 4,
      ∃ b, a = d + t + locallyFiniteBoundary 4 b := by
  have hs (t : unitInterval) (m : M) : 0 ≤ min (1 - t : ℝ) (δ m) ∧
      (⟨m, min (1 - t : ℝ) (δ m) • α m⟩ : CotangentBundle IM M) ∈ T.domain := by
    have h0 : 0 ≤ min (1 - t : ℝ) (δ m) := le_min (sub_nonneg.2 t.2.2) (hδ m).le
    exact ⟨h0, hδT m _ ((abs_of_nonneg h0).trans_le (min_le_right _ _))⟩
  let d := locallyFinitePrism 3 hH l
  -- the boundary of the chain of the rays
  have hd0 : locallyFinitePush 3 (isProperMap_homotopySlice hH 0) l ∈
      locallyFiniteChainsIn (range i)ᶜ 3 := by
    refine locallyFinitePush_mem _ (S := univ) (fun m _ => ?_) fun _ _ _ => mem_univ _
    rintro ⟨m', hm'⟩
    obtain ⟨rfl, h1⟩ := Bundle.TotalSpace.mk.inj (T.injOn (hs 0 m).2 (T.zero_mem_domain m')
      ((hHT 0 m).symm.trans (hm'.symm.trans (T.apply_zero m').symm)))
    rcases smul_eq_zero.1 (eq_of_heq h1) with h | h
    · exact (lt_min (by simp) (hδ m)).ne' h
    · exact (hα m).ne' (by rw [h]; rfl)
  have hd : locallyFiniteBoundary 3 d = locallyFinitePush 3 hi.isProperMap l -
      locallyFinitePush 3 (isProperMap_homotopySlice hH 0) l := by
    have h1 {f : C(M, X)} (hf : IsProperMap f) (hfi : f = i) :
        locallyFinitePush 3 hf l = locallyFinitePush 3 hi.isProperMap l := by
      subst hfi
      rfl
    have h2 := locallyFiniteBoundary_prism 2 hH l
    rw [hl, map_zero, add_zero, h1 _ (ContinuousMap.ext fun m => ?_)] at h2
    · exact h2
    · refine (hHT 1 m).trans (Eq.trans ?_ (T.apply_zero m))
      have h3 : min (1 - (1 : unitInterval) : ℝ) (δ m) = 0 := by simp [(hδ m).le]
      rw [h3, zero_smul]
  have hdT : d ∈ locallyFiniteChainsIn (T.toFun '' (T.domain ∩ rays α)) 4 :=
    locallyFinitePrism_mem hH (S := univ) (fun t m _ => (hHT t m).symm ▸ mem_image_of_mem _
      ⟨(hs t m).2, SameRay.sameRay_nonneg_smul_right _ (hs t m).1⟩) fun _ _ _ => mem_univ _
  have hdv : d ∈ locallyFiniteChainsIn
      (T.toFun '' {p ∈ T.domain | 0 < p.2 (v p.1) ∨ p.2 = 0}) 4 :=
    locallyFinitePrism_mem hH (S := univ) (fun t m _ => (hHT t m).symm ▸ mem_image_of_mem _
      ⟨(hs t m).2, by
        rcases (hs t m).1.eq_or_lt with h | h
        · exact .inr (by rw [← h, zero_smul])
        · exact .inl (mul_pos h (hα m))⟩) fun _ _ _ => mem_univ _
  obtain ⟨t, ht, b, hb⟩ := T.exists_eq_add_boundary_of_pos hi hv hv0 (sub_mem ha hdv) (by
    rw [map_sub, hd, sub_sub_eq_add_sub, add_sub_right_comm]
    exact add_mem hal hd0)
  refine ⟨d, ⟨hdT, fun s hs t => .inl ?_⟩, t, ht, b, ?_⟩
  · rw [hd, sub_sub_cancel_left] at hs
    exact neg_mem hd0 s hs t
  · rw [add_assoc, ← hb, add_sub_cancel]

end SkeinsOnBranes

namespace SkeinCount.FourChain

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : C(M, X)}
  {o : Manifold.Orientation (𝓡 3) M} {v : ∀ m : M, TangentSpace (𝓡 3) m} (C : FourChain J i o v)

/-- If the sum of chains in disjoint sets lies in a set, then so do the chains. -/
private theorem mem_of_add_mem {Y : Type} [TopologicalSpace Y] {k : ℕ} {V₁ V₂ S : Set Y}
    (hV : Disjoint V₁ V₂) {e₁ e₂ : locallyFiniteChains Y k} (h₁ : e₁ ∈ locallyFiniteChainsIn V₁ k)
    (h₂ : e₂ ∈ locallyFiniteChainsIn V₂ k) (h : e₁ + e₂ ∈ locallyFiniteChainsIn S k) :
    e₁ ∈ locallyFiniteChainsIn S k := fun s hs t => h s (fun h0 =>
  disjoint_left.1 hV (h₁ s hs t) (h₂ s (fun h => hs (by
    have h0' : e₁.1 s + e₂.1 s = 0 := h0
    rwa [h, add_zero] at h0')) t)) t

/-- Near its boundary the four-chain lies on one side of the Lagrangian. -/
private theorem eventually_mem_side (hJ : σ.IsTamed J) (h : σ.IsLagrangianEmbedding (𝓡 3) i)
    (T : CotangentTube σ (𝓡 3) i) {u : ∀ m : M, TangentSpace (𝓡 3) m}
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun m => (⟨m, u m⟩ : TangentBundle (𝓡 3) M)) {b : M ⊕ M}
    {m : M} (hbm : Sum.elim id id b = m) (hb : u m = sheetSign b • v m) :
    ∀ᶠ w in 𝓝 (C.edge b),
      C.toFun w ∈ T.toFun '' {p ∈ T.domain | 0 < p.2 (u p.1) ∨ p.2 = 0} := by
  subst hbm
  obtain ⟨ν, hν, hd⟩ := C.exists_ray b
  refine T.eventually_mem_image h hu C.contMDiff.contMDiffAt (C.apply_edge b) (.of_forall
    fun w hw => ?_) hν ?_
  · obtain ⟨b', rfl⟩ := C.isBoundary.2.2.1.ge hw
    exact ⟨_, (C.apply_edge b').symm⟩
  · let B := ConifoldTransition.pullbackBilinear (.id ℝ E) (σ.toFun (i (Sum.elim id id b)))
    have hB (a c : E) : B a c = σ.toFun (i (Sum.elim id id b)) ![a, c] :=
      ConifoldTransition.pullbackBilinear_apply (.id ℝ E) _ _ _
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] E := mfderiv (𝓡 3) 𝓘(ℝ, E) i (Sum.elim id id b)
    let w : E := D (v (Sum.elim id id b))
    have hw : w ≠ 0 := fun h0 => C.field_ne_zero (Sum.elim id id b)
      (h.1.injective_mfderiv _ (h0.trans (map_zero D).symm))
    let Jw : E := J (i (Sum.elim id id b)) w
    have h1 : 0 < B w Jw := (hJ _ w hw).trans_eq (hB _ _).symm
    have h2 : D (u (Sum.elim id id b)) = sheetSign b • w :=
      (congrArg D hb).trans (map_smul D _ _)
    have h3 : (show E from mfderiv (𝓡∂ 4) 𝓘(ℝ, E) C.toFun (C.edge b) ν) =
        -(sheetSign b • Jw) := by
      rcases b with b | b
      · exact hd.trans (congrArg Neg.neg (one_smul ℝ Jw).symm)
      · exact hd.trans ((neg_neg Jw).symm.trans (congrArg Neg.neg (neg_one_smul ℝ Jw).symm))
    refine (hB _ _).symm.trans_lt ((congrArg₂ (fun a c => B a c) h2 h3).trans_lt ?_)
    rw [map_smul, map_neg, _root_.smul_apply, map_smul, smul_smul]
    rcases b with b | b <;> simpa [sheetSign] using h1

variable [T2Space X] [SigmaCompactSpace X]

/-- **A four-chain presents a singular chain** with boundary `2L` that looks near the Lagrangian `L`
like the rays along `±Jv`, in every neighbourhood of `L` that is identified with one of the zero
section of `T*L`. -/
theorem exists_isRadialChain (hJ : σ.IsTamed J) (hi : IsClosedEmbedding i)
    (h : σ.IsLagrangianEmbedding (𝓡 3) i) (T : CotangentTube σ (𝓡 3) i) :
    ∃ c, IsRadialChain T hi.isProperMap o (rayForm σ J i v) c ∧ C.Presents hi.isProperMap c := by
  have : T2Space M := hi.isEmbedding.t2Space
  have : SigmaCompactSpace M := hi.sigmaCompactSpace
  have hF : IsProperMap C.chainMap := C.isProperMap
  have : SigmaCompactSpace C.carrier := ⟨⟨fun n => C.chainMap ⁻¹' compactCovering X n,
    fun n => hF.isCompact_preimage (isCompact_compactCovering X n), by
      rw [← preimage_iUnion, iUnion_compactCovering, preimage_univ]⟩⟩
  have : LocallyCompactSpace C.carrier := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 4)
  have hv := C.contMDiff_field
  have hα := contMDiff_rayForm (σ := σ) C.isAlmostComplexStructure h.1.contMDiff hv
  obtain ⟨δ, H, -, hδ, hδT, hH, hHT⟩ := T.exists_rayHomotopy hi hα
  obtain ⟨l, hl⟩ := Manifold.exists_isFundamentalChain (k := 2) (by simp) o
  have hl0 : locallyFiniteBoundary 2 l = 0 := hl.boundary_eq_zero
  -- the boundary of the four-chain
  let j : C(M ⊕ M, C.carrier) := ⟨C.edge, (C.contMDiff_edge hJ h).continuous⟩
  have hj : IsProperMap j := IsClosedEmbedding.isProperMap
    ⟨C.isBoundary.2.1, C.isBoundary.2.2.1 ▸ ModelWithCorners.isClosed_boundary (n := ∞) (by simp)⟩
  let l₁ := locallyFinitePush 3 (isProperMap_sumInl M M) l
  let l₂ := locallyFinitePush 3 (isProperMap_sumInr M M) l
  have hli {f : C(M, M ⊕ M)} (hf : IsProperMap f) (hfi : ∀ m, Sum.elim id id (f m) = m) :
      locallyFinitePush 3 hF (locallyFinitePush 3 hj (locallyFinitePush 3 hf l)) =
        locallyFinitePush 3 hi.isProperMap l := by
    rw [← locallyFinitePush_comp 3 hj hF (hF.comp hj) rfl,
      ← locallyFinitePush_comp 3 hf (hF.comp hj) hi.isProperMap]
    exact ContinuousMap.ext fun m => (congrArg i (hfi m).symm).trans (C.apply_edge (f m)).symm
  -- neighbourhoods of its parts on the sides of the Lagrangian
  let u : ∀ m : M, TangentSpace (𝓡 3) m := fun m => -v m
  have hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun m => (⟨m, u m⟩ : TangentBundle (𝓡 3) M) :=
    hv.neg_section
  let S (u : ∀ m : M, TangentSpace (𝓡 3) m) : Set X :=
    T.toFun '' {p ∈ T.domain | 0 < p.2 (u p.1) ∨ p.2 = 0}
  obtain ⟨V₁, V₂, hV₁, hV₂, hV, hlV₁, hlV₂, hSV₁, hSV₂⟩ : ∃ V₁ V₂ : Set C.carrier, IsOpen V₁ ∧
      IsOpen V₂ ∧ Disjoint V₁ V₂ ∧ (∀ m, j (.inl m) ∈ V₁) ∧ (∀ m, j (.inr m) ∈ V₂) ∧
      MapsTo C.chainMap V₁ (S v) ∧ MapsTo C.chainMap V₂ (S u) := by
    obtain ⟨O₁, O₂, hO₁, hO₂, h₁, h₂, hO⟩ := normal_separation
      (hj.comp (isProperMap_sumInl M M)).isClosedMap.isClosed_range
      (hj.comp (isProperMap_sumInr M M)).isClosedMap.isClosed_range
      (disjoint_left.2 fun _ ⟨_, hm⟩ ⟨_, hm'⟩ =>
        Sum.inl_ne_inr (C.isBoundary.2.1.injective (hm.trans hm'.symm)))
    refine ⟨interior (C.toFun ⁻¹' S v) ∩ O₁, interior (C.toFun ⁻¹' S u) ∩ O₂,
      isOpen_interior.inter hO₁, isOpen_interior.inter hO₂,
      hO.mono inter_subset_right inter_subset_right,
      fun m => ⟨mem_interior_iff_mem_nhds.2 ?_, h₁ (mem_range_self m)⟩,
      fun m => ⟨mem_interior_iff_mem_nhds.2 ?_, h₂ (mem_range_self m)⟩,
      fun w hw => (interior_subset hw.1 : w ∈ C.toFun ⁻¹' S v),
      fun w hw => (interior_subset hw.1 : w ∈ C.toFun ⁻¹' S u)⟩
    · exact C.eventually_mem_side hJ h T hv rfl (one_smul ℝ _).symm
    · exact C.eventually_mem_side hJ h T hu rfl (neg_one_smul ℝ _).symm
  -- the parts of a fundamental chain near the boundary
  let _ : ChartedSpace (EuclideanHalfSpace (2 + 1 + 1)) C.carrier := C.chartedSpace
  have _ : IsManifold (𝓡∂ (2 + 1 + 1)) ∞ C.carrier := C.isManifold
  obtain ⟨c₁, hc₁, c₂, hc₂, hc, hcl⟩ := exists_isFundamentalChain_add (d := 2) (j := j)
    (C.contMDiff_edge hJ h) C.isBoundary hj (.const _ 1) (y := l₁ + l₂)
    (hl.sum (by simp) (Manifold.Orientation.preserves_inl o o)
      (Manifold.Orientation.preserves_inr o o) hl) (hV₁.union hV₂) (by
        rintro _ ⟨m | m, rfl⟩
        · exact .inl (hlV₁ m)
        · exact .inr (hlV₂ m))
  obtain ⟨a₁, a₂, rfl, ha₁, ha₂⟩ := exists_eq_add_of_locallyFiniteChain c₁
    fun s => range (SingularSimplex.toMap s) ⊆ V₁
  replace ha₁ : a₁ ∈ locallyFiniteChainsIn V₁ 4 := fun s hs t => (ha₁ s hs).2 (mem_range_self t)
  replace ha₂ : a₂ ∈ locallyFiniteChainsIn V₂ 4 := fun s hs t =>
    ((isPreconnected_range (SingularSimplex.toMap s).continuous).subset_or_subset hV₁ hV₂ hV
      (range_subset_iff.2 (hc₁ s (ha₂ s hs).1))).resolve_left (ha₂ s hs).2 (mem_range_self t)
  have hb : (locallyFiniteBoundary 3 a₁ - locallyFinitePush 3 hj l₁) +
      (locallyFiniteBoundary 3 a₂ - locallyFinitePush 3 hj l₂) ∈
        locallyFiniteChainsIn (range j)ᶜ 3 := by
    have h1 := hcl
    rw [map_add, map_add, map_add] at h1
    rw [sub_add_sub_comm, ← h1, sub_add_cancel_left]
    exact neg_mem (locallyFiniteBoundary_mem hc₂)
  have hl₁ : locallyFiniteBoundary 3 a₁ - locallyFinitePush 3 hj l₁ ∈
      locallyFiniteChainsIn V₁ 3 :=
    sub_mem (locallyFiniteBoundary_mem ha₁) (locallyFinitePush_mem hj (S := range Sum.inl)
      (by rintro _ ⟨m, rfl⟩; exact hlV₁ m) (locallyFinitePush_mem _ (S := univ)
        (fun m _ => mem_range_self m) fun _ _ _ => mem_univ _))
  have hl₂ : locallyFiniteBoundary 3 a₂ - locallyFinitePush 3 hj l₂ ∈
      locallyFiniteChainsIn V₂ 3 :=
    sub_mem (locallyFiniteBoundary_mem ha₂) (locallyFinitePush_mem hj (S := range Sum.inr)
      (by rintro _ ⟨m, rfl⟩; exact hlV₂ m) (locallyFinitePush_mem _ (S := univ)
        (fun m _ => mem_range_self m) fun _ _ _ => mem_univ _))
  have hFr : MapsTo C.chainMap (range j)ᶜ (range i)ᶜ := fun w hw h' => hw (C.mem_range w h')
  -- the chains of the rays
  obtain ⟨d₁, hd₁, t₁, ht₁, b₁, hb₁⟩ : ∃ d, IsRayChain T hi.isProperMap (rayForm σ J i v) l d ∧
      ∃ t ∈ locallyFiniteChainsIn (range i)ᶜ 4, ∃ b,
        locallyFinitePush 4 hF a₁ = d + t + locallyFiniteBoundary 4 b := by
    refine T.exists_isRayChain_add hi hv C.field_ne_zero
      (fun m => rayForm_pos hJ h (C.field_ne_zero m)) (fun m => (hδ m).1) hδT
      (H := H.comp ((ContinuousMap.id _).prodMap .sumInl))
      (hH.comp (isProperMap_id.prodMap (isProperMap_sumInl M M))) (fun t m => ?_) hl0
      (locallyFinitePush_mem hF hSV₁ ha₁) ?_
    · exact (hHT t (.inl m)).trans
        (congrArg (fun r : ℝ => T.toFun ⟨m, r • rayForm σ J i v m⟩) (one_mul _))
    · rw [locallyFiniteBoundary_push, ← hli (isProperMap_sumInl M M) fun _ => rfl, ← map_sub]
      exact locallyFinitePush_mem hF hFr (mem_of_add_mem hV hl₁ hl₂ hb)
  obtain ⟨d₂, hd₂, t₂, ht₂, b₂, hb₂⟩ : ∃ d,
      IsRayChain T hi.isProperMap (fun m => -rayForm σ J i v m) l d ∧
      ∃ t ∈ locallyFiniteChainsIn (range i)ᶜ 4, ∃ b,
        locallyFinitePush 4 hF a₂ = d + t + locallyFiniteBoundary 4 b := by
    refine T.exists_isRayChain_add hi hu (fun m => neg_ne_zero.2 (C.field_ne_zero m))
      (fun m => ?_) (fun m => (hδ m).1) (fun m t ht => ?_)
      (H := H.comp ((ContinuousMap.id _).prodMap .sumInr))
      (hH.comp (isProperMap_id.prodMap (isProperMap_sumInr M M))) (fun t m => ?_) hl0
      (locallyFinitePush_mem hF hSV₂ ha₂) ?_
    · exact (rayForm_pos hJ h (C.field_ne_zero m)).trans_eq
        ((neg_neg _).symm.trans (congrArg Neg.neg (map_neg (rayForm σ J i v m) (v m)).symm))
    · rw [smul_neg, ← neg_smul]
      exact hδT m (-t) (by rwa [abs_neg])
    · have h1 (r : ℝ) (β : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) : (-1 * r) • β = r • -β :=
        ContinuousLinearMap.ext fun x => show -1 * r * β x = r * -β x by ring
      exact (hHT t (.inr m)).trans (congrArg (fun β : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ =>
        T.toFun ⟨m, β⟩) (h1 _ _))
    · rw [locallyFiniteBoundary_push, ← hli (isProperMap_sumInr M M) fun _ => rfl, ← map_sub]
      exact locallyFinitePush_mem hF hFr (mem_of_add_mem hV.symm hl₂ hl₁
        (by rwa [add_comm]))
  have hc' : d₁ + d₂ + (t₁ + t₂ + locallyFinitePush 4 hF c₂) =
      locallyFinitePush 4 hF (a₁ + a₂ + c₂) + locallyFiniteBoundary 4 (-(b₁ + b₂)) := by
    rw [map_add, map_add, hb₁, hb₂, map_neg, map_add]
    abel
  refine ⟨d₁ + d₂ + (t₁ + t₂ + locallyFinitePush 4 hF c₂), ⟨l, d₁, d₂, _, hl, hd₁, hd₂,
    add_mem (add_mem ht₁ ht₂) (locallyFinitePush_mem hF hFr hc₂), rfl, ?_⟩, a₁ + a₂ + c₂,
    -(b₁ + b₂), 0, hc, by rw [map_zero, add_zero, hc']⟩
  rw [hc', map_add, locallyFiniteBoundary_boundary, add_zero, locallyFiniteBoundary_push, hcl,
    map_add, map_add, hli _ fun _ => rfl, hli _ fun _ => rfl, two_smul]

end SkeinCount.FourChain
