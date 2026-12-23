import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Complement
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Compact
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.CouponShrink
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The complement of a graph with squares is connected

In a three-manifold without boundary a connected open set stays connected when curves are removed,
and when finitely many disjoint embedded convex pieces inside it are: shrunk about their centres
these miss any given path that misses the centres. So in the three-sphere the
complement of a ribbon graph of space together with finitely many curves is connected.

## Main results

* `Canon.isPreconnected_diff_of_subset_curveImages`, `Canon.isPreconnected_diff_pieces`,
  `Canon.isPreconnected_compl_pieces`
* `Canon.EmbeddedRibbonGraph.isPreconnected_compl_image_toSphereThree`
-/

noncomputable section

open Set Filter Function Module Metric Topology
open scoped Manifold ContDiff

namespace Canon

section Curves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {ι : Type*} [Countable ι] {γ : ι → ℝ → M} {s : ι → Set ℝ} {K U : Set M}

/-- A connected open set stays connected without a closed set covered by countably many curves,
in dimension at least three. -/
theorem isPreconnected_diff_of_subset_curveImages (hE : 2 < finrank ℝ E) (hU : IsOpen U)
    (hUc : IsPreconnected U) (hγ : ∀ i, ∀ t ∈ s i, ContMDiffAt 𝓘(ℝ, ℝ) I 1 (γ i) t)
    (hKc : IsClosed K) (hK : K ⊆ ⋃ i, γ i '' s i) : IsPreconnected (U \ K) := by
  have : PreconnectedSpace U := Subtype.preconnectedSpace hUc
  set K' : Set U := Subtype.val ⁻¹' K
  have hint : interior K' = ∅ := by
    rw [← hU.isOpenMap_subtype_val.preimage_interior_eq_interior_preimage continuous_subtype_val K,
      interior_eq_empty_of_subset_curves (by omega) hγ hK, preimage_empty]
  have hc : IsPreconnected K'ᶜ := by
    refine isPreconnected_compl_of_locally (hKc.preimage continuous_subtype_val) hint ?_
    rintro ⟨x, hxU⟩ -
    set φ := extChartAt I x
    have hT : φ.target ∩ φ.symm ⁻¹' U ∈ 𝓝 (φ x) :=
      Filter.inter_mem ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target (I := I) x))
        ((continuousAt_extChartAt_symm x).preimage_mem_nhds
          (hU.mem_nhds (by rwa [extChartAt_to_inv x])))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hT
    refine ⟨Subtype.val ⁻¹' (φ.symm '' ball (φ x) r), ?_, ?_⟩
    · refine continuous_subtype_val.continuousAt.preimage_mem_nhds ?_
      rw [φ.symm_image_eq_source_inter_preimage (fun y hy => (hball hy).1)]
      exact Filter.inter_mem (extChartAt_source_mem_nhds x)
        ((continuousAt_extChartAt x).preimage_mem_nhds (ball_mem_nhds _ hr))
    rw [← IsInducing.subtypeVal.isPreconnected_image, ← preimage_sdiff, Subtype.image_preimage_coe]
    have himage : U ∩ (φ.symm '' ball (φ x) r \ K) =
        φ.symm '' (ball (φ x) r \ φ.symm ⁻¹' K) := by
      ext y
      constructor
      · rintro ⟨-, ⟨z, hz, rfl⟩, hy⟩
        exact ⟨z, ⟨hz, hy⟩, rfl⟩
      · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
        exact ⟨(hball hz).2, ⟨z, hz, rfl⟩, hz'⟩
    rw [himage]
    refine ((Convex.isPreconnected_diff_curves hE (convex_ball _ r) isOpen_ball
      (δ := fun i => φ ∘ γ i) (s := fun i => s i ∩ γ i ⁻¹' φ.source) (fun i t ht =>
        contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt' (by simpa [φ] using ht.2)).comp t
          (hγ i t ht.1))) ?_)).image _
      ((continuousOn_extChartAt_symm x).mono fun z hz => (hball hz.1).1)
    rintro z ⟨hz, hzb⟩
    obtain ⟨i, t, ht, he⟩ := mem_iUnion.1 (hK hz)
    refine mem_iUnion.2 ⟨i, t, ⟨ht, show γ i t ∈ φ.source from he ▸ φ.map_target (hball hzb).1⟩, ?_⟩
    show φ (γ i t) = z
    rw [he, φ.right_inv (hball hzb).1]
  have h := hc.image _ continuous_subtype_val.continuousOn
  rwa [← preimage_compl, Subtype.image_preimage_coe] at h

end Curves

section Pieces

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [BoundarylessManifold (𝓡 3) M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ι : Type*} [Finite ι] {f : ι → F → M} (hf : ∀ i, ContMDiff 𝓘(ℝ, F) (𝓡 3) ∞ (f i))
  {K : ι → Set F} (hK : ∀ i, IsCompact (K i)) (hconv : ∀ i, Convex ℝ (K i)) {c : ι → F}
  (hc : ∀ i, c i ∈ interior (K i))
  (himm : ∀ i, ∀ p ∈ K i, Injective (mfderiv 𝓘(ℝ, F) (𝓡 3) (f i) p))
  (hinj : InjOn (fun p : ι × F => f p.1 p.2) {p | p.2 ∈ K p.1})

include hf hK hconv hc himm hinj in
/-- A connected open set of a three-manifold without boundary stays connected without finitely
many disjoint embedded compact convex pieces inside it with interior points, of a space of
dimension at most two. -/
theorem isPreconnected_diff_pieces {U : Set M} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hfU : ∀ i, f i '' K i ⊆ U) : IsPreconnected (U \ ⋃ i, f i '' K i) := by
  refine isPreconnected_of_forall_pair fun a ha b hb => ?_
  set Z : Set M := range fun i => f i (c i)
  have hZ : ∀ x : M, x ∉ ⋃ i, f i '' K i → x ∉ Z := by
    rintro x hx ⟨i, rfl⟩
    exact hx (mem_iUnion.2 ⟨i, c i, interior_subset (hc i), rfl⟩)
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have hpath : IsPathConnected (U \ Z) :=
    ((hU.sdiff (finite_range _).isClosed).isConnected_iff_isPathConnected).1
      ⟨⟨a, ha.1, hZ a ha.2⟩, isPreconnected_diff_of_subset_curveImages (I := 𝓡 3)
        (γ := fun i (_ : ℝ) => f i (c i)) (s := fun _ => {0}) (by simp) hU hUc
        (fun _ _ _ => contMDiffAt_const) (finite_range _).isClosed
        (by rintro _ ⟨i, rfl⟩; exact mem_iUnion.2 ⟨i, 0, rfl, rfl⟩)⟩
  obtain ⟨P, hP⟩ := hpath.joinedIn a ⟨ha.1, hZ a ha.2⟩ b ⟨hb.1, hZ b hb.2⟩
  have hPc : IsClosed (range P) := (isCompact_range P.continuous).isClosed
  have hev : ∀ᶠ μ in 𝓝 (0 : ℝ), ∀ i, ∀ p ∈ K i, f i (c i + μ • (p - c i)) ∉ range P :=
    eventually_all.2 fun i => (hK i).eventually_forall_of_forall_eventually fun p _ => by
      have hcont : Continuous fun x : ℝ × F => f i (c i + x.1 • (x.2 - c i)) :=
        (hf i).continuous.comp (by fun_prop)
      refine hcont.continuousAt.eventually_mem (hPc.isOpen_compl.mem_nhds ?_)
      rintro ⟨t, ht⟩
      exact (hP t).2 ⟨i, by simpa using ht.symm⟩
  obtain ⟨μ, hμ, hμ0, hμ1⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (Ioc_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
  have hV : IsOpen (U \ {a, b}) := hU.sdiff (toFinite _).isClosed
  obtain ⟨h, hh, hs⟩ := Skein.exists_shrink_pieces hf hK hconv hc himm hinj hV
    (fun i x hx => ⟨hfU i hx, by
      rintro (rfl | rfl)
      exacts [ha.2 (mem_iUnion.2 ⟨i, hx⟩), hb.2 (mem_iUnion.2 ⟨i, hx⟩)]⟩) hμ0 hμ1
  obtain ⟨g, hg, hgl, hgr⟩ := hh.exists_inverse
  refine ⟨g '' range P, ?_, ⟨a, ⟨0, P.source⟩, hg.apply_of_notMem (by simp)⟩,
    ⟨b, ⟨1, P.target⟩, hg.apply_of_notMem (by simp)⟩,
    (isPreconnected_range P.continuous).image _ hg.contMDiff.continuous.continuousOn⟩
  rintro _ ⟨y, ⟨t, rfl⟩, rfl⟩
  refine ⟨(hg.mono sdiff_subset).mapsTo (hP t).1, fun hmem => ?_⟩
  obtain ⟨i, p, hp, e⟩ := mem_iUnion.1 hmem
  exact hμ i p hp (by rw [← hs i p hp, e, hgr]; exact mem_range_self t)

include hf hK hconv hc himm hinj in
/-- Finitely many disjoint embedded compact convex pieces with interior points, of a space of
dimension at most two, do not disconnect a connected three-manifold without boundary. -/
theorem isPreconnected_compl_pieces [PreconnectedSpace M] :
    IsPreconnected (⋃ i, f i '' K i)ᶜ := by
  rw [compl_eq_univ_sdiff]
  exact isPreconnected_diff_pieces hf hK hconv hc himm hinj isOpen_univ isPreconnected_univ
    fun _ => subset_univ _

end Pieces

/-- The complement in the three-sphere of a ribbon graph of space and a compact set covered by
countably many curves is connected. -/
theorem EmbeddedRibbonGraph.isPreconnected_compl_image_toSphereThree {κ : Type*}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
    (T : EmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3))) {ι : Type*} [Countable ι]
    {k : ι → ℝ → EuclideanSpace ℝ (Fin 3)} (hk : ∀ j, ContDiff ℝ ∞ (k j))
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsCompact C) (hCk : C ⊆ ⋃ j, range (k j)) :
    IsPreconnected (toSphereThree '' (T.image ∪ C))ᶜ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (3 + 1))) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : ConnectedSpace SphereThree := Subtype.connectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  set Q : Set SphereThree := ⋃ c, (toSphereThree ∘ T.coupon c) '' Icc (0 : ℝ × ℝ) 1
  have hQ : IsPreconnected Qᶜ := by
    refine isPreconnected_compl_pieces (c := fun _ => ((1 / 2 : ℝ), (1 / 2 : ℝ)))
      (fun c => contMDiff_toSphereThree.comp (T.smooth_coupon c)) (fun _ => isCompact_Icc)
      (fun _ => Icc_prod_eq (0 : ℝ × ℝ) 1 ▸ (convex_Icc _ _).prod (convex_Icc _ _))
      (fun _ => ?_) (fun c p hp => ?_) fun p hp q hq e =>
        T.injOn_coupon hp hq (toSphereThree_injective e)
    · refine mem_interior_iff_mem_nhds.2 ?_
      rw [Icc_prod_eq]
      exact prod_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num))
        (Icc_mem_nhds (by norm_num) (by norm_num))
    · rw [mfderiv_comp p (contMDiff_toSphereThree.mdifferentiableAt (by simp))
        ((T.smooth_coupon c).mdifferentiableAt (by simp))]
      exact (mfderiv_toSphereThree_injective _).comp (T.immersed_coupon c p hp)
  have hQc : IsClosed Q := (isCompact_iUnion fun c => isCompact_Icc.image
    (continuous_toSphereThree.comp (T.smooth_coupon c).continuous)).isClosed
  set S : (ι ⊕ T.Strand) ⊕ (T.Strand × Fin 2) → Set ℝ :=
    Sum.elim (Sum.elim (fun _ => univ) (fun e => interior (T.domain e))) (fun _ => univ)
  set δ : (ι ⊕ T.Strand) ⊕ (T.Strand × Fin 2) → ℝ → SphereThree :=
    fun i t => toSphereThree (Sum.elim (Sum.elim k T.curve)
      (fun e (_ : ℝ) => T.curve e.1 ((e.2 : ℕ) : ℝ)) i t)
  have hcl : IsClosed (toSphereThree '' ((⋃ e, T.curve e '' T.domain e) ∪ C)) := by
    refine (((isCompact_iUnion fun e => ?_).union hC).image continuous_toSphereThree).isClosed
    rcases e with i | i
    · show IsCompact ((fun t => (T.loop i t).proj) '' univ)
      rw [image_univ, ← Periodic.image_Icc (fun t => congrArg (fun q => q.proj)
        (T.isFramedLinkBand.periodic i t)) one_pos 0]
      exact isCompact_Icc.image (T.isFramedLinkBand.contMDiff_proj i).continuous
    · have h : ContMDiffOn 𝓘(ℝ) (𝓡 3) ∞ (fun u => (T.edge i u).proj) (Icc 0 1) :=
        (Bundle.contMDiff_proj (IB := 𝓡 3)
          (TangentSpace (𝓡 3) : EuclideanSpace ℝ (Fin 3) → Type _)).comp_contMDiffOn
          (T.smooth_edge i)
      exact isCompact_Icc.image_of_continuousOn h.continuousOn
  have hU := isPreconnected_diff_of_subset_curveImages (I := 𝓡 3) (γ := δ) (s := S) (by simp)
    hQc.isOpen_compl hQ ?_ hcl ?_
  · refine (congrArg IsPreconnected ?_).mp hU
    rw [EmbeddedRibbonGraph.image, Set.sdiff_eq, ← compl_union]
    congr 1
    simp only [Q, image_union, image_iUnion, Set.image_image, comp_apply]
    ac_rfl
  · rintro ((j | e) | e) t ht
    · exact ((contMDiff_toSphereThree.comp (hk j).contMDiff).of_le (by simp)).contMDiffAt
    · refine (contMDiff_toSphereThree.of_le (by simp)).contMDiffAt.comp t ?_
      rcases e with i | i
      · exact ((T.isFramedLinkBand.contMDiff_proj i).of_le (by simp)).contMDiffAt
      · have h : ContMDiffOn 𝓘(ℝ) (𝓡 3) ∞ (fun u => (T.edge i u).proj) (Icc 0 1) :=
          (Bundle.contMDiff_proj (IB := 𝓡 3)
            (TangentSpace (𝓡 3) : EuclideanSpace ℝ (Fin 3) → Type _)).comp_contMDiffOn
            (T.smooth_edge i)
        exact (h.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contMDiffAt
          (mem_interior_iff_mem_nhds.1 ht)
    · exact (contMDiffAt_const : ContMDiffAt 𝓘(ℝ) (𝓡 3) 1
        (fun _ : ℝ => toSphereThree (T.curve e.1 ((e.2 : ℕ) : ℝ))) t)
  · rintro _ ⟨x, hx | hx, rfl⟩
    · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hx
      by_cases hti : t ∈ interior (T.domain e)
      · exact mem_iUnion.2 ⟨.inl (.inr e), t, hti, rfl⟩
      obtain ⟨b, rfl⟩ : ∃ b : Fin 2, ((b : ℕ) : ℝ) = t := by
        rcases e with i | i
        · exact absurd (show t ∈ interior (univ : Set ℝ) by simp) hti
        · change t ∈ Icc (0 : ℝ) 1 at ht
          change t ∉ interior (Icc (0 : ℝ) 1) at hti
          rw [interior_Icc] at hti
          rcases ht.1.eq_or_lt with h | h
          · exact ⟨0, by simpa using h⟩
          · exact ⟨1, by simpa using le_antisymm (not_lt.1 fun h' => hti ⟨h, h'⟩) ht.2⟩
      exact mem_iUnion.2 ⟨.inr (e, b), 0, mem_univ _, rfl⟩
    · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 (hCk hx)
      exact mem_iUnion.2 ⟨.inl (.inl j), t, mem_univ t, rfl⟩

end Canon

end
