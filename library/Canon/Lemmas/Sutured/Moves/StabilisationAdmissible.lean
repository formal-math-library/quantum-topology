/-
A stabilisation of an admissible diagram is admissible.
-/
import Canon.Lemmas.FloerAnalysis.ISO.SingleCrossing
import Canon.Lemmas.Manifold.DiscNonseparating
import Canon.Lemmas.Manifold3.CrossingChart
import Canon.Lemmas.Sutured.GeneratorSpinc.BallChart
import Canon.Lemmas.Sutured.GeneratorSpinc.ExistsUnique
import Canon.Lemmas.Sutured.Moves.Overlap

/-!
# Stabilisations and admissibility

A periodic domain of a stabilised diagram has coefficient zero on the two new circles, which meet
once, and therefore restricts to a periodic domain of the diagram outside the ball.  So it
vanishes when that diagram is admissible.

## Main results

* `Sutured.BalancedDiagram.exists_disc_of_replacement`: the disc in the ball separates nothing.
* `Sutured.BalancedDiagram.IsStabilisation.isAdmissible`: admissibility.
-/

open scoped Manifold ContDiff Topology
open Set Filter
open Manifold3 (circleSet IsCrossingChart)

noncomputable section

namespace Sutured.BalancedDiagram

open FloerAnalysis.Isotopy

/-- A circle without one of its points is path connected. -/
theorem isPathConnected_range_sdiff_singleton {X : Type*} [TopologicalSpace X] {c : Circle → X}
    (hc : Topology.IsEmbedding c) (u : Circle) : IsPathConnected (range c \ {c u}) := by
  have himg : range c \ {c u} =
      (fun θ => c (u * Circle.exp θ)) '' Ioo 0 (2 * Real.pi) := by
    ext x
    constructor
    · rintro ⟨⟨v, rfl⟩, hv⟩
      obtain ⟨θ, hθ⟩ := Circle.exp_surjective (u⁻¹ * v)
      set θ' := toIcoMod Real.two_pi_pos 0 θ with hθ'
      have hmem : θ' ∈ Ico (0 : ℝ) (2 * Real.pi) := by
        simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 θ
      have hexp : Circle.exp θ' = u⁻¹ * v := by
        rw [hθ', ← self_sub_toIcoDiv_zsmul, Circle.periodic_exp.sub_zsmul_eq, hθ]
      refine ⟨θ', ⟨lt_of_le_of_ne hmem.1 fun h0 => hv ?_, hmem.2⟩, by simp [hexp]⟩
      rw [← h0, Circle.exp_zero] at hexp
      simp [← inv_mul_eq_one.1 hexp.symm]
    · rintro ⟨θ, hθ, rfl⟩
      refine ⟨mem_range_self _, fun h => ?_⟩
      have h1 : Circle.exp θ = 1 := mul_eq_left.1 (hc.injective h)
      obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 h1
      rcases lt_trichotomy k 0 with hk0 | rfl | hk0
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk0
        nlinarith [hθ.1, Real.two_pi_pos]
      · simp at hk
        exact hθ.1.ne' hk
      · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
        nlinarith [hθ.2, Real.two_pi_pos]
  rw [himg]
  exact ((convex_Ioo _ _).isPathConnected (nonempty_Ioo.2 Real.two_pi_pos)).image
    (hc.continuous.comp (by fun_prop))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- The part of the surface in a set that meets it in a closed disc is compact and connected, and
separates no connected open set. -/
theorem exists_disc_of_replacement (D : BalancedDiagram γ) {B : Set M}
    (hD : Nonempty (↥(range D.inclusion ∩ B) ≃ₜ Metric.closedBall (0 : ℂ) 1)) :
    Nonempty D.Surface ∧ IsCompact (D.inclusion ⁻¹' B) ∧ IsPreconnected (D.inclusion ⁻¹' B) ∧
      ∀ W : Set D.Surface, IsOpen W → IsPreconnected W → D.inclusion ⁻¹' B ⊆ W →
        IsPreconnected (W \ D.inclusion ⁻¹' B) := by
  classical
  obtain ⟨θ⟩ := hD
  have hne : Nonempty D.Surface :=
    let ⟨x, _⟩ := (θ.symm ⟨0, by simp⟩).2.1
    ⟨x⟩
  have : T2Space D.Surface := D.t2Space_surface
  set φ : ℂ → D.Surface := fun z => if h : z ∈ Metric.closedBall (0 : ℂ) 1 then
    Function.invFun D.inclusion (θ.symm ⟨z, h⟩ : M) else hne.some with hφ
  have hval : ∀ z (h : z ∈ Metric.closedBall (0 : ℂ) 1),
      D.inclusion (φ z) = (θ.symm ⟨z, h⟩ : M) := fun z h => by
    rw [hφ]
    simp only [dif_pos h]
    exact Function.invFun_eq (θ.symm ⟨z, h⟩).2.1
  have hc : ContinuousOn φ (Metric.closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict, D.isEmbedding.isInducing.continuous_iff]
    refine (continuous_subtype_val.comp θ.symm.continuous).congr fun z => ?_
    exact (hval z z.2).symm
  have hi : InjOn φ (Metric.closedBall 0 1) := fun z hz z' hz' h => by
    have := congrArg D.inclusion h
    rw [hval z hz, hval z' hz'] at this
    exact congrArg Subtype.val (θ.symm.injective (Subtype.ext this))
  have himg : φ '' Metric.closedBall 0 1 = D.inclusion ⁻¹' B := by
    ext x
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨z, hz, rfl⟩
      show D.inclusion (φ z) ∈ B
      rw [hval z hz]
      exact (θ.symm ⟨z, hz⟩).2.2
    · refine ⟨θ ⟨D.inclusion x, mem_range_self x, hx⟩, Subtype.property _,
        D.isEmbedding.injective ?_⟩
      rw [hval _ (Subtype.property _)]
      simp
  rw [← himg]
  exact ⟨hne, (isCompact_closedBall 0 1).image_of_continuousOn hc,
    (convex_closedBall 0 1).isPreconnected.image φ hc,
    fun W hWo hW hsub => Manifold.isPreconnected_sdiff_image_closedBall hWo hW hc hi hsub⟩

/-- No component of the complement of a closed set that misses the part of the surface in an
interior closed set lies in that part. -/
theorem not_component_subset (D : BalancedDiagram γ) {B : Set M} (hB : IsClosed B)
    (hBi : B ⊆ (𝓡∂ 3).interior M) {O : Set D.Surface} (hO : IsOpen O)
    (hBO : D.inclusion ⁻¹' B ⊆ O) {x : D.Surface} (hx : x ∈ O) :
    ∃ y ∈ connectedComponentIn O x, D.inclusion y ∉ B := by
  by_contra hcon
  push Not at hcon
  have : T2Space D.Surface := D.t2Space_surface
  have : SecondCountableTopology D.Surface := D.secondCountableTopology_surface
  have : LocallyCompactSpace D.Surface := ChartedSpace.locallyCompactSpace ℂ D.Surface
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  set C := connectedComponentIn O x
  have hclC : closure C ⊆ D.inclusion ⁻¹' B :=
    closure_minimal (fun y hy => hcon y hy) (hB.preimage D.isEmbedding.continuous)
  have hclopen : IsClopen C :=
    ⟨closure_subset_iff_isClosed.1 (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hx)) (hclC.trans hBO)), hO.connectedComponentIn⟩
  obtain ⟨F, hF⟩ := exists_cutFamily_of_circles D.lower_isSmoothEmbedding
    D.lower_pairwise_disjoint
  have hFu : F.union = circleSet D.lower := by
    simp only [CutFamily.union, circleSet, hF]
  obtain ⟨x', hx'C, hx'⟩ :=
    F.dense_compl_union.inter_open_nonempty C hclopen.2 ⟨x, mem_connectedComponentIn hx⟩
  obtain ⟨q, hq, hqb⟩ := D.lower_reaches x' (hFu ▸ hx')
  have hsub : connectedComponentIn (circleSet D.lower)ᶜ x' ⊆ C :=
    ((isPreconnected_connectedComponentIn.subset_connectedComponent
      (mem_connectedComponentIn (hFu ▸ hx'))).trans (hclopen.connectedComponent_subset hx'C))
  exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint q).1
    (hBi (closure_minimal (image_subset_iff.2 fun y hy => hcon y (hsub hy)) hB hq)) hqb

/-- A periodic lift is continuous less the combinations at the points where the coefficients of
the cuts through them vanish. -/
theorem continuousAt_liftValue {X : Type*} [TopologicalSpace X] {ι κ : Type*} [Fintype ι]
    [Fintype κ] {F : CutFamily X ι} {G : CutFamily X κ} (n : ι → ℤ) (m : κ → ℤ) (L : C(X, ℝ))
    {x : X} (hn : ∀ i, x ∈ F.curve i → n i = 0) (hm : ∀ i, x ∈ G.curve i → m i = 0) :
    ContinuousAt (liftValue F G n m L) x :=
  L.continuous.continuousAt.sub ((F.continuousAt_combo n hn).add (G.continuousAt_combo m hm))

/-- **A stabilisation of an admissible diagram is admissible.** -/
theorem IsStabilisation.isAdmissible {D D' : BalancedDiagram γ} (hst : IsStabilisation D D')
    (hD : D.IsAdmissible) : D'.IsAdmissible := by
  classical
  obtain ⟨h, B, hB, ⟨hdisc, hout⟩, a, e, hold, hain, hein, p, hp⟩ := hst
  obtain ⟨hne, hPc, hPp, hPsep⟩ := D.exists_disc_of_replacement hdisc
  have hBc : IsClosed B := hB.isClosed
  have hBi : B ⊆ (𝓡∂ 3).interior M := fun z hz => by
    obtain ⟨Φ, c, r, -, hsub, rfl⟩ := hB.exists_flat
    obtain ⟨u, hu, rfl⟩ := hz
    exact Manifold.isInteriorPoint_of_mem_flat_source (Φ.map_target' (hsub hu))
  have hne' : Nonempty D'.Surface :=
    ⟨D'.lower (Fin.cast h.symm (a (Fin.last _))) 1⟩
  have : T2Space D'.Surface := D'.t2Space_surface
  have : SecondCountableTopology D'.Surface := D'.secondCountableTopology_surface
  have : LocallyCompactSpace D'.Surface := ChartedSpace.locallyCompactSpace ℂ D'.Surface
  have : LocallyConnectedSpace D'.Surface := ChartedSpace.locallyConnectedSpace ℂ D'.Surface
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have hV : range D.inclusion ∩ Bᶜ = range D'.inclusion ∩ Bᶜ := by
    ext q
    refine ⟨fun ⟨hq, hqB⟩ => ⟨?_, hqB⟩, fun ⟨hq, hqB⟩ => ⟨?_, hqB⟩⟩
    · exact (hout.symm.subset ⟨hq, fun h => hqB (interior_subset h)⟩).1
    · exact (hout.subset ⟨hq, fun h => hqB (interior_subset h)⟩).1
  obtain ⟨j, hjs, hjt, hjι, hjι', -, -⟩ := exists_overlap D.contMDiff D'.contMDiff D.isEmbedding
    D'.isEmbedding D.injective_mfderiv D'.injective_mfderiv hBc.isOpen_compl hV
  set la : Fin (D.size + 1) → Fin D'.size := fun k => Fin.cast h.symm (a k)
  set lb : Fin (D.size + 1) → Fin D'.size := fun k => Fin.cast h.symm (e k)
  have hla : Function.Surjective la := fun I =>
    ⟨a.symm (Fin.cast h I), by simp [la]⟩
  have hlb : Function.Surjective lb := fun I =>
    ⟨e.symm (Fin.cast h I), by simp [lb]⟩
  have hlai : Function.Injective la := fun k l hkl => a.injective (Fin.cast_injective h.symm hkl)
  have hlbi : Function.Injective lb := fun k l hkl => e.injective (Fin.cast_injective h.symm hkl)
  have hsplitA : ∀ I, I ≠ la (Fin.last _) → ∃ i : Fin D.size, I = la i.castSucc := fun I hI => by
    obtain ⟨k, rfl⟩ := hla I
    obtain ⟨i, rfl⟩ | rfl := k.eq_castSucc_or_eq_last
    exacts [⟨i, rfl⟩, absurd rfl hI]
  have hsplitB : ∀ I, I ≠ lb (Fin.last _) → ∃ i : Fin D.size, I = lb i.castSucc := fun I hI => by
    obtain ⟨k, rfl⟩ := hlb I
    obtain ⟨i, rfl⟩ | rfl := k.eq_castSucc_or_eq_last
    exacts [⟨i, rfl⟩, absurd rfl hI]
  have hnewA : ∀ x ∈ range (D'.lower (la (Fin.last _))), D'.inclusion x ∈ B := by
    rintro _ ⟨u, rfl⟩
    exact interior_subset (hain ⟨u, rfl⟩)
  have hnewB : ∀ x ∈ range (D'.upper (lb (Fin.last _))), D'.inclusion x ∈ B := by
    rintro _ ⟨u, rfl⟩
    exact interior_subset (hein ⟨u, rfl⟩)
  have holdA : ∀ I, I ≠ la (Fin.last _) → ∀ x ∈ range (D'.lower I), D'.inclusion x ∉ B := by
    intro I hI
    obtain ⟨i, rfl⟩ := hsplitA I hI
    rintro _ ⟨u, rfl⟩ hu
    exact disjoint_left.1 (hold i).1 ((hold i).2.2.1.subset ⟨u, rfl⟩) hu
  have holdB : ∀ I, I ≠ lb (Fin.last _) → ∀ x ∈ range (D'.upper I), D'.inclusion x ∉ B := by
    intro I hI
    obtain ⟨i, rfl⟩ := hsplitB I hI
    rintro _ ⟨u, rfl⟩ hu
    exact disjoint_left.1 (hold i).2.1 ((hold i).2.2.2.subset ⟨u, rfl⟩) hu
  have hjA : ∀ y ∈ j.source, j y ∈ circleSet D'.lower ↔ y ∈ circleSet D.lower := by
    intro y hy
    have hyB : D.inclusion y ∉ B := by rwa [hjs] at hy
    simp only [circleSet, mem_iUnion]
    refine ⟨fun ⟨I, hI⟩ => ?_, fun ⟨i, hi⟩ => ?_⟩
    · rcases eq_or_ne I (la (Fin.last _)) with rfl | hne
      · exact absurd (hjι y hy ▸ hnewA _ hI) hyB
      · obtain ⟨i, rfl⟩ := hsplitA I hne
        obtain ⟨u, hu⟩ := hI
        obtain ⟨v, hv⟩ := (hold i).2.2.1.subset ⟨u, rfl⟩
        exact ⟨i, v, D.isEmbedding.injective (hv.trans ((congrArg D'.inclusion hu).trans (hjι y hy)))⟩
    · obtain ⟨v, hv⟩ := hi
      obtain ⟨u, hu⟩ := (hold i).2.2.1.symm.subset ⟨v, rfl⟩
      refine ⟨la i.castSucc, u, D'.isEmbedding.injective (hu.trans ?_)⟩
      rw [hjι y hy, ← hv]
      rfl
  have hjB : ∀ y ∈ j.source, j y ∈ circleSet D'.upper ↔ y ∈ circleSet D.upper := by
    intro y hy
    have hyB : D.inclusion y ∉ B := by rwa [hjs] at hy
    simp only [circleSet, mem_iUnion]
    refine ⟨fun ⟨I, hI⟩ => ?_, fun ⟨i, hi⟩ => ?_⟩
    · rcases eq_or_ne I (lb (Fin.last _)) with rfl | hne
      · exact absurd (hjι y hy ▸ hnewB _ hI) hyB
      · obtain ⟨i, rfl⟩ := hsplitB I hne
        obtain ⟨u, hu⟩ := hI
        obtain ⟨v, hv⟩ := (hold i).2.2.2.subset ⟨u, rfl⟩
        exact ⟨i, v, D.isEmbedding.injective (hv.trans ((congrArg D'.inclusion hu).trans (hjι y hy)))⟩
    · obtain ⟨v, hv⟩ := hi
      obtain ⟨u, hu⟩ := (hold i).2.2.2.symm.subset ⟨v, rfl⟩
      refine ⟨lb i.castSucc, u, D'.isEmbedding.injective (hu.trans ?_)⟩
      rw [hjι y hy, ← hv]
      rfl
  intro φ hφ hpos x' hx'
  -- the lift of the domain
  obtain ⟨F, hF⟩ := exists_cutFamily_of_circles D'.lower_isSmoothEmbedding
    D'.lower_pairwise_disjoint
  obtain ⟨G, hG⟩ := exists_cutFamily_of_circles D'.upper_isSmoothEmbedding
    D'.upper_pairwise_disjoint
  have hFu : F.union = circleSet D'.lower := by simp only [CutFamily.union, circleSet, hF]
  have hGu : G.union = circleSet D'.upper := by simp only [CutFamily.union, circleSet, hG]
  have hX : ∀ q ∈ F.union ∩ G.union, ∃ c, IsCrossingChart univ F.union G.union q c := by
    rw [hFu, hGu]
    exact fun q hq => FloerAnalysis.MOV.exists_isCrossingChart_of_crosses D'.isCurveFamily_lower
      D'.isCurveFamily_upper D'.transverse hq
  have hb : D'.outerRegions ⊆ (F.union ∪ G.union)ᶜ := by
    rw [hFu, hGu]
    exact fun q hq => hq.1
  obtain ⟨n, m, L, hL, hv⟩ := exists_periodicLift_of_isPeriodicDomain hb
    (by rw [hFu, hGu]; exact hφ) hX
  obtain ⟨q₀, hq₀⟩ : ∃ q, D'.inclusion q = p := by
    obtain ⟨u, hu⟩ := (hp.symm.subset (mem_singleton p)).1
    exact ⟨_, hu⟩
  have hsingle : range (D'.lower (la (Fin.last _))) ∩ range (D'.upper (lb (Fin.last _))) = {q₀} := by
    apply D'.isEmbedding.injective.image_injective
    rw [image_inter D'.isEmbedding.injective, image_singleton, hq₀, ← range_comp, ← range_comp]
    exact hp
  have hn : n (la (Fin.last _)) = 0 := by
    obtain ⟨h1, u, hu⟩ := hsingle.symm.subset (mem_singleton q₀)
    refine hL.coeff_eq_zero_of_single_crossing (j := lb (Fin.last _)) (p := q₀) (by rwa [hF, hG])
      (fun k hk => ?_) (hX q₀ ?_) ?_
    · rw [hF, hG]
      exact disjoint_left.2 fun x hx hx2 => holdA k hk x hx (hnewB x hx2)
    · exact ⟨F.mem_union.2 ⟨la (Fin.last _), by rw [hF]; exact h1⟩,
        G.mem_union.2 ⟨lb (Fin.last _), by rw [hG]; exact ⟨u, hu⟩⟩⟩
    · rw [hG, ← hu]
      exact isPathConnected_range_sdiff_singleton
        (D'.upper_isSmoothEmbedding _).isEmbedding u
  have hm : m (lb (Fin.last _)) = 0 := by
    obtain ⟨⟨u, hu⟩, h2⟩ := hsingle.symm.subset (mem_singleton q₀)
    refine hL.swap.coeff_eq_zero_of_single_crossing (j := la (Fin.last _)) (p := q₀)
      (by rw [hF, hG, inter_comm]; exact hsingle) (fun k hk => ?_) ?_ ?_
    · rw [hF, hG]
      exact disjoint_left.2 fun x hx hx2 => holdB k hk x hx (hnewA x hx2)
    · rw [hFu, hGu]
      refine FloerAnalysis.MOV.exists_isCrossingChart_of_crosses D'.isCurveFamily_upper
        D'.isCurveFamily_lower (FloerAnalysis.MOV.crosses_symm D'.transverse) ⟨?_, ?_⟩
      · exact mem_iUnion.2 ⟨_, h2⟩
      · exact mem_iUnion.2 ⟨_, u, hu⟩
    · rw [hF, ← hu]
      exact isPathConnected_range_sdiff_singleton
        (D'.lower_isSmoothEmbedding _).isEmbedding u
  -- the components off the old circles
  set O : Set D'.Surface :=
    ((⋃ I ∈ ({la (Fin.last _)}ᶜ : Set (Fin D'.size)), F.curve I) ∪
      ⋃ I ∈ ({lb (Fin.last _)}ᶜ : Set (Fin D'.size)), G.curve I)ᶜ with hOdef
  have hOo : IsOpen O := (((Set.toFinite _).isClosed_biUnion fun I _ => (F.isCut I).isClosed).union
    ((Set.toFinite _).isClosed_biUnion fun I _ => (G.isCut I).isClosed)).isOpen_compl
  have hBO : D'.inclusion ⁻¹' B ⊆ O := by
    rintro x hx (h' | h') <;> obtain ⟨I, hI, hxI⟩ := mem_iUnion₂.1 h'
    exacts [holdA I hI x (hF I ▸ hxI) hx, holdB I hI x (hG I ▸ hxI) hx]
  have hvO : ∀ x ∈ O, ContinuousAt (liftValue F G n m L) x := fun x hx =>
    continuousAt_liftValue n m L
      (fun I hI => by_contra fun h0 => hx (Or.inl (mem_iUnion₂.2
        ⟨I, fun hI' => h0 (show n I = 0 by rw [mem_singleton_iff.1 hI']; exact hn), hI⟩)))
      fun I hI => by_contra fun h0 => hx (Or.inr (mem_iUnion₂.2
        ⟨I, fun hI' => h0 (show m I = 0 by rw [mem_singleton_iff.1 hI']; exact hm), hI⟩))
  have hoff : ∀ {x}, x ∉ circleSet D'.lower ∪ circleSet D'.upper → x ∈ O := by
    rintro x hx (h' | h') <;> obtain ⟨I, -, hxI⟩ := mem_iUnion₂.1 h'
    exacts [hx (Or.inl (mem_iUnion.2 ⟨I, hF I ▸ hxI⟩)), hx (Or.inr (mem_iUnion.2 ⟨I, hG I ▸ hxI⟩))]
  obtain ⟨y', hy'C, hy'B⟩ := D'.not_component_subset hBc hBi hOo hBO (hoff hx'.2)
  have hy'O : y' ∈ O := connectedComponentIn_subset _ _ hy'C
  have hy' : y' ∉ circleSet D'.lower ∪ circleSet D'.upper := by
    rintro (h' | h') <;> obtain ⟨I, hI⟩ := mem_iUnion.1 h'
    · rcases eq_or_ne I (la (Fin.last _)) with rfl | hne
      exacts [hy'B (hnewA _ hI), hy'O (Or.inl (mem_iUnion₂.2 ⟨I, hne, hF I ▸ hI⟩))]
    · rcases eq_or_ne I (lb (Fin.last _)) with rfl | hne
      exacts [hy'B (hnewB _ hI), hy'O (Or.inr (mem_iUnion₂.2 ⟨I, hne, hG I ▸ hI⟩))]
  have hxy : φ x' = φ y' := by
    set C := connectedComponentIn O x'
    have : PreconnectedSpace C := Subtype.preconnectedSpace isPreconnected_connectedComponentIn
    have hcont : Continuous fun z : C => liftValue F G n m L z :=
      continuous_iff_continuousAt.2 fun z =>
        (hvO z (connectedComponentIn_subset _ _ z.2)).comp continuous_subtype_val.continuousAt
    have heq := eq_of_forall_exists_int hcont (fun z => hL.exists_int z)
      ⟨x', mem_connectedComponentIn (hoff hx'.2)⟩ ⟨y', hy'C⟩
    simp only at heq
    rw [hv x' (by rw [hFu, hGu]; exact hx'.2), hv y' (by rw [hFu, hGu]; exact hy')] at heq
    exact_mod_cast heq
  -- the domain on the first diagram
  set A₀ := circleSet D.lower ∪ circleSet D.upper
  have hA₀c : IsClosed A₀ :=
    (isClosed_iUnion_of_finite fun i => (isCompact_range
      (D.lower_isSmoothEmbedding i).isEmbedding.continuous).isClosed).union
    (isClosed_iUnion_of_finite fun i => (isCompact_range
      (D.upper_isSmoothEmbedding i).isEmbedding.continuous).isClosed)
  have : T2Space D.Surface := D.t2Space_surface
  have hPA : Disjoint (D.inclusion ⁻¹' B) A₀ := disjoint_left.2 fun y hy hyA => by
    rcases hyA with h' | h' <;> obtain ⟨i, u, rfl⟩ := mem_iUnion.1 h'
    exacts [disjoint_left.1 (hold i).1 ⟨u, rfl⟩ hy, disjoint_left.1 (hold i).2.1 ⟨u, rfl⟩ hy]
  have hjoff : ∀ {y}, y ∈ j.source → y ∉ A₀ →
      j y ∉ circleSet D'.lower ∪ circleSet D'.upper := fun hy hyA h' =>
    hyA (h'.imp (hjA _ hy).1 (hjB _ hy).1)
  -- constancy on the regions without the disc
  have hconst : ∀ x, ∀ y₁ ∈ connectedComponentIn A₀ᶜ x, ∀ y₂ ∈ connectedComponentIn A₀ᶜ x,
      y₁ ∈ j.source → y₂ ∈ j.source → φ (j y₂) = φ (j y₁) := by
    intro x y₁ h₁ y₂ h₂ hs₁ hs₂
    set R := connectedComponentIn A₀ᶜ x
    have hQ : IsPreconnected (R ∩ j.source) := by
      have hR : R ∩ j.source = R \ D.inclusion ⁻¹' B := by
        rw [hjs]
        rfl
      rw [hR]
      by_cases hPR : (D.inclusion ⁻¹' B ∩ R).Nonempty
      · obtain ⟨z, hzB, hzR⟩ := hPR
        refine hPsep R hA₀c.isOpen_compl.connectedComponentIn isPreconnected_connectedComponentIn
          fun w hw => ?_
        rw [show R = connectedComponentIn A₀ᶜ z from connectedComponentIn_eq hzR]
        exact hPp.subset_connectedComponentIn hzB (fun v hv => disjoint_left.1 hPA hv) hw
      · rw [sdiff_eq_self_iff_disjoint.2]
        · exact isPreconnected_connectedComponentIn
        exact disjoint_left.2 fun w hw hwR => hPR ⟨w, hw, hwR⟩
    have hsub : j '' (R ∩ j.source) ⊆ univ \ (circleSet D'.lower ∪ circleSet D'.upper) := by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨mem_univ _, hjoff hy.2 (connectedComponentIn_subset _ _ hy.1)⟩
    exact hφ.1 (j y₁) ⟨mem_univ _, hjoff hs₁ (connectedComponentIn_subset _ _ h₁)⟩ (j y₂)
      ((hQ.image j (j.continuousOn.mono inter_subset_right)).subset_connectedComponentIn
        ⟨y₁, ⟨h₁, hs₁⟩, rfl⟩ hsub ⟨y₂, ⟨h₂, hs₂⟩, rfl⟩)
  set ψ : D.Surface → ℤ := fun x =>
    if h : ∃ y ∈ connectedComponentIn A₀ᶜ x, y ∈ j.source then φ (j h.choose) else 0
  have hψ : ∀ x, ∀ y ∈ connectedComponentIn A₀ᶜ x, y ∈ j.source → ψ x = φ (j y) := by
    intro x y hy hys
    have hex : ∃ y ∈ connectedComponentIn A₀ᶜ x, y ∈ j.source := ⟨y, hy, hys⟩
    simp only [ψ, dif_pos hex]
    exact hconst x y hy _ hex.choose_spec.1 hys hex.choose_spec.2
  have hrep : ∀ x ∉ A₀, ∃ y ∈ connectedComponentIn A₀ᶜ x, y ∈ j.source := fun x hx => by
    obtain ⟨y, hy, hyB⟩ := D.not_component_subset hBc hBi hA₀c.isOpen_compl
      (fun w hw => disjoint_left.1 hPA hw) hx
    exact ⟨y, hy, by rw [hjs]; exact hyB⟩
  have hψreg : ∀ x ∉ A₀, ∀ y ∈ connectedComponentIn A₀ᶜ x, ψ y = ψ x := fun x hx y hy => by
    obtain ⟨z, hz, hzs⟩ := hrep x hx
    rw [hψ x z hz hzs, hψ y z (by rwa [← connectedComponentIn_eq hy]) hzs]
  have hψ0 : ∀ x ∈ univ \ A₀, ψ x = 0 := by
    refine hD ψ ⟨fun x hx y hy => ?_, fun x hx => ?_, fun q hq c hc k hk => ?_⟩ fun x hx => ?_
    · rw [← compl_eq_univ_sdiff] at hy
      exact hψreg x hx.2 y hy
    · -- outer regions go to outer regions
      obtain ⟨hxA, r, hr, hrb⟩ := hx
      have hrB : r ∉ B := fun h' =>
        ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint r).1 (hBi h') hrb
      obtain ⟨_, ⟨-, hwB⟩, w, hw, rfl⟩ := mem_closure_iff.1 hr _
        (isOpen_univ.inter hBc.isOpen_compl) ⟨mem_univ r, hrB⟩
      have hws : w ∈ j.source := by rw [hjs]; exact hwB
      rw [hψ x w hw hws]
      refine hφ.2.1 (j w) ⟨hjoff hws (connectedComponentIn_subset _ _ hw), r,
        mem_closure_iff.2 fun U hU hrU => ?_, hrb⟩
      obtain ⟨_, ⟨hyU, hyB⟩, y, hy, rfl⟩ := mem_closure_iff.1 hr _
        (hU.inter hBc.isOpen_compl) ⟨hrU, hrB⟩
      have hys : y ∈ j.source := by rw [hjs]; exact hyB
      refine ⟨_, hyU, j y, ?_, hjι y hys⟩
      -- the segment of the region outside the disc
      have hR : connectedComponentIn A₀ᶜ x = connectedComponentIn A₀ᶜ w :=
        connectedComponentIn_eq hw
      set R := connectedComponentIn A₀ᶜ x
      have hRs : IsPreconnected (R ∩ j.source) := by
        by_cases hPR : (D.inclusion ⁻¹' B ∩ R).Nonempty
        · obtain ⟨z, hzB, hzR⟩ := hPR
          rw [hjs]
          refine hPsep R hA₀c.isOpen_compl.connectedComponentIn
            isPreconnected_connectedComponentIn fun v hv => ?_
          rw [show R = connectedComponentIn A₀ᶜ z from connectedComponentIn_eq hzR]
          exact hPp.subset_connectedComponentIn hzB (fun v hv => disjoint_left.1 hPA hv) hv
        · rw [inter_eq_left.2]
          · exact isPreconnected_connectedComponentIn
          intro v hv
          rw [hjs]
          exact fun hvB => hPR ⟨v, hvB, hv⟩
      refine (hRs.image j (j.continuousOn.mono inter_subset_right)).subset_connectedComponentIn
        ⟨w, ⟨hw, hws⟩, rfl⟩ ?_ ⟨y, ⟨hy, hys⟩, rfl⟩
      rintro _ ⟨v, hv, rfl⟩
      exact hjoff hv.2 (connectedComponentIn_subset _ _ hv.1)
    · -- crossings
      have hqs : q ∈ j.source := by
        rw [hjs]
        intro hqB
        exact disjoint_left.1 hPA hqB (Or.inl hq.1)
      obtain ⟨r, hr0, hr1, c', hc', hc's⟩ := exists_crossingChart_overlap hjA hjB hqs hc
      choose z hz hzk using hk
      have hsum := hφ.2.2 (j q) ⟨(hjA q hqs).2 hq.1, (hjB q hqs).2 hq.2⟩ c' hc'
        (fun l => ((c'.symm (z l) : (univ : Set D'.Surface)) : D'.Surface))
        fun l => ⟨z l, hz l, rfl⟩
      refine (Finset.sum_congr rfl fun l _ => ?_).trans hsum
      congr 1
      obtain ⟨hs, he'⟩ := hc's (z l) (Manifold3.sector_subset_ball l (hz l))
      rw [he']
      refine hψ _ _ ?_ hs
      refine (hc.isPreconnected_cornerSet l).subset_connectedComponentIn ⟨z l, hz l, hzk l⟩
        (fun v hv => (hc.cornerSet_subset l hv).2) ⟨r • z l, ?_, rfl⟩
      rw [Complex.real_smul]
      exact Manifold3.smul_mem_sector (hz l) hr0 hr1
    · obtain ⟨y, hy, hys⟩ := hrep x hx.2
      rw [hψ x y hy hys]
      exact hpos _ ⟨mem_univ _, hjoff hys (connectedComponentIn_subset _ _ hy)⟩
  -- back to the stabilised diagram
  have hy's : y' ∈ j.target := by rw [hjt]; exact hy'B
  have hys : j.symm y' ∈ j.source := j.map_target hy's
  have hyA : j.symm y' ∉ A₀ := fun h' => hy' (by
    rw [← j.right_inv hy's]
    exact h'.imp (hjA _ hys).2 (hjB _ hys).2)
  rw [hxy, ← j.right_inv hy's, ← hψ _ _ (mem_connectedComponentIn hyA) hys]
  exact hψ0 _ ⟨mem_univ _, hyA⟩

end Sutured.BalancedDiagram
