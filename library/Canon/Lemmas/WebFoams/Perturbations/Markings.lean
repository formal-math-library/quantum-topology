/-
Lifts over the marked ball of a web are finitely many up to isomorphism.
-/
import Canon.Lemmas.GaugeAnalysis.Marking.Gluing
import Canon.Lemmas.FurtherTheorems.DottedFoams.Dilation
import Canon.Lemmas.FurtherTheorems.DottedFoams.LiftHomotopy
import Canon.Lemmas.FurtherTheorems.DottedFoams.LinkPush

/-!
# Finitely many markings

A finite union of convex open sets off the singular set carries finitely many lifts of a bundle to
`SU(2)`, up to isomorphism: over each of the sets two lifts are isomorphic, and where two of them
meet the isomorphisms differ by a sign.  The marked ball of a web, less its Hopf link and arc, is
deformed into a compact set which such a union covers.  So a bifold bundle has finitely many
markings there.

## Main results

* `WebFoams.exists_finite_lifts`: finite unions of convex sets.
* `WebFoams.exists_finite_markings`: the marked ball of a web.
-/

open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace InstantonWeb GaugeAnalysis.Marking GaugeAnalysis.EmptyWebFlat
open FurtherTheorems.DottedFoams

noncomputable section

namespace WebFoams

section Convex

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {S : Set M} {A : BifoldAtlas n I M S} {P : BifoldBundle A}
  {R : Set M} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {e : V → M}

/-- **Lifts over a finite union of convex open sets** are finitely many up to isomorphism. -/
theorem exists_finite_lifts (he : Topology.IsOpenEmbedding e) {s : Set (Set V)} (hs : s.Finite)
    (hsc : ∀ C ∈ s, IsOpen C ∧ Convex ℝ C) (hR : e '' ⋃₀ s ⊆ R) :
    ∃ t : Set (SpinLift P R), t.Finite ∧
      ∀ L : SpinLift P R, ∃ L' ∈ t, L.IsCompatible L' (e '' ⋃₀ s) fun _ _ => 1 := by
  rcases isEmpty_or_nonempty (SpinLift P R) with h | ⟨⟨L₀⟩⟩
  · exact ⟨∅, finite_empty, fun L => (h.false L).elim⟩
  let O : Opens M := ⟨e '' ⋃₀ s, he.isOpenMap _ (isOpen_sUnion fun C hC => (hsc C hC).1)⟩
  have hO : Disjoint (O : Set M) S := (disjoint_singular L₀).mono_left hR
  have := hs.to_subtype
  let W : Set V → Set O := fun C => (↑) ⁻¹' (e '' C)
  have hW : ∀ C : s, IsOpen (W C) := fun C =>
    (he.isOpenMap _ (hsc C C.2).1).preimage continuous_subtype_val
  have hsub : ∀ C ∈ s, e '' C ⊆ range ((↑) : O → M) := fun C hC => by
    rw [Subtype.range_coe]
    exact image_mono (subset_sUnion_of_mem hC)
  have key : FinitelyManyClasses (openBundle hO P) ((↑) ⁻¹' R) univ := by
    refine finitelyManyClasses_glue (fun m _ => hR m.2) (O := fun C : s => W C)
      (fun C => finitelyManyClasses_of_subsingleton fun L L' => ?_) (V := fun C : s => W C) id hW
      (fun C => inter_subset_right) (fun m _ => ?_) (C := fun C : s × s => W (C.1 ∩ C.2))
      (fun C => ?_) fun C D _ m hm => ⟨(C, D), ?_⟩
    · rw [univ_inter]
      rcases C.1.eq_empty_or_nonempty with h | h
      · rw [h, show W ∅ = ∅ by simp [W]]
        exact isCompatible_one_iff.1 (isCompatible_empty L L' _)
      · let φ : C ≃ₜ W C := (he.isEmbedding.homeomorphImage C).trans
          (Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange (hsub C C.2)).symm
        have := (hsc C C.2).2.contractibleSpace h
        have := φ.symm.contractibleSpace
        have := (hsc C C.2).1.locallyPathConnectedSpace
        have := φ.symm.isOpenEmbedding.locallyPathConnectedSpace
        exact exists_isComparison_of_simplyConnected L L' (hW C) (fun m _ => hR m.2)
          fun m _ => hR m.2
    · obtain ⟨x, ⟨C, hC, hx⟩, h⟩ := m.2
      exact mem_iUnion.2 ⟨⟨C, hC⟩, x, hx, h⟩
    · refine (Topology.IsInducing.subtypeVal.isPreconnected_image).1 ?_
      change IsPreconnected (((↑) : O → M) '' ((↑) ⁻¹' (e '' (C.1 ∩ C.2))))
      rw [image_preimage_eq_of_subset ((image_mono inter_subset_left).trans (hsub _ C.1.2))]
      exact ((hsc _ C.1.2).2.inter (hsc _ C.2.2).2).isPreconnected.image _
        he.continuous.continuousOn
    · simp only [W, image_inter he.injective, preimage_inter]
      exact ⟨⟨hm.1.2, hm.2⟩, fun _ h => ⟨⟨mem_univ _, h.1⟩, h.2⟩⟩
  obtain ⟨t, ht, h⟩ := key
  choose c hc u hu using fun L => h (openLift hO L)
  have := (ht.subset (range_subset_iff.2 hc)).to_subtype
  refine ⟨_, finite_range (rangeSplitting c), fun L => ⟨_, mem_range_self ⟨c L, L, rfl⟩, ?_⟩⟩
  have h1 := isCompatible_one_iff.2 ⟨_, hu L⟩
  have h2 := isCompatible_one_iff.2 ⟨_, hu (rangeSplitting c ⟨c L, L, rfl⟩)⟩
  rw [apply_rangeSplitting c] at h2
  have h3 := isCompatible_of_openLift (T := univ) (τ := fun _ _ => 1)
    (isCompatible_one_trans (fun m _ => hR m.2) h1 (isCompatible_one_symm h2))
  rwa [univ_inter] at h3

end Convex

variable {r : ℝ}

/-- Near a point off the Hopf link the points off the arc form a finite union of convex open
sets. -/
private theorem exists_convex_near (hr : 0 < r) {y : Space} (hy : y ∉ hopfLink r) :
    ∃ (ε : ℝ) (s : Set (Set Space)), 0 < ε ∧ s.Finite ∧ (∀ C ∈ s, IsOpen C ∧ Convex ℝ C) ∧
      ∀ x ∈ Metric.ball y ε, x ∈ ⋃₀ s ↔ x ∉ hopfLink r ∧ x ∉ hopfSegment r := by
  have hl : IsClosed (hopfLink r) := by
    convert (isClosed_sharpSet hr).preimage continuous_fromInfinity using 1
    simp [sharpSet, Web.empty, preimage_image_eq _ fromInfinity_injective]
  have hs : IsClosed (hopfSegment r) := by
    convert (isClosed_hopfArc r).preimage continuous_fromInfinity using 1
    exact (preimage_image_eq _ fromInfinity_injective).symm
  by_cases hys : y ∈ hopfSegment r
  · obtain ⟨h1, h2, h3, h4⟩ := hys
    have h3' : -(3 * r / 8) < y 0 := h3.lt_of_ne fun h => hy (Or.inl ⟨h2, by rw [h1, ← h]; ring⟩)
    have h4' : y 0 < -(r / 8) := h4.lt_of_ne fun h => hy (Or.inr ⟨h1, by rw [h2, h]; ring⟩)
    have hc : Continuous fun x : Space => x 0 := PiLp.continuous_apply 2 _ 0
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 (inter_mem (hl.isOpen_compl.mem_nhds hy)
      (hc.continuousAt.preimage_mem_nhds (Ioo_mem_nhds h3' h4')))
    let π : Fin 3 → Space →L[ℝ] ℝ := EuclideanSpace.proj
    refine ⟨ε, (fun f : Space →L[ℝ] ℝ => f ⁻¹' Ioi 0) '' {-π 1, π 1, -π 2, π 2}, hε,
      (toFinite _).image _, ?_, fun x hx => ?_⟩
    · rintro _ ⟨f, -, rfl⟩
      exact ⟨isOpen_Ioi.preimage f.continuous, (convex_Ioi 0).linear_preimage f.toLinearMap⟩
    · obtain ⟨hx1, hx2, hx3⟩ := h hx
      have hxs : x ∈ hopfSegment r ↔ x 1 = 0 ∧ x 2 = 0 := by simp [hopfSegment, hx2.le, hx3.le]
      rw [and_iff_right (show x ∉ hopfLink r from hx1), hxs, not_and_or, ← ne_eq, ← ne_eq,
        ← lt_or_lt_iff_ne, ← lt_or_lt_iff_ne, or_assoc, sUnion_image]
      simp [π]
  · obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 (inter_mem (hl.isOpen_compl.mem_nhds hy)
      (hs.isOpen_compl.mem_nhds hys))
    exact ⟨ε, {univ}, hε, finite_singleton _, by simp [convex_univ], fun x hx => by
      simpa using h hx⟩

/-- **A bundle has finitely many markings** on the marked ball of a web. -/
theorem exists_finite_markings {K : Web} (hr : IsBallRadius K r)
    {A : BifoldAtlas 3 (𝓡 3) ThreeSphere (sharpSet K r)} (P : BifoldBundle A) :
    ∃ t : Set (SpinLift P (markedBall r \ (sharpSet K r ∪ hopfArc r))), t.Finite ∧
      ∀ L : SpinLift P (markedBall r \ (sharpSet K r ∪ hopfArc r)), ∃ L' ∈ t,
        L.IsCompatible L' (markedBall r \ (sharpSet K r ∪ hopfArc r)) fun _ _ => 1 := by
  have e : markedBall r \ (sharpSet K r ∪ hopfArc r) = offArc r := by
    ext p
    refine and_congr_right fun hp => not_congr (or_congr_left ?_)
    have h : p ∉ toSphere '' K.carrier := fun h =>
      disjoint_left.1 hr.2 h (image_mono Metric.ball_subset_closedBall hp)
    simp [sharpSet, Web.empty, h]
  rw [e]
  obtain ⟨F, T, hT, hTr, hTl, h0, h1⟩ := exists_push hr.1
  obtain ⟨s, hs, hsc, hsr, hTs⟩ : ∃ s : Set (Set Space), s.Finite ∧
      (∀ C ∈ s, IsOpen C ∧ Convex ℝ C) ∧ fromInfinity '' ⋃₀ s ⊆ offArc r ∧
        T ∩ offArc r ⊆ fromInfinity '' ⋃₀ s := by
    refine hT.induction_on ⟨∅, by simp⟩ ?_ ?_ fun p hp => ?_
    · exact fun B B' hB ⟨s, h1, h2, h3, h4⟩ =>
        ⟨s, h1, h2, h3, (inter_subset_inter_left _ hB).trans h4⟩
    · rintro B B' ⟨s, h1, h2, h3, h4⟩ ⟨s', h1', h2', h3', h4'⟩
      rw [union_inter_distrib_right]
      exact ⟨s ∪ s', h1.union h1', fun C hC => hC.elim (h2 C) (h2' C), by
        rw [sUnion_union, image_union]
        exact union_subset h3 h3', by
        rw [sUnion_union, image_union]
        exact union_subset_union h4 h4'⟩
    · obtain ⟨y, -, rfl⟩ := hTr hp
      obtain ⟨ε, s, hε, hs, hsc, h⟩ := exists_convex_near hr.1 (y := y) fun h =>
        disjoint_left.1 hTl hp (Or.inr ⟨y, h, rfl⟩)
      refine ⟨fromInfinity '' Metric.ball y ε, mem_nhdsWithin_of_mem_nhds
        (isOpenEmbedding_fromInfinity.isOpenMap.image_mem_nhds (Metric.ball_mem_nhds y hε)),
        (fun C => C ∩ (Metric.ball y ε ∩ Metric.ball 0 r)) '' s, hs.image _, ?_, ?_, ?_⟩
      · rintro _ ⟨C, hC, rfl⟩
        exact ⟨(hsc C hC).1.inter (Metric.isOpen_ball.inter Metric.isOpen_ball),
          (hsc C hC).2.inter ((convex_ball y ε).inter (convex_ball 0 r))⟩
      · rintro _ ⟨x, ⟨_, ⟨C, hC, rfl⟩, hx⟩, rfl⟩
        exact fromInfinity_mem_offArc.2 ⟨mem_ball_zero_iff.1 hx.2.2, (h x hx.2.1).1 ⟨C, hC, hx.1⟩⟩
      · rintro _ ⟨⟨x, hx, rfl⟩, hx'⟩
        obtain ⟨h1, h2⟩ := fromInfinity_mem_offArc.1 hx'
        obtain ⟨C, hC, hxC⟩ := (h x hx).2 h2
        exact ⟨x, ⟨_, ⟨C, hC, rfl⟩, hxC, hx, mem_ball_zero_iff.2 h1⟩, rfl⟩
  obtain ⟨t, ht, h⟩ := exists_finite_lifts (P := P) isOpenEmbedding_fromInfinity hs hsc hsr
  refine ⟨t, ht, fun L => ?_⟩
  obtain ⟨L', hL', hc⟩ := h L
  exact ⟨L', hL', isCompatible_of_homotopy (O := ⟨offArc r, isOpen_offArc hr.1⟩)
    (disjoint_singular L) F h0 h1 (GaugeAnalysis.BifoldConnection.isCompatible_mono hTs hc)⟩

end WebFoams
