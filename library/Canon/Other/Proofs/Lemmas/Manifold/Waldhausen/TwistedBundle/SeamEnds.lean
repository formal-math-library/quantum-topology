import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.RimColours
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.SeamColours

/-!
# The ends of an arc of the seam in a ball

In a transverse carving with unique faces in both colours and four crossings or more on each rim,
an arc of the seam in a ball does not return to the face it started from: its ends would share the
arcs of the rim of both colours next to them and so would be the only crossings of the rim.

## Main results

* `Canon.Carving.IsTransverse.seam_ends_ne_of_faceUnique`
-/

noncomputable section

open Set Metric Function Topology

namespace Canon

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Two connected parts of a circle less a point that are both adherent to two more points of it
meet. -/
private theorem inter_nonempty_of_mem_closure {I J : Set (closedBall (0 : E2) 1)}
    {c z w : closedBall (0 : E2) 1} (hI : IsPreconnected I) (hJ : IsPreconnected J)
    (hIc : I ⊆ {v | ‖(v : E2)‖ = 1 ∧ v ≠ c}) (hJc : J ⊆ {v | ‖(v : E2)‖ = 1 ∧ v ≠ c})
    (hc : ‖(c : E2)‖ = 1) (hz : ‖(z : E2)‖ = 1) (hw : ‖(w : E2)‖ = 1) (hzw : z ≠ w) (hzc : z ≠ c)
    (hwc : w ≠ c) (hzI : z ∈ closure I) (hwI : w ∈ closure I) (hzJ : z ∈ closure J)
    (hwJ : w ∈ closure J) : (I ∩ J).Nonempty := by
  let p : ℂ ≃ₗᵢ[ℝ] E2 := Complex.orthonormalBasisOneI.repr
  let r : closedBall (0 : E2) 1 → ℂ := fun v => -(p.symm (v : E2) / p.symm (c : E2))
  let f : closedBall (0 : E2) 1 → ℝ := fun v => Complex.arg (r v)
  have hc0 : p.symm (c : E2) ≠ 0 :=
    norm_ne_zero_iff.1 (by rw [p.symm.norm_map, hc]; exact one_ne_zero)
  have hrn : ∀ {v : closedBall (0 : E2) 1}, ‖(v : E2)‖ = 1 → ‖r v‖ = 1 := fun {v} hv => by
    simp [r, hv, hc]
  have hri : Injective r := fun u v h =>
    Subtype.ext (p.symm.injective ((div_left_inj' hc0).1 (neg_injective h)))
  -- the angle seen from `c` is continuous off it
  have hfc : ∀ v ∈ {v : closedBall (0 : E2) 1 | ‖(v : E2)‖ = 1 ∧ v ≠ c}, ContinuousAt f v := by
    rintro v ⟨hv, hvc⟩
    refine (Complex.continuousAt_arg ?_).comp (by fun_prop)
    refine Complex.mem_slitPlane_iff_arg.2 ⟨fun h => hvc (hri ?_), ?_⟩
    · refine Complex.ext_norm_arg ((hrn hv).trans (hrn hc).symm) (h.trans ?_)
      simp [r, hc0]
    · exact norm_ne_zero_iff.1 (by rw [hrn hv]; exact one_ne_zero)
  have hfi : InjOn f {v | ‖(v : E2)‖ = 1} := fun u hu v hv h =>
    hri (Complex.ext_norm_arg ((hrn hu).trans (hrn hv).symm) h)
  -- so both parts hold what is between the two points
  have hmid : ∀ S : Set (closedBall (0 : E2) 1), IsPreconnected S →
      S ⊆ {v | ‖(v : E2)‖ = 1 ∧ v ≠ c} → z ∈ closure S → w ∈ closure S →
      (f z + f w) / 2 ∈ f '' S := by
    intro S hS hsub hzS hwS
    have hord := (hS.image f fun v hv => (hfc v (hsub hv)).continuousWithinAt).ordConnected
    have hz' := _root_.mem_closure_iff.1
      ((hfc z ⟨hz, hzc⟩).continuousWithinAt.mem_closure_image hzS)
    have hw' := _root_.mem_closure_iff.1
      ((hfc w ⟨hw, hwc⟩).continuousWithinAt.mem_closure_image hwS)
    rcases (hfi.ne hz hw hzw).lt_or_gt with h | h
    · obtain ⟨a, ha, haS⟩ := hz' (Iio ((f z + f w) / 2)) isOpen_Iio (by simp; linarith)
      obtain ⟨b, hb, hbS⟩ := hw' (Ioi ((f z + f w) / 2)) isOpen_Ioi (by simp; linarith)
      exact hord.out haS hbS ⟨ha.le, hb.le⟩
    · obtain ⟨a, ha, haS⟩ := hw' (Iio ((f z + f w) / 2)) isOpen_Iio (by simp; linarith)
      obtain ⟨b, hb, hbS⟩ := hz' (Ioi ((f z + f w) / 2)) isOpen_Ioi (by simp; linarith)
      exact hord.out haS hbS ⟨ha.le, hb.le⟩
  obtain ⟨u, hu, hu'⟩ := hmid I hI hIc hzI hwI
  obtain ⟨v, hv, hv'⟩ := hmid J hJ hJc hzJ hwJ
  obtain rfl : u = v := hfi (hIc hu).1 (hJc hv).1 (hu'.trans hv'.symm)
  exact ⟨u, hu, hv⟩

namespace Carving

variable {W : Type} [TopologicalSpace W] [T2Space W] {K : Carving W}

/-- The points of the circle of the disc that are no crossings of the rim of the slab `i`. -/
private abbrev free (K : Carving W) (i : Fin K.numSlabs) : Set (closedBall (0 : E2) 1) :=
  {v | ‖(v : E2)‖ = 1} \ K.crossings i

/-- Each colour is on an arc of the rim next to a crossing. -/
private theorem exists_arc_colour (ht : K.IsTransverse) {i : Fin K.numSlabs}
    {z : closedBall (0 : E2) 1} (hz : z ∈ K.crossings i) {X : Set W}
    (hX : X = K.outer ∨ X = K.bandSides) (t : Icc (-1 : ℝ) 1) :
    ∃ u ∈ free K i, z ∈ closure (connectedComponentIn (free K i) u) ∧ K.slab i (u, t) ∈ X := by
  obtain ⟨δ, hδ, c, hc, hc1, hc0, hfree, hnhds⟩ := exists_circleArc hz.1 (ht.finite_crossings i)
  -- the middle rim near the crossing has points of the colour alone
  obtain ⟨Y, hYs, hcl, hYX⟩ : ∃ Y : Set W, K.seam ⊆ Y ∧
      K.slab i (z, bandMiddle) ∈ closure (K.rim i bandMiddle \ Y) ∧
      ∀ v : closedBall (0 : E2) 1, ‖(v : E2)‖ = 1 → K.slab i (v, bandMiddle) ∉ Y →
        K.slab i (v, t) ∈ X := by
    have hcov : ∀ (v : closedBall (0 : E2) 1) s, ‖(v : E2)‖ = 1 →
        K.slab i (v, s) ∈ K.outer ∪ K.bandSides := fun v s hv => (K.slabsInBody.mem_iff i _).2 hv
    have hcl := ht.mem_closure_rim_sdiff hz (show |((bandMiddle : Icc (-1 : ℝ) 1) : ℝ)| < 1 by simp)
    rcases hX with rfl | rfl
    · exact ⟨_, seam_subset_bandSides, hcl.1, fun v hv h =>
        (ht.slab_mem_colour_iff (.inl rfl) i v t bandMiddle).2 ((hcov v _ hv).resolve_right h)⟩
    · exact ⟨_, seam_subset_outer, hcl.2, fun v hv h => (hcov v t hv).resolve_left
        fun h' => h ((ht.slab_mem_colour_iff (.inl rfl) i v t bandMiddle).1 h')⟩
  obtain ⟨s, hs, hsY⟩ : ∃ s ∈ Ioo (-δ) δ, K.slab i (c s, bandMiddle) ∉ Y := by
    let g : closedBall (0 : E2) 1 → W := fun v => K.slab i (v, bandMiddle)
    have hg : IsEmbedding g :=
      (K.slabsInBody.isEmbedding i).comp (isEmbedding_prodMkLeft bandMiddle)
    have hmem : z ∈ closure {v : closedBall (0 : E2) 1 | ‖(v : E2)‖ = 1 ∧ g v ∉ Y} := by
      rw [hg.isInducing.closure_eq_preimage_closure_image]
      refine closure_mono ?_ hcl
      rintro _ ⟨⟨⟨v, r⟩, ⟨hv, rfl⟩, rfl⟩, hvY⟩
      exact ⟨v, ⟨hv, hvY⟩, rfl⟩
    obtain ⟨N, hN, hzN, hNsub⟩ := mem_nhdsWithin.1 hnhds
    obtain ⟨v, hvN, hv, hvY⟩ := _root_.mem_closure_iff.1 hmem N hN hzN
    obtain ⟨s, hs, rfl⟩ := hNsub ⟨hvN, hv⟩
    exact ⟨s, hs, hvY⟩
  have hs0 : s ≠ 0 := fun h => hsY (hYs (by rw [h, hc0]; exact hz.2))
  let a : ℝ → closedBall (0 : E2) 1 := fun r => c (r * s)
  have hac : Continuous a := by fun_prop
  have ha : a '' Ioc 0 1 ⊆ free K i := image_subset_iff.2 fun r hr =>
    ⟨hc1 _, hfree _ (by constructor <;> nlinarith [hr.1, hr.2, hs.1, hs.2])
      (mul_ne_zero hr.1.ne' hs0)⟩
  refine ⟨c s, ⟨hc1 s, hfree s hs hs0⟩, ?_, hYX _ (hc1 s) hsY⟩
  refine closure_mono ((isPreconnected_Ioc.image a hac.continuousOn).subset_connectedComponentIn
    ⟨1, ⟨one_pos, le_rfl⟩, congrArg c (one_mul s)⟩ ha)
    (image_closure_subset_closure_image hac ⟨0, ?_, (congrArg c (zero_mul s)).trans hc0⟩)
  rw [closure_Ioc zero_ne_one]
  exact ⟨le_rfl, zero_le_one⟩

/-- An arc of a rim free of crossings has one colour. -/
private theorem slab_image_subset (ht : K.IsTransverse) {i : Fin K.numSlabs}
    {t : Icc (-1 : ℝ) 1} {I : Set (closedBall (0 : E2) 1)} (hI : IsPreconnected I)
    (hIf : I ⊆ free K i) {X : Set W} (hX : X = K.outer ∨ X = K.bandSides)
    {u : closedBall (0 : E2) 1} (hu : u ∈ I) (huX : K.slab i (u, t) ∈ X) :
    ∀ v ∈ I, K.slab i (v, t) ∈ X := by
  have hc : Continuous fun v => K.slab i (v, t) :=
    (K.slabsInBody.isEmbedding i).continuous.comp (by fun_prop)
  have hoff : ∀ v ∈ I, K.slab i (v, t) ∉ K.seam := fun v hv h =>
    (hIf hv).2 ((ht.slab_mem_iff (w := (v, t))).1 h)
  have hsub := isPreconnected_iff_subset_of_disjoint_closed.1 (hI.image _ hc.continuousOn)
    K.outer K.bandSides isClosed_outer isClosed_bandSides
    (image_subset_iff.2 fun v hv => (K.slabsInBody.mem_iff i _).2 (hIf hv).1)
    (eq_empty_of_forall_notMem fun y ⟨⟨v, hv, hvy⟩, hy⟩ =>
      hoff v hv (by subst hvy; exact outer_inter_bandSides.le hy))
  intro v hv
  rcases hX with rfl | rfl <;> rcases hsub with h | h
  · exact h ⟨v, hv, rfl⟩
  · exact (hoff u hu (outer_inter_bandSides.le ⟨huX, h ⟨u, hu, rfl⟩⟩)).elim
  · exact (hoff u hu (outer_inter_bandSides.le ⟨h ⟨u, hu, rfl⟩, huX⟩)).elim
  · exact h ⟨v, hv, rfl⟩

omit [T2Space W] in
/-- The middle rims are off the balls. -/
private theorem balls_disjoint_middle : Disjoint K.balls (⋃ j, K.rim j bandMiddle) := by
  refine disjoint_left.2 fun y hy hm => hy.2 ?_
  obtain ⟨j, w, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hm
  exact (slab_mem_iUnion_slabInterior_iff K.slabsInBody.isEmbedding K.slabsInBody.disjoint).2
    (by simp [hw])

/-- Crossings of one rim that are in one piece of a colour off the middles, seen from one side,
are next to one arc of the rim in that colour, if it has unique faces. -/
private theorem exists_common_arc (ht : K.IsTransverse) {X : Set W}
    (hX : X = K.outer ∨ X = K.bandSides) (hu : K.IsFaceUniqueIn X) {i : Fin K.numSlabs}
    {t : Icc (-1 : ℝ) 1} (ht0 : (t : ℝ) ≠ 0) {z w : closedBall (0 : E2) 1}
    (hz : z ∈ K.crossings i) (hw : w ∈ K.crossings i)
    (hzw : K.slab i (w, t) ∈
      connectedComponentIn (X \ ⋃ j, K.rim j bandMiddle) (K.slab i (z, t))) :
    ∃ u ∈ free K i, K.slab i (u, t) ∈ X ∧ z ∈ closure (connectedComponentIn (free K i) u) ∧
      w ∈ closure (connectedComponentIn (free K i) u) := by
  have hmid : ∀ v, K.slab i (v, t) ∉ ⋃ j, K.rim j bandMiddle := fun v hv => by
    obtain ⟨j, y, ⟨-, hy⟩, he⟩ := mem_iUnion.1 hv
    obtain ⟨-, rfl⟩ := slab_apply_eq K.slabsInBody.isEmbedding K.slabsInBody.disjoint he
    exact ht0 (by rw [show t = bandMiddle from hy])
  have hc : Continuous fun v => K.slab i (v, t) :=
    (K.slabsInBody.isEmbedding i).continuous.comp (by fun_prop)
  -- a crossing is in the piece of the arcs of that colour next to it
  have hpiece : ∀ {z}, z ∈ K.crossings i → ∃ u ∈ free K i, K.slab i (u, t) ∈ X ∧
      z ∈ closure (connectedComponentIn (free K i) u) ∧
      K.slab i (u, t) ∈ connectedComponentIn (X \ ⋃ j, K.rim j bandMiddle) (K.slab i (z, t)) := by
    intro z hz
    obtain ⟨u, huf, hcl, huX⟩ := exists_arc_colour ht hz hX t
    refine ⟨u, huf, huX, hcl, ?_⟩
    set I := connectedComponentIn (free K i) u
    refine (IsPreconnected.image (s := insert z I) ?_ _ hc.continuousOn).subset_connectedComponentIn
      ⟨z, mem_insert _ _, rfl⟩ ?_ ⟨u, mem_insert_of_mem _ (mem_connectedComponentIn huf), rfl⟩
    · exact isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
        (insert_subset hcl subset_closure)
    · rintro _ ⟨v, hv, rfl⟩
      refine ⟨hv.elim (fun h => ?_) fun h => slab_image_subset ht
        isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) hX
        (mem_connectedComponentIn huf) huX v h, hmid v⟩
      have hs : K.slab i (v, t) ∈ K.seam := (ht.slab_mem_iff (w := (v, t))).2 (h ▸ hz)
      rcases hX with rfl | rfl
      exacts [seam_subset_outer hs, seam_subset_bandSides hs]
  obtain ⟨u, huf, huX, hzu, hu'⟩ := hpiece hz
  obtain ⟨v, hvf, -, hwv, hv'⟩ := hpiece hw
  have hvu : v ∈ connectedComponentIn (free K i) u :=
    hu i t ht0 u v huf.1 hvf.1 huf.2 hvf.2
      (by rwa [← connectedComponentIn_eq hu', connectedComponentIn_eq hzw])
  exact ⟨u, huf, huX, hzu, connectedComponentIn_eq hvu ▸ hwv⟩

/-- If the faces are unique in both colours and each rim has four crossings or more, an arc of
the seam in a ball does not return to the face it starts from. -/
theorem IsTransverse.seam_ends_ne_of_faceUnique (ht : K.IsTransverse)
    (ho : K.IsFaceUniqueIn K.outer) (hb : K.IsFaceUniqueIn K.bandSides)
    (h4 : ∀ i, 4 ≤ (K.crossings i).ncard) (p q : Fin K.numSlabs × Bool)
    (z w : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hmem : slabFace K.slab q w ∈ connectedComponentIn (K.seam ∩ K.balls) (slabFace K.slab p z))
    (hz : slabFace K.slab p z ∈ K.seam) (hne : slabFace K.slab q w ≠ slabFace K.slab p z) :
    p ≠ q := by
  rintro rfl
  obtain ⟨i, b⟩ := p
  have hzc : z ∈ K.crossings i := (ht.slab_mem_iff (w := (z, faceLevel b))).1 hz
  have hwc : w ∈ K.crossings i :=
    (ht.slab_mem_iff (w := (w, faceLevel b))).1 (connectedComponentIn_subset _ _ hmem).1
  have hzw : z ≠ w := fun h => hne (h ▸ rfl)
  have ht0 : (faceLevel b : ℝ) ≠ 0 := fun h => by simpa [h] using abs_faceLevel b
  have hcomp : ∀ X, X = K.outer ∨ X = K.bandSides → slabFace K.slab (i, b) w ∈
      connectedComponentIn (X \ ⋃ j, K.rim j bandMiddle) (slabFace K.slab (i, b) z) :=
    fun X hX => by
    refine connectedComponentIn_mono _ (subset_sdiff.2 ⟨inter_subset_left.trans ?_,
      balls_disjoint_middle.mono_left inter_subset_right⟩) hmem
    rcases hX with rfl | rfl
    exacts [seam_subset_outer, seam_subset_bandSides]
  obtain ⟨u, huf, huo, hzu, hwu⟩ :=
    exists_common_arc ht (.inl rfl) ho ht0 hzc hwc (hcomp _ (.inl rfl))
  obtain ⟨v, hvf, hvb, hzv, hwv⟩ :=
    exists_common_arc ht (.inr rfl) hb ht0 hzc hwc (hcomp _ (.inr rfl))
  -- a third crossing makes the two arcs one
  obtain ⟨c, hc, hcz⟩ := exists_mem_notMem_of_ncard_lt_ncard (s := {z, w}) (t := K.crossings i)
    ((ncard_pair hzw).trans_lt (by linarith [h4 i])) (toFinite _)
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hcz
  have hsub : ∀ x, connectedComponentIn (free K i) x ⊆
      {y | ‖(y : E2)‖ = 1 ∧ y ≠ c} := fun x y hy =>
    ⟨(connectedComponentIn_subset _ _ hy).1,
      fun h => (connectedComponentIn_subset _ _ hy).2 (h ▸ hc)⟩
  obtain ⟨x, hxu, hxv⟩ := inter_nonempty_of_mem_closure isPreconnected_connectedComponentIn
    isPreconnected_connectedComponentIn (hsub u) (hsub v) hc.1 hzc.1 hwc.1 hzw (Ne.symm hcz.1)
    (Ne.symm hcz.2) hzu hwu hzv hwv
  have hxo := slab_image_subset ht isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _) (.inl rfl) (mem_connectedComponentIn huf) huo x hxu
  have hxb := slab_image_subset ht isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _) (.inr rfl) (mem_connectedComponentIn hvf) hvb x hxv
  exact (connectedComponentIn_subset _ _ hxu).2
    ((ht.slab_mem_iff (w := (x, faceLevel b))).1 (outer_inter_bandSides.le ⟨hxo, hxb⟩))

end Carving

end Canon

end
