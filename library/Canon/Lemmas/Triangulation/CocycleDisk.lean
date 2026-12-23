import Canon.Lemmas.Topology.ConstantCocycle
import Canon.Lemmas.Triangulation.Realization
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Algebra.Group.Indicator

/-!
# One-cocycles of a simplicial complex on an open disk

A one-cocycle on the edges of a finite simplicial complex `K` is here a function `c` of two
vertices, additive on every three vertices of a common simplex. Over an open disk `D` of the
realisation it is a coboundary: there are values at the vertices whose differences give the cocycle
on every edge inside `D`. When the cocycle also vanishes away from a compact subset of `D`, these
values extend to all the vertices, so that the cocycle is a coboundary on the whole complex.

## Main results

* `AbstractSimplicialComplex.exists_add_eq_of_disk`: the coboundary on a disk.
* `AbstractSimplicialComplex.exists_add_eq_of_disk_of_compact`: the coboundary of a cocycle
  carried by a compact subset of a disk.
-/

open Set Filter Topology

namespace AbstractSimplicialComplex

variable {ι : Type*} [Fintype ι] (K : AbstractSimplicialComplex ι) {G : Type*} [AddCommGroup G]

/-- The members of a finite set of vertices with positive coordinates at one point of the
realisation lie in one simplex. -/
private theorem exists_face_of_mem_openStar (y : K.stdRealization) :
    ∃ s ∈ K.faces, ∀ i, y ∈ K.openStarB i → i ∈ s := by
  obtain ⟨s, hs, hys⟩ := mem_iUnion₂.mp y.2
  exact ⟨s, hs, fun i hi => mem_of_mem_closedFace_of_ne_zero hys (ne_of_gt hi)⟩

/-- Functions on the open stars that are locally constant and differ on an overlap by `c` differ
by `c` at the two ends of an edge whose closed face lies where they are so. -/
theorem apply_vertex_add_eq [DecidableEq ι] (W : Set K.stdRealization) (c : ι → ι → G)
    (H : ι → K.stdRealization → G)
    (hH : ∀ i, ∀ y ∈ K.openStarB i, y ∈ W → ∀ᶠ z in 𝓝 y, H i z = H i y)
    (hc : ∀ i j, ∀ y ∈ K.openStarB i ∩ K.openStarB j, y ∈ W → H i y + c i j = H j y)
    {v w : ι} (hvw : v ≠ w) (he : {v, w} ∈ K.faces)
    (hW : ∀ y : K.stdRealization, (y : ι → ℝ) ∈ closedFace {v, w} → y ∈ W) :
    H v (K.vertex v) + c v w = H w (K.vertex w) := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  -- the half of the edge at the first of two vertices
  have hmem : ∀ (a b : ι) (_ : ({a, b} : Finset ι) = {v, w}) (t : unitInterval),
      (1 - (t : ℝ) / 2) • (Pi.single a 1 : ι → ℝ) + ((t : ℝ) / 2) • Pi.single b 1 ∈
        closedFace {v, w} := fun a b hab t =>
    convex_closedFace _ (single_mem_closedFace (hab ▸ Finset.mem_insert_self a _))
      (single_mem_closedFace (hab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
      (by linarith [t.2.2]) (by linarith [t.2.1]) (sub_add_cancel _ _)
  let γ : ∀ a b : ι, ({a, b} : Finset ι) = {v, w} → unitInterval → K.stdRealization :=
    fun a b hab t => ⟨_, closedFace_subset_realization K he (hmem a b hab t)⟩
  have key : ∀ (a b : ι) (_ : a ≠ b) (hab : ({a, b} : Finset ι) = {v, w}),
      γ a b hab 1 ∈ K.openStarB a ∧ H a (γ a b hab 1) = H a (K.vertex a) := by
    intro a b hne hab
    have hcont : Continuous (γ a b hab) := by
      refine Continuous.subtype_mk ?_ _
      fun_prop
    have hstar : ∀ t, γ a b hab t ∈ K.openStarB a := fun t => by
      show 0 < ((1 - (t : ℝ) / 2) • (Pi.single a 1 : ι → ℝ) +
        ((t : ℝ) / 2) • (Pi.single b 1 : ι → ℝ) : ι → ℝ) a
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hne, smul_eq_mul]
      linarith [t.2.2]
    have hconst : Continuous fun t => H a (γ a b hab t) :=
      continuous_iff_continuousAt.mpr fun t =>
        (continuousAt_const (y := H a (γ a b hab t))).congr
          ((hcont.continuousAt.eventually (hH a _ (hstar t) (hW _ (hmem a b hab t)))).mono
            fun z hz => hz.symm)
    have h0 : γ a b hab 0 = K.vertex a := by
      refine Subtype.ext ?_
      rw [coe_vertex]
      simp [γ]
    refine ⟨hstar 1, ?_⟩
    rw [← h0]
    exact PreconnectedSpace.constant inferInstance hconst
  obtain ⟨hv1, hv2⟩ := key v w hvw rfl
  obtain ⟨hw1, hw2⟩ := key w v hvw.symm (Finset.pair_comm w v)
  have hmid : γ w v (Finset.pair_comm w v) 1 = γ v w rfl 1 := by
    refine Subtype.ext ?_
    simp only [γ, Set.Icc.coe_one]
    norm_num
    exact add_comm _ _
  rw [hmid] at hw1 hw2
  rw [← hv2, ← hw2]
  exact hc v w _ ⟨hv1, hw1⟩ (hW _ (hmem v w rfl 1))

variable (D : Set K.stdRealization) (c : ι → ι → G)

open Classical in
/-- On an open disk of the realisation a cocycle is the difference of locally constant functions
on the open stars. -/
theorem exists_locallyConstant_add_eq_of_disk (hD : IsOpen D)
    (φ : D ≃ₜ EuclideanSpace ℝ (Fin 2))
    (hc : ∀ s ∈ K.faces, ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, c i j + c j k = c i k) :
    ∃ h : ι → K.stdRealization → G,
      (∀ i, ∀ y ∈ K.openStarB i, y ∈ D → ∀ᶠ z in 𝓝 y, h i z = h i y) ∧
      ∀ i j, ∀ y ∈ K.openStarB i ∩ K.openStarB j, y ∈ D → h i y + c i j = h j y := by
  let U : ι → Set (EuclideanSpace ℝ (Fin 2)) := fun i =>
    (fun z => (φ.symm z : K.stdRealization)) ⁻¹' K.openStarB i
  obtain ⟨h, h1, h2⟩ := exists_locallyConstant_sub_eq_of_cocycle U
    (fun i => (K.isOpen_openStar i).preimage (continuous_subtype_val.comp φ.symm.continuous))
    (fun z => K.exists_mem_openStar _) c (fun i j k z hz => by
      obtain ⟨s, hs, hmem⟩ := K.exists_face_of_mem_openStar (φ.symm z : K.stdRealization)
      exact hc s hs i (hmem i hz.1.1) j (hmem j hz.1.2) k (hmem k hz.2))
  have hU : ∀ i y (hy : y ∈ D), y ∈ K.openStarB i → φ ⟨y, hy⟩ ∈ U i := fun i y hy hi => by
    simpa [U] using hi
  refine ⟨fun i y => if hy : y ∈ D then h i (φ ⟨y, hy⟩) else 0, fun i y hyi hy => ?_,
    fun i j y hy hyD => ?_⟩
  · rw [← (hD.isOpenEmbedding_subtypeVal).map_nhds_eq (⟨y, hy⟩ : D), eventually_map]
    refine (φ.continuous.continuousAt.eventually (h1 i _ (hU i y hy hyi))).mono fun z hz => ?_
    simpa [dif_pos hy, dif_pos z.2] using hz
  · simp only [dif_pos hyD]
    exact h2 i j _ ⟨hU i y hyD hy.1, hU j y hyD hy.2⟩

/-- On an open disk of the realisation a cocycle is a coboundary: it gives, on every edge inside
the disk, the difference of values at the two ends. -/
theorem exists_add_eq_of_disk [DecidableEq ι] (hD : IsOpen D)
    (φ : D ≃ₜ EuclideanSpace ℝ (Fin 2))
    (hc : ∀ s ∈ K.faces, ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, c i j + c j k = c i k) :
    ∃ g : ι → G, ∀ v w, v ≠ w → {v, w} ∈ K.faces →
      (∀ y : K.stdRealization, (y : ι → ℝ) ∈ closedFace {v, w} → y ∈ D) → g v + c v w = g w := by
  obtain ⟨h, h1, h2⟩ := K.exists_locallyConstant_add_eq_of_disk D c hD φ hc
  exact ⟨fun v => h v (K.vertex v), fun v w hvw he hW =>
    K.apply_vertex_add_eq D c h h1 h2 hvw he hW⟩

open Classical in
/-- A cocycle that vanishes at the points outside a compact subset of an open disk of the
realisation is a coboundary on the whole complex. -/
theorem exists_add_eq_of_disk_of_compact [DecidableEq ι] (hD : IsOpen D)
    (φ : D ≃ₜ EuclideanSpace ℝ (Fin 2))
    (hc : ∀ s ∈ K.faces, ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, c i j + c j k = c i k)
    (C : Set K.stdRealization) (hC : IsCompact C) (hCD : C ⊆ D)
    (hout : ∀ i j, ∀ y ∈ K.openStarB i ∩ K.openStarB j, y ∉ C → c i j = 0) :
    ∃ g : ι → G, ∀ v w, v ≠ w → {v, w} ∈ K.faces → g v + c v w = g w := by
  obtain ⟨h, h1, h2⟩ := K.exists_locallyConstant_add_eq_of_disk D c hD φ hc
  let f : EuclideanSpace ℝ (Fin 2) → K.stdRealization := fun z => φ.symm z
  have hf : Continuous f := continuous_subtype_val.comp φ.symm.continuous
  -- a round disk around `C`
  have hC' : IsCompact (φ '' (Subtype.val ⁻¹' C)) :=
    ((Topology.IsEmbedding.subtypeVal.isCompact_preimage_iff
      (by simpa using hCD)).mpr hC).image φ.continuous
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧
      φ '' (Subtype.val ⁻¹' C) ⊆ Metric.closedBall 0 r := by
    obtain ⟨r, hr⟩ := hC'.isBounded.subset_closedBall 0
    exact ⟨max r 0, le_max_right _ _, hr.trans
      (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩
  set P : Set K.stdRealization := f '' {z | r < ‖z‖} with hP
  have hPD : ∀ y ∈ P, y ∈ D ∧ y ∉ C := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨(φ.symm z).2, fun hzC => ?_⟩
    have := hr ⟨φ.symm z, hzC, φ.apply_symm_apply z⟩
    rw [mem_closedBall_zero_iff] at this
    exact absurd (this.trans_lt hz) (lt_irrefl _)
  have hPpre : IsPreconnected P := by
    refine IsPreconnected.image ?_ f hf.continuousOn
    have himg : {z : EuclideanSpace ℝ (Fin 2) | r < ‖z‖} =
        (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.2 • p.1) ''
          (Metric.sphere 0 1 ×ˢ Ioi r) := by
      ext z
      simp only [mem_image, mem_prod, mem_sphere_zero_iff_norm, mem_Ioi, Prod.exists,
        mem_ofPred_eq]
      constructor
      · intro hz
        have hpos : 0 < ‖z‖ := hr0.trans_lt hz
        refine ⟨‖z‖⁻¹ • z, ‖z‖, ⟨?_, hz⟩, smul_inv_smul₀ hpos.ne' z⟩
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
      · rintro ⟨u, t, ⟨hu, ht⟩, rfl⟩
        rw [norm_smul, hu, mul_one, Real.norm_eq_abs]
        exact ht.trans_le (le_abs_self t)
    rw [himg]
    refine IsPreconnected.image ?_ _ (by fun_prop)
    have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num
    exact ((isPathConnected_sphere hrank (0 : EuclideanSpace ℝ (Fin 2))
      zero_le_one).isConnected.isPreconnected).prod isPreconnected_Ioi
  -- outside `C` the functions agree on overlaps, and their value is constant on `P`
  choose idx hidx using K.exists_mem_openStar
  have hindep : ∀ y ∈ P, ∀ i, y ∈ K.openStarB i → h i y = h (idx y) y := fun y hy i hi => by
    have := h2 i (idx y) y ⟨hi, hidx y⟩ (hPD y hy).1
    rwa [hout i (idx y) y ⟨hi, hidx y⟩ (hPD y hy).2, add_zero] at this
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : G, ∀ y ∈ P, h (idx y) y = c₀ := by
    have hcont : ContinuousOn (fun y => h (idx y) y) P := by
      intro y hy
      refine (continuousWithinAt_const (b := h (idx y) y)).congr_of_eventuallyEq ?_ rfl
      filter_upwards [self_mem_nhdsWithin,
        (h1 _ y (hidx y) (hPD y hy).1).filter_mono nhdsWithin_le_nhds,
        nhdsWithin_le_nhds ((K.isOpen_openStar _).mem_nhds (hidx y))] with z hzP hz hzi
      rw [← hindep z hzP _ hzi, hz]
    rcases P.eq_empty_or_nonempty with hPe | ⟨p, hp⟩
    · exact ⟨0, fun y hy => absurd hy (hPe ▸ notMem_empty y)⟩
    · exact ⟨h (idx p) p, fun y hy => hPpre.constant hcont hy hp⟩
  let H : ι → K.stdRealization → G := fun i y => if y ∈ D then h i y - c₀ else 0
  have hcl : IsClosed (f '' Metric.closedBall 0 r) :=
    ((isCompact_closedBall _ _).image hf).isClosed
  have hHlc : ∀ i, ∀ y ∈ K.openStarB i, y ∈ (univ : Set K.stdRealization) →
      ∀ᶠ z in 𝓝 y, H i z = H i y := by
    intro i y hyi _
    by_cases hy : y ∈ D
    · filter_upwards [hD.mem_nhds hy, h1 i y hyi hy] with z hzD hz
      simp only [H, if_pos hzD, if_pos hy, hz]
    · have hyB : y ∉ f '' Metric.closedBall 0 r := by
        rintro ⟨z, -, rfl⟩
        exact hy (φ.symm z).2
      filter_upwards [hcl.isOpen_compl.mem_nhds hyB, (K.isOpen_openStar i).mem_nhds hyi]
        with z hzB hzi
      simp only [H, if_neg hy]
      split_ifs with hzD
      · have hzP : z ∈ P := by
          refine ⟨φ ⟨z, hzD⟩, ?_, by simp [f]⟩
          by_contra hle
          exact hzB ⟨φ ⟨z, hzD⟩, mem_closedBall_zero_iff.mpr (not_lt.mp hle), by simp [f]⟩
        rw [hindep z hzP i hzi, hc₀ z hzP, sub_self]
      · rfl
  refine ⟨fun v => H v (K.vertex v), fun v w hvw he =>
    K.apply_vertex_add_eq univ c H hHlc (fun i j y hy _ => ?_) hvw he (fun _ _ => mem_univ _)⟩
  simp only [H]
  split_ifs with hyD
  · rw [← h2 i j y hy hyD, sub_add_eq_add_sub]
  · rw [zero_add]
    exact hout i j y hy fun hyC => hyD (hCD hyC)

end AbstractSimplicialComplex
