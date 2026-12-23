/-
The balls over a collar of the boundary in the cover of a three-manifold over its interior.
-/
import Canon.Lemmas.ExtendedBloch.CuspClass
import Canon.Lemmas.Ptolemy.CuspCover
import Canon.Lemmas.SingularHomology.ChainDetection
import Canon.Lemmas.TopManifold.BoundaryCollar

/-!
# The ball system of a collar

A closed collar of the boundary of a compact connected 3-manifold lifts to a collar of the
universal cover over the boundary. The points of height less than one over one component give a
ball at that cusp, with the preimages of the neighbourhoods of its cone point as deep
neighbourhoods; the completed space maps to the collapsed manifold, and outside the ends the
interior is compact, connected and detects relative cycles at one point.

## Main definitions and results

* `Ptolemy.Collar`, `Ptolemy.exists_collar_range_subset`: collars.
* `Ptolemy.Collar.lift`: the collar of the cover.
* `Ptolemy.Collar.ballSystem`, `Ptolemy.Collar.hatProj`: the balls and the projection.
* `Ptolemy.Collar.exists_deep`: small connected deep neighbourhoods.
* `Ptolemy.Collar.exists_eq_add_of_local`: detection at one point.
-/

noncomputable section

open Set Filter Topology CuspChains SingularSubdivision Finsupp
open scoped Manifold unitInterval

universe u

namespace Ptolemy

variable (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- A closed collar of the boundary whose part of height less than one is open. -/
structure Collar where
  /-- The collar map. -/
  toMap : C(↥((𝓡∂ 3).boundary M) × I, M)
  /-- It is a closed embedding. -/
  isClosedEmbedding : IsClosedEmbedding toMap
  /-- It starts at the inclusion. -/
  apply_zero : ∀ y, toMap (y, 0) = y
  /-- It meets the boundary at height zero only. -/
  eq_zero_of_mem : ∀ y t, toMap (y, t) ∈ (𝓡∂ 3).boundary M → t = 0
  /-- The points of height less than one form an open set. -/
  isOpen_image : IsOpen (toMap '' {q | (q.2 : ℝ) < 1})

variable {M}

/-- Every neighbourhood of the boundary contains a collar. -/
theorem exists_collar_range_subset [T2Space M] [CompactSpace M] {U : Set M} (hU : IsOpen U)
    (hB : (𝓡∂ 3).boundary M ⊆ U) : ∃ k : Collar M, range k.toMap ⊆ U := by
  have hM : TopManifold.IsTopologicalManifold 3 M :=
    TopManifold.isTopologicalManifold_of_compactSpace fun x => ⟨_, mem_chart_source _ x⟩
  obtain ⟨k₀, hk₀, h0₀, hz₀, ho₀⟩ := TopManifold.exists_boundaryCollar hM
  obtain ⟨k, hk, h0, hz, ho⟩ : ∃ k : C(↥((𝓡∂ 3).boundary M) × I, M), IsClosedEmbedding k ∧
      (∀ y, k (y, 0) = y) ∧ (∀ y t, k (y, t) ∈ (𝓡∂ 3).boundary M → t = 0) ∧
      IsOpen (k '' {q | (q.2 : ℝ) < 1}) := by
    rw [← TopManifold.boundary_eq_modelBoundary (n := 3) (X := M)]
    exact ⟨k₀, hk₀, h0₀, hz₀, ho₀⟩
  have : CompactSpace ↥((𝓡∂ 3).boundary M) :=
    isCompact_iff_compactSpace.1 (isClosed_modelBoundary (M := M)).isCompact
  obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma
    (isCompact_univ (X := ↥((𝓡∂ 3).boundary M))) (isCompact_singleton (x := (0 : I)))
    (hU.preimage k.continuous) (by
      rintro ⟨y, t⟩ ⟨-, rfl⟩
      show k (y, 0) ∈ U
      rw [h0]
      exact hB y.2)
  obtain ⟨δ, hδ, hδv⟩ := Metric.isOpen_iff.1 hv 0 (hv0 rfl)
  set ε : ℝ := min (δ / 2) 1 with hεdef
  have hε : 0 < ε := lt_min (half_pos hδ) one_pos
  let sc : C(↥((𝓡∂ 3).boundary M) × I, ↥((𝓡∂ 3).boundary M) × I) :=
    ⟨fun q => (q.1, ⟨ε * q.2, mul_nonneg hε.le q.2.2.1,
      (mul_le_of_le_one_right hε.le q.2.2.2).trans (min_le_right _ _)⟩),
      continuous_fst.prodMk ((continuous_const.mul
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _)⟩
  have hsc : Function.Injective sc := fun q q' h => by
    obtain ⟨h1, h2⟩ := Prod.mk_inj.1 h
    exact Prod.ext h1 (Subtype.ext (mul_left_cancel₀ hε.ne' (congrArg Subtype.val h2)))
  refine ⟨⟨k.comp sc, hk.comp (sc.continuous.isClosedEmbedding hsc), fun y => ?_, fun y t ht => ?_,
    ?_⟩, ?_⟩
  · show k (sc (y, 0)) = y
    rw [show sc (y, 0) = (y, 0) from Prod.ext rfl (Subtype.ext (mul_zero _))]
    exact h0 y
  · have h := congrArg Subtype.val (hz _ _ ht)
    exact Subtype.ext ((mul_eq_zero.1 h).resolve_left hε.ne')
  · have he : sc '' {q | (q.2 : ℝ) < 1} = {q | (q.2 : ℝ) < ε} := by
      ext q
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact mul_lt_of_lt_one_right hε hq
      · intro hq
        refine ⟨(q.1, ⟨q.2 / ε, div_nonneg q.2.2.1 hε.le, (div_le_one hε).2 (le_of_lt hq)⟩),
          (div_lt_one hε).2 hq, Prod.ext rfl (Subtype.ext ?_)⟩
        show ε * ((q.2 : ℝ) / ε) = q.2
        field_simp
    have hlt : k '' {q | (q.2 : ℝ) < ε} =
        (k '' {q | (q.2 : ℝ) < 1}) \ k '' {q | ε ≤ (q.2 : ℝ)} := by
      rw [← image_sdiff hk.injective]
      congr 1
      ext q
      simp only [mem_ofPred_eq, Set.mem_sdiff, not_le]
      exact ⟨fun h => ⟨h.trans_le (min_le_right _ _), h⟩, fun h => h.2⟩
    rw [ContinuousMap.coe_comp, image_comp, he, hlt]
    exact ho.sdiff (hk.isClosedMap _
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)))
  · rintro _ ⟨q, rfl⟩
    refine huv ⟨hu (mem_univ _), hδv ?_⟩
    show |ε * (q.2 : ℝ) - 0| < δ
    rw [sub_zero, abs_of_nonneg (mul_nonneg hε.le q.2.2.1)]
    exact ((mul_le_of_le_one_right hε.le q.2.2.2).trans (min_le_left _ _)).trans_lt
      (half_lt_self hδ)

namespace Collar

variable (k : Collar M)

/-- The open collar. -/
def nhd : Set M := k.toMap '' {q | (q.2 : ℝ) < 1}

/-- The boundary is in the open collar. -/
theorem boundary_subset_nhd : (𝓡∂ 3).boundary M ⊆ k.nhd := fun y hy =>
  ⟨(⟨y, hy⟩, 0), by simp, k.apply_zero ⟨y, hy⟩⟩

/-- The collar is open on the open sets of height less than one. -/
theorem isOpen_image_of_subset {W : Set (↥((𝓡∂ 3).boundary M) × I)} (hW : IsOpen W)
    (h : W ⊆ {q | (q.2 : ℝ) < 1}) : IsOpen (k.toMap '' W) := by
  have he : k.toMap '' W = k.nhd \ k.toMap '' Wᶜ := by
    rw [nhd, ← image_sdiff k.isClosedEmbedding.injective]
    congr 1
    ext q
    simp only [Set.mem_sdiff, mem_compl_iff, not_not]
    exact ⟨fun hq => ⟨h hq, hq⟩, fun hq => hq.2⟩
  exact he ▸ k.isOpen_image.sdiff (k.isClosedEmbedding.isClosedMap _ hW.isClosed_compl)

variable [ConnectedSpace M] (x₀ : M)

/-- The collar over a point of the cover over the boundary. -/
def coverCollarMap : C(I × ↥((UniversalCover.proj : UniversalCover M x₀ → M) ⁻¹'
    (𝓡∂ 3).boundary M), M) :=
  k.toMap.comp ⟨fun q => (⟨q.2.1.proj, q.2.2⟩, q.1),
    (((isCoveringMap_coverProj x₀).continuous.comp
      (continuous_subtype_val.comp continuous_snd)).subtype_mk fun q => q.2.2).prodMk
        continuous_fst⟩

/-- The collar starts at the projection. -/
theorem coverCollarMap_zero
    (w : ↥((UniversalCover.proj : UniversalCover M x₀ → M) ⁻¹' (𝓡∂ 3).boundary M)) :
    k.coverCollarMap x₀ (0, w) = w.1.proj :=
  k.apply_zero ⟨w.1.proj, w.2⟩

/-- The collar of the universal cover: the lift of the collar that starts at the inclusion. -/
def lift : C(↥((UniversalCover.proj : UniversalCover M x₀ → M) ⁻¹' (𝓡∂ 3).boundary M) × I,
    UniversalCover M x₀) :=
  ((isCoveringMap_coverProj x₀).liftHomotopy (k.coverCollarMap x₀)
    ⟨Subtype.val, continuous_subtype_val⟩ (k.coverCollarMap_zero x₀)).comp ContinuousMap.prodSwap

variable {x₀}

/-- The lift lies over the collar. -/
theorem proj_lift
    (w : ↥((UniversalCover.proj : UniversalCover M x₀ → M) ⁻¹' (𝓡∂ 3).boundary M)) (t : I) :
    (k.lift x₀ (w, t)).proj = k.toMap (⟨w.1.proj, w.2⟩, t) :=
  congrFun ((isCoveringMap_coverProj x₀).liftHomotopy_lifts (k.coverCollarMap x₀)
    ⟨Subtype.val, continuous_subtype_val⟩ (k.coverCollarMap_zero x₀)) (t, w)

/-- The lift starts at the inclusion. -/
theorem lift_zero
    (w : ↥((UniversalCover.proj : UniversalCover M x₀ → M) ⁻¹' (𝓡∂ 3).boundary M)) :
    k.lift x₀ (w, 0) = w.1 :=
  (isCoveringMap_coverProj x₀).liftHomotopy_zero (k.coverCollarMap x₀)
    ⟨Subtype.val, continuous_subtype_val⟩ (k.coverCollarMap_zero x₀) w

/-- The lift commutes with translation. -/
theorem lift_boundaryTranslate (p : FundamentalGroup M x₀)
    (w : ↥((UniversalCover.proj : UniversalCover M x₀ → M) ⁻¹' (𝓡∂ 3).boundary M)) (t : I) :
    k.lift x₀ (boundaryTranslate p w, t) = p • k.lift x₀ (w, t) := by
  refine congrFun ((isCoveringMap_coverProj x₀).eq_of_comp_eq
    (g₁ := fun s : I => k.lift x₀ (boundaryTranslate p w, s))
    (g₂ := fun s : I => p • k.lift x₀ (w, s))
    ((k.lift x₀).continuous.comp (by fun_prop))
    (((k.lift x₀).continuous.comp (by fun_prop)).const_smul p) (funext fun s => ?_) 0 ?_) t
  · simp only [Function.comp_apply, proj_coverSMul, proj_lift]
    rfl
  · show k.lift x₀ (boundaryTranslate p w, 0) = p • k.lift x₀ (w, 0)
    rw [lift_zero, lift_zero]
    rfl

/-- The collar of the cover is injective. -/
theorem lift_injective : Function.Injective (k.lift x₀) := by
  rintro ⟨w, t⟩ ⟨w', t'⟩ h
  have h1 := congrArg UniversalCover.proj h
  rw [proj_lift, proj_lift] at h1
  obtain ⟨hy, rfl⟩ := Prod.mk_inj.1 (k.isClosedEmbedding.injective h1)
  obtain ⟨p, hp⟩ := (proj_eq_iff_exists_coverSMul_eq w.1 w'.1).1 (congrArg Subtype.val hy)
  have hw : boundaryTranslate p w = w' := Subtype.ext hp
  rw [← hw, lift_boundaryTranslate] at h
  rw [eq_one_of_coverSMul_eq p _ h.symm, one_smul] at hp
  exact Prod.ext (Subtype.ext hp) rfl

/-- Every point over the collar is in the collar of the cover. -/
theorem exists_lift_eq {z : UniversalCover M x₀} {y : ↥((𝓡∂ 3).boundary M)} {t : I}
    (h : z.proj = k.toMap (y, t)) : ∃ w, w.1.proj = y.1 ∧ k.lift x₀ (w, t) = z := by
  obtain ⟨w₀, hw₀⟩ := exists_proj_eq x₀ y.1
  let w : ↥((UniversalCover.proj : UniversalCover M x₀ → M) ⁻¹' (𝓡∂ 3).boundary M) :=
    ⟨w₀, show w₀.proj ∈ _ from hw₀ ▸ y.2⟩
  obtain ⟨p, hp⟩ := (proj_eq_iff_exists_coverSMul_eq (k.lift x₀ (w, t)) z).1 (by
    rw [proj_lift, h]
    exact congrArg (fun v => k.toMap (v, t)) (Subtype.ext hw₀))
  exact ⟨boundaryTranslate p w, (proj_coverSMul p w₀).trans hw₀,
    (k.lift_boundaryTranslate p w t).trans hp⟩

/-- The collar of the cover is open on the open sets of height less than one. -/
theorem isOpen_lift_image
    {W : Set (↥((UniversalCover.proj : UniversalCover M x₀ → M) ⁻¹' (𝓡∂ 3).boundary M) × I)}
    (hW : IsOpen W) (h : W ⊆ {q | (q.2 : ℝ) < 1}) : IsOpen (k.lift x₀ '' W) := by
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨e, hqe, he⟩ := (isCoveringMap_coverProj x₀).isLocalHomeomorph (k.lift x₀ q)
  set W' := W ∩ k.lift x₀ ⁻¹' e.source
  have hW' : IsOpen W' := hW.inter (e.open_source.preimage (k.lift x₀).continuous)
  have hr : IsOpenMap ((((𝓡∂ 3).boundary M).restrictPreimage
      (UniversalCover.proj : UniversalCover M x₀ → M))) :=
    ((isCoveringMap_coverProj x₀).isCoveringMapOn.mono (subset_univ
      ((𝓡∂ 3).boundary M))).isCoveringMap_restrictPreimage.isOpenMap
  have himg : IsOpen (k.toMap '' (Prod.map (((𝓡∂ 3).boundary M).restrictPreimage
      (UniversalCover.proj : UniversalCover M x₀ → M)) id '' W')) :=
    k.isOpen_image_of_subset (hr.prodMap IsOpenMap.id _ hW') (by
      rintro _ ⟨q', hq', rfl⟩
      exact h hq'.1)
  refine ⟨e.source ∩ UniversalCover.proj ⁻¹' (k.toMap '' (Prod.map
    (((𝓡∂ 3).boundary M).restrictPreimage
      (UniversalCover.proj : UniversalCover M x₀ → M)) id '' W')), ?_,
    e.open_source.inter (himg.preimage (isCoveringMap_coverProj x₀).continuous),
    hqe, ⟨_, ⟨q, ⟨hq, hqe⟩, rfl⟩, (k.proj_lift q.1 q.2).symm⟩⟩
  rintro z ⟨hz, _, ⟨q', hq', rfl⟩, hzq⟩
  refine ⟨q', hq'.1, e.injOn hq'.2 hz ?_⟩
  show (e : UniversalCover M x₀ → M) _ = e z
  rw [← he]
  exact (k.proj_lift q'.1 q'.2).trans hzq

/-- The ball at a cusp: the lifted open collar over the component. -/
def ball (c : Cusp x₀) : Set (CuspCover x₀) :=
  {z | ∃ q, ConnectedComponents.mk q.1 = c ∧ (q.2 : ℝ) < 1 ∧ k.lift x₀ q = z.1}

/-- A lift is in the ball of one cusp only. -/
theorem eq_of_mem_ball {c d : Cusp x₀} {z : CuspCover x₀} (hc : z ∈ k.ball c) (hd : z ∈ k.ball d) :
    c = d := by
  obtain ⟨q, rfl, -, hq⟩ := hc
  obtain ⟨q', rfl, -, hq'⟩ := hd
  rw [k.lift_injective (hq.trans hq'.symm)]

/-- The translate of a ball. -/
theorem smul_mem_ball (p : FundamentalGroup M x₀) (c : Cusp x₀) (z : CuspCover x₀) :
    p • z ∈ k.ball (p • c) ↔ z ∈ k.ball c := by
  suffices h : ∀ (p : FundamentalGroup M x₀) c z, z ∈ k.ball c → p • z ∈ k.ball (p • c) by
    refine ⟨fun hz => ?_, h p c z⟩
    have := h p⁻¹ _ _ hz
    rwa [inv_smul_smul, inv_smul_smul] at this
  rintro p c z ⟨⟨w, t⟩, rfl, ht, hz⟩
  exact ⟨(boundaryTranslate p w, t), rfl, ht,
    (k.lift_boundaryTranslate p w t).trans (congrArg (p • ·) hz)⟩

/-- The points of the balls lie over the open collar. -/
theorem mem_ball_iff_proj_mem (z : CuspCover x₀) : (∃ c, z ∈ k.ball c) ↔ z.1.proj ∈ k.nhd := by
  constructor
  · rintro ⟨c, ⟨w, t⟩, -, ht, hz⟩
    exact ⟨_, ht, (k.proj_lift w t).symm.trans (congrArg UniversalCover.proj hz)⟩
  · rintro ⟨⟨y, t⟩, ht, hy⟩
    obtain ⟨w, -, hw⟩ := k.exists_lift_eq hy.symm
    exact ⟨_, (w, t), rfl, ht, hw⟩

variable [T2Space M] [CompactSpace M]

/-- The balls are open. -/
theorem isOpen_ball (c : Cusp x₀) : IsOpen (k.ball c) := by
  have := locallyPathConnectedSpace_coverBoundary (x₀ := x₀)
  have hc : IsOpen {w : ↥((UniversalCover.proj : UniversalCover M x₀ → M) ⁻¹'
      (𝓡∂ 3).boundary M) | ConnectedComponents.mk w = c} := by
    obtain ⟨w, rfl⟩ := ConnectedComponents.surjective_coe c
    convert isOpen_connectedComponent (x := w) using 1
    ext w'
    exact ConnectedComponents.coe_eq_coe'
  have he : k.ball c = Subtype.val ⁻¹' (k.lift x₀ ''
      ({w | ConnectedComponents.mk w = c} ×ˢ {t : I | (t : ℝ) < 1})) := by
    ext z
    exact ⟨fun ⟨q, h1, h2, h3⟩ => ⟨q, ⟨h1, h2⟩, h3⟩, fun ⟨q, ⟨h1, h2⟩, h3⟩ => ⟨q, h1, h2, h3⟩⟩
  rw [he]
  exact (k.isOpen_lift_image (hc.prod (isOpen_lt continuous_subtype_val continuous_const))
    fun q hq => hq.2).preimage continuous_subtype_val

variable (x₀) in
/-- **The ball system of a collar.** -/
def ballSystem : BallSystem (FundamentalGroup M x₀) (CuspCover x₀) (Cusp x₀) where
  ball := k.ball
  isOpen_ball := k.isOpen_ball
  eq_of_mem := k.eq_of_mem_ball
  smul_mem_ball := k.smul_mem_ball
  nhd c := Filter.comap (fun z : CuspCover x₀ => (Quot.mk _ z.1.proj : BoundaryCollapse M))
    (𝓝 (cuspCone c)) ⊓ 𝓟 (k.ball c)
  ball_mem_nhd c := mem_inf_of_right (mem_principal_self _)
  preimage_mem_nhd p c U hU := by
    rw [mem_inf_principal, mem_comap] at hU ⊢
    obtain ⟨W, hW, hWU⟩ := hU
    exact ⟨W, cuspCone_smul p c ▸ hW,
      fun z hz hzc => hWU (show p • z ∈ _ from hz) ((k.smul_mem_ball p c z).2 hzc)⟩

/-- **Small connected deep neighbourhoods.** -/
theorem exists_deep (c : Cusp x₀) {W : Set (BoundaryCollapse M)} (hW : W ∈ 𝓝 (cuspCone c)) :
    ∃ D ∈ (k.ballSystem x₀).nhd c, IsPreconnected D ∧ D.Nonempty ∧ D ⊆ k.ball c ∧
      ∀ z ∈ D, (Quot.mk _ z.1.proj : BoundaryCollapse M) ∈ W := by
  obtain ⟨w, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨V, hVW, hV, hwV⟩ := mem_nhds_iff.1 hW
  have : CompactSpace ↥((𝓡∂ 3).boundary M) :=
    isCompact_iff_compactSpace.1 (isClosed_modelBoundary (M := M)).isCompact
  obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma
    ((isClosed_connectedComponent (x := (⟨w.1.proj, w.2⟩ : ↥((𝓡∂ 3).boundary M)))).isCompact)
    (isCompact_singleton (x := (0 : I)))
    (hV.preimage (continuous_quot_mk.comp k.toMap.continuous)) (by
      rintro ⟨y, t⟩ ⟨hy, rfl⟩
      show Quot.mk _ (k.toMap (y, 0)) ∈ V
      rw [k.apply_zero]
      rw [cuspCone_mk] at hwV
      refine (Quot.sound ⟨w.2, ?_⟩ :
        (Quot.mk _ w.1.proj : BoundaryCollapse M) = Quot.mk _ y.1) ▸ hwV
      rw [connectedComponentIn_eq_image (show w.1.proj ∈ (𝓡∂ 3).boundary M from w.2)]
      exact ⟨y, hy, rfl⟩)
  obtain ⟨δ, hδ, hδv⟩ := Metric.isOpen_iff.1 hv 0 (hv0 rfl)
  set ε : ℝ := min δ 1
  have hε : 0 < ε := lt_min hδ one_pos
  set D : Set (CuspCover x₀) := Subtype.val ⁻¹' (k.lift x₀ ''
    (connectedComponent w ×ˢ {t : I | 0 < (t : ℝ) ∧ (t : ℝ) < ε}))
  have hsub : k.lift x₀ '' (connectedComponent w ×ˢ {t : I | 0 < (t : ℝ) ∧ (t : ℝ) < ε}) ⊆
      range (Subtype.val : CuspCover x₀ → UniversalCover M x₀) := by
    rintro _ ⟨⟨w', t⟩, ⟨-, ht⟩, rfl⟩
    refine ⟨⟨_, fun hb => ?_⟩, rfl⟩
    rw [k.proj_lift] at hb
    exact ht.1.ne' (congrArg Subtype.val (k.eq_zero_of_mem _ _ hb))
  have hDball : D ⊆ k.ball (ConnectedComponents.mk w) := by
    rintro z ⟨q, ⟨hq1, -, hq2⟩, hqz⟩
    exact ⟨q, ConnectedComponents.coe_eq_coe'.2 hq1, hq2.trans_le (min_le_right _ _), hqz⟩
  refine ⟨D, ?_, ?_, ?_, hDball, ?_⟩
  · set O : Set M := k.toMap '' {q | (q.2 : ℝ) < ε}
    have hO : IsOpen O := k.isOpen_image_of_subset
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
      fun q hq => (show (q.2 : ℝ) < ε from hq).trans_le (min_le_right _ _)
    have hBO : (𝓡∂ 3).boundary M ⊆ O := fun y hy =>
      ⟨(⟨y, hy⟩, 0), by simpa using hε, k.apply_zero ⟨y, hy⟩⟩
    have hsat : Quot.mk _ ⁻¹' ((Quot.mk _ : M → BoundaryCollapse M) '' O) = O := by
      refine Subset.antisymm (fun y ⟨y', hy', h⟩ => ?_) (subset_preimage_image _ _)
      by_cases hy : y ∈ (𝓡∂ 3).boundary M
      · exact hBO hy
      · exact eq_of_mk_eq h hy ▸ hy'
    refine mem_inf_principal.2 (mem_comap.2 ⟨(Quot.mk _ : M → BoundaryCollapse M) '' O,
      (isQuotientMap_quot_mk.isOpen_preimage.1 (hsat.symm ▸ hO)).mem_nhds ?_, ?_⟩)
    · rw [cuspCone_mk]
      exact mem_image_of_mem _ (hBO w.2)
    · rintro z hz ⟨⟨w', t⟩, hw', -, hz'⟩
      have hz2 : z.1.proj ∈ O := hsat.subset hz
      obtain ⟨q, hq, hqz⟩ := hz2
      rw [← hz', k.proj_lift] at hqz
      obtain rfl := k.isClosedEmbedding.injective hqz
      refine ⟨(w', t), ⟨ConnectedComponents.coe_eq_coe'.1 hw', ?_, hq⟩, hz'⟩
      refine lt_of_le_of_ne t.2.1 fun h0 => z.2 ?_
      rw [← hz', show t = 0 from Subtype.ext h0.symm, k.lift_zero]
      exact w'.2
  · refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    have hI : IsPreconnected {t : I | 0 < (t : ℝ) ∧ (t : ℝ) < ε} := by
      rw [← IsInducing.subtypeVal.isPreconnected_image]
      convert isPreconnected_Ioo (a := (0 : ℝ)) (b := ε) using 1
      ext r
      exact ⟨fun ⟨t, ht, he⟩ => he ▸ ht,
        fun hr => ⟨⟨r, hr.1.le, hr.2.le.trans (min_le_right _ _)⟩, hr, rfl⟩⟩
    convert (isPreconnected_connectedComponent.prod hI).image _ (k.lift x₀).continuous.continuousOn
      using 1
    exact image_preimage_eq_of_subset hsub
  · have ht : (⟨ε / 2, by linarith, by linarith [min_le_right δ 1]⟩ : I) ∈
        {t : I | 0 < (t : ℝ) ∧ (t : ℝ) < ε} := ⟨by dsimp; linarith, by dsimp; linarith⟩
    obtain ⟨z, hz⟩ := hsub ⟨(w, _), ⟨mem_connectedComponent, ht⟩, rfl⟩
    exact ⟨z, (w, _), ⟨mem_connectedComponent, ht⟩, hz.symm⟩
  · rintro z ⟨⟨w', t⟩, ⟨hw', -, ht⟩, hz⟩
    refine hVW ?_
    rw [← hz, k.proj_lift]
    refine huv ⟨hu ?_, hδv ?_⟩
    · have hc : Continuous fun v : ↥((UniversalCover.proj : UniversalCover M x₀ → M) ⁻¹'
          (𝓡∂ 3).boundary M) => (⟨v.1.proj, v.2⟩ : ↥((𝓡∂ 3).boundary M)) :=
        ((isCoveringMap_coverProj x₀).continuous.comp continuous_subtype_val).subtype_mk _
      exact hc.image_connectedComponent_subset w ⟨w', hw', rfl⟩
    · show |(t : ℝ) - 0| < δ
      rw [sub_zero, abs_of_nonneg t.2.1]
      exact ht.trans_le (min_le_left _ _)

/-- Near a cone point every point of the cover is in a ball of that cone point. -/
theorem eventually_exists_mem_ball {y : M} (hy : y ∈ (𝓡∂ 3).boundary M) :
    ∀ᶠ b in 𝓝 (Quot.mk _ y : BoundaryCollapse M), ∀ z : CuspCover x₀,
      (Quot.mk _ z.1.proj : BoundaryCollapse M) = b →
        ∃ c, cuspCone c = Quot.mk _ y ∧ z ∈ k.ball c := by
  have := locallyPathConnectedSpace_boundary (M := M)
  set C : Set ↥((𝓡∂ 3).boundary M) := connectedComponent ⟨y, hy⟩
  set O : Set M := k.toMap '' (C ×ˢ {t : I | (t : ℝ) < 1})
  have hO : IsOpen O := k.isOpen_image_of_subset
    (isOpen_connectedComponent.prod (isOpen_lt continuous_subtype_val continuous_const))
    fun q hq => hq.2
  have hmem : ∀ {y' : ↥((𝓡∂ 3).boundary M)}, y' ∈ C ↔
      y'.1 ∈ connectedComponentIn ((𝓡∂ 3).boundary M) y := fun {y'} => by
    rw [connectedComponentIn_eq_image hy, Subtype.val_injective.mem_set_image]
  have hCO : ∀ {y' : ↥((𝓡∂ 3).boundary M)}, y' ∈ C → y'.1 ∈ O := fun {y'} h =>
    ⟨(y', 0), ⟨h, by simp⟩, k.apply_zero y'⟩
  have hsat : Quot.mk _ ⁻¹' ((Quot.mk _ : M → BoundaryCollapse M) '' O) = O := by
    refine Subset.antisymm (fun x ⟨x', hx', h⟩ => ?_) (subset_preimage_image _ _)
    by_cases hx : x ∈ (𝓡∂ 3).boundary M
    · obtain ⟨⟨y', t⟩, ⟨hy', -⟩, rfl⟩ := hx'
      have ht : t = 0 := k.eq_zero_of_mem _ _ (by
        by_contra hb
        exact hb (eq_of_mk_eq h.symm hb ▸ hx))
      subst ht
      rw [k.apply_zero] at h
      refine hCO (y' := ⟨x, hx⟩) (hmem.2 ?_)
      have hr : ∀ a b : M, Relation.EqvGen (fun x y : M => x ∈ (𝓡∂ 3).boundary M ∧
          y ∈ connectedComponentIn ((𝓡∂ 3).boundary M) x) a b →
          connectedComponentIn ((𝓡∂ 3).boundary M) a =
            connectedComponentIn ((𝓡∂ 3).boundary M) b := by
        intro a b h
        induction h with
        | rel a b h => exact connectedComponentIn_eq h.2
        | refl => rfl
        | symm a b _ ih => exact ih.symm
        | trans a b c _ _ ih ih' => exact ih.trans ih'
      rw [connectedComponentIn_eq (hmem.1 hy'), hr _ _ (Quot.eqvGen_exact h)]
      exact mem_connectedComponentIn hx
    · exact eq_of_mk_eq h hx ▸ hx'
  refine eventually_of_mem ((isQuotientMap_quot_mk.isOpen_preimage.1 (hsat.symm ▸ hO)).mem_nhds
    (mem_image_of_mem _ (hCO (y' := ⟨y, hy⟩) mem_connectedComponent))) fun b hb z hzb => ?_
  have hz : z.1.proj ∈ O := hsat.subset (show Quot.mk _ z.1.proj ∈ _ from hzb ▸ hb)
  obtain ⟨⟨y', t⟩, ⟨hy', ht⟩, hzy⟩ := hz
  obtain ⟨w, hwy, hw⟩ := k.exists_lift_eq hzy.symm
  refine ⟨ConnectedComponents.mk w, ?_, (w, t), rfl, ht, hw⟩
  rw [cuspCone_mk, hwy]
  exact (Quot.sound ⟨hy, hmem.1 hy'⟩).symm

variable (x₀) in
/-- The projection of the completed cover onto the collapsed manifold. -/
def hatProj : C((k.ballSystem x₀).Hat, BoundaryCollapse M) where
  toFun := Sum.elim (fun z : CuspCover x₀ => Quot.mk _ z.1.proj) cuspCone
  continuous_toFun := continuous_def.2 fun V hV =>
    ⟨hV.preimage (continuous_quot_mk.comp
      ((isCoveringMap_coverProj x₀).continuous.comp continuous_subtype_val)),
      fun _ hc => mem_inf_of_left ⟨V, hV.mem_nhds hc, Subset.rfl⟩⟩

/-- The projection is invariant. -/
theorem hatProj_smul (p : FundamentalGroup M x₀) (x : (k.ballSystem x₀).Hat) :
    k.hatProj x₀ (p • x) = k.hatProj x₀ x := by
  rcases x with z | c
  · rfl
  · exact cuspCone_smul p c

/-- The ends are the open collar. -/
theorem mem_ends_iff {y : ↥((𝓡∂ 3).boundary M)ᶜ} :
    y ∈ (k.ballSystem x₀).ends (cuspProj x₀) ↔ y.1 ∈ k.nhd := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (k.mem_ball_iff_proj_mem z).1 (mem_iUnion.1 hz)
  · intro hy
    obtain ⟨z, rfl⟩ := cuspProj_surjective (x₀ := x₀) y
    exact ⟨z, mem_iUnion.2 ((k.mem_ball_iff_proj_mem z).2 hy), rfl⟩

omit [ConnectedSpace M] [T2Space M] in
/-- Outside the open collar the interior is compact. -/
theorem isCompact_setOf_notMem_nhd :
    IsCompact {y : ↥((𝓡∂ 3).boundary M)ᶜ | y.1 ∉ k.nhd} := by
  rw [IsEmbedding.subtypeVal.isCompact_iff]
  convert k.isOpen_image.isClosed_compl.isCompact using 1
  ext x
  exact ⟨fun ⟨y, hy, h⟩ => h ▸ hy,
    fun hx => ⟨⟨x, fun hb => hx (k.boundary_subset_nhd hb)⟩, hx, rfl⟩⟩

omit [CompactSpace M] [T2Space M] in
/-- Outside the open collar the interior is connected. -/
theorem isPreconnected_setOf_notMem_nhd :
    IsPreconnected {y : ↥((𝓡∂ 3).boundary M)ᶜ | y.1 ∉ k.nhd} := by
  classical
  set ρ : M → M := Function.extend k.toMap (fun q => k.toMap (q.1, 1)) id
  have hρk : ∀ q, ρ (k.toMap q) = k.toMap (q.1, 1) := fun q =>
    k.isClosedEmbedding.injective.extend_apply _ _ q
  have hρout : ∀ x ∉ range k.toMap, ρ x = x := fun x hx =>
    Function.extend_apply' _ _ _ fun ⟨q, hq⟩ => hx ⟨q, hq⟩
  have htop : ∀ x, x ∉ k.nhd → ρ x = x := fun x hx => by
    by_cases h : x ∈ range k.toMap
    · obtain ⟨q, rfl⟩ := h
      have h1 : q.2 = 1 :=
        Subtype.ext (le_antisymm q.2.2.2 (not_lt.1 fun hlt => hx ⟨q, hlt, rfl⟩))
      rw [hρk, ← h1]
    · exact hρout x h
  have h1 : ContinuousOn ρ (range k.toMap) := by
    rw [← image_univ, k.isClosedEmbedding.isInducing.continuousOn_image_iff, continuousOn_univ]
    have hc : Continuous fun q : ↥((𝓡∂ 3).boundary M) × I => k.toMap (q.1, 1) := by fun_prop
    exact hc.congr fun q => (hρk q).symm
  have h2 : ContinuousOn ρ k.nhdᶜ := continuousOn_id.congr htop
  have hρ : Continuous ρ := by
    refine continuousOn_univ.1 ((h1.union_of_isClosed h2 k.isClosedEmbedding.isClosed_range
      k.isOpen_image.isClosed_compl).mono fun x _ => ?_)
    by_cases hx : x ∈ k.nhd
    · obtain ⟨q, -, rfl⟩ := hx
      exact Or.inl (mem_range_self q)
    · exact Or.inr hx
  rw [← IsInducing.subtypeVal.isPreconnected_image]
  convert isPreconnected_range hρ using 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, htop _ hy⟩
  · rintro ⟨x, rfl⟩
    have hnot : ρ x ∉ k.nhd := fun h => by
      by_cases hx : x ∈ range k.toMap
      · obtain ⟨q, rfl⟩ := hx
        rw [hρk] at h
        obtain ⟨q', hq', he⟩ := h
        rw [k.isClosedEmbedding.injective he] at hq'
        exact lt_irrefl (1 : ℝ) hq'
      · rw [hρout x hx] at h
        obtain ⟨q, -, hq⟩ := h
        exact hx ⟨q, hq⟩
    exact ⟨⟨ρ x, fun hb => hnot (k.boundary_subset_nhd hb)⟩, hnot, rfl⟩

omit [ConnectedSpace M] [CompactSpace M] [T2Space M] in
/-- The interior has charts in the open half-space. -/
theorem exists_interior_chart (y : ↥((𝓡∂ 3).boundary M)ᶜ) :
    ∃ (U : Set ↥((𝓡∂ 3).boundary M)ᶜ) (φ : U → EuclideanHalfSpace 3),
      IsOpen U ∧ y ∈ U ∧ IsOpenEmbedding φ ∧ ∀ u, 0 < (φ u).1 0 := by
  set e := chartAt (EuclideanHalfSpace 3) y.1
  have hv : IsOpenEmbedding (Subtype.val : ↥((𝓡∂ 3).boundary M)ᶜ → M) :=
    (isClosed_modelBoundary (M := M)).isOpen_compl.isOpenEmbedding_subtypeVal
  let U : Set ↥((𝓡∂ 3).boundary M)ᶜ := Subtype.val ⁻¹' e.source
  refine ⟨U, fun u => e u.1.1, e.open_source.preimage continuous_subtype_val,
    mem_chart_source _ y.1,
    e.isOpenEmbedding_restrict.comp (f := fun u : U => (⟨u.1.1, u.2⟩ : e.source)) ?_, fun u => ?_⟩
  · refine IsOpenEmbedding.of_comp _ e.open_source.isOpenEmbedding_subtypeVal ?_
    exact hv.comp (e.open_source.preimage continuous_subtype_val).isOpenEmbedding_subtypeVal
  · exact lt_of_le_of_ne (e u.1.1).2 fun h =>
      u.1.2 ((Brouwer.isBoundaryPoint_halfSpace_iff e u.2).2 h.symm)

/-- **Relative cycles are detected at one point outside the ends.** -/
theorem exists_eq_add_of_local {x : ↥((𝓡∂ 3).boundary M)ᶜ}
    (hx : x ∉ (k.ballSystem x₀).ends (cuspProj x₀)) (z : SChain ↥((𝓡∂ 3).boundary M)ᶜ 3)
    (hz : ∀ τ ∈ (sbdry _ 2 z).support, range τ ⊆ (k.ballSystem x₀).ends (cuspProj x₀))
    (hloc : ∃ (b : SChain ↥((𝓡∂ 3).boundary M)ᶜ 4) (e : SChain ↥((𝓡∂ 3).boundary M)ᶜ 3),
      z = sbdry _ 3 b + e ∧ ∀ τ ∈ e.support, x ∉ range τ) :
    ∃ (b : SChain ↥((𝓡∂ 3).boundary M)ᶜ 4) (e : SChain ↥((𝓡∂ 3).boundary M)ᶜ 3),
      z = sbdry _ 3 b + e ∧
        ∀ τ ∈ e.support, range τ ⊆ (k.ballSystem x₀).ends (cuspProj x₀) := by
  have he : ((k.ballSystem x₀).ends (cuspProj x₀))ᶜ =
      {y : ↥((𝓡∂ 3).boundary M)ᶜ | y.1 ∉ k.nhd} := Set.ext fun y => not_congr k.mem_ends_iff
  exact exists_eq_sbdry_add_of_local exists_interior_chart
    (he ▸ k.isCompact_setOf_notMem_nhd) (he ▸ k.isPreconnected_setOf_notMem_nhd) hx z hz hloc

end Collar

end Ptolemy

end
