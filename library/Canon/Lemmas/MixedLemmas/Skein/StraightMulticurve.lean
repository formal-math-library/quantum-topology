/-
Link diagrams without crossings and without trivial loops are smooth relative multicurves.
-/
import Canon.Lemmas.SurfaceDiagram.SmoothMulticurve
import Canon.Lemmas.MixedLemmas.Skein.StraightCurves
import Canon.Lemmas.Topology.FiniteUnionComponents
import Canon.Surface.SmoothRelMulticurve

/-!
# Diagrams without crossings as smooth relative multicurves

A link diagram without crossings on a surface with boundary is a disjoint union of smooth simple
closed curves and of smooth arcs which leave the boundary transversally.  If no component bounds a
smooth disc, it is a smooth relative multicurve.

## Main results

* `MixedLemmas.Skein.exists_isStraightSystem`: a compact set which is an arc or the end of an arc
  near each point is a system of curves with straight ends.
* `MixedLemmas.Skein.isSmoothRelMulticurve_of_isMulticurveOf`: the multicurves among the link
  diagrams are smooth relative multicurves.
-/

open scoped Manifold ContDiff Topology
open Set Surface _root_.Skein Skein.SurfaceDiagram Skein.RelFibred

noncomputable section

namespace MixedLemmas.Skein

universe u

variable {F : Type u} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A compact set which is an arc or the end of an arc near each of its points is a system of
curves with straight ends. -/
theorem exists_isStraightSystem {K : Set F} (hK : IsCompact K)
    (h : ∀ p ∈ K, IsArcAt K p ∨ IsEndAt K p) :
    ∃ (χ : {p // IsEndAt K p} → OpenPartialHomeomorph F (EuclideanHalfSpace 2)) (δ : ℝ),
      IsStraightSystem K χ δ := by
  have hfin : {p | IsEndAt K p}.Finite :=
    finite_setOf_isEndAt hK fun p hp => (h p hp).imp_right .inr
  have : Finite {p // IsEndAt K p} := hfin.to_subtype
  choose e he hpe hp0 heK using fun p : {p // IsEndAt K p} => isEndAt_iff.1 p.2
  obtain ⟨U, hU, hd⟩ := hfin.t2_separation
  set χ := fun p : {p // IsEndAt K p} => (e p).restrOpen (U p) (hU p).2
  have hsrc : ∀ p, (χ p).source = (e p).source ∩ U p := fun p => (e p).restrOpen_source _ _
  have hps : ∀ p : {p // IsEndAt K p}, (p : F) ∈ (χ p).source := fun p =>
    (hsrc p).symm ▸ ⟨hpe p, (hU p).1⟩
  have h00 : halfPoint 0 0 = 0 := by
    apply Subtype.ext
    ext i
    fin_cases i
    exacts [(halfPoint_val_zero 0 0).trans (max_self 0), halfPoint_val_one 0 0]
  have hev : ∀ᶠ q in 𝓝 ((0, 0) : ℝ × ℝ), ∀ p, halfPoint q.1 q.2 ∈ (χ p).target := by
    refine Filter.eventually_all.2 fun p => continuous_halfPoint.continuousAt.eventually_mem
      ((χ p).open_target.mem_nhds ?_)
    rw [h00, ← hp0 p]
    exact (χ p).map_source (hps p)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hmt : ∀ p x y, x ≤ r / 2 → |y| ≤ r / 2 → halfPoint x y ∈ (χ p).target := by
    intro p x y hx hy
    have h1 : halfPoint x y = halfPoint (max x 0) y := by
      ext i
      fin_cases i <;> simp [halfPoint]
    rw [h1]
    refine hball (y := (max x 0, y)) ?_ p
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
      abs_of_nonneg (le_max_right _ _)]
    exact max_lt (max_lt (by linarith) hr) (by linarith)
  refine ⟨χ, r / 2, hK, fun p => (he p).restrOpen _ _, fun p q hpq => ?_, half_pos hr, hmt,
    fun p x y hx hxr hy => ?_, fun p hp hne => (h p hp).resolve_right fun hpe' => ?_⟩
  · change Disjoint (χ p).source (χ q).source
    rw [hsrc, hsrc]
    exact (hd p.2 q.2 fun h' => hpq (Subtype.ext h')).mono inter_subset_right inter_subset_right
  · have ht := hmt p x y hxr hy
    have h1 := (χ p).map_target ht
    have h2 : (e p ((χ p).symm (halfPoint x y))) = halfPoint x y := (χ p).right_inv ht
    rw [hsrc] at h1
    rw [heK p _ h1.1, h2, halfPoint_val_one]
  · refine hne ⟨p, hpe'⟩ ?_
    have h1 := (χ ⟨p, hpe'⟩).left_inv (hps ⟨p, hpe'⟩)
    rw [h00, ← hp0 ⟨p, hpe'⟩]
    exact h1.symm

omit [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- A curve whose depth in a half-plane chart has nonzero derivative at a boundary point is
transverse to the boundary there. -/
theorem mfderivWithin_notMem_boundaryTangentSpace
    {e : OpenPartialHomeomorph F (EuclideanHalfSpace 2)} (he : IsSmoothChart (𝓡∂ 2) e)
    {c : ℝ → F} {t d : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hc : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) c (Icc 0 1) t) (hs : c t ∈ e.source)
    (h : HasDerivWithinAt (fun u => (e (c u)).1 0) d (Icc 0 1) t) (hd : d ≠ 0) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) c (Icc 0 1) t (1 : ℝ) ∉
      Manifold.boundaryTangentSpace (𝓡∂ 2) (c t) := by
  intro hv
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) t :=
    (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt
  have h1 := mfderiv_comp_mfderivWithin t (((contMDiffOn_inwardCoord he _ hs).contMDiffAt
    (e.open_source.mem_nhds hs)).mdifferentiableAt (by simp)) hc hu
  have h2 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ((fun y => (e y).1 0) ∘ c) (Icc 0 1) t =
      ContinuousLinearMap.toSpanSingleton ℝ d :=
    h.hasFDerivWithinAt.hasMFDerivWithinAt.mfderivWithin hu
  rw [h2] at h1
  have h3 : d = (0 : ℝ) := (one_mul d).symm.trans ((DFunLike.congr_fun h1 (1 : ℝ)).trans
    (mfderiv_inwardCoord_eq_zero he hs hv))
  exact hd h3

/-- **The curves of a system with straight ends form a smooth relative multicurve** if no loop
bounds a smooth disc. -/
theorem IsStraightParam.isSmoothRelMulticurve {ι : Type*} {C : Set F}
    {χ : ι → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {δ η : ℝ} {n m : ℕ}
    {ℓ : Fin n → ℝ → F} {γ : Fin m → ℝ → F} {τ : Fin m × Bool → ι} (h : IsStraightSystem C χ δ)
    (hp : IsStraightParam C χ δ ℓ γ τ η) (hd : ∀ i, ¬ BoundsSmoothDisk (range (ℓ i))) :
    IsSmoothRelMulticurve (C ∩ (𝓡∂ 2).boundary F) C := by
  have hδ := h.pos
  have h0 : |(0 : ℝ)| ≤ δ := by simpa using hδ.le
  have hη := hp.pos
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hstart : ∀ k, γ k 0 = (χ (τ (k, false))).symm (halfPoint 0 0) := fun k => by
    obtain ⟨c, -, -, hc⟩ := hp.start k
    rw [hc 0 ⟨le_rfl, hη.le⟩, mul_zero]
  have hstop : ∀ k, γ k 1 = (χ (τ (k, true))).symm (halfPoint 0 0) := fun k => by
    obtain ⟨c, -, -, hc⟩ := hp.stop k
    have h1 := hc 0 ⟨le_rfl, hη.le⟩
    rwa [mul_zero, sub_zero] at h1
  have hend : ∀ i, ∃ k,
      (χ i).symm (halfPoint 0 0) = γ k 0 ∨ (χ i).symm (halfPoint 0 0) = γ k 1 := by
    intro i
    obtain ⟨⟨k, b⟩, rfl⟩ := hp.bijective.2 i
    cases b
    exacts [⟨k, .inl (hstart k).symm⟩, ⟨k, .inr (hstop k).symm⟩]
  have hbd : ∀ i, (χ i).symm (halfPoint 0 0) ∈ (𝓡∂ 2).boundary F := fun i =>
    ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).2 fun h' =>
      lt_irrefl _ ((isInteriorPoint_symm_halfPoint_iff le_rfl (h.mem_target i _ _ hδ.le h0)).1 h')
  have hint : ∀ p ∈ C, (∀ k, p ≠ γ k 0 ∧ p ≠ γ k 1) → (𝓡∂ 2).IsInteriorPoint p := fun p hpC hne =>
    isInteriorPoint_of_isArcAt (h.arc p hpC fun i hi => by
      obtain ⟨k, hk | hk⟩ := hend i
      exacts [(hne k).1 (hi.trans hk), (hne k).2 (hi.trans hk)])
  have hγb : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, γ k t ∈ (𝓡∂ 2).boundary F ↔ t = 0 ∨ t = 1 := by
    intro k t ht
    constructor
    · intro hb
      by_contra hne
      rw [not_or] at hne
      refine ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1 hb (hint _ ?_ fun k' => ⟨?_, ?_⟩)
      · rw [hp.cover]
        exact Or.inr (mem_iUnion.2 ⟨k, t, ht, rfl⟩)
      · exact fun he => hne.1 (hp.arc_injective k k' t ht 0 h01 he).2
      · exact fun he => hne.2 (hp.arc_injective k k' t ht 1 h11 he).2
    · rintro (rfl | rfl)
      exacts [hstart k ▸ hbd _, hstop k ▸ hbd _]
  have htr : ∀ k, ∀ e ∈ ({0, 1} : Set ℝ), mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ k) (Icc 0 1) e (1 : ℝ) ∉
      Manifold.boundaryTangentSpace (𝓡∂ 2) (γ k e) := by
    rintro k e (rfl | rfl)
    · obtain ⟨c, hc0, hcη, hc⟩ := hp.start k
      refine mfderivWithin_notMem_boundaryTangentSpace (h.isSmoothChart (τ (k, false))) h01
        ((hp.contMDiffOn_arc k 0 h01).mdifferentiableWithinAt (by simp)) ?_
        (((hasDerivAt_id (0 : ℝ)).const_mul c).hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_)
        (by simpa using hc0.ne')
      · rw [hstart]
        exact (χ _).map_target (h.mem_target _ _ _ hδ.le h0)
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hη)]
          with u hu hu'
        have h1 : c * u ≤ δ := (mul_le_mul_of_nonneg_left (le_of_lt hu') hc0.le).trans hcη
        rw [hc u ⟨hu.1, le_of_lt hu'⟩, (χ _).right_inv (h.mem_target _ _ _ h1 h0),
          halfPoint_val_zero, max_eq_left (mul_nonneg hc0.le hu.1), id]
      · rw [hstart, (χ _).right_inv (h.mem_target _ _ _ hδ.le h0), halfPoint_val_zero]
        simp
    · obtain ⟨c, hc0, hcη, hc⟩ := hp.stop k
      refine mfderivWithin_notMem_boundaryTangentSpace (h.isSmoothChart (τ (k, true))) h11
        ((hp.contMDiffOn_arc k 1 h11).mdifferentiableWithinAt (by simp)) ?_
        ((((hasDerivAt_id (1 : ℝ)).const_sub 1).const_mul c).hasDerivWithinAt.congr_of_eventuallyEq
          ?_ ?_) (by simpa using hc0.ne')
      · rw [hstop]
        exact (χ _).map_target (h.mem_target _ _ _ hδ.le h0)
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (Ioi_mem_nhds (sub_lt_self 1 hη))] with u hu hu'
        have hu0 : 0 ≤ 1 - u := sub_nonneg.2 hu.2
        have hu1 : 1 - u ≤ η := by linarith [show 1 - η < u from hu']
        have h1 : c * (1 - u) ≤ δ := (mul_le_mul_of_nonneg_left hu1 hc0.le).trans hcη
        have h2 := hc (1 - u) ⟨hu0, hu1⟩
        rw [sub_sub_cancel] at h2
        rw [h2, (χ _).right_inv (h.mem_target _ _ _ h1 h0), halfPoint_val_zero,
          max_eq_left (mul_nonneg hc0.le hu0), id]
      · rw [hstop, (χ _).right_inv (h.mem_target _ _ _ hδ.le h0), halfPoint_val_zero]
        simp
  refine ⟨n, m, fun i => range (ℓ i), γ, fun i => ⟨⟨ℓ i, hp.contMDiff_loop i, hp.periodic i,
    fun t => ?_, fun t t' he => ?_, fun t => ?_, rfl⟩, hd i⟩, fun k => ⟨hp.contMDiffOn_arc k,
    fun t ht => ?_, fun t ht t' ht' he => (hp.arc_injective k k t ht t' ht' he).2, hγb k, htr k⟩,
    fun i j hij => ?_, fun i j hij => ?_, fun i k => ?_, hp.cover, ?_⟩
  · exact Manifold.clm_real_injective_of_ne_zero (E := EuclideanSpace ℝ (Fin 2))
      (hp.loop_regular i t)
  · exact (hp.loop_injective i i t' t he.symm).2
  · refine hint _ ?_ fun k => ⟨hp.loop_ne_arc i k t 0 h01, hp.loop_ne_arc i k t 1 h11⟩
    rw [hp.cover]
    exact Or.inl (mem_iUnion.2 ⟨i, t, rfl⟩)
  · intro h1
    by_cases ht' : t ∈ ({0, 1} : Set ℝ)
    · refine htr k t ht' ?_
      rw [h1]
      exact Submodule.zero_mem _
    · have h2 : t ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne ht.1 fun h' => ht' (Or.inl h'.symm), lt_of_le_of_ne ht.2 fun h' =>
          ht' (Or.inr h')⟩
      rw [mfderivWithin_of_mem_nhds (Icc_mem_nhds h2.1 h2.2)] at h1
      exact hp.arc_regular k t h2 h1
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    exact hij (hp.loop_injective i j s t ht.symm).1
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, he⟩
    exact hij (hp.arc_injective i j s hs t ht he.symm).1
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨s, rfl⟩ ⟨t, ht, he⟩
    exact hp.loop_ne_arc i k s t ht he.symm
  · ext x
    constructor
    · rintro ⟨hxC, hxb⟩
      by_contra hne
      refine ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1 hxb (hint x hxC fun k => ?_)
      exact ⟨fun he => hne ⟨k, .inl he.symm⟩, fun he => hne ⟨k, .inr he.symm⟩⟩
    · rintro ⟨k, rfl | rfl⟩
      · refine ⟨?_, (hγb k 0 h01).2 (.inl rfl)⟩
        rw [hp.cover]
        exact Or.inr (mem_iUnion.2 ⟨k, 0, h01, rfl⟩)
      · refine ⟨?_, (hγb k 1 h11).2 (.inr rfl)⟩
        rw [hp.cover]
        exact Or.inr (mem_iUnion.2 ⟨k, 1, h11, rfl⟩)

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Each loop of a system of curves with straight ends is a connected component of the system. -/
theorem IsStraightParam.connectedComponentIn_eq {ι : Type*} {C : Set F}
    {χ : ι → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {δ η : ℝ} {n m : ℕ}
    {ℓ : Fin n → ℝ → F} {γ : Fin m → ℝ → F} {τ : Fin m × Bool → ι}
    (hp : IsStraightParam C χ δ ℓ γ τ η) (i : Fin n) (s : ℝ) :
    connectedComponentIn C (ℓ i s) = range (ℓ i) := by
  set K : Fin n ⊕ Fin m → Set F := Sum.elim (fun i => range (ℓ i)) fun k => γ k '' Icc 0 1
  have hC : C = ⋃ q, K q := by rw [hp.cover, iUnion_sum]; rfl
  have hconn : ∀ q, IsConnected (K q) := by
    rintro (i | k)
    · exact isConnected_range (hp.contMDiff_loop i).continuous
    · exact (isConnected_Icc zero_le_one).image _ (hp.contMDiffOn_arc k).continuousOn
  have hcl : ∀ q, IsClosed (K q) := by
    rintro (i | k)
    · exact (Function.Periodic.compact_of_continuous (hp.periodic i) one_ne_zero
        (hp.contMDiff_loop i).continuous).isClosed
    · exact (isCompact_Icc.image_of_continuousOn (hp.contMDiffOn_arc k).continuousOn).isClosed
  have hdis : Pairwise (Function.onFun Disjoint K) := by
    rintro (i | k) (i' | k') hne <;> refine Set.disjoint_left.2 ?_
    · rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
      exact hne (congrArg _ (hp.loop_injective i i' s t ht.symm).1)
    · rintro _ ⟨s, rfl⟩ ⟨t, ht, he⟩
      exact hp.loop_ne_arc i k' s t ht he.symm
    · rintro _ ⟨t, ht, rfl⟩ ⟨s, he⟩
      exact hp.loop_ne_arc i' k s t ht he
    · rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, he⟩
      exact hne (congrArg _ (hp.arc_injective k k' s hs t ht he.symm).1)
  rw [hC]
  exact connectedComponentIn_iUnion_eq_of_pairwise_disjoint hconn hcl hdis (i := .inl i)
    (mem_range_self s)

/-- **The multicurves among the link diagrams are smooth relative multicurves**: a link diagram
without crossings none of whose components bounds a smooth disc is one, and its end points are its
points on the boundary. -/
theorem isSmoothRelMulticurve_of_isMulticurveOf {B : Set F} {D : SurfaceDiagram B}
    (hD : IsMulticurveOf BoundsSmoothDisk D) :
    IsSmoothRelMulticurve (D.carrier ∩ (𝓡∂ 2).boundary F) D.carrier := by
  have hloc : ∀ p ∈ D.carrier, IsArcAt D.carrier p ∨ IsEndAt D.carrier p := fun p hp =>
    (D.local_model p hp).imp_right fun h => h.resolve_left fun hc =>
      notMem_empty p (hD.1 ▸ (show p ∈ D.crossings from hc))
  have hfin := finite_setOf_isEndAt D.isCompact_carrier fun p hp => (hloc p hp).imp_right .inr
  have : Finite {p // IsEndAt D.carrier p} := hfin.to_subtype
  obtain ⟨χ, δ, h⟩ := exists_isStraightSystem D.isCompact_carrier hloc
  obtain ⟨n, m, ℓ, γ, τ, η, hp⟩ := h.exists_param
  refine hp.isSmoothRelMulticurve h fun i hi => ?_
  have hℓ : ℓ i 0 ∈ D.carrier := by
    rw [hp.cover]
    exact Or.inl (mem_iUnion.2 ⟨i, 0, rfl⟩)
  refine hD.2 _ hℓ ?_
  rwa [hp.connectedComponentIn_eq]

end MixedLemmas.Skein
