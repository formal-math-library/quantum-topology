import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.HandleCutGlue
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSide
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CutHomeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.HandleWall
import Canon.Other.Proofs.Manifold.ThreeManifold.Incompressible

/-!
# A meridian disc as a surface to cut along

In a compact side read as a manifold with boundary the disc of a meridian chart is a smooth
two-sided π₁-injective surface that meets the boundary, and it has a slab that is vertical in the
chart. So what is left off the open unit slab is homeomorphic to the cut side.

## Main results

* `Canon.Chartwise.IsHandleCut.exists_cutFrame_disc`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type*} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h h₁ : N → ℝ}
  {e : OpenPartialHomeomorph (ℂ × ℝ) N} {τ : ℝ}

/-- The disc of a cut, read in the side as a manifold with boundary, is a surface with a slab
whose core is homeomorphic to the cut side. -/
theorem IsHandleCut.exists_cutFrame_disc (hc : IsHandleCut h e τ h₁) (he : IsMeridianChart h e)
    (hh : IsCompactSide h) [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ h x}]
    [IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ h x}]
    (hval : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : {x // 0 ≤ h x} → N))
    (hbd : manifoldBoundary 3 {x // 0 ≤ h x} = {x : {x // 0 ≤ h x} | h x = 0})
    (hinv : ∀ r : N → {x // 0 ≤ h x}, (∀ x : {x // 0 ≤ h x}, r x = x) →
      ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ r {x | 0 ≤ h x}) :
    ∃ (S : Set {x // 0 ≤ h x}) (D : CutFrame S), IsSmoothTwoSidedSurface S ∧ IsPi1Injective S ∧
      (∀ x ∈ S, (connectedComponentIn S x ∩ manifoldBoundary 3 {x // 0 ≤ h x}).Nonempty) ∧
      Nonempty (D.cutCore ≃ₜ {x // 0 ≤ h₁ x}) ∧ Nonempty (closedBall (0 : ℂ) 1 ≃ₜ S) := by
  classical
  let M := {x // 0 ≤ h x}
  have hτ := hc.pos
  have : CompactSpace M := isCompact_iff_compactSpace.1 hh.isCompact
  have hX : IsClosed {x | 0 ≤ h x} := isClosed_le continuous_const hh.contMDiff.continuous
  have hdisc : (0 : ℝ) ≤ h (e ((0 : ℂ), (0 : ℝ))) :=
    (he.nonneg_iff (he.disc_subset ⟨mem_closedBall_self zero_le_one, mem_singleton _⟩)).2 (by simp)
  obtain ⟨σ, hτσ, hσ, hσX⟩ := hc.exists_band he hX ⟨univ, isOpen_univ, univ_inter _⟩ hdisc
  let x₀ : M := ⟨e ((0 : ℂ), (0 : ℝ)), hdisc⟩
  let r : N → M := fun y => if hy : 0 ≤ h y then ⟨y, hy⟩ else x₀
  have hr : ∀ x : M, r x = x := fun x => dif_pos x.2
  let L : ℂ × ℝ → M := fun p => r (e p)
  have hL : ∀ {p}, p ∈ e.source → ‖p.1‖ ≤ 1 → (L p : N) = e p := fun {p} hp hp1 =>
    congrArg Subtype.val (dif_pos ((he.nonneg_iff hp).2 hp1))
  let w : M → ℂ := fun x => (e.symm x.1).1
  let U : Set M := Subtype.val ⁻¹' e.target
  let f : M → ℝ := fun x => (e.symm x.1).2
  have hU : IsOpen U := e.open_target.preimage continuous_subtype_val
  have hw : ∀ x ∈ U, ‖w x‖ ≤ 1 ∧ L (w x, f x) = x ∧ (h x.1 = 0 ↔ ‖w x‖ = 1) := fun x hx => by
    have hp := e.map_target hx
    have hpx : e (e.symm x.1) = x := e.right_inv hx
    refine ⟨(he.nonneg_iff hp).1 (hpx.symm ▸ x.2), ?_, hpx ▸ he.eq_zero_iff _ hp⟩
    show r (e (e.symm x.1)) = x
    rw [hpx, hr]
  have hLU : ∀ {p}, p ∈ e.source → ‖p.1‖ ≤ 1 → L p ∈ U ∧ w (L p) = p.1 ∧ f (L p) = p.2 :=
    fun {p} hp hp1 => by
      have h1 : e.symm (L p).1 = p := by rw [hL hp hp1, e.left_inv hp]
      refine ⟨?_, congrArg Prod.fst h1, congrArg Prod.snd h1⟩
      show (L p).1 ∈ e.target
      rw [hL hp hp1]
      exact e.map_source hp
  have hf : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f U :=
    (contDiff_snd.contMDiff.comp_contMDiffOn he.contMDiffOn_symm).comp hval.contMDiffOn
      fun x hx => hx
  have hrs : ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ r {x | 0 ≤ h x} := hinv r hr
  have hband : ∀ {v : ℂ} {t : ℝ}, ‖v‖ ≤ 1 → |t| ≤ τ → (v, t) ∈ e.source := fun {v t} hv ht =>
    hσ ⟨mem_closedBall_zero_iff.2 hv, abs_le.1 (ht.trans hτσ.le)⟩
  set S : Set M := {x ∈ U | f x = 0} with hSdef
  have hS0 : ∀ {v : ℂ}, ‖v‖ ≤ 1 → L (v, 0) ∈ S := fun {v} hv => by
    obtain ⟨h1, -, h3⟩ := hLU (p := (v, 0)) (hband hv (by simp [hτ.le])) hv
    exact ⟨h1, h3⟩
  have hSw : ∀ x ∈ S, ‖w x‖ ≤ 1 ∧ L (w x, 0) = x := fun x hx => by
    obtain ⟨h1, h2, -⟩ := hw x hx.1
    rw [hx.2] at h2
    exact ⟨h1, h2⟩
  have hLc : ContinuousOn L {p | ‖p.1‖ ≤ 1 ∧ p ∈ e.source} := hrs.continuousOn.comp
    (e.continuousOn.mono fun p hp => hp.2) fun p hp => (he.nonneg_iff hp.2).2 hp.1
  -- the disc
  let d : closedBall (0 : ℂ) 1 ≃ₜ S :=
    { toFun := fun v => ⟨L (v, 0), hS0 (mem_closedBall_zero_iff.1 v.2)⟩
      invFun := fun x => ⟨w x, mem_closedBall_zero_iff.2 (hSw x x.2).1⟩
      left_inv := fun v => Subtype.ext (hLU (p := ((v : ℂ), 0))
        (hband (mem_closedBall_zero_iff.1 v.2) (by simp [hτ.le]))
        (mem_closedBall_zero_iff.1 v.2)).2.1
      right_inv := fun x => Subtype.ext (hSw x x.2).2
      continuous_toFun := Continuous.subtype_mk (hLc.comp_continuous (by fun_prop) fun v =>
        ⟨mem_closedBall_zero_iff.1 v.2,
          hband (mem_closedBall_zero_iff.1 v.2) (by simp [hτ.le])⟩) _
      continuous_invFun := Continuous.subtype_mk (continuous_fst.comp
        (e.continuousOn_symm.comp_continuous
          (continuous_subtype_val.comp continuous_subtype_val) fun x => x.2.1)) _ }
  have hScl : IsClosed S := by
    have : IsCompact (univ : Set S) := by
      rw [← d.surjective.range_eq]
      exact isCompact_range d.continuous
    exact (isCompact_iff_isCompact_univ.2 this).isClosed
  have hreg : ∀ x ∈ S, ∃ v : EuclideanSpace ℝ (Fin 3), (x ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f x v ≠ (0 : ℝ) := fun x hx => by
    obtain ⟨hw1, hwx⟩ := hSw x hx
    set u : ℝ → M := fun t => L (w x, t)
    have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), (w x, t) ∈ e.source :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (e.open_source.mem_nhds (hband hw1 (by simp [hτ.le])))
    have hu : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ u 0 := by
      have h1 : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun t : ℝ => e (w x, t))
          {t | (w x, t) ∈ e.source} :=
        he.contMDiffOn.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
          fun t ht => ht
      exact (hrs.comp h1 fun t ht => (he.nonneg_iff ht).2 hw1).contMDiffAt hmem
    refine ⟨mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) u 0 (1 : ℝ), fun hb => ?_, ?_⟩
    · have hmd := hu.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
      have hd : HasDerivAt (fun t => extChartAt (𝓡∂ 3) (u 0) (u t))
          (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ) (𝓡∂ 3) u 0 (1 : ℝ)) 0 := by
        have h1 := hmd.hasMFDerivAt.2
        simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
          PartialEquiv.refl_coe, modelWithCornersSelf_coe, range_id] at h1
        exact HasFDerivAt.hasDerivAt (f' := (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
          mfderiv 𝓘(ℝ) (𝓡∂ 3) u 0)) (h1.hasFDerivAt univ_mem)
      have hl := (EuclideanSpace.proj (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0 hd
      have h0 : (extChartAt (𝓡∂ 3) (u 0) (u 0)) 0 = 0 := by
        have hb' : (𝓡∂ 3).IsBoundaryPoint (u 0) := by
          rw [show u 0 = x from hwx]
          exact hb
        rw [ModelWithCorners.isBoundaryPoint_iff,
          frontier_range_modelWithCornersEuclideanHalfSpace] at hb'
        exact hb'.symm
      have hmin : IsLocalMin (fun t => extChartAt (𝓡∂ 3) (u 0) (u t) 0) 0 :=
        Filter.Eventually.of_forall fun t => by
          show extChartAt (𝓡∂ 3) (u 0) (u 0) 0 ≤ _
          rw [h0]
          exact (chartAt (EuclideanHalfSpace 3) (u 0) (u t)).2
      exact hmin.hasDerivAt_eq_zero hl
    · have hfu : f ∘ u =ᶠ[𝓝 0] id := hmem.mono fun t ht => (hLU ht hw1).2.2
      have hx' : u 0 ∈ U := (show u 0 = x from hwx) ▸ hx.1
      have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (f ∘ u) 0
          ((mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (u 0)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) u 0)) :=
        (((hf.contMDiffAt (hU.mem_nhds hx')).mdifferentiableAt (by simp)).hasMFDerivAt).comp 0
          ((hu.mdifferentiableAt (by simp)).hasMFDerivAt)
      have h2 := hasMFDerivAt_unique h1 ((hasMFDerivAt_id 0).congr_of_eventuallyEq hfu)
      have h3 := DFunLike.congr_fun h2 (1 : ℝ)
      rw [show u 0 = x from hwx] at h3
      intro h0
      exact one_ne_zero (α := ℝ) (h3.symm.trans h0)
  have hSS : IsSmoothTwoSidedSurface S := ⟨hScl, U, f, hU, hf, rfl, hreg⟩
  -- the slab of the chart
  have hsrc : ∀ (x : S) {t : ℝ}, |t| ≤ 1 → (w x, τ * t) ∈ e.source := fun x t ht =>
    hband (hSw x x.2).1 (by rw [abs_mul, abs_of_pos hτ]; exact mul_le_of_le_one_right hτ.le ht)
  let K : S × Icc (-1 : ℝ) 1 → M := fun q => L (w q.1, τ * q.2)
  have hwc : Continuous fun x : S => w x := continuous_fst.comp
    (e.continuousOn_symm.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
      fun x => x.2.1)
  have hKc : Continuous K := hLc.comp_continuous
    ((hwc.comp continuous_fst).prodMk (continuous_const.mul
      (continuous_subtype_val.comp continuous_snd)))
    fun q => ⟨(hSw q.1 q.1.2).1, hsrc q.1 (abs_le.2 q.2.2)⟩
  have hKfw : ∀ q, K q ∈ U ∧ w (K q) = w q.1 ∧ f (K q) = τ * q.2 := fun q =>
    hLU (hsrc q.1 (abs_le.2 q.2.2)) (hSw q.1 q.1.2).1
  have hKi : Injective K := fun p q hpq => by
    obtain ⟨-, h1, h2⟩ := hKfw p
    obtain ⟨-, h3, h4⟩ := hKfw q
    rw [hpq] at h1 h2
    refine Prod.ext (d.symm.injective (Subtype.ext (h1.symm.trans h3))) (Subtype.ext ?_)
    exact mul_left_cancel₀ hτ.ne' (h2.symm.trans h4)
  have : CompactSpace S := d.compactSpace
  have hopen : ∀ {a : ℝ}, a ≤ τ →
      IsOpen (Subtype.val ⁻¹' (e '' (closedBall 0 1 ×ˢ Ioo (-a) a)) : Set M) := fun {a} ha =>
    he.isOpen_preimage_band hσ subset_rfl (ha.trans hτσ.le)
  let k : S × Ioo (-1 : ℝ) 1 → M := fun q => K (q.1, ⟨q.2, Ioo_subset_Icc_self q.2.2⟩)
  have himg : ∀ {a : ℝ}, a ≤ 1 → k '' {q | |(q.2 : ℝ)| < a} =
      Subtype.val ⁻¹' (e '' (closedBall 0 1 ×ˢ Ioo (-(τ * a)) (τ * a))) := fun {a} ha => by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨(w q.1, τ * q.2), ⟨mem_closedBall_zero_iff.2 (hSw q.1 q.1.2).1, abs_lt.1 ?_⟩,
        (hL (hsrc q.1 (abs_le.2 (Ioo_subset_Icc_self q.2.2))) (hSw q.1 q.1.2).1).symm⟩
      show |τ * (q.2 : ℝ)| < τ * a
      rw [abs_mul, abs_of_pos hτ]
      exact mul_lt_mul_of_pos_left hq hτ
    · rintro ⟨⟨v, t⟩, ⟨hv, ht⟩, hvt⟩
      have hv' := mem_closedBall_zero_iff.1 hv
      have ht' : |t / τ| < a := by
        rw [abs_div, abs_of_pos hτ, div_lt_iff₀ hτ, mul_comm]
        exact abs_lt.2 ht
      refine ⟨(d ⟨v, hv⟩, ⟨t / τ, abs_lt.1 (ht'.trans_le ha)⟩), ht', ?_⟩
      have h1 : w (d ⟨v, hv⟩) = v := congrArg Subtype.val (d.symm_apply_apply ⟨v, hv⟩)
      refine Subtype.ext ?_
      show (L (w (d ⟨v, hv⟩), τ * (t / τ)) : N) = x
      rw [h1, mul_div_cancel₀ _ hτ.ne', ← hvt]
      exact hL (hband hv' ((mul_lt_of_lt_one_right hτ ((ht'.trans_le ha))).le.trans' (by
        rw [abs_div, abs_of_pos hτ, mul_div_cancel₀ _ hτ.ne']))) hv'
  have hk : IsOpenEmbedding k := by
    refine ⟨(hKc.isClosedEmbedding hKi).isEmbedding.comp
      (IsEmbedding.id.prodMap (IsEmbedding.inclusion Ioo_subset_Icc_self)), ?_⟩
    rw [← image_univ, ← eq_univ_of_forall
      (s := {q : S × Ioo (-1 : ℝ) 1 | |(q.2 : ℝ)| < 1}) fun q => abs_lt.2 q.2.2, himg le_rfl]
    exact hopen (mul_one τ).le
  obtain ⟨D, δ, hδ, hδ3, hD⟩ := exists_cutFrame_of_product hScl hU hf rfl hreg hτ hk
    (range_subset_iff.2 fun q => (hKfw _).1) (r := fun x => L (w x, 0))
    (hLc.comp ((continuous_fst.comp_continuousOn (e.continuousOn_symm.comp
        continuous_subtype_val.continuousOn fun x hx => hx)).prodMk continuousOn_const)
      (fun x hx => ⟨(hw x hx).1, hband (hw x hx).1 (by simp [hτ.le])⟩)
      |>.mono (range_subset_iff.2 fun q => (hKfw _).1))
    (fun s t => by
      obtain ⟨-, h1, h2⟩ := hKfw (s, ⟨t, Ioo_subset_Icc_self t.2⟩)
      exact ⟨by rw [h1]; exact (hSw s s.2).2, h2⟩)
    (fun s => by
      show L (w s, τ * 0) = s
      rw [mul_zero]
      exact (hSw s s.2).2)
    fun s t => by
      obtain ⟨h0, h1, -⟩ := hKfw (s, ⟨t, Ioo_subset_Icc_self t.2⟩)
      show K _ ∈ _ ↔ _
      rw [← manifoldBoundary_eq_boundary, hbd]
      show h (K _).1 = 0 ↔ h (s : M).1 = 0
      rw [(hw _ h0).2.2, (hw _ s.2.1).2.2, h1]
  refine ⟨S, D, hSS, fun x => ?_, fun x hx => ?_, ?_⟩
  · have := (convex_closedBall (0 : ℂ) 1).contractibleSpace (nonempty_closedBall.2 zero_le_one)
    have := d.symm.toHomotopyEquiv.simplyConnectedSpace
    exact injective_of_subsingleton _
  · have : ConnectedSpace (closedBall (0 : ℂ) 1) :=
      Subtype.connectedSpace ⟨nonempty_closedBall.2 zero_le_one,
        (convex_closedBall (0 : ℂ) 1).isPreconnected⟩
    have hc' : IsPreconnected S := isPreconnected_iff_preconnectedSpace.2
      (d.surjective.denseRange.preconnectedSpace d.continuous)
    have h1 : ‖(1 : ℂ)‖ ≤ 1 := by simp
    refine ⟨L (1, 0), hc'.subset_connectedComponentIn hx subset_rfl (hS0 h1), ?_⟩
    rw [hbd, mem_ofPred_eq, (hw _ (hS0 h1).1).2.2,
      (hLU (p := ((1 : ℂ), 0)) (hband h1 (by simp [hτ.le])) h1).2.1]
    simp
  · obtain ⟨g⟩ := hc.nonempty_homeomorph_diff he hX subset_rfl
      ⟨univ, isOpen_univ, univ_inter _⟩ hdisc (mul_pos hτ hδ)
      (mul_le_of_le_one_right hτ.le (by linarith))
    have hin : ∀ t : Ioo (-3 : ℝ) 3, δ * (t : ℝ) ∈ Ioo (-1 : ℝ) 1 := fun t => by
      constructor <;> nlinarith [t.2.1, t.2.2]
    have hcore : ∀ x : M, x ∈ D.cutCore ↔
        x.1 ∉ e '' (closedBall 0 1 ×ˢ Ioo (-(τ * δ)) (τ * δ)) := fun x => by
      refine not_congr ?_
      rw [← mem_preimage, ← himg (show δ ≤ 1 by linarith)]
      constructor
      · rintro ⟨⟨s, t⟩, ht, rfl⟩
        refine ⟨(s, ⟨δ * t, hin t⟩), ?_, (hD s t (hin t)).symm⟩
        show |δ * (t : ℝ)| < δ
        rw [abs_mul, abs_of_pos hδ]
        exact mul_lt_of_lt_one_right hδ ht
      · rintro ⟨⟨s, t⟩, ht, rfl⟩
        have ht' : |(t : ℝ) / δ| < 1 := by
          rw [abs_div, abs_of_pos hδ, div_lt_one hδ]
          exact ht
        refine ⟨(s, ⟨t / δ, abs_lt.1 (ht'.trans (by norm_num))⟩), ht', ?_⟩
        rw [hD s _ (hin _)]
        congr 2
        exact Subtype.ext (mul_div_cancel₀ _ hδ.ne')
    let c : D.cutCore ≃ₜ
        ↥({x | 0 ≤ h x} \ e '' (closedBall 0 1 ×ˢ Ioo (-(τ * δ)) (τ * δ))) :=
      { toFun := fun x => ⟨x.1.1, x.1.2, (hcore x.1).1 x.2⟩
        invFun := fun x => ⟨⟨x.1, x.2.1⟩, (hcore _).2 x.2.2⟩
        left_inv := fun x => rfl
        right_inv := fun x => rfl
        continuous_toFun := ((continuous_subtype_val (p := fun y : N => 0 ≤ h y)).comp
          (continuous_subtype_val (p := (· ∈ D.cutCore)))).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    exact ⟨⟨(c.trans g).trans (Homeomorph.setCongr
      (inter_eq_left.2 fun x hx => hc.nonneg_of_nonneg he hx))⟩, ⟨d⟩⟩

end Canon.Chartwise
