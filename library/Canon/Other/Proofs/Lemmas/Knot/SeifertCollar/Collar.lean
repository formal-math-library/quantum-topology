import Canon.Other.Proofs.Lemmas.Knot.SeifertCollar.Chart
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The collar of a Seifert surface

For all small amounts the push-offs along the normal are injective on the compact surface, and on
the surface less the link they form an open product neighbourhood, which misses the link.
-/

noncomputable section

open scoped ContDiff RealInnerProductSpace Topology
open Set Filter Topology

namespace Canon

namespace SeifertSurface

variable {L : Link} (F : SeifertSurface L)

/-- Euclidean three-space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- The push-off of all points of the surface by all amounts is continuous. -/
lemma continuous_pushOff :
    Continuous fun q : F.carrier × ℝ => F.pushOff q.2 (q.1 : Space) :=
  (continuous_subtype_val.comp continuous_fst).add (continuous_snd.smul
    ((continuousOn_iff_continuous_domRestrict.1 F.continuousOn_normal).comp continuous_fst))

/-- Near a point of the surface the normal extends smoothly, as the direction of a gradient. -/
lemma exists_smooth_normal {V : Set Space} {f : Space → ℝ} (hV : IsOpen V)
    (hf : ContDiffOn ℝ ∞ f V)
    (hn : ∀ y ∈ F.carrier ∩ V, 0 < fderiv ℝ f y (F.normal y) ∧
      ∀ v, fderiv ℝ f y v = fderiv ℝ f y (F.normal y) * ⟪F.normal y, v⟫) :
    ∃ ν : Space → Space, (∀ y ∈ F.carrier ∩ V, ν y = F.normal y) ∧
      ∀ y ∈ F.carrier ∩ V, ContDiffAt ℝ 1 ν y := by
  set b := EuclideanSpace.basisFun (Fin 3) ℝ with hb
  set g : Space → Space := fun z => ∑ i, fderiv ℝ f z (b i) • b i with hg
  have hgn : ∀ y ∈ F.carrier ∩ V, g y = fderiv ℝ f y (F.normal y) • F.normal y := fun y hy => by
    calc g y = ∑ i, (fderiv ℝ f y (F.normal y) * ⟪b i, F.normal y⟫) • b i :=
          Finset.sum_congr rfl fun i _ => by rw [(hn y hy).2, real_inner_comm]
      _ = fderiv ℝ f y (F.normal y) • ∑ i, ⟪b i, F.normal y⟫ • b i := by
          simp only [Finset.smul_sum, smul_smul]
      _ = _ := by rw [b.sum_repr']
  have hg0 : ∀ y ∈ F.carrier ∩ V, g y ≠ 0 := fun y hy h => by
    rw [hgn y hy, smul_eq_zero] at h
    rcases h with h | h
    · exact (hn y hy).1.ne' h
    · simpa [h] using F.norm_normal y hy.1
  have hgd : ∀ y ∈ F.carrier ∩ V, ContDiffAt ℝ 1 g y := fun y hy =>
    ContDiffAt.sum fun i _ => (((hf.contDiffAt (hV.mem_nhds hy.2)).fderiv_right
      (m := 1) (WithTop.coe_le_coe.2 le_top)).clm_apply
        contDiffAt_const).smul contDiffAt_const
  refine ⟨fun z => ‖g z‖⁻¹ • g z, fun y hy => ?_, fun y hy => ?_⟩
  · beta_reduce
    rw [hgn y hy, norm_smul, F.norm_normal y hy.1, mul_one,
      Real.norm_of_nonneg (hn y hy).1.le, smul_smul, inv_mul_cancel₀ (hn y hy).1.ne', one_smul]
  · exact (((hgd y hy).norm ℝ (hg0 y hy)).inv (norm_ne_zero_iff.2 (hg0 y hy))).smul (hgd y hy)

/-- Along a continuously differentiable curve on the surface the normal is continuously
differentiable. -/
theorem contDiff_normal_comp {δ : ℝ → Space} (hδ : ContDiff ℝ 1 δ)
    (hm : ∀ t, δ t ∈ F.carrier) : ContDiff ℝ 1 fun t => F.normal (δ t) := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  obtain ⟨V, hV, htV, f, -, hf, -, -, -, hn, -⟩ := F.exists_adapted_chart (hm t)
  obtain ⟨ν, hν, hνd⟩ := F.exists_smooth_normal hV hf hn
  refine ((hνd _ ⟨hm t, htV⟩).comp t hδ.contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hδ.continuous.continuousAt.preimage_mem_nhds (hV.mem_nhds htV)] with u hu
  exact (hν _ ⟨hm u, hu⟩).symm

/-- Around a point of the surface and the amount zero the push-off is injective on the surface,
and near a point off the link its image is a neighbourhood. -/
lemma exists_local_collar {x : Space} (hx : x ∈ F.carrier) :
    ∃ O : Set (Space × ℝ), IsOpen O ∧ (x, 0) ∈ O ∧
      InjOn (fun q : Space × ℝ => F.pushOff q.2 q.1) (O ∩ F.carrier ×ˢ univ) ∧
      ∀ p ∈ F.carrier \ L.image, ∀ s, (p, s) ∈ O → ∀ W ∈ 𝓝 (p, s),
        (fun q : Space × ℝ => F.pushOff q.2 q.1) '' (W ∩ (F.carrier \ L.image) ×ˢ univ) ∈
          𝓝 (F.pushOff s p) := by
  obtain ⟨V, hV, hxV, f, h, hf, hh, hcar, himg, hn, -⟩ := F.exists_adapted_chart hx
  obtain ⟨ν, hνn, hν⟩ := F.exists_smooth_normal hV hf hn
  set Ψ : Space × ℝ → Space × ℝ := fun q => (q.1 + q.2 • ν q.1, f q.1)
  have hνx := hν x ⟨hx, hxV⟩
  have hfx := hf.contDiffAt (hV.mem_nhds hxV)
  have hνn' := hνn x ⟨hx, hxV⟩
  have hΨ : ContDiffAt ℝ 1 Ψ (x, (0 : ℝ)) :=
    (contDiffAt_fst.add (contDiffAt_snd.smul (hνx.comp (x, (0 : ℝ)) contDiffAt_fst))).prodMk
      ((hfx.of_le (by simp)).comp (x, (0 : ℝ)) contDiffAt_fst)
  have hd : HasFDerivAt Ψ
      ((ContinuousLinearMap.fst ℝ Space ℝ +
          (ContinuousLinearMap.snd ℝ Space ℝ).smulRight (ν x)).prod
        ((fderiv ℝ f x).comp (ContinuousLinearMap.fst ℝ Space ℝ))) (x, (0 : ℝ)) := by
    have h2 : HasFDerivAt (fun q : Space × ℝ => q.2 • ν q.1)
        ((ContinuousLinearMap.snd ℝ Space ℝ).smulRight (ν x)) (x, (0 : ℝ)) := by
      convert (hasFDerivAt_snd (𝕜 := ℝ) (p := (x, (0 : ℝ)))).smul
        ((hνx.differentiableAt one_ne_zero).hasFDerivAt.comp (x, (0 : ℝ))
          (hasFDerivAt_fst (𝕜 := ℝ) (p := (x, (0 : ℝ))))) using 1
      all_goals try rfl
      refine ContinuousLinearMap.ext fun q => ?_
      simp
    exact ((hasFDerivAt_fst (𝕜 := ℝ) (p := (x, (0 : ℝ)))).add h2).prodMk
      ((hfx.differentiableAt (by simp)).hasFDerivAt.comp (x, (0 : ℝ))
        (hasFDerivAt_fst (𝕜 := ℝ) (p := (x, (0 : ℝ)))))
  have hinj : Function.Injective (fderiv ℝ Ψ (x, (0 : ℝ))) := by
    rw [hd.fderiv, injective_iff_map_eq_zero]
    rintro ⟨v, t⟩ hv
    simp only [ContinuousLinearMap.prod_apply, add_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.comp_apply, Prod.mk_eq_zero, hνn'] at hv
    have hv' : v = -(t • F.normal x) := eq_neg_of_add_eq_zero_left hv.1
    have ht : t = 0 := by
      have h3 := hv.2
      rw [hv', map_neg, map_smul, neg_eq_zero, smul_eq_mul] at h3
      exact (mul_eq_zero.1 h3).resolve_right (hn x ⟨hx, hxV⟩).1.ne'
    simp [hv', ht]
  let A : (Space × ℝ) ≃L[ℝ] (Space × ℝ) := LinearEquiv.toContinuousLinearEquiv
    (LinearEquiv.ofBijective (fderiv ℝ Ψ (x, (0 : ℝ))).toLinearMap
      ⟨hinj, LinearMap.surjective_of_injective hinj⟩)
  have hA : HasFDerivAt Ψ (A : Space × ℝ →L[ℝ] Space × ℝ) (x, (0 : ℝ)) := by
    rw [show (A : Space × ℝ →L[ℝ] Space × ℝ) = fderiv ℝ Ψ (x, (0 : ℝ)) from
      ContinuousLinearMap.ext fun v => rfl]
    exact (hΨ.differentiableAt one_ne_zero).hasFDerivAt
  set φ := hΨ.toOpenPartialHomeomorph Ψ hA one_ne_zero with hφ
  have hcoe : ⇑φ = Ψ := rfl
  have hkey : ∀ q : Space × ℝ, q.1 ∈ F.carrier ∩ V → φ q = (F.pushOff q.2 q.1, 0) := by
    intro q hq
    rw [hcoe]
    exact Prod.ext (by simp only [Ψ, pushOff, hνn q.1 hq])
      ((Set.ext_iff.1 hcar q.1).1 hq).2.1
  refine ⟨φ.source ∩ V ×ˢ univ, φ.open_source.inter (hV.prod isOpen_univ),
    ⟨hΨ.mem_toOpenPartialHomeomorph_source hA one_ne_zero, hxV, trivial⟩, ?_, ?_⟩
  · intro a ⟨⟨ha, haV⟩, hac⟩ b ⟨⟨hb, hbV⟩, hbc⟩ hab
    exact φ.injOn ha hb (by
      rw [hkey a ⟨hac.1, haV.1⟩, hkey b ⟨hbc.1, hbV.1⟩]
      exact congrArg (·, (0 : ℝ)) hab)
  rintro p ⟨hpc, hpL⟩ s ⟨hps, hpV, -⟩ W hW
  have hhp : 0 < h p := ((Set.ext_iff.1 hcar p).1 ⟨hpc, hpV⟩).2.2.lt_of_ne' fun h0 =>
    hpL ((Set.ext_iff.1 himg p).2 ⟨hpV, ((Set.ext_iff.1 hcar p).1 ⟨hpc, hpV⟩).2.1, h0⟩).1
  have hps' := hkey (p, s) ⟨hpc, hpV⟩
  have hback : Tendsto (fun y => φ.symm (y, (0 : ℝ))) (𝓝 (F.pushOff s p)) (𝓝 (p, s)) := by
    have := (φ.continuousAt_symm (φ.map_source hps)).tendsto
    rw [φ.left_inv hps, hps'] at this
    exact this.comp ((Continuous.prodMk_left (0 : ℝ)).tendsto _)
  have htgt : ∀ᶠ y in 𝓝 (F.pushOff s p), (y, (0 : ℝ)) ∈ φ.target :=
    ((Continuous.prodMk_left (0 : ℝ)).tendsto _).eventually
      (φ.open_target.mem_nhds (hps' ▸ φ.map_source hps))
  have hgood : ∀ᶠ q : Space × ℝ in 𝓝 (p, s), q ∈ W ∧ q.1 ∈ V ∧ 0 < h q.1 :=
    Filter.Eventually.and hW ((continuousAt_fst (p := (p, s))).eventually
       (Filter.Eventually.and (hV.mem_nhds hpV)
        ((hh.contDiffAt (hV.mem_nhds hpV)).continuousAt.eventually
        (eventually_gt_nhds hhp))))
  filter_upwards [hback.eventually hgood, htgt] with y ⟨hyW, hyV, hyh⟩ hyt
  have hr := φ.right_inv hyt
  set q := φ.symm (y, (0 : ℝ))
  have hfq : f q.1 = 0 := congrArg Prod.snd hr
  have hqc : q.1 ∈ F.carrier := ((Set.ext_iff.1 hcar q.1).2 ⟨hyV, hfq, hyh.le⟩).1
  refine ⟨q, ⟨hyW, ⟨hqc, fun hqL => hyh.ne' ((Set.ext_iff.1 himg q.1).1 ⟨hqL, hyV⟩).2.2⟩,
    trivial⟩, ?_⟩
  rw [hkey q ⟨hqc, hyV⟩] at hr
  exact congrArg Prod.fst hr

/-- For all small `δ` the push-offs by amounts of size less than `δ` are injective on the surface,
and off the link they give an open embedding of a product into space. -/
theorem eventually_collar :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      InjOn (fun q : Space × ℝ => F.pushOff q.2 q.1) (F.carrier ×ˢ Ioo (-δ) δ) ∧
      IsOpenEmbedding fun q : ↥(F.carrier \ L.image) × ↥(Ioo (-δ) δ) =>
        F.pushOff q.2 (q.1 : Space) := by
  have := isCompact_iff_compactSpace.1 F.isCompact
  choose O hO hxO hinj hopen using fun x : F.carrier => F.exists_local_collar x.2
  set ι : F.carrier × ℝ → Space × ℝ := fun q => (q.1, q.2)
  have hι : Continuous ι := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hcont := F.continuous_pushOff
  obtain ⟨t, ht, htinj⟩ := Set.InjOn.exists_mem_nhdsSet
    (f := fun q : F.carrier × ℝ => F.pushOff q.2 (q.1 : Space)) (s := univ ×ˢ {0})
    (fun a ⟨_, (ha : a.2 = 0)⟩ b ⟨_, (hb : b.2 = 0)⟩ hab => Prod.ext
      (Subtype.ext (by simpa [pushOff, ha, hb] using hab)) (ha.trans hb.symm))
    (isCompact_univ.prod isCompact_singleton) (fun q _ => hcont.continuousAt) fun q hq =>
      ⟨ι ⁻¹' O q.1, ((hO q.1).preimage hι).mem_nhds (by
        rw [mem_preimage, show ι q = ((q.1 : Space), 0) from Prod.ext rfl hq.2]; exact hxO q.1),
        fun a ha b hb hab => Prod.ext
          (Subtype.ext (congrArg Prod.fst (hinj q.1 ⟨ha, a.1.2, trivial⟩ ⟨hb, b.1.2, trivial⟩ hab)))
          (congrArg Prod.snd (hinj q.1 ⟨ha, a.1.2, trivial⟩ ⟨hb, b.1.2, trivial⟩ hab) :)⟩
  obtain ⟨u, hu, hsu, hut⟩ := mem_nhdsSet_iff_exists.1 ht
  obtain ⟨u', v, -, hv, hu', hv0, huv⟩ := generalized_tube_lemma (isCompact_univ (X := F.carrier))
    (isCompact_singleton (x := (0 : ℝ))) (hu.inter (isOpen_iUnion fun x => (hO x).preimage hι))
    (show (univ : Set F.carrier) ×ˢ ({0} : Set ℝ) ⊆ u ∩ ⋃ x, ι ⁻¹' O x from
      subset_inter hsu fun q hq => mem_iUnion.2 ⟨q.1, by
        rw [mem_preimage, show ι q = ((q.1 : Space), 0) from Prod.ext rfl hq.2]; exact hxO q.1⟩)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hv 0 (hv0 rfl)
  filter_upwards [Ioo_mem_nhdsGT hr] with δ hδ
  have hmem : ∀ (p : F.carrier), ∀ s ∈ Ioo (-δ) δ, (p, s) ∈ u ∩ ⋃ x, ι ⁻¹' O x := fun p s hs =>
    huv ⟨hu' trivial, hball (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      exact (abs_lt.2 hs).trans hδ.2)⟩
  have hinjδ : InjOn (fun q : Space × ℝ => F.pushOff q.2 q.1) (F.carrier ×ˢ Ioo (-δ) δ) := by
    intro a ha b hb hab
    have := htinj (hut (hmem ⟨a.1, ha.1⟩ a.2 ha.2).1) (hut (hmem ⟨b.1, hb.1⟩ b.2 hb.2).1) hab
    exact congrArg ι this
  refine ⟨hinjδ, ?_⟩
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hcont.comp ((((continuous_subtype_val (p := (· ∈ F.carrier \ L.image))).comp
      continuous_fst).subtype_mk fun q => q.1.2.1).prodMk
        (continuous_subtype_val.comp continuous_snd)))
    (fun a b hab => ?_) (IsOpenMap.of_nhds_le fun q => ?_)
  · have := hinjδ (x₁ := ((a.1 : Space), (a.2 : ℝ))) ⟨a.1.2.1, a.2.2⟩
      (x₂ := ((b.1 : Space), (b.2 : ℝ))) ⟨b.1.2.1, b.2.2⟩ hab
    exact Prod.ext (Subtype.ext (congrArg Prod.fst this :)) (Subtype.ext (congrArg Prod.snd this :))
  intro U hU
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 (mem_map.1 hU)
  obtain ⟨A', hA', hAA⟩ := mem_nhds_subtype _ q.1 A |>.1 hA
  obtain ⟨B', hB', hBB⟩ := mem_nhds_subtype _ q.2 B |>.1 hB
  obtain ⟨x, hx⟩ := mem_iUnion.1 (hmem ⟨q.1, q.1.2.1⟩ q.2 q.2.2).2
  refine mem_of_superset (hopen x q.1 q.1.2 q.2 hx (A' ×ˢ (B' ∩ Ioo (-δ) δ))
    (prod_mem_nhds hA' (inter_mem hB' (isOpen_Ioo.mem_nhds q.2.2)))) ?_
  rintro _ ⟨⟨p, s⟩, ⟨⟨hp, hs, hsI⟩, hpc, -⟩, rfl⟩
  exact hAB (show ((⟨p, hpc⟩ : ↥(F.carrier \ L.image)), (⟨s, hsI⟩ : ↥(Ioo (-δ) δ))) ∈ A ×ˢ B from
    ⟨hAA hp, hBB hs⟩)

/-- A push-off by a small non-zero amount misses the surface and with it the link. -/
theorem pushOff_notMem {δ s : ℝ} {p : Space}
    (h : InjOn (fun q : Space × ℝ => F.pushOff q.2 q.1) (F.carrier ×ˢ Ioo (-δ) δ))
    (hp : p ∈ F.carrier) (hs : s ∈ Ioo (-δ) δ) (hs0 : s ≠ 0) : F.pushOff s p ∉ F.carrier := by
  intro hc
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
  exact hs0 (congrArg Prod.snd (h (x₁ := (p, s)) ⟨hp, hs⟩ (x₂ := (F.pushOff s p, 0))
    ⟨hc, h0⟩ (by simp [pushOff])))

/-- A push-off of a point off the link misses the link. -/
theorem pushOff_notMem_image {δ s : ℝ} {p : Space}
    (h : InjOn (fun q : Space × ℝ => F.pushOff q.2 q.1) (F.carrier ×ˢ Ioo (-δ) δ))
    (hp : p ∈ F.carrier \ L.image) (hs : s ∈ Ioo (-δ) δ) : F.pushOff s p ∉ L.image := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simpa [pushOff] using hp.2
  · exact fun hc => F.pushOff_notMem h hp.1 hs hs0 (F.image_subset hc)

end SeifertSurface

end Canon
