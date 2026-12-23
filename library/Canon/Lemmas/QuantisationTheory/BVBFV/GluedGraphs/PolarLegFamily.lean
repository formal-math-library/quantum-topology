/-
The seam integral of a leg polar at the seam as the integral of a polar family.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.PolarLegFar

/-!
# The seam integral of a polar leg

Let a seam integral have a polar leg and a second factor smooth in the parameters and the seam
point.  As a function of the point of the leg, at height `t` over `a`, and the parameters, it is
smooth for `0 < t` and grows at `t = 0` of every positive order.  On horizontal vectors its height
derivative grows of every positive order too, and it tends to the flux of the polar form at radius
zero times the second factor at the seam point.

## Main definitions

* `QuantisationTheory.BVBFV.legFibre`: the localised seam integral.

## Main results

* `QuantisationTheory.BVBFV.IsPolarLeg.exists_polarFamily`: it is the integral of a polar family.
* `QuantisationTheory.BVBFV.IsPolarLeg.contDiffOn_legFibre`,
  `QuantisationTheory.BVBFV.IsPolarLeg.hasOrder_legFibre`,
  `QuantisationTheory.BVBFV.IsPolarLeg.hasOrder_heightDeriv_legFibre`,
  `QuantisationTheory.BVBFV.IsPolarLeg.tendsto_legFibre`: its regularity and its limit.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Filter Function
open QuantisationTheory.BVBFV.CrossPropagator QuantisationTheory.BVBFV.SeamRegularisation
open scoped Manifold ContDiff Topology
open _root_.BVBFV (HomForm wedgeForm contDiffOn_wedgeForm)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

section Integrable

variable {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X} {R : X → ℝ}
  {P : PolarArgument n X → ℝ}

/-- The integrand of a polar family is integrable at positive heights. -/
theorem integrable_polarFunction (h : IsPolarFamily U R P) (k : ℕ) {w : X} (hw : w ∈ U) {t : ℝ}
    (ht : 0 < t) : Integrable fun a => polarFunction k P w (polarPoint t a) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.intro
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (R w)) fun a ha => ?_)
  · have hc : Continuous fun a : EuclideanSpace ℝ (Fin n) => (w, polarPoint t a) :=
      continuous_const.prodMk (continuous_const.add seamInclusion.continuous)
    have hd : ContinuousOn (fun p : X × EuclideanSpace ℝ (Fin (n + 1)) => polarFunction k P p.1 p.2)
        (U ×ˢ {d | 0 < d 0}) := (contDiffOn_polarFunction h k).continuousOn
    have hm : ∀ a, (w, polarPoint t a) ∈ U ×ˢ {d : EuclideanSpace ℝ (Fin (n + 1)) | 0 < d 0} :=
      fun a => ⟨hw, show 0 < polarPoint t a 0 by rw [polarPoint_zero]; exact ht⟩
    have h' := hd.comp_continuous hc hm
    simpa only [comp_def] using h'
  · rw [mem_closedBall_zero_iff, not_le] at ha
    simp [polarFunction, h.support _ (polarPoint_mem hw (norm_nonneg _) ht a)
      (ha.trans_le (norm_le_norm_polarPoint t a))]

end Integrable

variable {n q : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace (SeamVector n) S]
  [IsManifold (𝓡 n) ∞ S] [T2Space S] [CompactSpace S]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s₀ : S}
  {ψ : SeamVector n → SeamVector n} {W : Set (SeamVector n)} {T : Set (PointVector n)}
  {L : S → PointVector n × SeamVector n → (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ}
  {A : PolarArgument n (SeamVector n) → (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ}
  (oS : Manifold.Orientation (𝓡 n) S)

/-- The localised seam integral on the vectors `v`, at the point of height `p.2 ()` over
`p.1.1`. -/
def legFibre (κ : PointVector n → ℝ)
    (F : PointVector n → X → S → List (HomForm (E × SeamVector n))) (v : Fin q → E)
    (p : (SeamVector n × X) × (Unit → ℝ)) : ℝ :=
  κ (polarPoint (p.2 ()) p.1.1) * seamFibre oS q (F (polarPoint (p.2 ()) p.1.1) p.1.2) v

variable {oS} {pr : E →L[ℝ] PointVector n} {v : Fin q → E}
  {B : S → X × SeamVector n → (E × SeamVector n) [⋀^Fin q]→L[ℝ] ℝ}
  {κ : PointVector n → ℝ} {F : PointVector n → X → S → List (HomForm (E × SeamVector n))}
  (hL : IsPolarLeg s₀ ψ W T L A) {U : Set X} (hU : IsOpen U)
  (hB : ∀ c, ContDiffOn ℝ ∞ (B c) (U ×ˢ (extChartAt (𝓡 n) c).target))
  (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ) (hκT : tsupport κ ⊆ T)
  (hF : ∀ u ∈ T, 0 < u 0 → ∀ w ∈ U, ∀ c, ∀ z ∈ (extChartAt (𝓡 n) c).target,
    seamReading q (F u w) c z = wedgeForm (q + n)
      [(⟨n, (L c (u, z)).compContinuousLinearMap
          (pr.prodMap (ContinuousLinearMap.id ℝ (SeamVector n)))⟩ :
        HomForm (E × SeamVector n)), ⟨q, B c (w, z)⟩])

omit [T2Space S] [CompactSpace S] [IsManifold (𝓡 n) ∞ S] in
/-- The parametrisation is open. -/
theorem IsPolarLeg.isOpen_image_seamParameterPoint (hL : IsPolarLeg s₀ ψ W T L A)
    {V : Set (SeamVector n)} (hV : IsOpen V) (hVW : V ⊆ W) :
    IsOpen (seamParameterPoint s₀ ψ '' V) := by
  have hψV : IsOpen (ψ '' V) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨b, hb, rfl⟩
    set e := (LinearEquiv.ofInjectiveEndo (fderiv ℝ ψ b).toLinearMap
      (hL.param_injective b (hVW hb))).toContinuousLinearEquiv
    have he : (e : SeamVector n →L[ℝ] SeamVector n) = fderiv ℝ ψ b :=
      ContinuousLinearMap.ext fun _ => rfl
    have hs := (hL.param_smooth.contDiffAt (hL.isOpen_parameters.mem_nhds (hVW hb))
      ).hasStrictFDerivAt (n := ∞) (by simp)
    rw [← he] at hs
    rw [← hs.map_nhds_eq_of_equiv]
    exact image_mem_map (hV.mem_nhds hb)
  have hsub : ψ '' V ⊆ (extChartAt (𝓡 n) s₀).target :=
    image_subset_iff.2 fun b hb => hL.param_mapsTo (hVW hb)
  rw [show seamParameterPoint s₀ ψ '' V = (extChartAt (𝓡 n) s₀).symm '' (ψ '' V) from
    (image_image (extChartAt (𝓡 n) s₀).symm ψ V).symm,
    PartialEquiv.symm_image_eq_source_inter_preimage _ hsub]
  exact (continuousOn_extChartAt s₀).isOpen_inter_preimage (isOpen_extChartAt_source s₀) hψV

include hL hκc hκT in
/-- **A cut-off** in the image of the parametrisation that is one near the singular points. -/
theorem IsPolarLeg.exists_cutoff :
    ∃ (K : Set (SeamVector n)) (χ : S → ℝ), IsCompact K ∧ K ⊆ W ∧
      ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ ∧ (∀ s, χ s ≠ 0 → s ∈ seamParameterPoint s₀ ψ '' W) ∧
      (∀ b ∈ W, b ∉ K → χ (seamParameterPoint s₀ ψ b) = 0) ∧
      ∀ u ∈ tsupport κ, ∀ᶠ s in 𝓝 (seamParameterPoint s₀ ψ (horizontal u)), χ s = 1 := by
  have hK₀ : IsCompact (horizontal '' tsupport κ) := hκc.isCompact.image horizontal.continuous
  have hK₀W : horizontal '' tsupport κ ⊆ W :=
    image_subset_iff.2 fun u hu => hL.horizontal_mem u (hκT hu)
  obtain ⟨K, hK, hK₀K, hKW⟩ := exists_compact_between hK₀ hL.isOpen_parameters hK₀W
  have hσ : ContinuousOn (seamParameterPoint s₀ ψ) W := fun b hb =>
    (hL.mfderiv_seamParameterPoint hb).1.continuousAt.continuousWithinAt
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) (𝓡 n)
    (hL.isOpen_image_seamParameterPoint isOpen_interior (interior_subset.trans hKW)).isClosed_compl
    (hK₀.image_of_continuousOn (hσ.mono hK₀W)).isClosed
    (disjoint_compl_left_iff_subset.2 (image_mono hK₀K))
  have hzero : ∀ s, χ s ≠ 0 → s ∈ seamParameterPoint s₀ ψ '' interior K := fun s hs =>
    by_contra fun h => hs (hχ0.self_of_nhdsSet _ h)
  refine ⟨K, χ, hK, hKW, χ.contMDiff, fun s hs =>
    image_mono (interior_subset.trans hKW) (hzero s hs), fun b hb hbK => ?_, fun u hu =>
      hχ1.filter_mono (nhds_le_nhdsSet (mem_image_of_mem _ (mem_image_of_mem _ hu)))⟩
  by_contra hne
  obtain ⟨b', hb', he⟩ := hzero _ hne
  have hb'W : b' ∈ W := hKW (interior_subset hb')
  rw [seamParameterPoint, seamParameterPoint] at he
  exact hbK (hL.param_injOn hb'W hb ((extChartAt (𝓡 n) s₀).symm.injOn (hL.param_mapsTo hb'W)
    (hL.param_mapsTo hb) he) ▸ interior_subset hb')

include hL hB hκ hκc hκT hF in
/-- **The localised seam integral is the integral of a polar family.** -/
theorem IsPolarLeg.exists_polarFamily (v : Fin q → E) :
    ∃ (R : SeamVector n × X → ℝ) (P : PolarArgument n (SeamVector n × X) → ℝ),
      IsPolarFamily (univ ×ˢ U) R P ∧
      EqOn (legFibre oS κ F v) (polarIntegral n P)
        (((univ : Set (SeamVector n)) ×ˢ U) ×ˢ univ.pi fun _ : Unit => Ioi (0 : ℝ)) ∧
      ((∀ i, pr (v i) 0 = 0) →
        (∀ p ∈ polarFamilyDomain n (univ ×ˢ U), p.2.2 0 = 0 → P p = 0) ∧
        ∀ p ∈ polarFamilyDomain n (univ ×ˢ U), p.2.1 = 0 →
          P p = κ (seamInclusion p.1.1) * (seamParameterSign oS s₀ ψ p.1.1 * ((-1) ^ (n * q) *
            ((A (p.1.1, p.2) fun i => ((0 : PointVector n), EuclideanSpace.single i (1 : ℝ))) *
              B s₀ (p.1.2, ψ p.1.1)
                fun i => (v i, fderiv ℝ ψ p.1.1 (horizontal (pr (v i)))))))) := by
  obtain ⟨K, χ, hK, hKW, hχ, hχs, hχ0, hχ1⟩ := hL.exists_cutoff hκc hκT
  obtain ⟨M, hnear⟩ := hL.isPolarFamily_legNear (oS := oS) (pr := pr) (v := v) hK hKW hχ0
    (hB s₀) hκ hκc hκT hχ
  have hfar := fun c =>
    hL.isPolarFamily_legFar (oS := oS) (pr := pr) (v := v) hB hκ hκc hκT hχ hχ1 c
  choose Mc hfar using hfar
  set near : PolarArgument n (SeamVector n × X) → ℝ := legNear oS pr v B κ χ s₀ ψ W A
  set far : S → PolarArgument n (SeamVector n × X) → ℝ := legFar oS pr v B κ χ L
  refine ⟨fun _ => max M 0 + ∑ c ∈ seamCharts (n := n) (S := S), max (Mc c) 0,
    fun p => near p + ∑ c ∈ seamCharts (n := n), far c p, ⟨?_, continuousOn_const, ?_⟩, ?_, ?_⟩
  · exact hnear.smooth.add (ContDiffOn.sum fun c _ => (hfar c).smooth)
  · intro p hp hlt
    have h1 : 0 ≤ ∑ c ∈ seamCharts (n := n) (S := S), max (Mc c) 0 :=
      Finset.sum_nonneg fun c _ => le_max_right _ _
    show near p + _ = 0
    rw [hnear.support p hp (by linarith [le_max_left M 0]), Finset.sum_eq_zero fun c hc =>
      (hfar c).support p hp (by
        linarith [le_max_left (Mc c) 0, le_max_right M 0, Finset.single_le_sum
          (f := fun c => max (Mc c) 0) (fun c _ => le_max_right _ _) hc]), add_zero]
  · rintro ⟨⟨a, w⟩, t⟩ ⟨⟨-, hw⟩, ht⟩
    have hw' : ((a, w) : SeamVector n × X) ∈ (univ : Set (SeamVector n)) ×ˢ U := ⟨mem_univ _, hw⟩
    have ht' : 0 < t () := ht () (mem_univ _)
    rw [show t = fun _ : Unit => t () from rfl]
    generalize t () = t at ht'
    have hi : ∀ c, Integrable fun x => polarFunction n (far c) (a, w) (polarPoint t x) := fun c =>
      integrable_polarFunction (hfar c) n hw' ht'
    have hpoly : ∀ x, polarFunction n (fun p => near p + ∑ c ∈ seamCharts (n := n), far c p) (a, w)
        (polarPoint t x) = polarFunction n near (a, w) (polarPoint t x) +
          ∑ c ∈ seamCharts (n := n), polarFunction n (far c) (a, w) (polarPoint t x) := fun x => by
      simp [polarFunction, mul_add, Finset.mul_sum]
    rw [polarIntegral, integral_congr_ae (Eventually.of_forall hpoly),
      integral_add (integrable_polarFunction hnear n hw' ht')
        (integrable_finsetSum _ fun c _ => hi c),
      integral_finsetSum _ fun c _ => hi c]
    have hu0 : 0 < polarPoint t a 0 := by simpa using ht'
    show legFibre oS κ F v ((a, w), fun _ => t) =
      polarIntegral n near ((a, w), fun _ => t) +
        ∑ c ∈ seamCharts (n := n), polarIntegral n (far c) ((a, w), fun _ => t)
    rw [hL.polarIntegral_legNear hκT (F := F (polarPoint t a) w) a w ht'
        (fun hT => hF _ hT hu0 w hw s₀),
      Finset.sum_congr rfl fun c _ => IsPolarLeg.polarIntegral_legFar (L := L) hκT
        (F := F (polarPoint t a) w) c a w ht' (fun hT => hF _ hT hu0 w hw c),
      ← Finset.mul_sum, ← mul_add]
    by_cases hT : polarPoint t a ∈ T
    swap
    · simp [legFibre, image_eq_zero_of_notMem_tsupport fun h => hT (hκT h)]
    refine congrArg (κ (polarPoint t a) * ·) (seamFibre_apply_eq_setIntegral_add ?_ v hχ.continuous
      hL.isOpen_parameters.measurableSet (fun b hb => (hL.mfderiv_seamParameterPoint hb).1) ?_ hχs)
    · intro c
      let d : Bool → ℕ := fun i => bif i then n else q
      let f : ∀ i, SeamVector n → (E × SeamVector n) [⋀^Fin (d i)]→L[ℝ] ℝ := fun i =>
        match i with
        | true => fun z => (L c (polarPoint t a, z)).compContinuousLinearMap
            (pr.prodMap (ContinuousLinearMap.id ℝ (SeamVector n)))
        | false => fun z => B c (w, z)
      have hf : ∀ i ∈ [true, false], ContDiffOn ℝ ∞ (f i) (extChartAt (𝓡 n) c).target := by
        intro i _
        cases i
        · exact (hB c).comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz => ⟨hw, hz⟩
        · exact (ContinuousAlternatingMap.compContinuousLinearMapCLM
            (pr.prodMap (ContinuousLinearMap.id ℝ (SeamVector n)))).contDiff.comp_contDiffOn
              ((hL.smooth c).comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz =>
                ⟨hT, hu0.le, hz, fun h => absurd h hu0.ne'⟩)
      refine ((contDiffOn_wedgeForm d f (N := q + n) [true, false] hf).continuousOn).congr
        fun z hz => ?_
      exact hF _ hT hu0 w hw c z hz
    · exact fun b hb b' hb' h => hL.param_injOn hb hb' ((extChartAt (𝓡 n) s₀).symm.injOn
        (hL.param_mapsTo hb) (hL.param_mapsTo hb') h)
  · intro hv
    refine ⟨fun p hp h0 => ?_, fun p hp h0 => ?_⟩
    · show near p + ∑ c ∈ seamCharts (n := n), far c p = 0
      rw [show near p = 0 from hL.legNear_eq_zero hκT hv hp h0,
        Finset.sum_eq_zero fun c _ => show far c p = 0 from
          hL.legFar_eq_zero hκT hχ1 hv c (Or.inr h0), add_zero]
    · show near p + ∑ c ∈ seamCharts (n := n), far c p = _
      rw [Finset.sum_eq_zero fun c _ => show far c p = 0 from
        hL.legFar_eq_zero hκT hχ1 hv c (Or.inl h0), add_zero]
      show legNear oS pr v B κ χ s₀ ψ W A p = _
      rw [legNear]
      have hb : polarBase p = p.1.1 := by simp [polarBase, h0]
      have hu : polarCentre p = seamInclusion p.1.1 := polarCentre_eq p (by simp [h0])
      rw [hb, hu]
      by_cases hT : seamInclusion p.1.1 ∈ tsupport κ
      swap
      · rw [image_eq_zero_of_notMem_tsupport hT]
        simp
      have ha : p.1.1 ∈ W := by simpa [horizontal_seamInclusion] using hL.horizontal_mem _ (hκT hT)
      have h1 := (hχ1 _ hT).self_of_nhds
      rw [horizontal_seamInclusion] at h1
      have hdom : ((p.1.1, p.2) : PolarArgument n (SeamVector n)) ∈ polarLegDomain W T :=
        ⟨⟨mem_univ _, hp.2⟩, ha, by simpa [h0] using hκT hT⟩
      rw [indicator_of_mem ha, h1, one_mul, legWedge_eq_mul hv (hL.polar_diff _ hdom h0)]
      rfl

variable {δ : ℝ} {r : ℕ}

include hL hU hB hκ hκc hκT hF in
/-- **It is smooth at positive heights.** -/
theorem IsPolarLeg.contDiffOn_legFibre (v : Fin q → E) :
    ContDiffOn ℝ ∞ (legFibre oS κ F v)
      (((univ : Set (SeamVector n)) ×ˢ U) ×ˢ univ.pi fun _ : Unit => Ioi (0 : ℝ)) := by
  obtain ⟨R, P, hP, hGP, -⟩ := hL.exists_polarFamily (oS := oS) hB hκ hκc hκT hF v
  exact (contDiffOn_polarIntegral (isOpen_univ.prod hU) hP n).congr hGP

include hL hU hB hκ hκc hκT hF in
/-- **It grows of every positive order.** -/
theorem IsPolarLeg.hasOrder_legFibre (hδ : 0 < δ) (v : Fin q → E) :
    HasOrder (univ ×ˢ U) r (fun _ => δ) (legFibre oS κ F v) := by
  obtain ⟨R, P, hP, hGP, -⟩ := hL.exists_polarFamily (oS := oS) hB hκ hκc hκT hF v
  have h := hasOrder_polarIntegral (r := r) (isOpen_univ.prod hU) hδ le_rfl hP
  simp only [sub_self, zero_add] at h
  exact h.congr (isOpen_univ.prod hU) hGP.symm

include hL hU hB hκ hκc hκT hF in
/-- **On horizontal vectors its height derivative grows of every positive order.** -/
theorem IsPolarLeg.hasOrder_heightDeriv_legFibre (hδ : 0 < δ) (hv : ∀ i, pr (v i) 0 = 0) :
    HasOrder (univ ×ˢ U) r (fun _ => δ) (heightDeriv (legFibre oS κ F v)) := by
  obtain ⟨R, P, hP, hGP, hzero⟩ := hL.exists_polarFamily (oS := oS) hB hκ hκc hκT hF v
  refine (hasOrder_heightDeriv_polarIntegral (isOpen_univ.prod hU) hδ hP (hzero hv).1).congr
    (isOpen_univ.prod hU) fun p hp => ?_
  have hev : polarIntegral n P =ᶠ[𝓝 p] legFibre oS κ F v :=
    eventually_of_mem (((isOpen_univ.prod hU).prod (isOpen_set_pi finite_univ fun _ _ =>
      isOpen_Ioi)).mem_nhds hp) hGP.symm
  simp only [heightDeriv, hev.fderiv_eq]

include hL hU hB hκ hκc hκT hF in
/-- **The limit at the seam** on horizontal vectors. -/
theorem IsPolarLeg.tendsto_legFibre (hv : ∀ i, pr (v i) 0 = 0) (a : SeamVector n) {w : X}
    (hw : w ∈ U) :
    Tendsto (fun s => legFibre oS κ F v ((a, w), fun _ => s)) (𝓝[>] 0)
      (𝓝 (κ (seamInclusion a) * (seamParameterSign oS s₀ ψ a * ((-1) ^ (n * q) *
        ((∫ b : EuclideanSpace ℝ (Fin n), (‖polarPoint 1 b‖ ^ n)⁻¹ *
            A (a, 0, ‖polarPoint 1 b‖⁻¹ • polarPoint 1 b)
              fun i => ((0 : PointVector n), EuclideanSpace.single i (1 : ℝ))) *
          B s₀ (w, ψ a) fun i => (v i, fderiv ℝ ψ a (horizontal (pr (v i))))))))) := by
  obtain ⟨R, P, hP, hGP, hzero⟩ := hL.exists_polarFamily (oS := oS) hB hκ hκc hκT hF v
  have hmem : ((a, w) : SeamVector n × X) ∈ (univ : Set (SeamVector n)) ×ˢ U := ⟨mem_univ _, hw⟩
  have hlim := (tendsto_polarIntegral (isOpen_univ.prod hU) hP (hzero hv).1 hmem).congr'
    (eventually_mem_nhdsWithin.mono fun s (hs : s ∈ Ioi (0 : ℝ)) =>
      (hGP ⟨hmem, fun _ _ => hs⟩).symm)
  refine (Eq.subst (motive := fun x => Tendsto _ (𝓝[>] (0 : ℝ)) (𝓝 x)) ?_ hlim)
  rw [← integral_mul_const, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun b => ?_)
  beta_reduce
  rw [(hzero hv).2 _ (polarPoint_mem hmem le_rfl one_pos b) rfl, smul_eq_mul]
  ring

end QuantisationTheory.BVBFV

end
