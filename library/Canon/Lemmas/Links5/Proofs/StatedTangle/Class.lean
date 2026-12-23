/-
Isotopic tangles of framed curves are thickened by isotopic tangles of bands.
-/
import Canon.Lemmas.Links5.Proofs.StatedTangle.Germ
import Canon.Lemmas.Skein.Wall.ReparamParam
import Canon.Lemmas.Skein.Wall.ThinIsotopic

/-!
# Thickenings of isotopic tangles

Every tangle of framed curves is thickened by a tangle of bands, and the thickenings of isotopic
tangles are isotopic.

## Main results

* `Links5.isotopicB_of_family`: thickenings of the two ends of a family of tangles are isotopic.
* `Links5.exists_thickens`: thickenings exist.
* `Links5.Thickens.isotopicB`: the thickenings of isotopic stated tangles are isotopic.
-/

noncomputable section

open Set Function Filter Skein
open Canon (curveVelocity IsFramedLinkBand)
open Canon.Skein (FramedPoint IsTangleBand arcVelocity endTime thickeningModel)
open scoped Manifold ContDiff Topology

namespace Links5

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {n m : ℕ}

/-- The framed core of a band with clamped transversals. -/
theorem coreFrame_clampArc (a : Fin m → ℝ × ℝ → F × ℝ) (j : Fin m) :
    coreFrame (KRel.clampArc a j) = coreFrame (a j) := by
  funext t
  refine Bundle.TotalSpace.ext (KRel.clampArc_zero a j t) (heq_of_eq ?_)
  have h : (fun s => KRel.clampArc a j (t, s)) =ᶠ[𝓝 0] fun s => a j (t, s) :=
    KRel.bandClamp_eventuallyEq.mono fun s hs => congrArg (fun x => a j (t, x)) hs
  exact congrArg (fun D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ => D 1) h.mfderiv_eq

variable [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {L : Type*}

/-- Two germs with the same cores, the widths of which can be moved straight to one another
without becoming tangent, have isotopic thin bands. -/
theorem thinIsotopic_of_isBeside {c c' : Fin n → ℝ × ℝ → F × ℝ} {a a' : Fin m → ℝ × ℝ → F × ℝ}
    (hg : KRel.IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a)
    (hg' : KRel.IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) c' a')
    (hc0 : ∀ i t, c' i (t, 0) = c i (t, 0))
    (ha0 : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, a' j (t, 0) = a j (t, 0))
    (hc : ∀ i t, IsBeside (curveVelocity thickeningModel (fun u => c i (u, 0)) t)
      (bandWidth (c i) t) (bandWidth (c' i) t))
    (ha : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, IsBeside (arcVelocity (fun u => a j (u, 0)) t)
      (bandWidth (a j) t) (bandWidth (a' j) t)) :
    KRel.ThinIsotopic (𝓡∂ 2) ((𝓡∂ 2).boundary F) L c c' a a' := by
  have hcl : ∀ {b : ℝ × ℝ → F × ℝ}, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ b → ∀ s,
      bandWidth b s = mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel b (s, 0) ((0 : ℝ), (1 : ℝ)) ∧
      curveVelocity thickeningModel (fun u => b (u, 0)) s =
        mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel b (s, 0) ((1 : ℝ), (0 : ℝ)) := fun {b} hb s => by
    have e := bandWidth_eq (R := univ) (b := b) (t := s) (by simp)
      (hb.mdifferentiableAt (by simp)).mdifferentiableWithinAt
    rw [mfderivWithin_univ] at e
    exact ⟨e, (OtherBridge.coreVel_eq_curveVelocity (b := fun _ : Fin 1 => b) 0 hb s).symm⟩
  refine (KRel.framingHomotopic_of_not_opposite hg hg' (fun k s hs => ?_) (fun i s α β e => ?_)
    fun j t ht α β e => ?_).thinIsotopic
  · rcases k with i | j
    exacts [(hc0 i s).symm, (ha0 j s hs).symm]
  · refine (hc i s).pos (α := α) ?_
    rw [(hcl (hg'.closed.1 i) s).1, (hcl (hg.closed.1 i) s).1, (hcl (hg.closed.1 i) s).2]
    exact e
  · have hd : ∀ {c : Fin n → ℝ × ℝ → F × ℝ} {b : Fin m → ℝ × ℝ → F × ℝ},
        KRel.IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) c b → MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ)
          thickeningModel (b j) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0) := fun h =>
      (h.contMDiffOn j).mdifferentiableOn (by simp) _ ⟨ht, mem_univ _⟩
    have hw := fun b : ℝ × ℝ → F × ℝ => bandWidth_eq (b := b) (R := Icc (0 : ℝ) 1 ×ˢ univ)
      (t := t) (Eventually.of_forall fun s => ⟨ht, mem_univ _⟩)
    refine (ha j t ht).pos (α := α) ?_
    rw [hw _ (hd hg'), hw _ (hd hg), arcVelocity_core ht (hd hg)]
    exact e

omit [T2Space F] in
/-- The widths of bands along a tangle can be moved straight to its framing, made upright near the
ends of the arcs. -/
theorem IsAlong.exists_pos_isBeside {loop : Fin n → ℝ → FramedPoint F}
    {arc : Fin m → ℝ → FramedPoint F} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
    (h : IsAlong loop arc c a) (hb : IsTangleBand loop arc)
    (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) :
    ∃ η₀ > 0, ∀ η, 0 < η → η ≤ η₀ → ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      IsBeside (arcVelocity (fun u => (arc j u).proj) t) (bandWidth (a j) t)
        (tilt (endCut η t) (arc j t)).vector := by
  have hsub : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ univ ×ˢ Icc 0 1 := fun p hp => ⟨mem_univ _, hp.2⟩
  have hsnd : MapsTo (Prod.snd : ℝ × ℝ → ℝ) (univ ×ˢ Icc 0 1) (Icc 0 1) := fun p hp => hp.2
  have hV : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (fun p : ℝ × ℝ => arc j p.2)
      (univ ×ˢ Icc 0 1) := fun j =>
    (hb.smooth j).comp contDiff_snd.contMDiff.contMDiffOn hsnd
  have hW : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞
      (fun p : ℝ × ℝ => coreFrame (a j) p.2) (univ ×ˢ Icc 0 1) := fun j => by
    rw [← coreFrame_clampArc]
    exact contMDiffOn_coreFrame (B := fun _ => KRel.clampArc a j) (uniqueDiffOn_Icc zero_lt_one)
      ((hp.isTangleGerm_clampArc.contMDiffOn j).comp contDiff_snd.contMDiff.contMDiffOn
        fun q hq => hq.2)
  choose η₀ hη₀ hη using fun j => exists_pos_forall_isBeside_tilt
    ((contMDiffOn_arcVelocity_family ((Bundle.contMDiff_proj _).comp_contMDiffOn
      (hV j))).continuousOn.mono hsub)
    ((hV j).continuousOn.mono hsub) ((hW j).continuousOn.mono hsub) (fun _ _ => rfl)
    (fun p hp => h.arc_core j p.2 hp.2) (fun p hp => (h.arc_side j p.2 hp.2).symm)
    (fun v _ t ht => by
      obtain ⟨b, rfl⟩ : ∃ b, t = endTime b := by
        rcases ht with rfl | rfl
        exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
      obtain ⟨k, -, e⟩ := hb.vertical j b
      exact congrArg Prod.fst e)
  obtain ⟨η₁, hη₁, hle⟩ := NormalBand.exists_pos_forall_le η₀ hη₀
  exact ⟨η₁, hη₁, fun η h0 h1 j t ht => hη j η h0 (h1.trans (hle j)) 0 ⟨le_rfl, zero_le_one⟩ t ht⟩

/-- A tangle of bands along a tangle and a germ with the same cores and with its framing, made
upright near the ends, as widths have isotopic thin bands. -/
theorem IsAlong.thinIsotopic {loop : Fin n → ℝ → FramedPoint F} {arc : Fin m → ℝ → FramedPoint F}
    {c c' : Fin n → ℝ × ℝ → F × ℝ} {a a' : Fin m → ℝ × ℝ → F × ℝ} (h : IsAlong loop arc c a)
    (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a)
    (hg : KRel.IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) c' a') {η : ℝ}
    (hs : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, IsBeside (arcVelocity (fun u => (arc j u).proj) t)
      (bandWidth (a j) t) (tilt (endCut η t) (arc j t)).vector)
    (hc : ∀ i t, coreFrame (c' i) t = loop i t)
    (ha : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, coreFrame (a' j) t = tilt (endCut η t) (arc j t)) :
    KRel.ThinIsotopic (𝓡∂ 2) ((𝓡∂ 2).boundary F) L c c' (KRel.clampArc a) a' := by
  refine thinIsotopic_of_isBeside hp.isTangleGerm_clampArc hg
    (fun i t => (congrArg (·.proj) (hc i t)).trans (h.loop_core i t).symm)
    (fun j t ht => ?_) (fun i t => ?_) fun j t ht => ?_
  · rw [KRel.clampArc_zero, h.arc_core j t ht]
    exact congrArg (·.proj) (ha j t ht)
  · have e : bandWidth (c' i) t = (loop i t).vector := by rw [← hc]; rfl
    rw [e, show (fun u => c i (u, 0)) = fun u => (loop i u).proj from funext (h.loop_core i)]
    exact (h.loop_side i t).symm
  · have e : bandWidth (a' j) t = (tilt (endCut η t) (arc j t)).vector := by rw [← ha j t ht]; rfl
    have e' : bandWidth (KRel.clampArc a j) t = bandWidth (a j) t :=
      congrArg FramedPoint.vector (congrFun (coreFrame_clampArc a j) t)
    have ev : arcVelocity (fun u => KRel.clampArc a j (u, 0)) t =
        arcVelocity (fun u => (arc j u).proj) t := by
      have he : EqOn (fun u => KRel.clampArc a j (u, 0)) (fun u => (arc j u).proj) (Icc 0 1) :=
        fun u hu => (KRel.clampArc_zero a j u).trans (h.arc_core j u hu)
      show mfderivWithin 𝓘(ℝ) thickeningModel _ (Icc 0 1) t (1 : ℝ) = _
      rw [mfderivWithin_congr he (he ht)]
      rfl
    rw [e, e', ev]
    exact hs j t ht

/-- **Thickenings along a family.**  Tangles of bands along the two ends of a smooth family of
tangles of framed curves, with the same states, are isotopic. -/
theorem isotopicB_of_family {Φ : Fin n → ℝ × ℝ → FramedPoint F}
    {Ψ : Fin m → ℝ × ℝ → FramedPoint F}
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Φ i))
    (hΨ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Ψ j) (univ ×ˢ Icc 0 1))
    (h : ∀ v ∈ Icc (0 : ℝ) 1, IsTangleBand (fun i t => Φ i (v, t)) fun j t => Ψ j (v, t))
    {c c' : Fin n → ℝ × ℝ → F × ℝ} {a a' : Fin m → ℝ × ℝ → F × ℝ}
    (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a)
    (hp' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c' a')
    (hal : IsAlong (fun i t => Φ i (0, t)) (fun j t => Ψ j (0, t)) c a)
    (hal' : IsAlong (fun i t => Φ i (1, t)) (fun j t => Ψ j (1, t)) c' a')
    (σ : Fin m → Bool → L) {T T' : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary F) L}
    (hT : T.1 = (bandSystemSet c a, bandEnds a σ))
    (hT' : T'.1 = (bandSystemSet c' a', bandEnds a' σ)) : T.IsotopicB T' := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨η₀, hη₀, hfam⟩ := exists_isTangleGermFamily hΦ hΨ h
  obtain ⟨η₁, hη₁, hs⟩ := hal.exists_pos_isBeside (h 0 h0) hp
  obtain ⟨η₂, hη₂, hs'⟩ := hal'.exists_pos_isBeside (h 1 h1) hp'
  obtain ⟨η, hη, hle0, hle1, hle2⟩ : ∃ η > 0, η ≤ η₀ ∧ η ≤ η₁ ∧ η ≤ η₂ :=
    ⟨min η₀ (min η₁ η₂), lt_min hη₀ (lt_min hη₁ hη₂), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨-, C, A, hCA, hC, hA⟩ := hfam η hη hle0
  have hC0 := fun i t => (hC 0 i t).trans (by rw [Real.smoothTransition.zero])
  have hA0 := fun j t ht => (hA 0 j t ht).trans (by rw [Real.smoothTransition.zero])
  have hC1 := fun i t => (hC 1 i t).trans (by rw [Real.smoothTransition.one])
  have hA1 := fun j t ht => (hA 1 j t ht).trans (by rw [Real.smoothTransition.one])
  have e1 : KRel.ThinIsotopic (𝓡∂ 2) ((𝓡∂ 2).boundary F) L c (C 0) (KRel.clampArc a) (A 0) :=
    hal.thinIsotopic hp (hCA.isTangleGerm h0) (hs η hη hle1) hC0 hA0
  have e2 : KRel.ThinIsotopic (𝓡∂ 2) ((𝓡∂ 2).boundary F) L c' (C 1) (KRel.clampArc a') (A 1) :=
    hal'.thinIsotopic hp' (hCA.isTangleGerm h1) (hs' η hη hle2) hC1 hA1
  obtain ⟨w₁, hw₁, e1⟩ := e1.trans (hCA.isTangleGerm h0) hCA.thinIsotopic
  obtain ⟨w₂, hw₂, e2⟩ := e2
  obtain ⟨ε, hε, hthin⟩ := hCA.exists_pos_forall_isTangleParam_thinBand
  obtain ⟨w, hw, hwε, hww₁, hww₂, hw2⟩ : ∃ w > 0, w ≤ ε ∧ w ≤ w₁ ∧ w ≤ w₂ ∧ w ≤ 1 / 2 :=
    ⟨min (min ε w₁) (min w₂ (1 / 2)), lt_min (lt_min hε hw₁) (lt_min hw₂ (by norm_num)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨k, i1⟩ := hp.exists_isotopicB_thinBand_clampArc σ hT hw hw2
  obtain ⟨k', i2⟩ := hp'.exists_isotopicB_thinBand_clampArc σ hT' hw hw2
  have hm := hthin 1 h1 w hw hwε
  exact (i1.trans (e1 w hw hww₁ σ _ (StatedTangle.ofParam hm σ) rfl rfl)).trans
    (i2.trans (e2 w hw hww₂ σ _ (StatedTangle.ofParam hm σ) rfl rfl)).symm

/-! ### Existence -/

omit [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- A thinner band has a smaller width. -/
theorem bandWidth_thinBand (w : ℝ) (b : Fin m → ℝ × ℝ → F × ℝ) (j : Fin m) {t : ℝ}
    (hb : MDifferentiableAt 𝓘(ℝ) thickeningModel (fun s => b j (t, s)) 0) :
    bandWidth (thinBand w b j) t = w • bandWidth (b j) t := by
  let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderiv 𝓘(ℝ) thickeningModel (fun s => b j (t, s)) 0
  have hw : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ => w * s) 0
      ((ContinuousLinearMap.id ℝ ℝ).smulRight w) := by
    have h : HasDerivAt (fun s : ℝ => w * s) w 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul w
    exact h.hasFDerivAt.hasMFDerivAt
  have hD : HasMFDerivAt 𝓘(ℝ) thickeningModel (fun s => b j (t, s)) (w * 0) D := by
    rw [mul_zero]
    exact hb.hasMFDerivAt
  have h := (hD.comp (0 : ℝ) hw).mfderiv
  rw [show (fun s => b j (t, s)) ∘ (fun s : ℝ => w * s) = fun s => thinBand w b j (t, s) from
    funext fun s => (thinBand_apply w b j t s).symm] at h
  refine (DFunLike.congr_fun h (1 : ℝ)).trans ?_
  show D ((1 : ℝ) • w) = w • D 1
  rw [← map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

omit [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- Thinner bands of a germ run along the same framed curves. -/
theorem IsAlong.thinBand {loop : Fin n → ℝ → FramedPoint F} {arc : Fin m → ℝ → FramedPoint F}
    {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ} (h : IsAlong loop arc c a)
    (hg : KRel.IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) {w : ℝ} (hw : 0 < w) :
    IsAlong loop arc (Skein.thinBand w c) (Skein.thinBand w a) := by
  refine ⟨fun i t => ?_, fun j t ht => ?_, fun i t => ?_, fun j t ht => ?_⟩
  · rw [thinBand_apply, mul_zero]
    exact h.loop_core i t
  · rw [thinBand_apply, mul_zero]
    exact h.arc_core j t ht
  · rw [bandWidth_thinBand w c i (((hg.closed.1 i).comp (f := fun s : ℝ => (t, s))
      (contDiff_const.prodMk contDiff_id).contMDiff).mdifferentiableAt (by simp))]
    exact (h.loop_side i t).smul_right hw
  · have hd := (hg.contMDiffOn j).comp (f := fun s : ℝ => (t, s))
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn (s := univ)
      fun s _ => ⟨ht, mem_univ _⟩
    rw [bandWidth_thinBand w a j ((hd.contMDiffAt univ_mem).mdifferentiableAt (by simp))]
    exact (h.arc_side j t ht).smul_right hw

/-- **Thickenings exist.** -/
theorem exists_thickens (α : Canon.Skein.StatedTangle F) : ∃ T, Thickens α T := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨η, hη, h⟩ := exists_isTangleGermFamily (Φ := fun i p => α.loop i p.2)
    (Ψ := fun j p => α.arc j p.2)
    (fun i => (α.isTangleBand.loops.smooth i).comp contDiff_snd.contMDiff)
    (fun j => (α.isTangleBand.smooth j).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2)
    fun _ _ => α.isTangleBand
  obtain ⟨hside, C, A, hCA, hC, hA⟩ := h η hη le_rfl
  obtain ⟨w, hw, hT⟩ := hCA.exists_pos_forall_isTangleParam_thinBand
  have hT := hT 0 h0 w hw le_rfl
  have hal : IsAlong α.loop α.arc (C 0) (A 0) := by
    refine ⟨fun i t => congrArg (·.proj) (hC 0 i t), fun j t ht => congrArg (·.proj) (hA 0 j t ht),
      fun i t => ?_, fun j t ht => ?_⟩
    · rw [show bandWidth (C 0 i) t = (α.loop i t).vector from
        congrArg FramedPoint.vector (hC 0 i t)]
      exact isBeside_self.2 (α.isTangleBand.loops.independent i t)
    · rw [show bandWidth (A 0 j) t = _ from congrArg FramedPoint.vector (hA 0 j t ht)]
      exact hside 0 h0 j t ht
  exact ⟨StatedTangle.ofParam hT fun j b => α.state (j, b), _, _, hT,
    hal.thinBand (hCA.isTangleGerm h0) hw, rfl⟩

/-! ### Invariance -/

omit [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- The velocity of a curve with another parameter. -/
theorem curveVelocity_comp_param {γ : ℝ → F × ℝ} {ρ : ℝ → ℝ} {t d : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) thickeningModel γ (ρ t)) (hρ : HasDerivAt ρ d t) :
    (curveVelocity thickeningModel (fun u => γ (ρ u)) t : EuclideanSpace ℝ (Fin 2) × ℝ) =
      d • (curveVelocity thickeningModel γ (ρ t) : EuclideanSpace ℝ (Fin 2) × ℝ) := by
  let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ := mfderiv 𝓘(ℝ) thickeningModel γ (ρ t)
  refine (DFunLike.congr_fun (hγ.hasMFDerivAt.comp t hρ.hasFDerivAt.hasMFDerivAt).mfderiv
    (1 : ℝ)).trans ?_
  show D ((1 : ℝ) • d) = d • D 1
  rw [← map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

omit [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- The velocity of an arc with another parameter. -/
theorem arcVelocity_comp_param {γ : ℝ → F × ℝ} {κ : ℝ → ℝ} {t d : ℝ}
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) thickeningModel γ (Icc 0 1) (κ t)) (hκ : HasDerivAt κ d t)
    (hm : MapsTo κ (Icc 0 1) (Icc 0 1)) (ht : t ∈ Icc (0 : ℝ) 1) :
    arcVelocity (fun u => γ (κ u)) t = d • arcVelocity γ (κ t) := by
  let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderivWithin 𝓘(ℝ) thickeningModel γ (Icc 0 1) (κ t)
  refine (DFunLike.congr_fun ((hγ.hasMFDerivWithinAt.comp t
    hκ.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt hm).mfderivWithin
      ((uniqueDiffOn_Icc zero_lt_one) t ht).uniqueMDiffWithinAt) (1 : ℝ)).trans ?_
  show D ((1 : ℝ) • d) = d • D 1
  rw [← map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

omit [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- Bands run along arcs whatever these do outside `[0, 1]`. -/
theorem IsAlong.congr {loop : Fin n → ℝ → FramedPoint F} {arc arc' : Fin m → ℝ → FramedPoint F}
    {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ} (h : IsAlong loop arc c a)
    (ha : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, arc' j t = arc j t) : IsAlong loop arc' c a := by
  refine ⟨h.loop_core, fun j t ht => by rw [ha j t ht, h.arc_core j t ht], h.loop_side,
    fun j t ht => ?_⟩
  have he : EqOn (fun u => (arc' j u).proj) (fun u => (arc j u).proj) (Icc 0 1) :=
    fun u hu => congrArg (·.proj) (ha j u hu)
  have ev : arcVelocity (fun u => (arc' j u).proj) t = arcVelocity (fun u => (arc j u).proj) t := by
    show mfderivWithin 𝓘(ℝ) thickeningModel _ (Icc 0 1) t (1 : ℝ) = _
    rw [mfderivWithin_congr he (he ht)]
    rfl
  rw [ev, ha j t ht]
  exact h.arc_side j t ht

omit [T2Space F] in
/-- Renumbered bands with other parameters run along the curves with these parameters. -/
theorem IsAlong.reparam {n' m' : ℕ} {loop : Fin n → ℝ → FramedPoint F}
    {arc : Fin m → ℝ → FramedPoint F} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
    (h : IsAlong loop arc c a) (hb : IsTangleBand loop arc) (e' : Fin n' → Fin n)
    (e : Fin m' → Fin m) {ρ : Fin n' → ℝ → ℝ} {κ : Fin m' → ℝ → ℝ}
    (hρ : ∀ i t, ∃ d ≠ 0, HasDerivAt (ρ i) d t) (hκ : ∀ j t, ∃ d ≠ 0, HasDerivAt (κ j) d t)
    (hm : ∀ j, MapsTo (κ j) (Icc 0 1) (Icc 0 1)) :
    IsAlong (fun i t => loop (e' i) (ρ i t)) (fun j t => arc (e j) (κ j t))
      (fun i p => c (e' i) (ρ i p.1, p.2)) fun j p => a (e j) (κ j p.1, p.2) := by
  refine ⟨fun i t => h.loop_core _ _, fun j t ht => h.arc_core _ _ (hm j ht), fun i t => ?_,
    fun j t ht => ?_⟩
  · obtain ⟨d, hd, hdt⟩ := hρ i t
    have hs : MDifferentiableAt 𝓘(ℝ) thickeningModel (fun u => (loop (e' i) u).proj) (ρ i t) :=
      ((Bundle.contMDiff_proj _).comp (hb.loops.smooth (e' i))).mdifferentiableAt (n := ∞) (by simp)
    rw [curveVelocity_comp_param hs hdt]
    exact (h.loop_side (e' i) (ρ i t)).smul_left hd
  · obtain ⟨d, hd, hdt⟩ := hκ j t
    have hs : MDifferentiableWithinAt 𝓘(ℝ) thickeningModel (fun u => (arc (e j) u).proj) (Icc 0 1)
        (κ j t) := ((Bundle.contMDiff_proj _).comp_contMDiffOn (hb.smooth (e j))).mdifferentiableOn
          (n := ∞) (by simp) _ (hm j ht)
    rw [arcVelocity_comp_param hs hdt (hm j) ht]
    exact (h.arc_side (e j) (κ j t) (hm j ht)).smul_left hd

variable {α β : Canon.Skein.StatedTangle F} {T T' : StatedSurfaceTangle (𝓡∂ 2) F}

/-- Two thickenings of one tangle are isotopic. -/
theorem Thickens.isotopicB_self (hT : Thickens α T) (hT' : Thickens α T') : T.IsotopicB T' := by
  obtain ⟨c, a, hp, hal, e⟩ := hT
  obtain ⟨c', a', hp', hal', e'⟩ := hT'
  exact isotopicB_of_family (Φ := fun i p => α.loop i p.2) (Ψ := fun j p => α.arc j p.2)
    (fun i => (α.isTangleBand.loops.smooth i).comp contDiff_snd.contMDiff)
    (fun j => (α.isTangleBand.smooth j).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2)
    (fun _ _ => α.isTangleBand) hp hp' hal hal' _ e e'

/-- Thickenings of tangles joined by one step of an isotopy are isotopic. -/
theorem Thickens.isotopicB_of_step (hT : Thickens α T) (hT' : Thickens β T')
    (h : α.IsotopyStep β) : T.IsotopicB T' := by
  obtain ⟨e, r, ⟨e', r', Φ, Ψ, hΦ, hΨ, hb, h0, h0', h1, h1'⟩, hst⟩ := h
  obtain ⟨c, a, hp, hal, hT⟩ := hT
  obtain ⟨c', a', hp', hal', hT'⟩ := hT'
  -- the changes of parameter are affine
  let ε : Bool → ℝ := fun b => if b then -1 else 1
  let δ : Bool → ℝ := fun b => if b then 1 else 0
  have hε : ∀ b, ε b ≠ 0 := fun b => by cases b <;> simp [ε]
  have hd : ∀ x b t, HasDerivAt (fun t => x + ε b * t) (ε b) t := fun x b t => by
    simpa using ((hasDerivAt_id t).const_mul (ε b)).const_add x
  have hm : ∀ b, MapsTo (fun t => δ b + ε b * t) (Icc 0 1) (Icc 0 1) := fun b t ht => by
    cases b
    · simpa [δ, ε] using ht
    · show 1 + -1 * t ∈ Icc (0 : ℝ) 1
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨hp'', hset, hends⟩ := hp'.reparam e' e (ρ := fun i t => 0 + ε (r' i) * t)
    (κ := fun j t => δ (r j) + ε (r j) * t)
    (fun i => ⟨by fun_prop, fun s => by rw [(hd _ _ s).deriv]; exact hε _, by
        cases r' i
        · exact .inl fun s => by simp [ε]
        · exact .inr fun s => by simp [ε]; ring⟩)
    fun j => ⟨by fun_prop, fun s => by rw [(hd _ _ s).deriv]; exact hε _,
      (hm _).image_subset.antisymm fun t ht => ⟨_, hm (r j) ht, by cases r j <;> simp [δ, ε]⟩⟩
  refine isotopicB_of_family hΦ hΨ (fun v _ => hb v) hp hp'' ?_ ?_ _ hT
    (hT'.trans (Prod.ext hset.symm ?_))
  · rw [show (fun i t => Φ i (0, t)) = α.loop from funext₂ h0]
    exact hal.congr h0'
  · rw [show (fun i t => Φ i (1, t)) = fun i t => β.loop (e' i) (0 + ε (r' i) * t) from
      funext₂ fun i t => by rw [h1]; cases r' i <;> simp [ε]]
    exact (hal'.reparam β.isTangleBand e' e (fun i t => ⟨_, hε _, hd _ _ t⟩)
      (fun j t => ⟨_, hε _, hd _ _ t⟩) fun j => hm (r j)).congr fun j t ht => by
        rw [h1' j t ht]
        cases r j <;> simp [δ, ε, sub_eq_add_neg]
  · have hs : (fun j b => β.state (e j, decide (δ (r j) + ε (r j) * cond b 1 0 = 1))) =
        fun j b => α.state (j, b) := funext₂ fun j b => by
      rw [← hst]
      congr 2
      cases r j <;> cases b <;> simp [δ, ε]
    have h := hends fun j b => β.state (j, b)
    rw [hs] at h
    exact h.symm

/-- **The thickenings of isotopic tangles are isotopic.** -/
theorem Thickens.isotopicB (hT : Thickens α T) (hT' : Thickens β T') (h : α.IsIsotopic β) :
    T.IsotopicB T' := by
  induction h generalizing T T' with
  | rel α β h => exact hT.isotopicB_of_step hT' h
  | refl α => exact hT.isotopicB_self hT'
  | symm α β _ ih => exact (ih hT' hT).symm
  | trans α β γ _ _ ih ih' =>
    obtain ⟨T₁, hT₁⟩ := exists_thickens β
    exact (ih hT hT₁).trans (ih' hT₁ hT')

end Links5
