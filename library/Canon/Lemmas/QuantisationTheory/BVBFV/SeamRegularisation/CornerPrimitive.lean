/-
A small primitive of the loop on the wrong quadrant.
-/
import Canon.Lemmas.Manifold.SmoothRetraction
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.CornerLift
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.SmallPrimitive

/-!
# A primitive of the loop

On the wrong quadrant the loop is its pull-back from the centres plus the differential of its
integral along the segments to them.  When the form is mild at the corner, that is the width
times it is integrable uniformly in the width and tends to zero almost everywhere, the loop at
the centres has a small primitive on a tube of the seam.  Cut off across the quadrant it gives the
form joining the two ends of the band.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.IsMildCorner`: the condition at the corner.
* `QuantisationTheory.BVBFV.SeamRegularisation.loopPrimitive`: the primitive.
* `QuantisationTheory.BVBFV.SeamRegularisation.loopCorrection`: the joining form.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.exists_loopPrimitive_properties`
* `QuantisationTheory.BVBFV.SeamRegularisation.isLoopCorrection_loopCorrection`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Manifold MeasureTheory Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

/-- Zero up to five, one from six on. -/
def wrongStep (x : ℝ) : ℝ :=
  Real.smoothTransition (x - 5)

/-- The cut-off across the wrong quadrant: one beyond six widths in the second height, zero
before five widths in it and beyond six in the first. -/
def wrongCut (h : ℝ × ℝ × ℝ) : ℝ :=
  1 - (1 - wrongStep (-h.2.1 / h.2.2)) * wrongStep (h.1 / h.2.2)

theorem contDiffAt_wrongCut {h : ℝ × ℝ × ℝ} (hw : 0 < h.2.2) : ContDiffAt ℝ ∞ wrongCut h := by
  have hs : ContDiff ℝ ∞ wrongStep :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  exact contDiffAt_const.sub ((contDiffAt_const.sub (hs.contDiffAt.comp h
    (contDiffAt_snd.fst.neg.div contDiffAt_snd.snd hw.ne'))).mul
      (hs.contDiffAt.comp h (contDiffAt_fst.div contDiffAt_snd.snd hw.ne')))

/-- The segment to the centre. -/
def contraction (x : (ℝ × ℝ × ℝ) × ℝ) : ℝ × ℝ × ℝ :=
  (5 * x.1.2.2 + (x.1.1 - 5 * x.1.2.2) * Real.smoothTransition x.2,
    -(5 * x.1.2.2) + (x.1.2.1 + 5 * x.1.2.2) * Real.smoothTransition x.2, x.1.2.2)

theorem contDiff_contraction : ContDiff ℝ ∞ contraction :=
  ((contDiff_const.mul contDiff_fst.snd.snd).add
    ((contDiff_fst.fst.sub (contDiff_const.mul contDiff_fst.snd.snd)).mul
      (Real.smoothTransition.contDiff.comp contDiff_snd))).prodMk
  (((contDiff_const.mul contDiff_fst.snd.snd).neg.add
    ((contDiff_fst.snd.fst.add (contDiff_const.mul contDiff_fst.snd.snd)).mul
      (Real.smoothTransition.contDiff.comp contDiff_snd))).prodMk contDiff_fst.snd.snd)

variable {k q N : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin k)) S]
  [IsManifold (𝓡 k) ∞ S] {δ : ℝ}
  {Φ : (z : (S × S) × (ℝ × ℝ × ℝ)) →
    TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin (q + 1 + 1)]→L[ℝ] ℝ}
  {ι : S → EuclideanSpace ℝ (Fin N)} {r : EuclideanSpace ℝ (Fin N) → S}
  {U₀ : Set (EuclideanSpace ℝ (Fin N))}
  {A : Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))}

/-- **Mild at the corner**: almost everywhere on the set `A` of the tube the width times the lifted
form, at heights of the loop, is bounded by an integrable function and tends to zero. -/
structure IsMildCorner {m : ℕ} (r : EuclideanSpace ℝ (Fin N) → S)
    (A : Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))) (δ : ℝ)
    (Φ : (z : (S × S) × (ℝ × ℝ × ℝ)) →
      TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin (m + 1)]→L[ℝ] ℝ) :
    Prop where
  exists_bound : ∃ M : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ,
    IntegrableOn M A (volume.prod volume) ∧ ∀ᵐ y ∂(volume.prod volume).restrict A,
      ∀ w ∈ Ioo 0 (δ / 10), ∀ h ∈ loopHeights w, w * ‖liftedForm r Φ (y, h)‖ ≤ M y
  tendsto_zero : ∀ᵐ y ∂(volume.prod volume).restrict A, ∀ ε > 0, ∀ᶠ w in 𝓝[>] (0 : ℝ),
    ∀ h ∈ loopHeights w, w * ‖liftedForm r Φ (y, h)‖ ≤ ε

/-- The embedded pair with the width. -/
def centreProjection (ι : S → EuclideanSpace ℝ (Fin N)) (z : (S × S) × (ℝ × ℝ × ℝ)) :
    (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ :=
  ((ι z.1.1, ι z.1.2), z.2.2.2)

/-- **The primitive of the loop** with weight `φ`, from the width `w₁`. -/
def loopPrimitive (ι : S → EuclideanSpace ℝ (Fin N)) (r : EuclideanSpace ℝ (Fin N) → S)
    (φ : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (A : Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))) (w₁ : ℝ)
    (Φ : (z : (S × S) × (ℝ × ℝ × ℝ)) →
      TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin (q + 1 + 1)]→L[ℝ] ℝ) :
    (z : (S × S) × (ℝ × ℝ × ℝ)) →
      TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin q]→L[ℝ] ℝ :=
  Manifold.pullback _ 𝓘(ℝ, (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ)
      (centreProjection ι) (smallPrimitive φ (volume.prod volume) A w₁ (centredLoop r Φ)) +
    stageIntegral (loopIntegral Φ) contraction

/-- **The joining form** of a primitive. -/
def loopCorrection (K : (z : (S × S) × (ℝ × ℝ × ℝ)) →
    TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin q]→L[ℝ] ℝ) :
    (z : (S × S) × (ℝ × ℝ × ℝ)) →
      TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin (q + 1)]→L[ℝ] ℝ :=
  Manifold.extDeriv (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) fun y => wrongCut y.2 • K y

omit [ChartedSpace (EuclideanSpace ℝ (Fin k)) S] [IsManifold (𝓡 k) ∞ S] in
theorem isOpen_wrongQuadrant (δ : ℝ) : IsOpen (wrongQuadrant S δ) := by
  show IsOpen ({z : (S × S) × (ℝ × ℝ × ℝ) | z.2 ∈ heightDomain δ} ∩
    ({z | 4 * z.2.2.2 < z.2.1} ∩ {z | z.2.2.1 < -(4 * z.2.2.2)}))
  exact ((isOpen_heightDomain δ).preimage continuous_snd).inter
    ((isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop)))

/-- **A primitive of the loop cut off across the quadrant** joins the ends of the band. -/
theorem isLoopCorrection_loopCorrection
    {K : (z : (S × S) × (ℝ × ℝ × ℝ)) →
      TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin q]→L[ℝ] ℝ}
    (hK : IsSmoothFormOn (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (wrongQuadrant S δ) K)
    (hd : ∀ z ∈ wrongQuadrant S δ,
      Manifold.extDeriv (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) K z = loopIntegral Φ z) :
    IsLoopCorrection δ Φ (loopCorrection K) := by
  have hQ := isOpen_wrongQuadrant (S := S) δ
  have hcut := hK.smul_fun_at (f := fun y : (S × S) × (ℝ × ℝ × ℝ) => wrongCut y.2) fun y hy =>
    (contDiffAt_wrongCut hy.1.2.2.1).contMDiffAt.comp y contMDiffAt_snd
  refine ⟨hcut.extDeriv hQ, fun z hz => extDeriv_extDeriv_apply hQ hcut hz,
    fun z hz ha hb => ?_, fun z hz ha hb => ?_⟩
  · rw [loopCorrection, extDeriv_smul_fun_of_eventually (c := 1), one_smul, hd z hz]
    have hO : IsOpen (wrongQuadrant S δ ∩ {y | y.2.2.1 < -(6 * y.2.2.2)}) :=
      hQ.inter (isOpen_lt (by fun_prop) (by fun_prop))
    filter_upwards [hO.mem_nhds ⟨hz, hb⟩] with y hy
    have hw : 0 < y.2.2.2 := hy.1.1.2.2.1
    rw [wrongCut, wrongStep, Real.smoothTransition.one_of_one_le, sub_self, zero_mul, sub_zero]
    rw [le_sub_iff_add_le, le_div_iff₀ hw]
    linarith [show y.2.2.1 < -(6 * y.2.2.2) from hy.2]
  · rw [loopCorrection, extDeriv_smul_fun_of_eventually (c := 0), zero_smul]
    have hO : IsOpen (wrongQuadrant S δ ∩
        ({y | 6 * y.2.2.2 < y.2.1} ∩ {y | -(5 * y.2.2.2) < y.2.2.1})) :=
      hQ.inter ((isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop)))
    filter_upwards [hO.mem_nhds ⟨hz, ha, hb⟩] with y hy
    have hw : 0 < y.2.2.2 := hy.1.1.2.2.1
    rw [wrongCut, wrongStep, wrongStep, Real.smoothTransition.zero_of_nonpos,
      Real.smoothTransition.one_of_one_le, sub_zero, one_mul, sub_self]
    · rw [le_sub_iff_add_le, le_div_iff₀ hw]
      linarith [show 6 * y.2.2.2 < y.2.1 from hy.2.1]
    · rw [sub_nonpos, div_le_iff₀ hw]
      linarith [show -(5 * y.2.2.2) < y.2.2.1 from hy.2.2]

variable [T2Space S]

/-- The loop at the centres is integrable down to width zero and tends to zero in the mean. -/
theorem centredLoop_integrable (hΦ : IsClosedOffCorner δ Φ) (hmild : IsMildCorner r A δ Φ)
    (hU₀ : IsOpen U₀) (hr : ContMDiffOn (𝓡 N) (𝓡 k) ∞ r U₀) (hA : IsCompact A)
    (hAU : A ⊆ U₀ ×ˢ U₀) {w₁ : ℝ} (hw₁ : w₁ ∈ Ioo 0 (δ / 10)) :
    IntegrableOn (fun z => timeInsertion (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) q
        (centredLoop r Φ z)) (A ×ˢ Ioc 0 w₁) ((volume.prod volume).prod volume) ∧
      ∀ {η : ℕ → ℝ}, (∀ j, η j ∈ Ioc 0 w₁) → Tendsto η atTop (𝓝 0) →
        Tendsto (fun j => ∫ y in A, ‖widthSlice (centredLoop r Φ) (η j) y‖ ∂volume.prod volume)
          atTop (𝓝 0) := by
  obtain ⟨C, hC, hloop⟩ := exists_norm_centredLoop_le hΦ hU₀ hr
  obtain ⟨M, hM, hMb⟩ := hmild.exists_bound
  obtain ⟨hsm, -⟩ := centredLoop_properties hΦ hU₀ hr
  have hsub : A ×ˢ Ioc 0 w₁ ⊆ (U₀ ×ˢ U₀) ×ˢ Ioo 0 (δ / 10) := fun z hz =>
    ⟨hAU hz.1, hz.2.1, hz.2.2.trans_lt hw₁.2⟩
  have hb : ∀ᵐ y ∂(volume.prod volume).restrict A,
      ∀ w ∈ Ioc 0 w₁, ‖centredLoop r Φ (y, w)‖ ≤ C * max (M y) 0 := by
    filter_upwards [hMb, self_mem_ae_restrict hA.measurableSet] with y hy hyA w hw
    exact hloop y (hAU hyA) w ⟨hw.1, hw.2.trans_lt hw₁.2⟩ _ (le_max_right _ _)
      fun h hh => (hy w ⟨hw.1, hw.2.trans_lt hw₁.2⟩ h hh).trans (le_max_left _ _)
  refine ⟨?_, fun {η} hη hη0 => ?_⟩
  · have := secondCountableTopologyEither_of_left ((EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ)
      ((EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) [⋀^Fin q]→L[ℝ] ℝ)
    set T := timeInsertion (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) q
    have hmeas : AEStronglyMeasurable (fun z => T (centredLoop r Φ z))
        (((volume.prod volume).prod volume).restrict (A ×ˢ Ioc 0 w₁)) :=
      ((T.continuous.comp_continuousOn hsm.continuousOn).mono hsub).aestronglyMeasurable
        (hA.measurableSet.prod measurableSet_Ioc)
    have hint : Integrable (fun z : (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ => ‖T‖ * C * max (M z.1) 0 * (1 : ℝ))
        (((volume.prod volume).restrict A).prod (volume.restrict (Ioc 0 w₁))) :=
      (hM.pos_part.const_mul (‖T‖ * C)).mul_prod (integrable_const 1)
    rw [Measure.prod_restrict] at hint
    refine hint.mono' hmeas ?_
    have hfst : ∀ᵐ z ∂((volume.prod volume).prod volume).restrict (A ×ˢ Ioc 0 w₁),
        ∀ w ∈ Ioc 0 w₁, ‖centredLoop r Φ (z.1, w)‖ ≤ C * max (M z.1) 0 := by
      rw [← Measure.prod_restrict]
      exact Measure.quasiMeasurePreserving_fst.ae hb
    filter_upwards [hfst, self_mem_ae_restrict (hA.measurableSet.prod measurableSet_Ioc)]
      with z hz hzA
    rw [mul_one, mul_assoc]
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hz z.2 hzA.2) (norm_nonneg _))
  · set L := ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) ℝ
    have hsl : ∀ y, ∀ w, ‖widthSlice (centredLoop r Φ) w y‖ ≤
        ‖L‖ ^ (q + 1) * ‖centredLoop r Φ (y, w)‖ := fun y w => by
      refine ((centredLoop r Φ (y, w)).norm_compContinuousLinearMap_le L).trans_eq ?_
      rw [Fintype.card_fin, mul_comm]
    have h0 : (0 : ℝ) = ∫ _y in A, (0 : ℝ) ∂volume.prod volume := (integral_zero _ _).symm
    rw [h0]
    refine tendsto_integral_of_dominated_convergence
      (fun y => ‖L‖ ^ (q + 1) * (C * max (M y) 0)) (fun j => ?_)
      ((hM.pos_part.const_mul C).const_mul _) (fun j => ?_) ?_
    · refine (ContinuousOn.norm ?_).aestronglyMeasurable hA.measurableSet
      exact ((ContinuousAlternatingMap.compContinuousLinearMapCLM L).continuous.comp_continuousOn
        (hsm.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun y hy =>
          hsub ⟨hy, hη j⟩))
    · filter_upwards [hb] with y hy
      rw [norm_norm]
      exact (hsl y _).trans (mul_le_mul_of_nonneg_left (hy _ (hη j)) (by positivity))
    · filter_upwards [hmild.tendsto_zero, self_mem_ae_restrict hA.measurableSet] with y hy hyA
      refine squeeze_zero (fun j => norm_nonneg _) (fun j => hsl y (η j)) ?_
      rw [← mul_zero (‖L‖ ^ (q + 1))]
      refine Tendsto.const_mul _ (Metric.tendsto_atTop.2 fun ε hε => ?_)
      have hη' : Tendsto η atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨hη0, Eventually.of_forall fun j => (hη j).1⟩
      obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 (hη'.eventually (hy (ε / (C + 1)) (by positivity)))
      refine ⟨j₀, fun j hj => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_norm]
      refine (hloop y (hAU hyA) _ ⟨(hη j).1, (hη j).2.trans_lt hw₁.2⟩ _ (by positivity)
        (hj₀ j hj)).trans_lt ?_
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith

omit [T2Space S] in
/-- The central segment stays in the quadrant of both routes. -/
theorem contraction_mem {h : ℝ × ℝ × ℝ} (hh : h ∈ heightDomain δ) (hδ : h.2.2 < δ / 10)
    (ha : 4 * h.2.2 < h.1) (hb : h.2.1 < -(4 * h.2.2)) (τ : ℝ) :
    contraction (h, τ) ∈ heightDomain δ ∧ h.2.2 < |(contraction (h, τ)).1| ∧
      h.2.2 < |(contraction (h, τ)).2.1| := by
  obtain ⟨h1, h2, h3, h4⟩ := hh
  have hc := centreHeights_mem (δ := δ) ⟨h3, hδ⟩
  have e1 := abs_move_lt hc.1 h1 τ
  have e2 := abs_move_lt hc.2.1 h2 τ
  have t0 := Real.smoothTransition.nonneg τ
  have t1 := Real.smoothTransition.le_one τ
  simp only [centreHeights, sub_neg_eq_add] at e1 e2
  refine ⟨⟨e1, e2, h3, h4⟩, ?_, ?_⟩
  · refine lt_of_lt_of_le ?_ (le_abs_self _)
    show h.2.2 < 5 * h.2.2 + (h.1 - 5 * h.2.2) * Real.smoothTransition τ
    nlinarith
  · refine lt_of_lt_of_le ?_ (neg_le_abs _)
    show h.2.2 < -(-(5 * h.2.2) + (h.2.1 + 5 * h.2.2) * Real.smoothTransition τ)
    nlinarith

/-- The loop at the centres has a small primitive near the seam at small widths. -/
theorem exists_centredPrimitive_properties [CompactSpace S] (hδ : 0 < δ)
    (hΦ : IsClosedOffCorner δ Φ) (hU₀ : IsOpen U₀) (hr : ContMDiffOn (𝓡 N) (𝓡 k) ∞ r U₀)
    (hι : Continuous ι) (hA : IsCompact A)
    (hAU : A ⊆ U₀ ×ˢ U₀) (hιA : range (Prod.map ι ι) ⊆ interior A)
    (hmild : IsMildCorner r A δ Φ) :
    ∃ (U' : Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))) (w₀ w₁ : ℝ) (φ : (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) → ℝ), IsOpen U' ∧ 0 < w₀ ∧ w₀ ≤ δ / 10 ∧
      range (Prod.map ι ι) ⊆ U' ∧ U' ⊆ U₀ ×ˢ U₀ ∧
      (ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ ball 0 1 ∧ w₁ ∈ Ioo 0 (δ / 10)) ∧
      ContDiffOn ℝ ∞ (smallPrimitive φ (volume.prod volume) A w₁ (centredLoop r Φ))
        (U' ×ˢ Ioo 0 w₀) ∧
      ∀ z ∈ U' ×ˢ Ioo 0 w₀, _root_.extDeriv
        (smallPrimitive φ (volume.prod volume) A w₁ (centredLoop r Φ)) z = centredLoop r Φ z := by
  have hK : IsCompact (range (Prod.map ι ι)) := isCompact_range (hι.prodMap hι)
  obtain ⟨ρ, hρ, hρA⟩ := hK.exists_thickening_subset_open isOpen_interior hιA
  set w₀ := min (δ / 10) (ρ / 2) with hw₀
  have hw₀pos : 0 < w₀ := lt_min (by positivity) (by positivity)
  set U' := thickening (ρ / 2) (range (Prod.map ι ι))
  have hU' : IsOpen U' := isOpen_thickening
  have hmapsA : ∀ y ∈ U', ∀ ξ : (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)), ‖ξ‖ < 1 → ∀ w ∈ Ioo (0 : ℝ) w₀, y + w • ξ ∈ A := by
    intro y hy ξ hξ w hw
    obtain ⟨x, hx, hyx⟩ := mem_thickening_iff.1 hy
    refine interior_subset (hρA (mem_thickening_iff.2 ⟨x, hx, ?_⟩))
    have h2 : dist (y + w • ξ) y ≤ w := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hw.1]
      exact mul_le_of_le_one_right hw.1.le hξ.le
    linarith [dist_triangle (y + w • ξ) y x, hw.2, min_le_right (δ / 10) (ρ / 2)]
  set w₁ := w₀ / 2 with hw₁def
  have hw₁ : w₁ ∈ Ioo 0 w₀ := ⟨by positivity, half_lt_self hw₀pos⟩
  have hw₁δ : w₁ ∈ Ioo 0 (δ / 10) := ⟨hw₁.1, hw₁.2.trans_le (min_le_left _ _)⟩
  obtain ⟨hcs, hcd⟩ := centredLoop_properties hΦ hU₀ hr
  have hsubw : (U₀ ×ˢ U₀) ×ˢ Ioo 0 w₀ ⊆ (U₀ ×ˢ U₀) ×ˢ Ioo 0 (δ / 10) :=
    prod_mono subset_rfl (Ioo_subset_Ioo_right (min_le_left _ _))
  obtain ⟨hf, hslice⟩ := centredLoop_integrable hΦ hmild hU₀ hr hA hAU hw₁δ
  set bump : ContDiffBump (0 : (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  set φ := bump.normed (volume.prod volume : Measure (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))) with hφdef
  have hφ : ContDiff ℝ ∞ φ := bump.contDiff_normed
  have hsupp : tsupport φ ⊆ ball 0 1 := by
    rw [hφdef, bump.tsupport_normed_eq]
    exact closedBall_subset_ball (show (1 / 2 : ℝ) < 1 by norm_num)
  set η : ℕ → ℝ := fun j => w₁ / (j + 1)
  have hη : ∀ j, η j ∈ Ioc 0 w₁ := fun j =>
    ⟨by have := hw₁.1; positivity, div_le_self hw₁.1.le (by
      linarith [Nat.cast_nonneg (α := ℝ) j])⟩
  have hη0 : Tendsto η atTop (𝓝 0) := by
    simpa [η, div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul w₁
  set P := smallPrimitive φ (volume.prod volume) A w₁ (centredLoop r Φ)
  have hPs : ContDiffOn ℝ ∞ P (U' ×ˢ Ioo 0 w₀) :=
    contDiffOn_smallPrimitive (hU₀.prod hU₀) hU' hA hAU hmapsA hw₁ (hcs.mono hsubw)
      (fun z hz => hcd z (hsubw hz)) hf hφ hsupp
  have hPd : ∀ z ∈ U' ×ˢ Ioo 0 w₀, _root_.extDeriv P z = centredLoop r Φ z := fun z hz =>
    extDeriv_smallPrimitive (hU₀.prod hU₀) hU' hA hAU hmapsA hw₁ (hcs.mono hsubw)
      (fun z hz => hcd z (hsubw hz)) hf hφ hsupp bump.integral_normed hη hη0 (hslice hη hη0) hz
  exact ⟨U', w₀, w₁, φ, hU', hw₀pos, min_le_left _ _, self_subset_thickening (by positivity) _,
    fun y hy => hAU (interior_subset (hρA (thickening_mono (half_le_self hρ.le) _ hy))),
    ⟨hφ, hsupp, hw₁δ⟩, hPs, hPd⟩

/-- A primitive at the centres, carried back and joined by the segments, is one of the loop. -/
theorem contractedPrimitive_properties (hΦ : IsClosedOffCorner δ Φ) (hU₀ : IsOpen U₀)
    (hr : ContMDiffOn (𝓡 N) (𝓡 k) ∞ r U₀) (hι : ContMDiff (𝓡 k) (𝓡 N) ∞ ι)
    (hrι : ∀ s, r (ι s) = s) {U' : Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))} {w₀ : ℝ} (hU' : IsOpen U') (hw₀δ : w₀ ≤ δ / 10)
    (hιU' : range (Prod.map ι ι) ⊆ U') (hU'U : U' ⊆ U₀ ×ˢ U₀)
    {P : (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ → ((EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ) [⋀^Fin q]→L[ℝ] ℝ} (hPs : ContDiffOn ℝ ∞ P (U' ×ˢ Ioo 0 w₀))
    (hPd : ∀ z ∈ U' ×ˢ Ioo 0 w₀, _root_.extDeriv P z = centredLoop r Φ z) :
    IsSmoothFormOn (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
        (wrongQuadrant S (min δ (8 * w₀)))
        (Manifold.pullback _ 𝓘(ℝ, (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ) (centreProjection ι) P +
          stageIntegral (loopIntegral Φ) contraction) ∧
      ∀ z ∈ wrongQuadrant S (min δ (8 * w₀)),
        Manifold.extDeriv (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
          (Manifold.pullback _ 𝓘(ℝ, (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ) (centreProjection ι) P +
            stageIntegral (loopIntegral Φ) contraction) z = loopIntegral Φ z := by
  set δ' := min δ (8 * w₀)
  set Q := wrongQuadrant S δ'
  have hQ : IsOpen Q := isOpen_wrongQuadrant δ'
  have hQw : ∀ z ∈ Q, z.2 ∈ heightDomain δ ∧ z.2.2.2 < w₀ := fun z hz => by
    obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := hz
    exact ⟨⟨h1.trans_le (min_le_left _ _), h2.trans_le (min_le_left _ _), h3,
      by linarith [min_le_left δ (8 * w₀)]⟩, by linarith [min_le_right δ (8 * w₀)]⟩
  set W := {z : (S × S) × (ℝ × ℝ × ℝ) |
    z.2 ∈ heightDomain δ ∧ z.2.2.2 < |z.2.1| ∧ z.2.2.2 < |z.2.2.1|}
  obtain ⟨hs₁, hd₁⟩ := routeSecondFirst_properties hΦ
  obtain ⟨hs₂, hd₂⟩ := routeFirstSecond_properties hΦ
  have h₁ := hs₁.mono (V := W) fun z hz => ⟨hz.1, hz.2.1⟩
  have h₂ := hs₂.mono (V := W) fun z hz => ⟨hz.1, hz.2.2⟩
  have hclosed : ∀ z ∈ W, Manifold.extDeriv (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
      (loopIntegral Φ) z = 0 := fun z hz => by
    rw [loopIntegral, h₁.extDeriv_sub h₂ hz, hd₁ _ hz.1 hz.2.1, hd₂ _ hz.1 hz.2.2, sub_self]
  obtain ⟨hGs, hGd⟩ := stageIntegral_properties (Φ := loopIntegral Φ) ⟨h₁.sub h₂, hclosed⟩ hQ
    (fun z hz τ => contDiff_contraction.contDiffAt)
    (fun z hz τ => contraction_mem (hQw z hz).1
      ((hQw z hz).2.trans_le hw₀δ) hz.2.1 hz.2.2 τ)
  have hproj : ∀ z ∈ Q, ContMDiffAt (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
      𝓘(ℝ, (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ) ∞ (centreProjection ι) z := fun z _ =>
    (((hι _).comp z (contMDiffAt_fst.comp z contMDiffAt_fst)).prodMk_space
      ((hι _).comp z (contMDiffAt_snd.comp z contMDiffAt_fst))).prodMk_space
      (contDiffAt_snd.snd.contMDiffAt.comp z contMDiffAt_snd)
  have hmaps : MapsTo (centreProjection ι) Q (U' ×ˢ Ioo 0 w₀) := fun z hz =>
    ⟨hιU' ⟨z.1, rfl⟩, (hQw z hz).1.2.2.1, (hQw z hz).2⟩
  have hP : IsSmoothFormOn 𝓘(ℝ, (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ) (U' ×ˢ Ioo 0 w₀) P :=
    isSmoothFormOn_of_contDiffOn (hU'.prod isOpen_Ioo) hPs
  have hPK := hP.pullback hQ hproj hmaps
  refine ⟨hPK.add hGs, fun z hz => ?_⟩
  rw [hPK.extDeriv_add hGs hz, hGd z hz, hP.extDeriv_pullback hQ hproj hmaps hz]
  have e1 : (Prod.map id fun y : ℝ × ℝ × ℝ => contraction (y, 1)) =
      fun z : (S × S) × (ℝ × ℝ × ℝ) => z := by
    funext y
    refine Prod.ext rfl ?_
    simp [contraction]
  have e0 : (Prod.map id fun y : ℝ × ℝ × ℝ => contraction (y, 0)) =
      fun z : (S × S) × (ℝ × ℝ × ℝ) => centreLift r (centreProjection ι z) := by
    funext y
    refine Prod.ext (Prod.ext (hrι _).symm (hrι _).symm) ?_
    simp [contraction, centreLift, centreProjection, centreHeights]
  rw [e1, e0, pullback_id_at]
  have hzι : centreProjection ι z ∈ U' ×ˢ Ioo 0 w₀ := hmaps hz
  have hcent : MDifferentiableAt 𝓘(ℝ, (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ) (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (centreLift r) (centreProjection ι z) :=
    ((contMDiffAt_tubeLift (k := k) hU₀ hr (hU'U hzι.1)).2 z.2.2.2).mdifferentiableAt (by simp)
  have hval : Manifold.extDeriv 𝓘(ℝ, (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ) P (centreProjection ι z) =
      Manifold.pullback 𝓘(ℝ, (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ) (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (centreLift r) (loopIntegral Φ)
        (centreProjection ι z) :=
    (congrFun (Manifold.extDeriv_self P) _).trans (hPd _ hzι)
  have hsame := (pullback_apply_congr (I := (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))) (f := centreProjection ι) (x := z) hval).trans
    (pullback_pullback_at (g := centreProjection ι) (h := centreLift r) hcent
      ((hproj z hz).mdifferentiableAt (by simp)) (loopIntegral Φ))
  rw [hsame]
  abel

/-- **The loop has a small primitive** on the wrong quadrant at small widths. -/
theorem exists_loopPrimitive_properties [CompactSpace S] (hδ : 0 < δ)
    (hΦ : IsClosedOffCorner δ Φ) (hU₀ : IsOpen U₀) (hr : ContMDiffOn (𝓡 N) (𝓡 k) ∞ r U₀)
    (hι : ContMDiff (𝓡 k) (𝓡 N) ∞ ι) (hrι : ∀ s, r (ι s) = s) (hA : IsCompact A)
    (hAU : A ⊆ U₀ ×ˢ U₀) (hιA : range (Prod.map ι ι) ⊆ interior A)
    (hmild : IsMildCorner r A δ Φ) :
    ∃ δ' ∈ Ioc 0 δ, ∃ (φ : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ) (w₁ : ℝ),
      (ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ ball 0 1 ∧ w₁ ∈ Ioo 0 (δ / 10)) ∧
      IsSmoothFormOn (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (wrongQuadrant S δ')
          (loopPrimitive ι r φ A w₁ Φ) ∧
        ∀ z ∈ wrongQuadrant S δ', Manifold.extDeriv (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
          (loopPrimitive ι r φ A w₁ Φ) z = loopIntegral Φ z := by
  obtain ⟨U', w₀, w₁, φ, hU', hw₀pos, hw₀δ, hιU', hU'U, hφ, hPs, hPd⟩ :=
    exists_centredPrimitive_properties hδ hΦ hU₀ hr hι.continuous hA hAU hιA hmild
  exact ⟨min δ (8 * w₀), ⟨by positivity, min_le_left _ _⟩, φ, w₁, hφ,
    contractedPrimitive_properties hΦ hU₀ hr hι hrι hU' hw₀δ hιU' hU'U hPs hPd⟩

end QuantisationTheory.BVBFV.SeamRegularisation
