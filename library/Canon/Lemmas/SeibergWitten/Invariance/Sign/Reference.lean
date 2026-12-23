/-
The sign of a point of the family is the flow from the configuration zero at its own time.
-/
import Canon.Lemmas.Analysis.SymmetricFamilyCount.PairBordered
import Canon.Lemmas.SeibergWitten.Invariance.Equivariance

/-!
# The reference edge of the signs

At the configuration zero the derivative of the family commutes with the quarter phase and does
not depend on the time on forms, so the flow between two times is even.  Hence the sign of a point
`(t, x)` relative to any time is the parity of the flow from `0` to `x` at the time `t` of the
operators bordered by the phase direction.

## Main results

* `SeibergWitten.PathData.spaceDeriv_family_quarterPhase`: the commutation.
* `SeibergWitten.PathData.spaceDeriv_family_zero_eq_of_phase_eq_zero`: the fixed vectors.
* `SeibergWitten.PathData.even_segmentFlow_reference`: the reference edge is even.
* `SeibergWitten.PathData.paritySign_eq_pairFlow`: the sign.
-/

open MeasureTheory Set Module Quaternion Manifold Filter Manifold.SobolevEmbedding
  SymmetricFamilyCount
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace SeibergWitten

/-- The quarter phase on a pair with function zero multiplies the spinor by `i`. -/
theorem phaseAt_quarter {n : Fin 3 → ℝ} (hn : ∑ j, n j ^ 2 = 1) (v : ℍ[ℝ] × (Fin 3 → ℝ)) :
    tripleEquiv (pairToTriple v) + phaseAt n (tripleEquiv (pairToTriple v))
        + phaseAt n (phaseAt n (tripleEquiv (pairToTriple v))) =
      tripleEquiv (pairToTriple (spinorSMul n Complex.I v.1, v.2)) := by
  simp only [phaseAt_tripleEquiv, ← map_add]
  refine congrArg tripleEquiv ?_
  have hI : imQ n * imQ n = -1 := by
    rw [Fin.sum_univ_three] at hn
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> nlinarith
  simp [pairToTriple_apply, spinorSMul_I, mul_assoc, hI]

/-- The quarter phase as a sum. -/
theorem phaseRot_quarter_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : V →L[ℝ] V) (y : V) : phaseRot J (Real.pi / 2) y = y + J y + J (J y) := by
  simp [phaseRot_apply]

/-- The quarter phase has order four. -/
theorem phaseRot_quarter_four {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : V →L[ℝ] V} (hJ : ∀ y, J (J (J y)) = -J y) (y : V) :
    phaseRot J (Real.pi / 2) (phaseRot J (Real.pi / 2)
      (phaseRot J (Real.pi / 2) (phaseRot J (Real.pi / 2) y))) = y := by
  rw [phaseRot_phaseRot hJ, phaseRot_phaseRot hJ, phaseRot_phaseRot hJ,
    show Real.pi / 2 + Real.pi / 2 + Real.pi / 2 + Real.pi / 2 = 2 * Real.pi by ring]
  simp [phaseRot_apply]

/-- A vector fixed by the half phase is killed by the generator. -/
theorem eq_zero_of_phaseRot_quarter_twice {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : V →L[ℝ] V} (hJ : ∀ y, J (J (J y)) = -J y) {y : V}
    (h : phaseRot J (Real.pi / 2) (phaseRot J (Real.pi / 2) y) = y) : J y = 0 := by
  rw [phaseRot_phaseRot hJ, add_halves, phaseRot_apply, Real.sin_pi, Real.cos_pi, zero_smul,
    add_zero, add_eq_left, sub_neg_eq_add, smul_eq_zero] at h
  exact neg_eq_zero.1 (by rw [← hJ, h.resolve_left (by norm_num), map_zero])

/-- The linear part of a polynomial of degree two inherits a linear symmetry. -/
theorem ae_linear_part_eq {α X V : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p : ENNReal} [Fact (1 ≤ p)] {F : Lp V p μ} {L : X →L[ℝ] Lp V p μ}
    {Q : X →L[ℝ] X →L[ℝ] Lp V p μ} {φ : α → V → V} (hsub : ∀ x v w, φ x (v - w) = φ x v - φ x w)
    (hsmul : ∀ x (r : ℝ) v, φ x (r • v) = r • φ x v) {c d : X}
    (hp : ⇑(F + L d + Q d d) =ᵐ[μ] fun x => φ x ((F + L c + Q c c : Lp V p μ) x))
    (hm : ⇑(F + L (-d) + Q (-d) (-d)) =ᵐ[μ]
      fun x => φ x ((F + L (-c) + Q (-c) (-c) : Lp V p μ) x)) :
    ⇑(L d) =ᵐ[μ] fun x => φ x (L c x) := by
  have h2 : ∀ a, L a = (1 / 2 : ℝ) • ((F + L a + Q a a) - (F + L (-a) + Q (-a) (-a))) :=
    fun a => by
    simp only [map_neg, _root_.neg_apply, neg_neg]
    module
  rw [h2 d, h2 c]
  filter_upwards [hp, hm, Lp.coeFn_smul (1 / 2 : ℝ) ((F + L d + Q d d) - (F + L (-d) + Q (-d) (-d))),
    Lp.coeFn_sub (F + L d + Q d d) (F + L (-d) + Q (-d) (-d)),
    Lp.coeFn_smul (1 / 2 : ℝ) ((F + L c + Q c c) - (F + L (-c) + Q (-c) (-c))),
    Lp.coeFn_sub (F + L c + Q c c) (F + L (-c) + Q (-c) (-c))] with x e1 e2 e3 e4 e5 e6
  rw [e3, e5, Pi.smul_apply, Pi.smul_apply, e4, e6, Pi.sub_apply, Pi.sub_apply, e1, e2, hsmul,
    hsub]

/-- The bordered operators with border zero and corner one have even flow between two times at
the point zero when they commute with the quarter phase there and agree on its fixed vectors. -/
theorem even_segmentFlow_borderedFamily_zero {D V : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [CompleteSpace D] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {j : D →L[ℝ] V} {J : V →L[ℝ] V} {JD : D →L[ℝ] D} {A : ℝ × D → D →L[ℝ] V}
    (hA : Continuous A) (hcr : ∀ z, SpectralFlow.CompactResolvent j (A z))
    (hlift : ∀ w, j (JD w) = J (j w)) (hcube : ∀ y, J (J (J y)) = -J y)
    (hcomm : ∀ (s : ℝ) w, A (s, 0) (phaseRot JD (Real.pi / 2) w) =
      phaseRot J (Real.pi / 2) (A (s, 0) w))
    (hfix : ∀ (s t : ℝ) w, J (j w) = 0 → A (s, 0) w = A (t, 0) w) (a t : ℝ) :
    Even (SpectralFlow.segmentFlow (borderedIncl j) (borderedFamily j J A)
      ((a, 0), 0, 1) ((t, 0), 0, 1)) := by
  set R : WithLp 2 (V × WithLp 2 (ℝ × ℝ)) →ₗ[ℝ] WithLp 2 (V × WithLp 2 (ℝ × ℝ)) :=
    (toHilbertSum (H := V)).toLinearEquiv.toLinearMap ∘ₗ
      ((phaseRot J (Real.pi / 2) : V →ₗ[ℝ] V).prodMap (LinearMap.id : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)) ∘ₗ
        (toHilbertSum (H := V)).symm.toLinearEquiv.toLinearMap with hR
  have hRapply : ∀ p : V × ℝ × ℝ,
      R (toHilbertSum p) = toHilbertSum (phaseRot J (Real.pi / 2) p.1, p.2) := fun p => by
    simp [hR]
  have hjrot : ∀ f, j (phaseRot JD (Real.pi / 2) f) = phaseRot J (Real.pi / 2) (j f) := fun f => by
    simp [phaseRot_quarter_apply, hlift]
  have hline : ∀ θ : ℝ, AffineMap.lineMap ((((a, 0) : ℝ × D), (0 : V), (1 : ℝ)))
      ((((t, 0) : ℝ × D), (0 : V), (1 : ℝ))) θ =
      (((AffineMap.lineMap a t θ : ℝ), (0 : D)), (0 : V), (1 : ℝ)) :=
    fun θ => by simp [AffineMap.lineMap_apply_module]
  refine SpectralFlow.CompactResolvent.even_segmentFlow (convex_univ.prod convex_univ)
    (continuousOn_borderedFamily hA.continuousOn) (compactResolvent_borderedFamily fun z _ => hcr z)
    ⟨mem_univ _, trivial⟩ ⟨mem_univ _, trivial⟩ R
    (fun p => (phaseRot JD (Real.pi / 2) p.1, p.2)) (fun y => ?_) (fun p => ?_)
    (fun θ _ p => ?_) (fun θ _ p hp => ?_)
  · obtain ⟨⟨y, r⟩, rfl⟩ := toHilbertSum.surjective y
    simp only [hRapply, phaseRot_quarter_four hcube]
  · simp only [borderedIncl_apply, hRapply, hjrot]
  · simp only [hline, borderedFamily, borderedSum_apply, bordered_apply, map_zero, smul_zero,
      add_zero, inner_zero_left, hRapply, hcomm]
  · simp only [borderedIncl_apply, hRapply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq,
      and_true] at hp
    simp only [hline, borderedFamily, borderedSum_apply, bordered_apply, map_zero,
      hfix (AffineMap.lineMap a t θ) a _ (eq_zero_of_phaseRot_quarter_twice hcube hp)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x}
  {J : sliceTarget he →L[ℝ] sliceTarget he} {JD : coclosedSlice he →L[ℝ] coclosedSlice he}

namespace PathData

variable (P : PathData he u)
  (hJ : ∀ y, ⇑(J y : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e]
    fun x => phaseAt (direction he u x) ((y : Lp TripleSpace 2 (frameVolume e)) x))
  (hlift : ∀ f, sliceIncl he (JD f) = J (sliceIncl he f))

omit [T2Space M] [CompactSpace M] in
include P hJ hlift in
/-- The quarter phase of a configuration of the slice multiplies its spinor by `i`. -/
theorem quarterPhase_fst (f : coclosedSlice he) :
    ∀ᵐ x ∂frameVolume e, ((phaseRot JD (Real.pi / 2) f).1.1 x).1 =
      (spinorSMul (direction he u x) Complex.I (f.1.1 x).1.1, (f.1.1 x).1.2) := by
  set g := phaseRot JD (Real.pi / 2) f with hg
  have hval : sliceIncl he g =
      sliceIncl he f + J (sliceIncl he f) + J (J (sliceIncl he f)) := by
    simp [hg, phaseRot_quarter_apply, hlift]
  filter_upwards [coeFn_sliceValue he g, coeFn_sliceValue he f, hJ (sliceIncl he f),
    hJ (J (sliceIncl he f)),
    Lp.coeFn_add ((sliceIncl he f).1 + (J (sliceIncl he f)).1) (J (J (sliceIncl he f))).1,
    Lp.coeFn_add (sliceIncl he f).1 (J (sliceIncl he f)).1] with x h1 h2 h3 h4 h5 h6
  have h0 : sliceValue he g =
      (sliceIncl he f).1 + (J (sliceIncl he f)).1 + (J (J (sliceIncl he f))).1 :=
    congrArg Subtype.val hval
  rw [h0, h5, Pi.add_apply, h6, Pi.add_apply, h4, h3, coe_sliceIncl, h2,
    phaseAt_quarter (sum_sq_direction he u (P.base_regular.2 x))] at h1
  have := tripleEquiv.injective h1
  simp only [pairToTriple_apply, Prod.mk.injEq, and_true] at this
  exact Prod.ext this.1.symm this.2.symm

omit [T2Space M] [CompactSpace M] in
include hJ in
/-- The projection to the slice commutes with the quarter phase. -/
theorem sliceProj_quarterPhase
    (hskew : ∀ y y' : sliceTarget he, ⟪J y, y'⟫ = -⟪y, J y'⟫)
    (hn : ∀ x, ∑ j, direction he u x j ^ 2 = 1)
    {Y Y' : Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (h : ∀ᵐ x ∂frameVolume e, Y' x = (spinorSMul (direction he u x) Complex.I (Y x).1, (Y x).2)) :
    sliceProj he Y' = phaseRot J (Real.pi / 2) (sliceProj he Y) := by
  refine ext_inner_right ℝ fun y => ?_
  have e1 : ⟪phaseRot J (Real.pi / 2) (sliceProj he Y), y⟫ =
      ⟪sliceProj he Y, y - J y + J (J y)⟫ := by
    simp only [phaseRot_quarter_apply, inner_add_left, inner_add_right, inner_sub_right, hskew]
    ring
  rw [e1, inner_sliceProj, inner_sliceProj, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousLinearMap.coeFn_compLp
      ((tripleEquiv : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ →L[ℝ] TripleSpace).comp pairToTriple) Y,
    ContinuousLinearMap.coeFn_compLp
      ((tripleEquiv : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ →L[ℝ] TripleSpace).comp pairToTriple) Y',
    h, hJ y, hJ (J y), Lp.coeFn_add (y.1 - (J y).1) (J (J y)).1, Lp.coeFn_sub y.1 (J y).1]
    with x h1 h2 h3 h4 h5 h6 h7
  show ⟪pairEmbedding (frameVolume e) Y' x, y.1 x⟫ =
    ⟪pairEmbedding (frameVolume e) Y x, (y.1 - (J y).1 + (J (J y)).1 : Lp TripleSpace 2 _) x⟫
  rw [h6, Pi.add_apply, h7, Pi.sub_apply, h5, h4]
  refine (congrArg (fun p => ⟪p, y.1 x⟫) h2).trans (Eq.trans ?_
    (congrArg (fun p => ⟪p, y.1 x - phaseAt (direction he u x) (y.1 x)
      + phaseAt (direction he u x) (phaseAt (direction he u x) (y.1 x))⟫) h1).symm)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, h3,
    ← phaseAt_quarter (hn x) (Y x), inner_add_left, inner_add_right, inner_sub_right,
    inner_phaseAt]
  ring

omit [T2Space M] [CompactSpace M] in
/-- The derivative in the slice at the configuration zero is the linear part. -/
theorem valueDeriv_zero (t : ℝ) (w : coclosedSlice he) : P.valueDeriv (t, 0) w = P.lin t w.1 := by
  simp [valueDeriv]

include hJ hlift in
/-- **At zero the derivative commutes with the quarter phase.** -/
theorem spaceDeriv_family_quarterPhase (hE : finrank ℝ E = 3)
    (hskew : ∀ y y' : sliceTarget he, ⟪J y, y'⟫ = -⟪y, J y'⟫) (t : ℝ) (w : coclosedSlice he) :
    spaceDeriv P.family (t, 0) (phaseRot JD (Real.pi / 2) w) =
      phaseRot J (Real.pi / 2) (spaceDeriv P.family (t, 0) w) := by
  rw [P.spaceDeriv_family, P.spaceDeriv_family, P.valueDeriv_zero, P.valueDeriv_zero]
  refine sliceProj_quarterPhase hJ hskew
    (fun x => sum_sq_direction he u (P.base_regular.2 x)) ?_
  set g := phaseRot JD (Real.pi / 2) w with hgdef
  have hg := P.quarterPhase_fst hJ hlift w
  have hγ : IsGaugeTransformation he fun _ : M => -Complex.I :=
    ⟨memFrameL2Sobolev_of_contMDiff he 2 contMDiff_const, ae_of_all _ fun _ => by simp⟩
  have himg : ∀ c d : Configuration he, (∀ᵐ x ∂frameVolume e, (d.1 x).1 =
      (spinorSMul (direction he u x) Complex.I (c.1 x).1.1, (c.1 x).1.2)) →
      IsGaugeImage he u (fun _ : M => -Complex.I) c d := fun c d hcd =>
    ⟨fun _ _ => 0, fun i => (isWeakFrameDeriv_frameDeriv he i contMDiff_const).congr (ae_eq_refl _)
        (ae_of_all _ fun x => frameDeriv_fun_const e i (-Complex.I) x),
      hcd.mono fun x hx => by simp [hx, inv_neg]⟩
  have hneg : IsGaugeImage he u (fun _ : M => -Complex.I) (-w.1) (-g.1) := himg _ _ (by
    filter_upwards [hg, Lp.coeFn_neg w.1.1, Lp.coeFn_neg g.1.1] with x h1 h2 h3
    rw [show (-g.1 : Configuration he).1 x = -(g.1.1 x) from h3,
      show (-w.1 : Configuration he).1 x = -(w.1.1 x) from h2]
    rw [← hgdef] at h1
    simp [h1, spinorSMul_I])
  have hdet := P.det_pos t
  have hp := coeFn_monopoleValue_gauge hE he (P.isFrame t) hdet (P.field_regular t)
    (P.direction_eq t) (P.const_eq t) (P.lin_eq t) (P.quad_eq t) hγ (himg _ _ hg)
  have hm := coeFn_monopoleValue_gauge hE he (P.isFrame t) hdet (P.field_regular t)
    (P.direction_eq t) (P.const_eq t) (P.lin_eq t) (P.quad_eq t) hγ hneg
  have hconj : (starRingEnd ℂ) (-Complex.I) = Complex.I := by simp
  simp only [hconj] at hp hm
  exact ae_linear_part_eq (φ := fun x (v : ℍ[ℝ] × (Fin 3 → ℝ)) =>
      (spinorSMul (direction he u x) Complex.I v.1, v.2))
    (fun x v w => by simp [spinorSMul_I, add_mul, sub_eq_add_neg]; abel)
    (fun x r v => by simp [spinorSMul_I]) hp hm

include hJ in
/-- **At zero the derivative on the vectors fixed by the phases does not depend on the time.** -/
theorem spaceDeriv_family_zero_eq_of_phase_eq_zero (s t : ℝ) {w : coclosedSlice he}
    (hw : J (sliceIncl he w) = 0) :
    spaceDeriv P.family (s, 0) w = spaceDeriv P.family (t, 0) w := by
  rw [P.spaceDeriv_family, P.spaceDeriv_family, P.valueDeriv_zero, P.valueDeriv_zero]
  congr 1
  obtain ⟨N, hN⟩ := exists_jetComp he
    ((ContinuousLinearMap.inr ℝ ℍ[ℝ] (Fin 3 → ℝ)).comp (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)))
  have h0 : (w.1 : Configuration he) = N w.1 := configuration_ext_fst (by
    filter_upwards [hN w.1, ae_spinor_eq_zero_of_phase P.base_regular.2 hJ hw] with x h1 h2
    rw [h1]
    exact Prod.ext h2 rfl)
  refine Lp.ext ?_
  filter_upwards [P.lin_eq s w.1, P.lin_eq t w.1, hN w.1] with x h1 h2 h3
  rw [← h0] at h3
  rw [h1, h2, h3]
  simp [transportLinear, dirac, spinorDeriv, clifford]

/-- The derivative in the slice is continuous. -/
theorem continuous_spaceDeriv_family : Continuous (spaceDeriv P.family) :=
  Continuous.clm_comp (E := coclosedSlice he) (F := ℝ × coclosedSlice he) (G := sliceTarget he)
    (P.contDiff_family.continuous_fderiv (by simp)) continuous_const

include hJ hlift in
/-- **The reference edge is even.** -/
theorem even_segmentFlow_reference (hE : finrank ℝ E = 3)
    (hskew : ∀ y y' : sliceTarget he, ⟪J y, y'⟫ = -⟪y, J y'⟫)
    (hcube : ∀ y : sliceTarget he, J (J (J y)) = -J y)
    (hcr : ∀ z, SpectralFlow.CompactResolvent (sliceIncl he) (spaceDeriv P.family z)) (a t : ℝ) :
    Even (SpectralFlow.segmentFlow (borderedIncl (sliceIncl he))
      (borderedFamily (sliceIncl he) J (spaceDeriv P.family)) ((a, 0), 0, 1) ((t, 0), 0, 1)) := by
  have := completeSpace_coclosedSlice he
  exact even_segmentFlow_borderedFamily_zero P.continuous_spaceDeriv_family hcr hlift hcube
    (P.spaceDeriv_family_quarterPhase hJ hlift hE hskew)
    (fun s t _ hw => P.spaceDeriv_family_zero_eq_of_phase_eq_zero hJ s t hw) a t

include hJ hlift in
/-- **The sign of a point is the parity of the flow from zero at its own time.** -/
theorem paritySign_eq_pairFlow (hE : finrank ℝ E = 3)
    (hskew : ∀ y y' : sliceTarget he, ⟪J y, y'⟫ = -⟪y, J y'⟫)
    (hcube : ∀ y : sliceTarget he, J (J (J y)) = -J y)
    (hcr : ∀ z, SpectralFlow.CompactResolvent (sliceIncl he) (spaceDeriv P.family z)) (a t : ℝ)
    (x : coclosedSlice he) :
    paritySign (sliceIncl he) J (spaceDeriv P.family) (a, 0) ((t, x), 0, 1) =
      ((SpectralFlow.segmentFlow (pairIncl (sliceIncl he))
        (fun p => pairBordered (sliceIncl he) (spaceDeriv P.family (t, p)) (J (sliceIncl he p)))
        0 x).negOnePow : ℤˣ) := by
  have := completeSpace_coclosedSlice he
  have hA : ContinuousOn (spaceDeriv P.family) univ :=
    P.continuous_spaceDeriv_family.continuousOn
  have hseg : SpectralFlow.segmentFlow (borderedIncl (sliceIncl he))
      (borderedFamily (sliceIncl he) J (spaceDeriv P.family)) ((t, 0), 0, 1) ((t, x), 0, 1) =
      SpectralFlow.segmentFlow (borderedIncl (sliceIncl he))
        (fun p => borderedSum (sliceIncl he) (spaceDeriv P.family (t, p)) (J (sliceIncl he p)) 0 1)
        0 x := SpectralFlow.segmentFlow_congr _ fun θ => by
    simp [borderedFamily, AffineMap.lineMap_apply_module, ← add_mul]
  have hadd := SpectralFlow.CompactResolvent.segmentFlow_add (convex_univ.prod convex_univ)
    (continuousOn_borderedFamily (J := J) hA) (compactResolvent_borderedFamily fun z _ => hcr z)
    (x := ((a, 0), 0, 1)) (y := ((t, 0), 0, 1)) (z := ((t, x), 0, 1))
    ⟨mem_univ _, trivial⟩ ⟨mem_univ _, trivial⟩ ⟨mem_univ _, trivial⟩
  have hpair := segmentFlow_borderedSum_corner_one (j := sliceIncl he) convex_univ
    (A := fun p : coclosedSlice he => spaceDeriv P.family (t, p))
    (v := fun p : coclosedSlice he => J (sliceIncl he p))
    (P.continuous_spaceDeriv_family.comp (continuous_const.prodMk continuous_id)).continuousOn
    (fun p _ => hcr _) (J.continuous.comp (sliceIncl he).continuous).continuousOn
    (x := (0 : coclosedSlice he)) (y := x) (mem_univ _) (mem_univ _)
  unfold paritySign
  rw [← hadd, Int.negOnePow_add,
    Int.negOnePow_even _ (P.even_segmentFlow_reference hJ hlift hE hskew hcube hcr a t), one_mul,
    hseg.trans hpair]

end PathData

end SeibergWitten

end
