/-
Solutions of the official equations near a rigid path are regular.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.TermNorm
import Canon.Lemmas.SeibergWitten.Generic.Piece
import Canon.Lemmas.SeibergWitten.VortexSurface.LineClock
import Canon.Lemmas.SeibergWitten.VortexSurface.NearSolutions
import Canon.Lemmas.SeibergWitten.VortexSurface.PathDerivatives
import Canon.Lemmas.SeibergWitten.VortexSurface.RigidDimension
import Canon.Lemmas.SeibergWitten.VortexSurface.RigidRegular

/-!
# Official solutions near a rigid path

The one-form of a path of data may move while the metric does not change.  The monopole equations on
this moving cylinder may have small further terms at both ends.  Their solutions near an exact
solution which is isolated for some clocks are regular, with the clocks as a condition.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_norm_gauge_sub_le`: near paths in one gauge.
* `FurtherProofs.MonopoleKnot.DataPath.eventually_isRegular`
-/

open Filter Manifold MeasureTheory MonopoleFloer Set
open SeibergWitten.VortexSurface
open Real (smoothTransition)
open scoped ContDiff Manifold NNReal Quaternion RealInnerProductSpace Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- Sections with small components are small. -/
private theorem norm_extendedSection_le_two_mul {Y : Type*} {w : Extended Y} {y : Y} {δ : ℝ}
    (h : |w.1 y| ≤ δ) (h₁ : ‖w.2.1 y‖ ≤ δ) (h₂ : ‖w.2.2 y‖ ≤ δ) :
    ‖extendedSection w y‖ ≤ 2 * δ := by
  have h3 (i : Fin 3) : w.2.1 y i * w.2.1 y i ≤ δ ^ 2 := by
    rw [← sq]
    exact sq_le_sq' (abs_le.1 ((norm_le_pi_norm _ i).trans h₁)).1
      (abs_le.1 ((norm_le_pi_norm _ i).trans h₁)).2
  have h4 : w.1 y * w.1 y ≤ δ ^ 2 := by
    rw [← sq]
    exact sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
  refine (abs_le_of_sq_le_sq' ?_ (by linarith [(abs_nonneg _).trans h])).2
  rw [← real_inner_self_eq_norm_sq, inner_extendedSection, real_inner_self_eq_norm_sq,
    Fin.sum_univ_three]
  nlinarith [h3 0, h3 1, h3 2, pow_le_pow_left₀ (norm_nonneg _) h₂ 2]

/-- The volume of the cylinder for a metric with the same frames. -/
private theorem SliceDatum.volume_stretch_of_eq_one {D : SliceDatum}
    {G : D.metric.cylinder.Stretch} (hG : ∀ q, G.toFun q = 1) :
    (D.metric.cylinder.stretch G).volume = (volume : Measure ℝ).prod (frameVolume D.frame) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) D.Slice
  simp only [G.volume_stretch, hG, Matrix.det_one, inv_one, ENNReal.ofReal_one]
  exact withDensity_one.trans (MetricFrame.volume_cylinder D.metric)

/-- Near paths of pairs are near each other in one gauge. -/
theorem SliceDatum.exists_norm_gauge_sub_le (D : SliceDatum)
    {y z : ℝ → MonopoleFloer.Field D.Slice} {δ : ℝ}
    (h : IsNearWithin D.isLocalFrameOn D.field (fun _ _ => δ) y z) :
    ∃ g : ℝ × D.Slice → ℂ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ g ∧ (∀ q, ‖g q‖ = 1) ∧
      ∀ q, ‖gauge D.metric.cylinder g (D.pathEquiv (0, y)) q - D.pathEquiv (0, z) q‖ ≤ 2 * δ := by
  obtain ⟨U, hU⟩ := exists_forall_isometry D
  obtain ⟨g, hg, h⟩ := h
  refine ⟨g, hg, fun q => (h q.1 q.2).1, fun q => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h q.1 q.2
  rw [D.gauge_pathEquiv hg, hU, hU, ← map_sub, LinearIsometryEquiv.norm_map, ← Pi.sub_apply,
    ← map_sub]
  refine norm_extendedSection_le_two_mul ?_ h3 h4
  refine (congrArg abs (sub_zero _)).trans_le ((congrArg abs (zero_sub _)).trans_le ?_)
  rw [abs_neg]
  refine (Complex.abs_im_le_norm _).trans ?_
  rwa [norm_mul, norm_inv, h1, inv_one, one_mul]

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}
  {s s' : ℝ} {L : TimeLine s s'} (hP : ∀ t, P.frame t = P.frame 0) {m : ℕ} {b : Fin m → ℝ → ℝ}
  {η : Fin m → Y → Fin 3 → ℝ} {x y : MonopoleFloer.Field Y} {z : ℝ → MonopoleFloer.Field Y}
include hP

/-- The path is isolated for the clocks on the cylinder over the first slice. -/
private theorem isRigidWith_comp (h : IsRigidWith (P.datum 0).isLocalFrameOn (P.datum 0).field
    (fun i => clockField (P.datum 0).isLocalFrameOn (b i) (η i)) z) :
    IsRigidWith ((P.comp L.contDiff).datum 0).isLocalFrameOn ((P.comp L.contDiff).datum 0).field
      (fun i => clockField ((P.comp L.contDiff).datum 0).isLocalFrameOn (b i) (η i)) z := by
  obtain ⟨frame, hframe, h1, direction, h2, h3, form, h4, h5⟩ := P
  obtain ⟨e, rfl⟩ : ∃ e, frame = fun _ => e := ⟨frame 0, funext hP⟩
  exact h

/-- The clocks on the cylinder over the first slice. -/
private theorem clock_eq (v : ℝ × Y → PairSpace) : P.clock b η z v = fun i =>
    curvatureMean ((P.comp L.contDiff).datum 0).isLocalFrameOn ((P.comp L.contDiff).datum 0).field
      (b i) (η i) (((P.comp L.contDiff).datum 0).pathEquiv.symm v).2 -
        curvatureMean (P.datum 0).isLocalFrameOn (P.datum 0).field (b i) (η i) z := by
  rw [← pathEquiv_datum (P.comp L.contDiff) (Q := P) rfl 0 0]
  obtain ⟨frame, hframe, h1, direction, h2, h3, form, h4, h5⟩ := P
  obtain ⟨e, rfl⟩ : ∃ e, frame = fun _ => e := ⟨frame 0, funext hP⟩
  rfl

/-- The metric on the cylinder is that over the first slice. -/
private theorem stretch_eq_one (q : ℝ × Y) : (P.comp L.contDiff).stretch.toFun q = 1 := by
  have h1 : (P.comp L.contDiff).frame q.1 = (P.comp L.contDiff).frame 0 := (hP _).trans (hP _).symm
  show cylinderTurn (frameMatrix ((P.comp L.contDiff).isLocalFrameOn 0)
    ((P.comp L.contDiff).frame q.1) q.2) = 1
  rw [h1, SeibergWitten.frameMatrix_self]
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  exacts [rfl, rfl, rfl, by simp [Matrix.one_apply]]

/-- The derivative of the small further terms is small if it is small at all slices. -/
private theorem exists_isTermDeriv_norm_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : TameFamily (P.datum 0).isLocalFrameOn (P.datum 0).field E} {ε : E × E}
    {θ : ℝ → Y → Fin 3 → ℝ} (hθ : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (θ t))
    {F : (P.line L).Family Unit} (hF : IsSmallChange P L Q ε θ F) {u : ℝ × Y → PairSpace}
    (hu : (P.line L).theory.IsField u) {c : ℝ≥0} (hc : ∀ (a : E) t v, ‖a‖ ≤ 2 * ‖ε‖ →
      IsSmoothField v → fieldNorm (P.datum 0).frame 0 (fieldDerivative (Q.map a) ![v]
        (((P.datum 0).pathEquiv.symm u).2 t)) ≤ c * fieldNorm (P.datum 0).frame 0 v) :
    ∃ B, F.IsTermDeriv () u B ∧ ‖B‖ ≤ 2 * c := by
  have hw (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (P.form (L.toFun t)) :=
    P.contMDiff_form.comp (contMDiff_const.prodMk contMDiff_id)
  have h1 (t : ℝ) : IsSmoothMap fun _ : MonopoleFloer.Field (P.datum 0).Slice =>
      ((P.form (L.toFun t) + θ t, 0) : MonopoleFloer.Field (P.datum 0).Slice) :=
    fun _ _ _ => isSmoothFamily_const ⟨(hw t).add (hθ t), contMDiff_const⟩
  have h2 (t : ℝ) : IsSmoothMap (SliceDatum.smallChange Q (fun t => P.form (L.toFun t)) θ
      (L.bound + 21) ε t) := fun n z hz =>
    ⟨(h1 t n z hz).1.add ((Q.isTame _).smooth n z hz).1,
      (h1 t n z hz).2.add ((Q.isTame _).smooth n z hz).2⟩
  have h3 (t : ℝ) (e : E) : ‖smoothTransition t • e‖ ≤ ‖e‖ := by
    rw [norm_smul, Real.norm_of_nonneg (smoothTransition.nonneg t)]
    exact mul_le_of_le_one_left (norm_nonneg _) (smoothTransition.le_one t)
  refine SpincBundle.Family.exists_isTermDeriv_norm_le (cylinderNeck hP L) rfl h2
    (fun v hv t _ y => ?_) hu fun t ht v hv => ?_
  · rw [hF.term_eq v hv]
    rfl
  · have h4 := fieldDerivative_fun_add (h1 t) (Q.isTame (smoothTransition (-t - (L.bound + 21)) •
      ε.1 + smoothTransition (t - (L.bound + 21)) • ε.2)).smooth
        ((cylinderNeck hP L).isSmoothField_slice hu.1 ht) hv
    refine (congrArg (fieldNorm (P.datum 0).frame 0) (h4.trans ((congrArg (· + _)
      (fieldDerivative_const_succ _ _ _)).trans (zero_add _)))).trans_le
      (hc _ t v ((norm_add_le _ _).trans ?_) hv)
    linarith [h3 (-t - (L.bound + 21)) ε.1, h3 (t - (L.bound + 21)) ε.2, norm_fst_le ε,
      norm_snd_le ε]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (Q : TameFamily (P.datum 0).isLocalFrameOn (P.datum 0).field E)
  (h : (P.datum 0).IsRigidLine (fun t => P.form (L.toFun t)) (L.bound + 21) b η x y z)
  {Φ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ]
  (Λ : (Fin m → ℝ) ≃L[ℝ] Φ)
include h

omit [FiniteDimensional ℝ Φ] in
/-- The clocks are a condition, also with their values in another space. -/
theorem isCondition_apply_clock :
    (P.line L).theory.IsCondition fun _ : Unit => fun v => Λ (P.clock b η z v) :=
  (isCondition_clock (L := L) hP (fun i => (h.contDiff_weight i).continuous)
    h.hasCompactSupport_weight h.contMDiff_test z).comp (f := fun q => Λ q.2) (by fun_prop)

/-- Monopoles near the path are regular, for equations with small perturbations. -/
private theorem exists_isRegular : ∃ δ > 0, ∀ {F : (P.line L).Family Unit}
      {u : ℝ × Y → PairSpace} {B : Lp PairSpace 2 (P.lineFrame L).volume →L[ℝ]
        Lp PairSpace 2 (P.lineFrame L).volume}, (P.line L).theory.IsField u →
      (∀ q, ‖u q - (P.datum 0).pathEquiv (0, z) q‖ ≤ δ) → F.metric () = 1 →
      F.IsTermDeriv () u B → ‖B‖ ≤ δ →
        (F.problem fun _ v => Λ (P.clock b η z v)).IsRegular ((), u) := by
  have hb (i : Fin m) := (h.contDiff_weight i).continuous
  have hC := isCondition_apply_clock hP h Λ
  have hu := isField_pathEquiv (L := L) hP h.isMovingLine.smooth h.isMovingLine.tendsto_atBot
    h.tendsto_atTop
  obtain ⟨F, hF, hB, hd⟩ := exists_hasDimension hP h
    (Λ.toLinearEquiv.finrank_eq.symm.trans (Module.finrank_fin_fun ℝ)) hC
  rw [pathEquiv_datum (P.comp L.contDiff) (Q := P) rfl 0 0] at hu hB hd ⊢
  have hG := stretch_eq_one (L := L) hP
  have hc := clock_eq (L := L) (b := b) (η := η) (z := z) hP
  have hr := isRigidWith_comp (L := L) hP h.isRigidWith
  refine IsRigidWith.exists_isRegular (D := (P.comp L.contDiff).datum 0) hb
    h.hasCompactSupport_weight h.contMDiff_test hr h.isMovingLine.smooth ?_ ?_ ?_ hu Λ hC
      (fun v => congrArg Λ (hc v)) hF hB hd le_rfl
  exacts [SliceDatum.volume_stretch_of_eq_one hG, SpincBundle.isSmooth_pairs_stretch,
    SpincBundle.linearisation_stretch_of_eq_one (S := ((P.comp L.contDiff).datum 0).spinc) hG]

/-- **Solutions near the exact one are regular**, with the clocks as a condition, for small changes
of the equations. -/
theorem eventually_isRegular {ε : ℕ → E × E} (hε : Tendsto ε atTop (𝓝 0))
    {θ : ℕ → ℝ → Y → Fin 3 → ℝ} {F : ℕ → (P.line L).Family Unit}
    (hF : ∀ n, IsSmallChange P L Q (ε n) (θ n) (F n))
    (hθ : ∀ n, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => θ n p.1 p.2)
    (hθS : ∀ n t, L.bound + 21 ≤ |t| → θ n t = 0)
    (hθ0 : letI : MeasurableSpace Y := borel Y
      haveI : BorelSpace Y := ⟨rfl⟩
      TendsToPath (P.frame 0) univ (fun n t => (θ n t, 0)) 0)
    {z' : ℕ → ℝ → MonopoleFloer.Field Y}
    (hz : ∀ᶠ n in atTop, ∃ x' y', IsPerturbedLine (P.datum 0).isLocalFrameOn (P.datum 0).field
      (SliceDatum.smallChange Q (fun t => P.form (L.toFun t)) (θ n) (L.bound + 21) (ε n)) x' y'
        (z' n))
    (hn : ∀ r > 0, ∀ᶠ n in atTop, IsNearWithin (P.datum 0).isLocalFrameOn (P.datum 0).field
      (fun _ _ => r) (z' n) z) :
    ∀ᶠ n in atTop, ((F n).problem fun _ v => Λ (P.clock b η z v)).IsRegular
      ((), (P.datum 0).pathEquiv (0, z' n)) := by
  have hC := isCondition_apply_clock hP h Λ
  obtain ⟨δ, hδ, h1⟩ := exists_isRegular hP h Λ
  obtain ⟨r, hr, h2⟩ := Q.exists_forall_fieldNorm_fieldDerivative_le h.isMovingLine.smooth
    h.isMovingLine.tendsto_atBot h.tendsto_atTop (half_pos hδ)
  have h3 := h.eventually_exists_fieldNorm_le Q hε hθ hθS hθ0 hz hn 2 hr
  have h4 := hε.norm.const_mul 2
  rw [norm_zero, mul_zero] at h4
  filter_upwards [hz, hn (δ / 2) (half_pos hδ), h3, h4.eventually_le_const hr]
    with n ⟨x', y', hz'⟩ hn' h3 h4
  obtain ⟨g, hg, hg1, hgz⟩ := (P.datum 0).exists_norm_gauge_sub_le hn'
  rw [mul_div_cancel₀ _ two_ne_zero] at hgz
  obtain ⟨g', -, hy'⟩ := hz'.exists_tendsto_atTop
  have hv := isField_pathEquiv (L := L) hP hz'.smooth hz'.tendsto_atBot hy'
  have hu := isField_pathEquiv (L := L) hP h.isMovingLine.smooth h.isMovingLine.tendsto_atBot
    h.tendsto_atTop
  obtain ⟨v, hvg⟩ : ∃ v, v = gauge (P.lineFrame L) g ((P.datum 0).pathEquiv (0, z' n)) := ⟨_, rfl⟩
  have hgv : v = gauge (P.datum 0).metric.cylinder g ((P.datum 0).pathEquiv (0, z' n)) :=
    hvg.trans (gauge_line hP _ _)
  rw [← hgv] at hgz
  have hv' : (P.line L).theory.IsField v := by
    obtain ⟨C, hC⟩ := hu.2
    refine ⟨hvg ▸ SpincBundle.isSmooth_gauge hv.1 hg hg1, C + δ, fun q => ?_⟩
    have h5 := norm_add_le (v q - (P.datum 0).pathEquiv (0, z) q) ((P.datum 0).pathEquiv (0, z) q)
    rw [sub_add_cancel] at h5
    linarith [hgz q, hC q]
  have hs (t : ℝ) : ((P.datum 0).pathEquiv.symm v).2 t = gaugeField (P.datum 0).isLocalFrameOn
      (P.datum 0).field (fun q => g (t, q)) (z' n t) :=
    congrArg (fun p => p.2 t) ((congrArg (P.datum 0).pathEquiv.symm (hgv.trans
      ((P.datum 0).gauge_pathEquiv hg 0 (z' n)))).trans (Equiv.symm_apply_apply _ _))
  obtain ⟨B, hB, hBδ⟩ := exists_isTermDeriv_norm_le hP (c := ⟨δ / 2, (half_pos hδ).le⟩) (Q := Q)
    (ε := ε n) (θ := θ n) (fun t => (hθ n).comp (contMDiff_const.prodMk contMDiff_id)) (hF n) hv'
      fun a t v ha hv => by
        have hgt : (fun q => g (t, q)) ∈ gaugeGroup (P.datum 0).Slice :=
          ⟨hg.comp (contMDiff_const.prodMk contMDiff_id), fun q => hg1 _⟩
        obtain ⟨g₁, hg₁, h5⟩ := h3 t
        rw [hs]
        have hn := SeibergWitten.contMDiff_direction (P.datum 0).isLocalFrameOn (P.datum 0).field
          (P.datum 0).contMDiff_field (P.datum 0).field_ne_zero
        have hu0 := (P.datum 0).field_ne_zero
        have h6 := (gaugeField_gaugeField (he := (P.datum 0).isLocalFrameOn) hu0 hg₁
          (inv_mem_gaugeGroup hgt) _).symm.trans (congrArg _ (gaugeField_inv_gaugeField hu0 hgt
            (z' n t)))
        exact h2 a (ha.trans h4) t _ (isSmoothField_gaugeField hn hgt (isSmoothField_slice
          hz'.smooth t)) ⟨_, mul_mem_gaugeGroup (inv_mem_gaugeGroup hgt) hg₁, h6 ▸ h5⟩ v hv
  have h5 := h1 hv' hgz (hF n).metric_eq_one hB (hBδ.trans_eq (mul_div_cancel₀ _ two_ne_zero))
  exact ((F n).isGaugeInvariant_problem hC).isRegular hv' hv
    ((equivalence_isGaugeEquivalent _).symm ⟨g, hg, hg1, hvg.symm⟩) h5

end DataPath

end FurtherProofs.MonopoleKnot
