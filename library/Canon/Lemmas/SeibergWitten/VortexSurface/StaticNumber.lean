/-
The number of counted trajectories near a rigid one.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.MovingCondition
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.OneSolution
import Canon.Lemmas.SeibergWitten.VortexSurface.OfficialEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.OfficialLines
import Canon.Lemmas.SeibergWitten.VortexSurface.PersistentRigid
import Canon.Lemmas.SeibergWitten.VortexSurface.UniqueNear

/-!
# The number of trajectories near a rigid one

Let the Seiberg-Witten equations on the product of the line with a closed three-manifold, perturbed
by a one-form that does not move, have an exact solution that is isolated for some clocks, and the
only one in a region. The trajectories of monopole Floer theory are counted for equations with small
further terms. These have exactly one solution in this region with the same clocks, so its sign is
the number of trajectories.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRigidLine.eventually_exists_isOnlySolution`: the only
  trajectory near a rigid one.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsRigidLine.eventually_clockEntries_eq`: the number of
  trajectories.
-/

open Filter Manifold MeasureTheory Module MonopoleFloer Set
open SeibergWitten.VortexSurface
open Real (smoothTransition)
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The small changes of a form that does not move** do not move. -/
theorem perturbation_eq_smallChange (Q : TameFamily D.isLocalFrameOn D.field E)
    {w : D.Slice → Fin 3 → ℝ} {ε : E} {c : D.Change}
    (hc : ∀ x, c.perturbation x = (w, 0) + Q.map ε x) :
    (fun _ => c.perturbation) = smallChange Q (fun _ => w) 0 (-(1 / 2)) (ε, ε) := by
  funext t x
  have h1 : smoothTransition (-t - -(1 / 2)) + smoothTransition (t - -(1 / 2)) = 1 := by
    rw [show -t - -(1 / 2) = 1 - (t - -(1 / 2)) by ring, smoothTransition, smoothTransition,
      sub_sub_cancel, add_comm (expNegInvGlue (1 - _)), ← add_div, add_comm (expNegInvGlue (1 - _)),
      div_self (smoothTransition.pos_denom _).ne']
  rw [hc, smallChange, ← add_smul, h1, one_smul, Pi.zero_apply, add_zero]

/-- The further form is zero. -/
theorem tendsToPath_zero :
    TendsToPath D.frame univ (fun (_ : ℕ) t => ((0 : ℝ → D.Slice → Fin 3 → ℝ) t, 0)) 0 :=
  fun _ _ _ _ _ => tendsto_const_nhds.congr fun _ =>
    (sobolevSize_fun_zero.symm.trans (congrArg _ (sub_self _).symm))

/-- Degrees for the changed equations. -/
private theorem exists_hasDegree {Q : TameFamily D.isLocalFrameOn D.field E}
    {w : D.Slice → Fin 3 → ℝ} {ε : E} {c : D.Change}
    (hc : ∀ x, c.perturbation x = (w, 0) + Q.map ε x)
    (ht : IsTame D.isLocalFrameOn D.field fun _ => (w, 0)) {x y : MonopoleFloer.Field D.Slice}
    (hx : IsSmoothField x) (hy : IsSmoothField y) : ∃ k,
      ((D.perturb ht).change Q ε).HasDegree x (k + c.datum.flow x y) ∧
        ((D.perturb ht).change Q ε).HasDegree y k := by
  obtain ⟨p, hp, A, hA⟩ := c
  obtain rfl : p = fun x => (w, 0) + Q.map ε x := funext hc
  obtain ⟨k, hk⟩ := exists_hasFlow (D := (D.perturb ht).change Q ε) (zeroPart_mem_symmOps hx)
  obtain ⟨l, hl⟩ := exists_hasFlow (D := (D.perturb ht).change Q ε) (zeroPart_mem_symmOps hy)
  have h1 := HasDegree.sub_eq_flow hk hl hx hy
  exact ⟨l, (eq_add_of_sub_eq' h1) ▸ hk, hl⟩

variable [CompleteSpace E] {m : ℕ} {b : Fin m → ℝ → ℝ} {η : Fin m → D.Slice → Fin 3 → ℝ}

/-- The clocks: the means of the curvature against `b i η i`, less those of the path `z`. -/
private abbrev clocks (b : Fin m → ℝ → ℝ) (η : Fin m → D.Slice → Fin 3 → ℝ)
    (z : ℝ → MonopoleFloer.Field D.Slice) (v : ℝ × D.Slice → PairSpace) (i : Fin m) : ℝ :=
  curvatureMean D.isLocalFrameOn D.field (b i) (η i) (D.pathEquiv.symm v).2 -
    curvatureMean D.isLocalFrameOn D.field (b i) (η i) z

namespace IsRigidLine

variable {w : D.Slice → Fin 3 → ℝ} {x y : MonopoleFloer.Field D.Slice}
  {z : ℝ → MonopoleFloer.Field D.Slice} (Q : TameFamily D.isLocalFrameOn D.field E)
  (h : D.IsRigidLine (fun _ => w) (-(1 / 2)) b η x y z) {Φ : Type*} [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ] (Λ : (Fin m → ℝ) ≃L[ℝ] Φ) {ε : ℕ → E}
  (hε : Tendsto ε atTop (𝓝 0)) {c : ℕ → D.Change}
  (hc : ∀ n x, (c n).perturbation x = (w, 0) + Q.map (ε n) x)
include h

omit [FiniteDimensional ℝ Φ] in
/-- The clocks are a condition, also with their values in another space. -/
theorem isCondition_clocks : D.spinc.theory.IsCondition fun _ : Unit => fun v => Λ fun i =>
    curvatureMean D.isLocalFrameOn D.field (b i) (η i) (D.pathEquiv.symm v).2 -
      curvatureMean D.isLocalFrameOn D.field (b i) (η i) z :=
  (isCondition_pi fun i => (D.isCondition_curvatureMean (h.contDiff_weight i).continuous
    (h.hasCompactSupport_weight i) (h.contMDiff_test i)).comp
      (f := fun q => q.2 - curvatureMean D.isLocalFrameOn D.field (b i) (η i) z) (by fun_prop)).comp
        (f := fun q => Λ q.2) (by fun_prop)

omit [CompleteSpace E] [FiniteDimensional ℝ Φ] in
/-- Paths near the exact solution are near fields, in some gauge. -/
private theorem exists_isField_gauge {r : ℝ} {z' : ℝ → MonopoleFloer.Field D.Slice}
    (hz' : IsSmoothFamily z')
    (hn : IsNearWithin D.isLocalFrameOn D.field (fun _ _ => r) z' z) :
    ∃ g : ℝ × D.Slice → ℂ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ g ∧ (∀ q, ‖g q‖ = 1) ∧
      D.spinc.theory.IsField (gauge D.metric.cylinder g (D.pathEquiv (0, z'))) ∧
        ∀ q, ‖gauge D.metric.cylinder g (D.pathEquiv (0, z')) q - D.pathEquiv (0, z) q‖ ≤
          2 * r := by
  obtain ⟨g, hg, hg1, hgz⟩ := D.exists_norm_gauge_sub_le hn
  obtain ⟨C, hC⟩ := (D.isField_pathEquiv h.isMovingLine.smooth h.isMovingLine.tendsto_atBot
    h.tendsto_atTop).2
  exact ⟨g, hg, hg1, ⟨SpincBundle.isSmooth_gauge (isSmooth_pathEquiv.2
    (contMDiff_const.prodMk_space (hz'.1.prodMk_space hz'.2))) hg hg1, 2 * r + C, fun q =>
      (norm_le_norm_sub_add _ _).trans (add_le_add (hgz q) (hC q))⟩, hgz⟩

/-- Monopoles near the path are regular, for equations with small perturbations. -/
private theorem exists_isRegular : ∃ δ > 0, ∀ {F : D.spinc.Family Unit}
      {u : ℝ × D.Slice → PairSpace} {B : Lp PairSpace 2 D.metric.cylinder.volume →L[ℝ]
        Lp PairSpace 2 D.metric.cylinder.volume}, D.spinc.theory.IsField u →
      (∀ q, ‖u q - D.pathEquiv (0, z) q‖ ≤ δ) → F.metric () = 1 → F.IsTermDeriv () u B →
      ‖B‖ ≤ δ → (F.problem fun _ v => Λ (clocks b η z v)).IsRegular ((), u) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) D.Slice
  have hC := h.isCondition_clocks Λ
  have hx := h.isNondegenerate_left
  have hy := h.isNondegenerate_right
  have hz : IsFlowLine D.isLocalFrameOn D.field (fun _ => (w, 0)) x y z :=
    ⟨h.isMovingLine.smooth, h.isMovingLine.flow, h.isMovingLine.tendsto_atBot, h.tendsto_atTop⟩
  have hd := hasDimension_family (D := D.perturb (h.isTame 0)) (l := ()) hC hx hy
    (isAsymptotic_flowLine hz hx hy)
  refine IsRigidWith.exists_isRegular (D := D) (fun i => (h.contDiff_weight i).continuous)
    h.hasCompactSupport_weight h.contMDiff_test h.isRigidWith h.isMovingLine.smooth
    (MetricFrame.volume_cylinder D.metric) Iff.rfl (fun _ => rfl)
    (isField_flowLine (D := D.perturb (h.isTame 0)) hz hx hy) Λ hC (fun v => rfl)
    (P := (D.perturb (h.isTame 0)).family Unit) rfl ?_ hd ?_
  · intro J v _
    filter_upwards [Lp.coeFn_zero PairSpace 2 D.metric.cylinder.volume] with p hp
    exact ((hasDerivAt_const (0 : ℝ) (D.pathEquiv (0, fun _ => (w, 0)) p)).congr_of_eventuallyEq
      (.of_forall fun s => congrFun (family_term (D := D.perturb (h.isTame 0)) () _) p)).congr_deriv
        hp.symm
  · rw [h.flow_eq, ← Λ.toLinearEquiv.finrank_eq, finrank_fin_fun, finrank_zero_of_subsingleton]
    simp

include hε hc

/-- **Solutions near the exact one are regular**, with the clocks as a condition, for small changes
of the equations. -/
private theorem eventually_isRegular {z' : ℕ → ℝ → MonopoleFloer.Field D.Slice}
    (hz : ∀ᶠ n in atTop, ∃ x' y', IsPerturbedLine D.isLocalFrameOn D.field
      (fun _ => (c n).perturbation) x' y' (z' n))
    (hn : ∀ r > 0, ∀ᶠ n in atTop, IsNearWithin D.isLocalFrameOn D.field (fun _ _ => r) (z' n) z) :
    ∀ᶠ n in atTop, (((c n).datum.family Unit).problem fun _ v => Λ (clocks b η z v)).IsRegular
      ((), D.pathEquiv (0, z' n)) := by
  have hC := h.isCondition_clocks Λ
  have hQ (n : ℕ) := perturbation_eq_smallChange Q (hc n)
  obtain ⟨δ, hδ, h1⟩ := h.exists_isRegular Λ
  obtain ⟨r, hr, h2⟩ := Q.exists_forall_fieldNorm_fieldDerivative_le h.isMovingLine.smooth
    h.isMovingLine.tendsto_atBot h.tendsto_atTop (half_pos hδ)
  have h3 := h.eventually_exists_fieldNorm_le Q (ε := fun n => (ε n, ε n)) (θ := fun _ => 0)
    (hε.prodMk_nhds hε) (fun _ => contMDiff_const) (fun _ _ _ => rfl) tendsToPath_zero
      (hz.mono fun n hn => hQ n ▸ hn) hn 2 hr
  have h4 := hε.norm
  rw [norm_zero] at h4
  filter_upwards [hz, hn (δ / 2) (half_pos hδ), h3, h4.eventually_le_const hr]
    with n ⟨x', y', hz'⟩ hn' h3 h4
  have hu0 := D.field_ne_zero
  have hdir := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field hu0
  obtain ⟨g, hg, hg1, hv', hgz⟩ := h.exists_isField_gauge hz'.smooth hn'
  rw [mul_div_cancel₀ _ two_ne_zero] at hgz
  obtain ⟨v, hvg⟩ : ∃ v, v = gauge D.metric.cylinder g (D.pathEquiv (0, z' n)) := ⟨_, rfl⟩
  rw [← hvg] at hgz hv'
  have hs (t : ℝ) : (D.pathEquiv.symm v).2 t =
      gaugeField D.isLocalFrameOn D.field (fun q => g (t, q)) (z' n t) :=
    congrArg (fun p => p.2 t) ((congrArg D.pathEquiv.symm (hvg.trans
      (D.gauge_pathEquiv hg 0 (z' n)))).trans (Equiv.symm_apply_apply _ _))
  obtain ⟨B, hB, hBδ⟩ := SpincBundle.Family.exists_isTermDeriv_norm_le (N := D.neck)
    (P := (c n).datum.family Unit) (l := ()) (p := fun _ => (c n).perturbation) rfl
    (fun _ => (c n).isTame.smooth) (fun v _ t _ q => by rw [family_term]; rfl) hv'
    (c := ⟨δ / 2, (half_pos hδ).le⟩) fun t _ y hy => by
      have hgt : (fun q => g (t, q)) ∈ gaugeGroup D.Slice :=
        ⟨hg.comp (contMDiff_const.prodMk contMDiff_id), fun q => hg1 _⟩
      have hzt := isSmoothField_slice hz'.smooth t
      have hvt := isSmoothField_gaugeField hdir hgt hzt
      obtain ⟨g₁, hg₁, h5⟩ := h3 t
      have h6 := (gaugeField_gaugeField (he := D.isLocalFrameOn) hu0 hg₁ (inv_mem_gaugeGroup hgt)
        _).symm.trans (congrArg _ (gaugeField_inv_gaugeField hu0 hgt (z' n t)))
      have h7 := fieldDerivative_fun_add (q := fun _ => (w, 0)) (h.isTame 0).smooth
        (Q.isTame (ε n)).smooth hvt hy
      show fieldNorm D.frame 0 (fieldDerivative _ ![y] ((D.pathEquiv.symm v).2 t)) ≤ _
      rw [hs, funext (hc n)]
      exact (congrArg (fieldNorm D.frame 0) (h7.trans ((congrArg (· + _)
        (fieldDerivative_const_succ _ _ _)).trans (zero_add _)))).trans_le
        (h2 _ h4 t _ hvt ⟨_, mul_mem_gaugeGroup (inv_mem_gaugeGroup hgt) hg₁, h6 ▸ h5⟩ y hy)
  obtain ⟨g₀, -, hy'⟩ := hz'.exists_tendsto_atTop
  have hv := D.isField_pathEquiv hz'.smooth hz'.tendsto_atBot hy'
  have h5 := h1 hv' hgz rfl hB (hBδ.trans_eq (mul_div_cancel₀ _ two_ne_zero))
  exact (((c n).datum.family Unit).isGaugeInvariant_problem hC).isRegular hv' hv
    ((equivalence_isGaugeEquivalent _).symm ⟨g, hg, hg1, hvg.symm⟩) h5

omit h in
/-- Stationary pairs near a monopole are in the class near it. -/
private theorem eventually_isRepresentedBy_end
    {ht : IsTame D.isLocalFrameOn D.field fun _ => (w, 0)} {x : MonopoleFloer.Field D.Slice}
    (hx : (D.perturb ht).IsNondegenerate x)
    {a : ∀ n, (c n).datum.CriticalClass} (ha : ∀ r > 0, ∀ᶠ n in atTop, ∃ x₀,
      (a n).IsRepresentedBy x₀ ∧ IsNearPair D.isLocalFrameOn D.field 0 r x₀ x)
    {x' : ℕ → MonopoleFloer.Field D.Slice}
    (hs : ∀ n, IsStationary D.isLocalFrameOn D.field (c n).perturbation (x' n))
    (hxx : ∀ r > 0, ∀ᶠ n in atTop, IsNearPair D.isLocalFrameOn D.field 0 r (x' n) x) :
    ∀ᶠ n in atTop, (a n).IsRepresentedBy (x' n) := by
  choose x₀ hx₀ using fun n => (a n).exists_isRepresentedBy
  have h1 (n : ℕ) : (c n).perturbation = ((D.perturb ht).change Q (ε n)).perturbation :=
    funext (hc n)
  have h2 : ∀ r > 0, ∀ᶠ n in atTop, IsNearPair D.isLocalFrameOn D.field 0 r (x₀ n) x := by
    intro r hr
    filter_upwards [ha r hr] with n ⟨y, hy, h2⟩
    obtain ⟨g, hg, h3⟩ := (CriticalClass.IsRepresentedBy.iff hy).1 (hx₀ n)
    exact h3 ▸ h2.gaugeField D.field_ne_zero hg
  filter_upwards [hx.eventually_gaugeField_eq_of_isNearPair Q hε (x' := ![x', x₀])
    (Fin.forall_fin_two.2 ⟨fun n => h1 n ▸ hs n, fun n => h1 n ▸ (hx₀ n).isMonopole.toIsStationary⟩)
    (Fin.forall_fin_two.2 ⟨hxx, h2⟩)] with n ⟨g, hg, hn⟩
  refine (CriticalClass.IsRepresentedBy.iff (hx₀ n)).2 ⟨_, inv_mem_gaugeGroup hg, ?_⟩
  exact ((congrArg (gaugeField D.isLocalFrameOn D.field fun y => (g y)⁻¹) hn).symm.trans
    (gaugeField_inv_gaugeField D.field_ne_zero hg _)).symm

variable {a a' : ∀ n, (c n).datum.CriticalClass}
  (hac : ∀ r > 0, ∀ᶠ n in atTop,
    (∃ x', (a n).IsRepresentedBy x' ∧ IsNearPair D.isLocalFrameOn D.field 0 r x' x) ∧
      ∃ y', (a' n).IsRepresentedBy y' ∧ IsNearPair D.isLocalFrameOn D.field 0 r y' y)
include hac

/-- The ends of solutions near `z` have the given classes. -/
private theorem eventually_isRepresentedBy (hr : ∀ n, (c n).datum.IsRegular)
    {x' y' : ℕ → MonopoleFloer.Field D.Slice} {z' : ℕ → ℝ → MonopoleFloer.Field D.Slice}
    (hz' : ∀ n, IsPerturbedLine D.isLocalFrameOn D.field (fun _ => (c n).perturbation) (x' n)
      (y' n) (z' n))
    (hzz : ∀ r > 0, ∀ᶠ n in atTop, IsNearWithin D.isLocalFrameOn D.field (fun _ _ => r) (z' n) z) :
    ∀ᶠ n in atTop, (a n).IsRepresentedBy (x' n) ∧ (a' n).IsRepresentedBy (y' n) := by
  have hs (n : ℕ) := isSmoothField_slice (hz' n).smooth
  have hx' (n : ℕ) := (hz' n).tendsto_atBot.isSmoothField D.isLocalFrameOn (hs n)
  choose g hg hgy using fun n => (hz' n).exists_tendsto_atTop
  have hy' (n : ℕ) := (hgy n).isSmoothField D.isLocalFrameOn (hs n)
  have h1 {σ : ℝ} (hσ : σ * σ = 1) {n : ℕ} {v : MonopoleFloer.Field D.Slice} (hv : IsSmoothField v)
      (hl : TendsToField D.frame atTop (fun t => z' n (σ * t)) v) :
      IsStationary D.isLocalFrameOn D.field (c n).perturbation v := by
    refine (hr n).isStationary_of_tendsToField hσ (T := 0) (z := fun t => z' n (σ * t)) ?_ hv hl
    simp only [← mul_assoc, hσ, one_mul]
    exact ⟨(hz' n).smooth, fun t _ => (hz' n).flow t⟩
  filter_upwards [eventually_isRepresentedBy_end Q hε hc h.isNondegenerate_left
    (fun r hr => (hac r hr).mono fun n h => h.1) (fun n => h1 (σ := -1) (by norm_num) (hx' n) (by
      simpa only [neg_one_mul] using (hz' n).tendsto_atBot.comp tendsto_neg_atTop_atBot))
    fun r hr => eventually_isNearPair h.isMovingLine.smooth h.isNondegenerate_left.1.smooth
      h.isMovingLine.tendsto_atBot (fun n => (hz' n).smooth) hx' (fun n => (hz' n).tendsto_atBot)
        hzz hr, eventually_isRepresentedBy_end Q hε hc h.isNondegenerate_right
    (fun r hr => (hac r hr).mono fun n h => h.2) (fun n => h1 (σ := 1) (by norm_num) (hy' n) (by
      simpa only [one_mul] using hgy n))
    fun r hr => eventually_isNearPair h.isMovingLine.smooth h.isNondegenerate_right.1.smooth
      h.tendsto_atTop (fun n => (hz' n).smooth) hy' hgy hzz hr] with n h1 h2
  exact ⟨h1, (CriticalClass.IsRepresentedBy.iff h2).2 ⟨_, inv_mem_gaugeGroup (hg n),
    (gaugeField_inv_gaugeField D.field_ne_zero (hg n) _).symm⟩⟩

/-- There is only one trajectory with the same clocks in the region. -/
private theorem eventually_isGaugeEquivalent {B : (ℝ × D.Slice → PairSpace) → ℝ}
    (hB' : D.IsPathCondition fun z' => B (D.pathEquiv (0, z')))
    (hzB : h.IsOnlyIn Q fun z' => B (D.pathEquiv (0, z')))
    {z' : ℕ → ℝ → MonopoleFloer.Field D.Slice} (hz : ∀ n, ∃ x' y',
      IsPerturbedLine D.isLocalFrameOn D.field (fun _ => (c n).perturbation) x' y' (z' n))
    (hzz : ∀ r > 0, ∀ᶠ n in atTop, IsNearWithin D.isLocalFrameOn D.field (fun _ _ => r) (z' n) z)
    (hzc : ∀ n, clocks b η z (D.pathEquiv (0, z' n)) = 0) :
    ∀ᶠ n in atTop, ∀ v, (c n).datum.IsTrajectoryOfIndex (a n) (a' n) m v →
      B (D.pathEquiv (0, v)) < 0 → clocks b η z (D.pathEquiv (0, v)) = 0 →
        D.spinc.theory.IsGaugeEquivalent (D.pathEquiv (0, z' n)) (D.pathEquiv (0, v)) := by
  have hQ (n : ℕ) := perturbation_eq_smallChange Q (hc n)
  have h0 {v : ℝ → MonopoleFloer.Field D.Slice} (hv : clocks b η z (D.pathEquiv (0, v)) = 0)
      (i : Fin m) : curvatureMean D.isLocalFrameOn D.field (b i) (η i) v =
        curvatureMean D.isLocalFrameOn D.field (b i) (η i) z := by
    have h7 := sub_eq_zero.1 (congrFun hv i)
    rwa [Equiv.symm_apply_apply] at h7
  by_contra h1
  obtain ⟨φ, hφ, h1⟩ := extraction_of_frequently_atTop (not_eventually.1 h1)
  push Not at h1
  choose v hv hBv hcv h1 using h1
  choose x' y' hx' hy' hvl hm using hv
  have hεφ := hε.comp hφ.tendsto_atTop
  have hp (n : ℕ) : (c (φ n)).perturbation =
      ((D.perturb (h.isTame 0)).change Q (ε (φ n))).perturbation := funext (hc (φ n))
  have h2 (n : ℕ) : IsPerturbedLine D.isLocalFrameOn D.field
      (smallChange Q (fun _ => w) 0 (-(1 / 2)) (ε (φ n), ε (φ n))) (x' n) (y' n) (v n) :=
    hQ (φ n) ▸ ⟨(hvl n).smooth, (hvl n).flow, (hvl n).tendsto_atBot, _,
      const_mem_gaugeGroup norm_one, by rw [gaugeField_one]; exact (hvl n).tendsto_atTop⟩
  have h3 : h.IsNearbySequence Q (fun n => (ε (φ n), ε (φ n))) (fun _ => 0) x' y' v := {
    tendsto_term := hεφ.prodMk_nhds hεφ
    contMDiff_form := fun _ => contMDiff_const
    form_eq_zero := fun _ _ _ => rfl
    tendsToPath_form := tendsToPath_zero
    isStationary := fun n => ⟨hp n ▸ (hx' n).isMonopole.toIsStationary,
      hp n ▸ (hy' n).isMonopole.toIsStationary⟩
    isNearPair := fun r hr => by
      filter_upwards [hφ.tendsto_atTop.eventually (hac r hr)] with n ⟨⟨x₀, hx₀, h5⟩, y₀, hy₀, h6⟩
      obtain ⟨g, hg, hgx⟩ := (CriticalClass.IsRepresentedBy.iff hx₀).1 (hx' n)
      obtain ⟨k, hk, hky⟩ := (CriticalClass.IsRepresentedBy.iff hy₀).1 (hy' n)
      exact ⟨hgx ▸ h5.gaugeField D.field_ne_zero hg, hky ▸ h6.gaugeField D.field_ne_zero hk⟩
    isPerturbedLine := h2
    tendsToField := fun n => (hvl n).tendsto_atTop
    exists_hasDegree := fun n => hm n ▸ exists_hasDegree (hc (φ n)) (h.isTame 0)
      (hx' n).isMonopole.smooth (hy' n).isMonopole.smooth }
  have h4 {r : ℝ} := h.eventually_isNearWithin (r := r) h3 hB' hzB tendsto_const_nhds fun n =>
    ⟨h0 (hcv n), (hBv n).le⟩
  obtain ⟨n, g, hg, hn⟩ := (h.eventually_exists_gaugeField_eq Q (hεφ.prodMk_nhds hεφ)
    (θ := fun _ => 0) (fun _ => contMDiff_const) (fun _ _ _ => rfl) tendsToPath_zero
      (z' := ![fun n => z' (φ n), v]) (Fin.forall_fin_two.2 ⟨fun n => hQ (φ n) ▸ hz (φ n),
        fun n => ⟨_, _, h2 n⟩⟩) (Fin.forall_fin_two.2 ⟨fun r hr =>
          hφ.tendsto_atTop.eventually (hzz r hr), fun r hr => h4 hr⟩) fun n i =>
            (h0 (hzc (φ n)) i).trans (h0 (hcv n) i).symm).exists
  exact h1 n (D.isGaugeEquivalent_pathEquiv_iff.2 ⟨g, hg, hn⟩)

variable {hr : ∀ n, (c n).datum.IsRegular} {d : ∀ n, (c n).datum.OrientationData}

/-- **The trajectory near a rigid one.** The exact solution `z` is isolated for its clocks, and the
only one in the region `B < 0`. For small changes of the equations there is one trajectory in this
region with the same clocks, between monopoles near the ends of `z`. It is near `z` and regular. -/
theorem eventually_exists_isOnlySolution {B : (ℝ × D.Slice → PairSpace) → ℝ}
    (hB : D.spinc.theory.IsCondition fun _ : Unit => B)
    (hB' : D.IsPathCondition fun z' => B (D.pathEquiv (0, z')))
    (hzB : h.IsOnlyIn Q fun z' => B (D.pathEquiv (0, z'))) (hBz : B (D.pathEquiv (0, z)) < 0)
    {r : ℝ} (h0 : 0 < r) :
    ∀ᶠ n in atTop,
      let N : CountedDatum := (hr n).counted (d n)
      let C (v : ℝ × D.Slice → PairSpace) : Φ := Λ fun i =>
        curvatureMean D.isLocalFrameOn D.field (b i) (η i) (D.pathEquiv.symm v).2 -
          curvatureMean D.isLocalFrameOn D.field (b i) (η i) z
      ∃ (x' y' : N.Monopole) (z' : ℝ → MonopoleFloer.Field D.Slice),
        x'.toClass = a n ∧ y'.toClass = a' n ∧
        IsFlowLine D.isLocalFrameOn D.field (c n).perturbation x'.1 y'.1 z' ∧
        IsNearWithin D.isLocalFrameOn D.field (fun _ _ => r) z' z ∧
        (N.family Unit).IsOnlySolution (withLimits N.cylinder.toEnd (limits (a n) (a' n))) C B
          (N.pathEquiv (0, z')) ∧
        ∀ v, N.IsTrajectoryOfIndex (a n) (a' n) m v → B (N.pathEquiv (0, v)) < 0 →
          C (N.pathEquiv (0, v)) = 0 →
            N.spinc.theory.IsGaugeEquivalent (N.pathEquiv (0, z')) (N.pathEquiv (0, v)) := by
  have hC := h.isCondition_clocks Λ
  obtain ⟨z', hzz, hz⟩ := h.exists_isPerturbedLine Q (hε.prodMk_nhds hε) (θ := fun _ => 0)
    (fun _ => contMDiff_const) (fun _ _ _ => rfl) tendsToPath_zero
  by_contra h1
  obtain ⟨φ, hφ, h1⟩ := extraction_of_frequently_atTop ((not_eventually.1 h1).and_eventually hz)
  choose h1 h2 x' y' hz using h1
  simp only [← perturbation_eq_smallChange Q (hc _)] at hz
  have hφ' := hφ.tendsto_atTop
  have hε' := hε.comp hφ'
  have hc' (n : ℕ) := hc (φ n)
  have hac' := fun r hr => hφ'.eventually (hac r hr)
  have hzz' := fun r hr => hφ'.eventually (hzz r hr)
  have hzc (n : ℕ) : clocks b η z (D.pathEquiv (0, z' (φ n))) = 0 := by
    refine funext fun i => sub_eq_zero.2 ?_
    rw [Equiv.symm_apply_apply]
    exact h2 n i
  have h3 := h.eventually_isRepresentedBy Q hε' hc' hac' (fun n => hr (φ n)) hz hzz'
  have h4 := h.eventually_isRegular Q Λ hε' hc' (.of_forall fun n => ⟨_, _, hz n⟩) hzz'
  have h5 := h.eventually_isGaugeEquivalent Q hε' hc' hac' hB' hzB
    (fun n => ⟨_, _, hz n⟩) hzz' hzc
  have h6 : ∀ᶠ n in atTop, B (D.pathEquiv (0, z' (φ n))) < 0 := by
    obtain ⟨K, -, h6⟩ := hB.exists_isCompact
    obtain ⟨δ, hδ, h6⟩ := h6 () _ (D.isField_pathEquiv h.isMovingLine.smooth
      h.isMovingLine.tendsto_atBot h.tendsto_atTop) _ (neg_pos.2 hBz)
    filter_upwards [hzz' (δ / 4) (by positivity)] with n hn
    obtain ⟨g, hg, hg1, hv, h7⟩ := h.exists_isField_gauge (hz n).smooth hn
    have h8 := h6 () _ hv (by simpa using hδ) fun p _ => (h7 p).trans_lt (by linarith)
    rw [← hB.eq_of_isGaugeEquivalent () hv (D.spinc.theory.equivalence.symm ⟨g, hg, hg1, rfl⟩)]
    linarith [(abs_lt.1 h8).2]
  obtain ⟨n, ⟨h3, h3'⟩, h4, h5, h6, hzr⟩ := (h3.and (h4.and (h5.and (h6.and (hzz' r h0))))).exists
  obtain ⟨g, hg, hy'⟩ := (hz n).exists_tendsto_atTop
  have hz' : IsFlowLine D.isLocalFrameOn D.field (c (φ n)).perturbation (x' n)
      (gaugeField D.isLocalFrameOn D.field g (y' n)) (z' (φ n)) :=
    ⟨(hz n).smooth, (hz n).flow, (hz n).tendsto_atBot, hy'⟩
  have h3'' := h3'.gaugeField hg
  obtain ⟨h7, h8, h9⟩ := IsRegular.mem_between (D := (c (φ n)).datum) (hr (φ n)) (Λ := Unit)
    (C := fun _ v => Λ (clocks b η z v)) (l := ()) h3 h3'' hz'
  have h10 (v) (hv : (c (φ n)).datum.IsTrajectoryOfIndex (a (φ n)) (a' (φ n)) m v)
      (hBv : B (D.pathEquiv (0, v)) < 0) (hcv : Λ (clocks b η z (D.pathEquiv (0, v))) = 0) :=
    h5 v hv hBv ((map_eq_zero_iff Λ Λ.injective).1 hcv)
  refine h1 n ⟨⟨_, h3.isGenerator⟩, ⟨_, h3''.isGenerator⟩, z' (φ n),
    (Monopole.isRepresentedBy _).eq h3, (Monopole.isRepresentedBy _).eq h3'', hz', hzr,
    ⟨⟨h7, h8, (congrArg Λ (hzc n)).trans (map_zero Λ)⟩, ?_, h6, h4, fun v hv hBv hvs hvr => ?_⟩,
    h10⟩
  · exact (congrArg (fun a => D.pathEquiv _ ∈ withLimits (c (φ n)).datum.cylinder.toEnd a)
      (funext (Sum.rec (fun _ => rfl) fun _ => rfl))).mp h9
  · obtain ⟨u, hu, hvu⟩ := (hr (φ n)).exists_isTrajectoryOfIndex hC (u := ((), v))
      (x := limits (a (φ n)) (a' (φ n))) ⟨hvs, hv, hvr.hasDimension⟩
    rw [← Λ.toLinearEquiv.finrank_eq, finrank_fin_fun, finrank_zero_of_subsingleton, zero_add,
      Nat.cast_zero, sub_zero] at hu
    refine D.spinc.theory.equivalence.trans (h10 u hu ?_ ?_) (D.spinc.theory.equivalence.symm hvu)
    · exact (hB.eq_of_isGaugeEquivalent () hvs.isField hvu).symm.trans_lt hBv
    · exact (hC.eq_of_isGaugeEquivalent () hvs.isField hvu).symm.trans hvs.condition_eq_zero

/-- **The number of trajectories near a rigid one.** The exact solution `z` is isolated for its
clocks, and the only one in the region `B < 0`. For small changes of the equations all trajectories
in this region with the same clocks, between monopoles near the ends of `z`, are regular, and their
number is `1` or `-1`. -/
theorem eventually_clockEntries_eq {B : (ℝ × D.Slice → PairSpace) → ℝ}
    (hB : D.spinc.theory.IsCondition fun _ : Unit => B)
    (hB' : D.IsPathCondition fun z' => B (D.pathEquiv (0, z')))
    (hzB : h.IsOnlyIn Q fun z' => B (D.pathEquiv (0, z'))) (hBz : B (D.pathEquiv (0, z)) < 0) :
    ∀ᶠ n in atTop,
      let N : CountedDatum := (hr n).counted (d n)
      let C (v : ℝ × D.Slice → PairSpace) : Φ := Λ fun i =>
        curvatureMean D.isLocalFrameOn D.field (b i) (η i) (D.pathEquiv.symm v).2 -
          curvatureMean D.isLocalFrameOn D.field (b i) (η i) z
      (∀ {v}, N.IsTrajectoryOfIndex (a n) (a' n) m v → B (N.pathEquiv (0, v)) < 0 →
        C (N.pathEquiv (0, v)) = 0 →
          ((N.family Unit).problem fun _ => C).IsRegular ((), N.pathEquiv (0, v))) ∧
      ∃ σ : ℤˣ, N.clockEntries C B (a n) (a' n) = σ := by
  have hC := h.isCondition_clocks Λ
  filter_upwards [h.eventually_exists_isOnlySolution Q Λ hε hc hac (hr := hr) (d := d) hB hB' hzB
    hBz one_pos] with n ⟨x', y', z', _, _, _, _, h1, h2⟩
  exact ⟨fun {v} hv hBv hcv => (((c n).datum.family Unit).isGaugeInvariant_problem hC).isRegular
    h1.isSolution.isField (hv.isField (hr n)) (h2 v hv hBv hcv) h1.isRegular,
      CountedDatum.exists_clockEntries_eq (N := (hr n).counted (d n)) hC h1⟩

end IsRigidLine

end FurtherProofs.MonopoleKnot.SliceDatum
