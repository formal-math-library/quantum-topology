import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Cancellation.Avoidance
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Reverse
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SaddleBands.Tube

/-!
# A plane across a branch

In a chart at a saddle of index two in which the opposite field is linear with one rate `-1` the
first axis carries the two ascending branches. The plane at a height `a ≠ 0` on this axis is
crossed by the flow, and small discs in it about the branch are crossed once by each orbit.

## Main definitions and results

* `branchPoint a`: the plane;
* `branchBox`: the linear flow box over it;
* `HeegaardFlow.exists_branchCollar_injOn`: a small disc crossed once, whose orbits end at the sink.
-/

noncomputable section

open Set Filter Function Real Metric
open scoped Manifold ContDiff Topology

namespace Canon

open MorseDynamics

/-- The point over `v` of the plane at height `a` across the first axis. -/
def branchPoint (a : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[a, v 0, v 1]

/-- The plane is smoothly parametrised. -/
theorem contDiff_branchPoint (a : ℝ) : ContDiff ℝ ∞ (branchPoint a) := by
  refine (contDiff_piLp 2).2 fun l => ?_
  fin_cases l
  · exact contDiff_const
  · exact (contDiff_piLp 2).1 contDiff_id 0
  · exact (contDiff_piLp 2).1 contDiff_id 1

/-- The linear flow box over the plane: a diffeomorphism onto a half space. -/
def branchBox {a : ℝ} (ha : a ≠ 0) :
    PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (EuclideanSpace ℝ (Fin 2) × ℝ)
      (EuclideanSpace ℝ (Fin 3)) ∞ where
  toFun z := linFlow 1 (-z.2) (branchPoint a z.1)
  invFun y := (!₂[y 0 / a * y 1, y 0 / a * y 2], log (y 0 / a))
  source := univ
  target := {y | 0 < y 0 / a}
  map_source' z _ := by simp [branchPoint, morseSign, ha, exp_pos]
  map_target' _ _ := mem_univ _
  left_inv' z _ := by
    refine Prod.ext ?_ ?_
    · ext l
      fin_cases l <;>
        simp [branchPoint, morseSign, ha, exp_neg, exp_ne_zero]
    · simp [branchPoint, morseSign, ha]
  right_inv' y (hy : 0 < y 0 / a) := by
    have hy0 : y 0 ≠ 0 := fun h => by simp [h] at hy
    ext l
    fin_cases l
    · simp [branchPoint, morseSign, exp_log hy]
      field_simp
    all_goals
      simp [branchPoint, morseSign, exp_neg, exp_log hy]
      field_simp
  open_source := isOpen_univ
  open_target := isOpen_lt continuous_const (by fun_prop)
  contMDiffOn_toFun := by
    refine ((contDiff_linFlow (i := 1)).contMDiff.comp
      (ContMDiff.prodMk_space ?_ ((contDiff_branchPoint a).contMDiff.comp
        contMDiff_fst))).contMDiffOn
    exact contDiff_neg.contMDiff.comp contMDiff_snd
  contMDiffOn_invFun := by
    refine ContMDiffOn.prodMk (ContDiffOn.contMDiffOn ?_) (ContDiffOn.contMDiffOn ?_)
    · refine ((contDiff_piLp 2).2 fun l => ?_).contDiffOn
      fin_cases l
      · exact (((contDiff_piLp 2).1 contDiff_id 0).div_const a).mul
          ((contDiff_piLp 2).1 contDiff_id 1)
      · exact (((contDiff_piLp 2).1 contDiff_id 0).div_const a).mul
          ((contDiff_piLp 2).1 contDiff_id 2)
    · exact (((contDiff_piLp 2).1 contDiff_id 0).div_const a).contDiffOn.log fun y hy =>
        (show 0 < y 0 / a from hy).ne'

/-- A short segment of the linear flow through a point of a small plane stays in the cube. -/
theorem linFlow_branchPoint_mem_coordBox {a r t : ℝ} (ha : |a| ≤ r / 2)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ ≤ r / 2) (ht : |t| ≤ log 2) :
    linFlow 1 t (branchPoint a v) ∈ coordBox r := fun l => by
  have hb : |branchPoint a v l| ≤ r / 2 := by
    fin_cases l
    · simpa [branchPoint] using ha
    · simpa [branchPoint] using (PiLp.norm_apply_le v 0).trans hv
    · simpa [branchPoint] using (PiLp.norm_apply_le v 1).trans hv
  have he : exp (morseSign 1 l * t) ≤ 2 := by
    refine (exp_le_exp.2 ((le_abs_self _).trans ?_)).trans_eq (exp_log two_pos)
    rcases morseSign_eq_or 1 l with e | e <;> simpa [e] using ht
  rw [linFlow_apply, abs_mul, abs_exp]
  calc exp (morseSign 1 l * t) * |branchPoint a v l| ≤ 2 * (r / 2) :=
        mul_le_mul he hb (abs_nonneg _) two_pos.le
    _ = r := by ring

/-- The points of a small plane lie in the cube. -/
theorem branchPoint_mem_coordBox {a r : ℝ} (ha : |a| ≤ r / 2) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : ‖v‖ ≤ r / 2) : branchPoint a v ∈ coordBox r := by
  simpa using linFlow_branchPoint_mem_coordBox (t := 0) ha hv (by simp [log_nonneg])

namespace HeegaardFlow

variable {M : ClosedOrientedManifold 3} (H : HeegaardFlow M)
  {q : M.carrier} {φ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))} {a r : ℝ}

/-- The translates of the plane by the flow. -/
def branchCollar (φ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))) (a : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × ℝ) : M.carrier :=
  H.flow z.2 (φ.symm (branchPoint a z.1))

variable {H} (hc : IsLinearChart (fun x => -H.field x) q 1 φ) (hr : coordBox r ⊆ φ.target)
  (ha : a ≠ 0) (har : |a| ≤ r / 2)

include hc hr har in
/-- For a short time the translates are linear in the chart. -/
theorem branchCollar_eq {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ ≤ r / 2) {t : ℝ}
    (ht : |t| ≤ log 2) :
    H.branchCollar φ a (v, t) = φ.symm (linFlow 1 (-t) (branchPoint a v)) := by
  have h := hc.flow_symm H.isFlow.reverse H.contMDiff_field.neg_section hr
    (branchPoint_mem_coordBox har hv)
    (linFlow_branchPoint_mem_coordBox har hv (t := -t) (by rwa [abs_neg]))
  simp only [neg_neg] at h
  exact h

include hc hr ha har in
/-- The translates form a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_branchCollar {z : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hz : ‖z.1‖ < r / 2) :
    IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (H.branchCollar φ a) z := by
  let T : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ), (𝓡 2).prod 𝓘(ℝ)⟯
      (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    { toFun := fun y => (y.1, y.2 - z.2)
      invFun := fun y => (y.1, y.2 + z.2)
      left_inv := fun y => by simp
      right_inv := fun y => by simp
      contMDiff_toFun := contMDiff_fst.prodMk
        ((contDiff_id.sub contDiff_const).contMDiff.comp contMDiff_snd)
      contMDiff_invFun := contMDiff_fst.prodMk
        ((contDiff_id.add contDiff_const).contMDiff.comp contMDiff_snd) }
  have hmem : branchBox ha (T z) ∈ φ.target := by
    refine hr ?_
    change linFlow 1 (-(z.2 - z.2)) (branchPoint a z.1) ∈ coordBox r
    exact linFlow_branchPoint_mem_coordBox har hz.le (by simp [log_nonneg])
  refine (((T.isLocalDiffeomorph z).comp (K := 𝓡 3) (P := EuclideanSpace ℝ (Fin 3))
    (⟨branchBox ha, mem_univ _, fun _ _ => rfl⟩ :
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (branchBox ha) (T z))).comp
    (K := 𝓡 3) (P := M.carrier)
    (isLocalDiffeomorphAt_symm_of_mem_maximalAtlas hc.mem_atlas hmem)).comp (K := 𝓡 3)
    (P := M.carrier) (H.isFlow.isLocalDiffeomorph_time z.2 _) |>.congr_of_eventuallyEq ?_
  filter_upwards [continuous_fst.norm.continuousAt.preimage_mem_nhds (x := z) (Iio_mem_nhds hz),
    continuous_snd.continuousAt.preimage_mem_nhds (x := z)
      (Ioo_mem_nhds (a := z.2 - log 2) (b := z.2 + log 2) (by linarith [log_pos one_lt_two])
        (by linarith [log_pos one_lt_two]))] with y (hy : ‖y.1‖ < r / 2)
      (hy' : y.2 ∈ Ioo (z.2 - log 2) (z.2 + log 2))
  change H.branchCollar φ a y = H.flow z.2 (φ.symm (linFlow 1 (-(y.2 - z.2)) (branchPoint a y.1)))
  rw [← branchCollar_eq hc hr har hy.le (t := y.2 - z.2)
    (abs_le.2 ⟨by linarith [hy'.1], by linarith [hy'.2]⟩), branchCollar, branchCollar,
    ← H.isFlow.map_add, add_sub_cancel]

include hc hr ha har in
/-- The centre of the plane lies on a branch of the saddle: its orbit comes from the saddle and
ends at a sink. -/
theorem exists_sink (hq : q ∈ H.zeros 2) :
    Tendsto (fun t => H.branchCollar φ a (0, t)) atBot (𝓝 q) ∧
      ∃ b ∈ H.zeros 3, Tendsto (fun t => H.branchCollar φ a (0, t)) atTop (𝓝 b) := by
  have hr0 : 0 < r := by linarith [abs_pos.2 ha]
  have h0 : ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ≤ r / 2 := by simp; linarith
  have hp := branchPoint_mem_coordBox (v := 0) har h0
  have hlim : Tendsto (fun t => H.flow (-t) (φ.symm (branchPoint a 0))) atTop (𝓝 q) := by
    refine (hc.tendsto_atTop_iff H.isFlow.reverse H.contMDiff_field.neg_section hr0 hr).2
      ⟨0, ?_⟩
    simp only [neg_zero, H.isFlow.map_zero, φ.right_inv (hr hp)]
    refine ⟨φ.map_target (hr hp), hp, fun l hl => ?_⟩
    fin_cases l <;> simp_all [branchPoint, morseSign]
    norm_num at hl
  have hbot : Tendsto (fun t => H.flow t (φ.symm (branchPoint a 0))) atBot (𝓝 q) := by
    simpa [comp_def] using hlim.comp tendsto_neg_atBot_atTop
  refine ⟨hbot, H.hasBranchesToExtrema.2 _ q hq (fun e => ha ?_) hbot⟩
  have h := congrArg φ e
  rw [hc.map_center, φ.right_inv (hr hp)] at h
  simpa [branchPoint] using congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 0) h

include hc hr ha har in
/-- A small disc of the plane is crossed once by the flow, and its orbits end at the sink of the
branch. -/
theorem exists_branchCollar_injOn (hq : q ∈ H.zeros 2) :
    ∃ R, 0 < R ∧ R < r / 2 ∧
      InjOn (H.branchCollar φ a) (closedBall 0 R ×ˢ univ) ∧
      ∃ b ∈ H.zeros 3, ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
        Tendsto (fun t => H.branchCollar φ a (v, t)) atTop (𝓝 b) := by
  obtain ⟨hbot, b, hb, htop⟩ := exists_sink hc hr ha har hq
  set x₀ := φ.symm (branchPoint a 0)
  have hx₀ : x₀ ≠ b := fun e => by
    change Tendsto (fun t => H.flow t x₀) atBot (𝓝 q) at hbot
    rw [e] at hbot
    have h := tendsto_nhds_unique hbot (LinearZeroFlow.tendsto_atBot_self hb)
    exact LinearZeroFlow.notMem_zeros_zero_of_mem_zeros_one (H := H.toLinearZeroFlow.reverse)
      (p := q) (by rwa [LinearZeroFlow.reverse_zeros _ (by omega)])
      (by rw [LinearZeroFlow.reverse_zeros _ (by omega), h]; exact hb)
  obtain ⟨ψ, hψ⟩ := (H.isLinearZero 3 b hb).exists_chart
  obtain ⟨s', hs'0, hs'⟩ : ∃ s', 0 < s' ∧
      coordBox s' ⊆ ψ.target ∩ ψ.symm ⁻¹' {x₀}ᶜ := by
    refine exists_coordBox_subset ?_
    have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ψ.target :=
      hψ.map_center ▸ ψ.map_source hψ.mem_source
    refine inter_mem (ψ.open_target.mem_nhds h0) ((ψ.continuousAt_symm h0).preimage_mem_nhds
      (isOpen_compl_singleton.mem_nhds fun e => hx₀ ?_))
    rw [← (e : ψ.symm 0 = x₀), ← hψ.map_center, ψ.left_inv hψ.mem_source]
  set B := ψ.symm '' coordBox s'
  have hsub : coordBox s' ⊆ ψ.target := fun y hy => (hs' hy).1
  have hBc : IsClosed B := by
    refine (IsCompact.image_of_continuousOn ?_ (ψ.continuousOn_symm.mono hsub)).isClosed
    refine Metric.isCompact_of_isClosed_isBounded ?_ ((Metric.isBounded_closedBall
      (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := 3 * s')).subset fun y hy =>
      mem_closedBall_zero_iff.2 ?_)
    · simp only [coordBox, ofPred_forall]
      exact isClosed_iInter fun l => isClosed_le (by fun_prop) continuous_const
    · rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
      refine ⟨by linarith, ?_⟩
      simp only [Fin.sum_univ_three, Real.norm_eq_abs]
      nlinarith [hy 0, hy 1, hy 2, abs_nonneg (y 0), abs_nonneg (y 1), abs_nonneg (y 2)]
  have hxB : x₀ ∉ B := fun ⟨y, hy, e⟩ => (hs' hy).2 e
  -- orbits near the branch end in the cube about the sink
  obtain ⟨T, hT⟩ := ((htop.eventually (inter_mem (ψ.open_source.mem_nhds hψ.mem_source)
    ((ψ.continuousAt hψ.mem_source).preimage_mem_nhds
      (hψ.map_center ▸ coordBox_mem_nhds (half_pos hs'0))))).and
    (eventually_ge_atTop 1)).exists
  obtain ⟨⟨hTs, hTb⟩, hT1⟩ := hT
  have hcont : ∀ t, Continuous fun x => H.flow t x := fun t =>
    H.isFlow.continuous.comp (continuous_const.prodMk continuous_id)
  have hin : ∀ x, H.flow T x ∈ ψ.source → ψ (H.flow T x) ∈ coordBox s' →
      Tendsto (fun t => H.flow t x) atTop (𝓝 b) ∧ ∀ t, T ≤ t → H.flow t x ∈ B := by
    intro x hxs hxb
    have hneg : ∀ l : Fin 3, morseSign 3 l = -1 := fun l =>
      morseSign_eq_neg_one_iff.2 l.isLt
    refine ⟨(hψ.tendsto_atTop_iff H.isFlow H.contMDiff_field hs'0 hsub).2
      ⟨T, hxs, hxb, fun l hl => by rw [hneg] at hl; norm_num at hl⟩, fun t ht => ?_⟩
    have hmem : linFlow 3 (t - T) (ψ (H.flow T x)) ∈ coordBox s' :=
      linFlow_mem_coordBox_of_zero (d := 1) (.inl rfl) hxb
        (fun l hl => by rw [hneg] at hl; norm_num at hl) (by linarith)
    refine ⟨_, hmem, ?_⟩
    rw [← hψ.flow_eq H.isFlow H.contMDiff_field hsub hxs hxb hmem, ← H.isFlow.map_add,
      sub_add_cancel]
  -- the local injectivity and the injectivity on the branch
  have hr0 : 0 < r := by linarith [abs_pos.2 ha]
  have hcc : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ < r / 2 →
      ContinuousAt (fun v => φ.symm (branchPoint a v)) v := fun v hv =>
    (φ.continuousAt_symm (hr (branchPoint_mem_coordBox har hv.le))).comp
      (contDiff_branchPoint a).continuous.continuousAt
  have hinj₀ : InjOn (H.branchCollar φ a) ({(0 : EuclideanSpace ℝ (Fin 2))} ×ˢ Icc (-T) T) := by
    rintro ⟨v, t⟩ ⟨rfl, -⟩ ⟨v', t'⟩ ⟨rfl, -⟩ e
    by_contra hne
    refine hx₀ (LinearZeroFlow.eq_of_flow_eq_self (H := H.toLinearZeroFlow) (T := t - t')
      (sub_ne_zero.2 fun h => hne (by rw [h])) ?_ htop)
    have h : H.flow (-t') (H.flow t x₀) = H.flow (-t') (H.flow t' x₀) := congrArg _ e
    rwa [H.isFlow.neg_apply, ← H.isFlow.map_add, neg_add_eq_sub] at h
  obtain ⟨U, hU, hKU, hinjU⟩ := hinj₀.exists_isOpen_superset
    (isCompact_singleton.prod isCompact_Icc)
    (fun z hz => (isLocalDiffeomorphAt_branchCollar hc hr ha har
      (by rw [show z.1 = 0 from hz.1, norm_zero]; linarith)).contMDiffAt.continuousAt)
    fun z hz => by
      obtain ⟨Ψ, hzΨ, hΨ⟩ := isLocalDiffeomorphAt_branchCollar hc hr ha har (z := z)
        (by rw [show z.1 = 0 from hz.1, norm_zero]; linarith)
      exact ⟨Ψ.source, Ψ.open_source.mem_nhds hzΨ,
        Ψ.toPartialEquiv.injOn.congr fun y hy => (hΨ hy).symm⟩
  obtain ⟨V, W, hV, hW, h0V, hIW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hU hKU
  have hnear : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), v ∈ V ∧ φ.symm (branchPoint a v) ∉ B ∧
      H.flow T (φ.symm (branchPoint a v)) ∈ ψ.source ∩ ψ ⁻¹' coordBox s' ∧ ‖v‖ < r / 2 := by
    have h0 : ‖(0 : EuclideanSpace ℝ (Fin 2))‖ < r / 2 := by simpa using half_pos hr0
    refine Eventually.and (hV.mem_nhds (h0V rfl)) (Eventually.and ((hcc 0 h0).preimage_mem_nhds
      (hBc.isOpen_compl.mem_nhds hxB)) ?_)
    refine Eventually.and (((hcont T).continuousAt.comp (hcc 0 h0)).preimage_mem_nhds
      (inter_mem (ψ.open_source.mem_nhds hTs)
      ((ψ.continuousAt hTs).preimage_mem_nhds ?_)))
      (continuous_norm.continuousAt.preimage_mem_nhds (Iio_mem_nhds h0))
    refine mem_interior_iff_mem_nhds.1 ?_
    refine interior_maximal (t := {y : EuclideanSpace ℝ (Fin 3) | ∀ l, |y l| < s'})
      (fun y hy l => (hy l).le) ?_ ?_
    · simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun l => isOpen_lt (by fun_prop) continuous_const
    · exact fun l => (hTb l).trans_lt (by linarith)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hnear
  refine ⟨min (ε / 2) (r / 4), lt_min (half_pos hε) (by linarith),
    (min_le_right _ _).trans_lt (by linarith), ?_, b, hb, fun v hv => ?_⟩
  rotate_left
  · exact (hin _ (hball (closedBall_subset_ball (by linarith [min_le_left (ε / 2) (r / 4)])
      hv)).2.2.1.1 (hball (closedBall_subset_ball (by linarith [min_le_left (ε / 2) (r / 4)])
      hv)).2.2.1.2).1
  have hgood : ∀ {v : EuclideanSpace ℝ (Fin 2)}, v ∈ closedBall 0 (min (ε / 2) (r / 4)) →
      v ∈ V ∧ φ.symm (branchPoint a v) ∉ B ∧
      ∀ t, T ≤ t → H.flow t (φ.symm (branchPoint a v)) ∈ B := fun {v} hv => by
    obtain ⟨h1, h2, ⟨h3, h4⟩, -⟩ :=
      hball (closedBall_subset_ball (by linarith [min_le_left (ε / 2) (r / 4)]) hv)
    exact ⟨h1, h2, (hin _ h3 h4).2⟩
  rintro ⟨v, t⟩ ⟨hv, -⟩ ⟨v', t'⟩ ⟨hv', -⟩ e
  change H.flow t (φ.symm (branchPoint a v)) = H.flow t' (φ.symm (branchPoint a v')) at e
  obtain ⟨hvV, hvB, hvT⟩ := hgood hv
  obtain ⟨hvV', hvB', hvT'⟩ := hgood hv'
  have key : H.flow (t - t') (φ.symm (branchPoint a v)) = φ.symm (branchPoint a v') := by
    have h := congrArg (H.flow (-t')) e
    rwa [H.isFlow.neg_apply, ← H.isFlow.map_add, neg_add_eq_sub] at h
  have hlo : -T ≤ t - t' := by
    by_contra hn
    refine hvB ?_
    have h := congrArg (H.flow (-(t - t'))) key
    rw [H.isFlow.neg_apply] at h
    exact h ▸ hvT' _ (by linarith [not_le.1 hn])
  have hhi : t - t' ≤ T := by
    by_contra hn
    exact hvB' (key ▸ hvT _ (by linarith [not_le.1 hn]))
  have hm : ((v, t - t') : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ U := hVW ⟨hvV, hIW ⟨hlo, hhi⟩⟩
  have hm' : ((v', 0) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ U :=
    hVW ⟨hvV', hIW (show (0 : ℝ) ∈ Icc (-T) T by constructor <;> linarith)⟩
  have h := hinjU hm hm' (show H.branchCollar φ a (v, t - t') = H.branchCollar φ a (v', 0) by
    rw [branchCollar, branchCollar, H.isFlow.map_zero]; exact key)
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  exact Prod.ext h1 (sub_eq_zero.1 h2)

end HeegaardFlow

end Canon
