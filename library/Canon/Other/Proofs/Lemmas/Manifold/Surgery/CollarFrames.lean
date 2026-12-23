import Canon.Other.Proofs.Lemmas.Manifold.Surgery.LogTube
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeFields
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Fields along and across shifted tubes

Next to the curves of disjoint shifted tubes one field runs, with given weights, along the shifted
lines of constant radius and angle, and one runs outwards along the shifted radii. Both are cut off
to zero before radius a quarter. The second is continuous off the curves, the first also at the
points of the curves at which the shifts have the slope of the curve.

## Main definitions

* `Canon.collarCutoff`

## Main results

* `Canon.ShiftedTube.exists_collarFrame`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon

/-- The cut-off of a radius: one up to an eighth, zero from a quarter on. -/
def collarCutoff (ρ : ℝ) : ℝ := max 0 (min 1 (2 - 8 * ρ))

theorem continuous_collarCutoff : Continuous collarCutoff := by
  unfold collarCutoff; fun_prop

theorem collarCutoff_pos {ρ : ℝ} (h : ρ < 1 / 4) : 0 < collarCutoff ρ :=
  lt_max_of_lt_right (lt_min one_pos (by linarith))

theorem collarCutoff_of_le {ρ : ℝ} (h : ρ ≤ 1 / 8) : collarCutoff ρ = 1 := by
  rw [collarCutoff, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem collarCutoff_of_ge {ρ : ℝ} (h : 1 / 4 ≤ ρ) : collarCutoff ρ = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

namespace ShiftedTube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (S : ShiftedTube M)

theorem periodic_curve : Periodic S.curve 1 := fun t => by
  simp only [← S.family_zero, S.family_periodic]

theorem shift_add_one (x : ℝ × ℂ) :
    S.shift (x.1 + 1, x.2) = ((S.shift x).1 + 1, (S.shift x).2) := by
  simp [shift_apply, S.family_periodic]

theorem symm_shift_add_one (y : ℝ × ℂ) :
    S.shift.symm (y.1 + 1, y.2) = ((S.shift.symm y).1 + 1, (S.shift.symm y).2) :=
  S.shift.injective (by rw [S.shift.apply_symm_apply, shift_add_one, S.shift.apply_symm_apply])

/-- Off the axis the shift is smooth. -/
theorem contDiffAt_shift {x : ℝ × ℂ} (hx : x.2 ≠ 0) : ContDiffAt ℝ ∞ S.shift x := by
  have h : ContDiffAt ℝ ∞ (fun x : ℝ × ℂ => (x.1, x.2 + S.family (‖x.2‖, x.1))) x :=
    contDiffAt_fst.prodMk (contDiffAt_snd.add ((S.contDiffOn_family.contDiffAt
      ((isOpen_lt continuous_const continuous_fst).mem_nhds
        (show ((‖x.2‖, x.1) : ℝ × ℝ) ∈ {p : ℝ × ℝ | 0 < p.1} from norm_pos_iff.2 hx))).comp x
      (((contDiffAt_norm ℝ hx).comp x contDiffAt_snd).prodMk contDiffAt_fst)))
  exact h

theorem fderiv_shift_apply_one {x : ℝ × ℂ} (hx : x.2 ≠ 0) :
    fderiv ℝ S.shift x (1, 0) = (1, deriv (fun t => S.family (‖x.2‖, t)) x.1) := by
  have hl : HasDerivAt (fun t : ℝ => ((t, x.2) : ℝ × ℂ)) (1, 0) x.1 :=
    (hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2)
  have h1 := ((S.contDiffAt_shift hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    x.1 hl rfl
  have hd : HasDerivAt (fun t => S.family (‖x.2‖, t))
      (deriv (fun t => S.family (‖x.2‖, t)) x.1) x.1 :=
    (((S.contDiffOn_family.contDiffAt ((isOpen_lt continuous_const continuous_fst).mem_nhds
      (show ((‖x.2‖, x.1) : ℝ × ℝ) ∈ {p : ℝ × ℝ | 0 < p.1} from norm_pos_iff.2 hx))
        ).differentiableAt (by simp)).comp x.1
      ((differentiableAt_const _).prodMk differentiableAt_id)).hasDerivAt
  exact h1.unique ((HasDerivAt.prodMk (hasDerivAt_id x.1) (hd.const_add x.2)).congr_of_eventuallyEq
    (Eventually.of_forall fun t => by simp [shift_apply]))

theorem norm_shift_le {x : ℝ × ℂ} (h : ‖x.2‖ ≤ 1 / 4) : ‖(S.shift x).2‖ ≤ 3 / 4 := by
  have h1 := S.family_lipschitz _ (norm_nonneg x.2) 0 le_rfl x.1
  rw [sub_zero, abs_norm, S.family_zero] at h1
  rw [shift_apply]
  linarith [norm_add_le x.2 (S.family (‖x.2‖, x.1)), S.norm_curve_le x.1,
    norm_le_norm_add_norm_sub' (S.family (‖x.2‖, x.1)) (S.curve x.1)]

variable [IsManifold (𝓡 3) ∞ M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The differential of the logarithmic coordinates through the shift and the tube. -/
theorem mfderiv_logTube {p : ℝ × ℝ × ℝ} {L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℂ}
    (hL : HasFDerivAt (fun x => S.shift (logPolar x)) L p) (v : ℝ × ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) S.logTube p v : (EuclideanSpace ℝ (Fin 3))) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) S.tube (S.shift (logPolar p)) (L v) :=
  DFunLike.congr_fun ((((S.tube_localDiffeomorph _).contMDiffAt.mdifferentiableAt (by simp)
    ).hasMFDerivAt.comp p hL.hasMFDerivAt).mfderiv) v

variable {ι : Type*}

/-- There are a field along the shifted lines with given weights and one outwards, both cut off,
continuous off the curves and the first also where the shifts have the slope of the curve. -/
theorem exists_collarFrame [T2Space M] [Finite ι] (S : ι → ShiftedTube M)
    (hdisj : ∀ i j p q, ‖p.2‖ < 1 → ‖q.2‖ < 1 → (S i).tube p = (S j).tube q → i = j)
    {s : ι → ℝ} (hs : ∀ i, s i ≠ 0) :
    ∃ b R : ∀ q : M, TangentSpace (𝓡 3) q,
      (∀ i (x : ℝ × ℂ), ‖x.2‖ < 1 / 4 → (b ((S i).tube ((S i).shift x)) :
          (EuclideanSpace ℝ (Fin 3))) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (S i).tube ((S i).shift x) ((s i * collarCutoff ‖x.2‖) •
          ((1 : ℝ), deriv (fun t => (S i).family (‖x.2‖, t)) x.1))) ∧
      (∀ q, (∀ i (x : ℝ × ℂ), ‖x.2‖ < 1 / 4 → (S i).tube ((S i).shift x) ≠ q) → b q = 0) ∧
      (∀ i, ∀ p ∈ logDomain, ∃ β : ℝ, β ≠ 0 ∧ b ((S i).logTube p) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (S i).logTube p ((β, 0, 0) : ℝ × ℝ × ℝ)) ∧
      (∀ i, ∀ p ∈ logDomain, ∃ γ : ℝ, 0 < γ ∧ R ((S i).logTube p) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (S i).logTube p ((0, 0, γ) : ℝ × ℝ × ℝ)) ∧
      (∀ i (x : ℝ × ℂ), ‖x.2‖ < 1 / 4 → (R ((S i).tube ((S i).shift x)) :
          (EuclideanSpace ℝ (Fin 3))) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (S i).tube ((S i).shift x)
          (fderiv ℝ (S i).shift x (0, collarCutoff ‖x.2‖ • x.2))) ∧
      (∀ A : Set M, (∀ i t, (S i).tube (t, (S i).curve t) ∉ A) →
        Continuous fun q : A => (⟨q, R q⟩ : TangentBundle (𝓡 3) M)) ∧
      ∀ A : Set M, (∀ i t, (S i).tube (t, (S i).curve t) ∈ A →
        ∃ σ, HasStrictDerivAt (S i).curve σ t ∧
          Tendsto (fun x : ℝ × ℝ => deriv (fun t => (S i).family (x.1, t)) x.2)
            (𝓝[{x | 0 < x.1}] (0, t)) (𝓝 σ)) →
        Continuous fun q : A => (⟨q, b q⟩ : TangentBundle (𝓡 3) M) := by
  classical
  have hσ : ∀ i j p q, ‖p.2‖ < 1 → ‖q.2‖ < 1 → (S i).tube p = (S j).tube q →
      i = j ∧ q.2 = p.2 ∧ ∃ k : ℤ, q.1 = p.1 + k := fun i j p q hp hq h => by
    obtain rfl := hdisj i j p q hp hq h
    exact ⟨rfl, (S i).tube_eq_imp p q hp hq h⟩
  let vb : ι → ℝ × ℂ → ℝ × ℂ := fun i y =>
    (s i * collarCutoff ‖((S i).shift.symm y).2‖) • ((1 : ℝ),
      deriv (fun t => (S i).family (‖((S i).shift.symm y).2‖, t)) ((S i).shift.symm y).1)
  let vR : ι → ℝ × ℂ → ℝ × ℂ := fun i y => fderiv ℝ (S i).shift ((S i).shift.symm y)
    (0, collarCutoff ‖((S i).shift.symm y).2‖ • ((S i).shift.symm y).2)
  have hvb : ∀ i t z, vb i (t + 1, z) = vb i (t, z) := fun i t z => by
    simp only [vb, (S i).symm_shift_add_one (t, z)]
    rw [← deriv_comp_add_const (f := fun t => (S i).family (_, t))]
    simp only [(S i).family_periodic]
  have hvR : ∀ i t z, vR i (t + 1, z) = vR i (t, z) := fun i t z => by
    simp only [vR, (S i).symm_shift_add_one (t, z)]
    set x := (S i).shift.symm (t, z)
    have h : fderiv ℝ (fun y => (S i).shift (y + ((1 : ℝ), 0))) x =
        fderiv ℝ (S i).shift x := by
      rw [show (fun y => (S i).shift (y + ((1 : ℝ), 0))) =
          fun y => (S i).shift y + ((1 : ℝ), 0) from funext fun y => by
        simpa [Prod.add_def] using (S i).shift_add_one y, fderiv_add_const]
    rw [fderiv_comp_add_right] at h
    rw [← h, show x + ((1 : ℝ), 0) = (x.1 + 1, x.2) by simp [Prod.add_def]]
  have hsupp : ∀ i (y : ℝ × ℂ), 3 / 4 < ‖y.2‖ → collarCutoff ‖((S i).shift.symm y).2‖ = 0 :=
    fun i y hy => collarCutoff_of_ge (by
      by_contra! h
      have := (S i).norm_shift_le h.le
      rw [(S i).shift.apply_symm_apply] at this
      linarith)
  have hσd := fun i => (S i).tube_localDiffeomorph
  have hσp := fun i => (S i).tube_periodic
  obtain ⟨b, hb, hb0⟩ := exists_tubeField hσd hσp hσ hvb
  obtain ⟨R, hR, hR0⟩ := exists_tubeField hσd hσp hσ hvR
  have hlt : ∀ i (x : ℝ × ℂ), ‖x.2‖ < 1 / 4 → ‖((S i).shift x).2‖ < 1 := fun i _ h =>
    (S i).norm_shift_lt h
  have hcurve : ∀ i (y : ℝ × ℂ), ((S i).shift.symm y).2 = 0 → y = (y.1, (S i).curve y.1) :=
    fun i y h => by
    have e := (S i).shift.apply_symm_apply y
    rw [shift_apply, h, norm_zero, zero_add, (S i).family_zero] at e
    rw [← e]
  have hsymm : ∀ i (p : ℝ × ℝ × ℝ),
      (S i).shift.symm ((S i).shift (logPolar p)) = logPolar p := fun i p =>
    (S i).shift.symm_apply_apply _
  refine ⟨b, R, fun i x hx => ?_, fun q hq => ?_, fun i p hp => ?_, fun i p hp => ?_,
    fun i x hx => ?_, fun A hA => ?_, fun A hA => ?_⟩
  · rw [hb i _ (hlt i x hx)]
    simp only [vb, (S i).shift.symm_apply_apply]
  · by_cases h : ∃ i y, ‖y.2‖ < 1 ∧ (S i).tube y = q
    · obtain ⟨i, y, hy, rfl⟩ := h
      have h' := hb i y hy
      rw [show vb i y = 0 by
        simp only [vb]
        rw [collarCutoff_of_ge (le_of_not_gt fun h => hq i _ h
          (congrArg _ ((S i).shift.apply_symm_apply y))), mul_zero, zero_smul]] at h'
      exact h'.trans (map_zero _)
    · push Not at h
      exact hb0 q h
  · refine ⟨s i * collarCutoff (Real.exp p.2.2),
      mul_ne_zero (hs i) (collarCutoff_pos hp).ne', ?_⟩
    obtain ⟨L, hL, -⟩ := (S i).hasFDerivAt_shift_logPolar p
    refine (hb i _ (hlt i _ (by rw [norm_logPolar]; exact hp))).trans ?_
    rw [(S i).mfderiv_logTube hL]
    congr 1
    have hne : (logPolar p).2 ≠ 0 := norm_pos_iff.1 (by rw [norm_logPolar]; exact Real.exp_pos _)
    have hline : HasDerivAt (fun t : ℝ => ((t, p.2.1, p.2.2) : ℝ × ℝ × ℝ)) (1, 0, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have h1 := hL.comp_hasDerivAt_of_eq p.1 hline rfl
    have hl : HasDerivAt (fun t : ℝ => ((t, (logPolar p).2) : ℝ × ℂ)) (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 (logPolar p).2)
    have h2 := ((S i).contDiffAt_shift hne).differentiableAt (by simp) |>.hasFDerivAt
      |>.comp_hasDerivAt_of_eq p.1 hl rfl
    simp only [vb, hsymm, norm_logPolar]
    rw [show ((s i * collarCutoff (Real.exp p.2.2), 0, 0) : ℝ × ℝ × ℝ) =
      (s i * collarCutoff (Real.exp p.2.2)) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) by simp, map_smul]
    refine congrArg _ (Eq.trans ?_ ((h2.congr_of_eventuallyEq
      (Eventually.of_forall fun t => rfl)).unique h1))
    rw [(S i).fderiv_shift_apply_one hne, norm_logPolar]
  · refine ⟨collarCutoff (Real.exp p.2.2), collarCutoff_pos hp, ?_⟩
    obtain ⟨L, hL, -⟩ := (S i).hasFDerivAt_shift_logPolar p
    refine (hR i _ (hlt i _ (by rw [norm_logPolar]; exact hp))).trans ?_
    rw [(S i).mfderiv_logTube hL]
    congr 1
    have hne : (logPolar p).2 ≠ 0 := norm_pos_iff.1 (by rw [norm_logPolar]; exact Real.exp_pos _)
    have hline : HasDerivAt (fun r : ℝ => ((p.1, p.2.1, r) : ℝ × ℝ × ℝ)) (0, 0, 1) p.2.2 :=
      HasDerivAt.prodMk (hasDerivAt_const _ p.1)
        (HasDerivAt.prodMk (hasDerivAt_const _ p.2.1) (hasDerivAt_id p.2.2))
    have hz : HasDerivAt (fun r : ℝ => logPolar (p.1, p.2.1, r)) (0, (logPolar p).2) p.2.2 := by
      refine ((hasDerivAt_const _ p.1).prodMk
        (((Real.hasDerivAt_exp p.2.2).ofReal_comp).mul_const
          (Complex.exp (p.2.1 * Complex.I)))).congr_of_eventuallyEq
            (Eventually.of_forall fun r => rfl)
    have h1 := hL.comp_hasDerivAt_of_eq p.2.2 hline rfl
    have h2 := ((S i).contDiffAt_shift hne).differentiableAt (by simp) |>.hasFDerivAt
      |>.comp_hasDerivAt_of_eq p.2.2 hz rfl
    simp only [vR, hsymm, norm_logPolar]
    rw [show ((0, 0, collarCutoff (Real.exp p.2.2)) : ℝ × ℝ × ℝ) =
      collarCutoff (Real.exp p.2.2) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by simp, map_smul,
      show ((0, collarCutoff (Real.exp p.2.2) • (logPolar p).2) : ℝ × ℂ) =
        collarCutoff (Real.exp p.2.2) • ((0 : ℝ), (logPolar p).2) by simp, map_smul]
    exact congrArg _ (h2.unique h1)
  · rw [hR i _ (hlt i x hx)]
    simp only [vR, (S i).shift.symm_apply_apply]
  · refine continuous_tubeField hσd hσp hR hR0 (r := 3 / 4) (by norm_num) (fun i y hy => ?_)
      fun i y _ hyA => ContinuousAt.continuousWithinAt ?_
    · simp only [vR, hsupp i y hy, zero_smul, Prod.mk_zero_zero, map_zero]
    · have hne : ((S i).shift.symm y).2 ≠ 0 := fun h => hA i y.1 ((hcurve i y h) ▸ hyA)
      have hf : ContinuousAt (fderiv ℝ (S i).shift) ((S i).shift.symm y) :=
        ((S i).contDiffAt_shift hne).continuousAt_fderiv (by simp)
      have hc : Continuous (S i).shift.symm := (S i).shift.symm.continuous
      exact (hf.comp hc.continuousAt).clm_apply (continuousAt_const.prodMk
        (((continuous_collarCutoff.comp hc.snd.norm).smul hc.snd).continuousAt))
  · refine continuous_tubeField hσd hσp hb hb0 (r := 3 / 4) (by norm_num) (fun i y hy => ?_)
      fun i y _ hyA => ?_
    · simp only [vb, hsupp i y hy, mul_zero, zero_smul]
    have hc : Continuous (S i).shift.symm := (S i).shift.symm.continuous
    have hfac : Continuous fun y => s i * collarCutoff ‖((S i).shift.symm y).2‖ :=
      continuous_const.mul (continuous_collarCutoff.comp hc.snd.norm)
    refine hfac.continuousWithinAt.smul (continuousWithinAt_const.prodMk ?_)
    set x := (S i).shift.symm y
    by_cases hx : x.2 = 0
    · have hy' := hcurve i y hx
      obtain ⟨σ, hσ', hslope⟩ := hA i y.1 (hy' ▸ hyA)
      have hx1 : x.1 = y.1 := rfl
      change Tendsto _ _ (𝓝 (deriv (fun t => (S i).family (‖x.2‖, t)) x.1))
      simp only [hx, norm_zero, hx1, (S i).family_zero, hσ'.hasDerivAt.deriv]
      let g : ℝ × ℝ → ℂ := fun z => deriv (fun t => (S i).family (z.1, t)) z.2
      let good : Set (ℝ × ℝ) :=
        {z | 0 < z.1} ∪ {z | z.1 = 0 ∧ ∃ σ, HasStrictDerivAt (S i).curve σ z.2}
      have hgood : Tendsto g (𝓝[good] (0, y.1)) (𝓝 σ) := by
        rw [nhdsWithin_union]
        refine hslope.sup ?_
        rw [Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
          ((hasStrictDerivAt_iff_hasStrictFDerivAt.1 hσ').isLittleO.def (half_pos hε))
        refine ⟨δ / 2, half_pos hδ, ?_⟩
        rintro ⟨r, t⟩ ⟨hr, σ', hσ''⟩ hd
        obtain rfl : r = 0 := hr
        have htd : dist t y.1 < δ / 2 := lt_of_le_of_lt (le_max_right _ _) hd
        have hdiff : HasDerivAt (fun u => (S i).curve u - u • σ) (σ' - σ) t := by
          simpa using! hσ''.hasDerivAt.sub ((hasDerivAt_id t).smul_const σ)
        have hle : ‖σ' - σ‖ ≤ ε / 2 := by
          refine hdiff.le_of_lip' (half_pos hε).le ?_
          filter_upwards [Metric.ball_mem_nhds t (half_pos hδ)] with u hu
          have hu' : dist ((u, t) : ℝ × ℝ) (y.1, y.1) < δ := max_lt
            (lt_of_le_of_lt (dist_triangle u t y.1) (by linarith [Metric.mem_ball.1 hu]))
            (by linarith)
          have := hball hu'
          simp only [ContinuousLinearMap.toSpanSingleton_apply] at this
          refine le_trans (le_of_eq (congrArg norm ?_)) this
          rw [sub_smul]
          abel
        change dist (g (0, t)) σ < ε
        simp only [g, (S i).family_zero, hσ''.hasDerivAt.deriv, dist_eq_norm]
        linarith
      refine hgood.comp (f := fun z => (‖((S i).shift.symm z).2‖, ((S i).shift.symm z).1))
        (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · refine (((hc.snd.norm.prodMk hc.fst).tendsto' y _ ?_)).mono_left nhdsWithin_le_nhds
        refine Prod.ext ?_ hx1
        change ‖x.2‖ = 0
        rw [hx, norm_zero]
      · filter_upwards [self_mem_nhdsWithin] with z hz
        by_cases h : ((S i).shift.symm z).2 = 0
        · obtain ⟨σ', hσ'', -⟩ := hA i z.1 (hcurve i z h ▸ hz)
          refine Or.inr ⟨by simp [h], σ', ?_⟩
          exact hσ''
        · exact Or.inl (norm_pos_iff.2 h)
    · have hf : ContinuousAt (fun u => fderiv ℝ (S i).shift u ((1 : ℝ), (0 : ℂ))) x :=
        (((S i).contDiffAt_shift hx).continuousAt_fderiv (by simp)).clm_apply continuousAt_const
      refine ((continuous_snd.continuousAt.comp
        (ContinuousAt.comp (f := (S i).shift.symm) hf hc.continuousAt)).congr
        ?_).continuousWithinAt
      filter_upwards [hc.snd.continuousAt.eventually_ne hx] with z hz
      change (fderiv ℝ (S i).shift ((S i).shift.symm z) ((1 : ℝ), (0 : ℂ))).2 = _
      rw [(S i).fderiv_shift_apply_one hz]

end ShiftedTube

end Canon

end
