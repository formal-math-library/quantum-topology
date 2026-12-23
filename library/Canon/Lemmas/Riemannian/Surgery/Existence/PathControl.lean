/-
Curvature and length of a path followed backwards along a history.
-/
import Canon.Lemmas.Riemannian.Coordinate.CurvatureSquare
import Canon.Lemmas.Riemannian.HamiltonIvey.Comparison
import Canon.Lemmas.Riemannian.Surgery.Existence.NewPoints
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.Backward
import Canon.Lemmas.Riemannian.Surgery.Existence.Trajectory
import Canon.Lemmas.Riemannian.Surgery.Shi.DistanceTime

/-!
# Curvature control along paths

Let `|∂R/∂t| ≤ C R²` hold where `R ≥ Q` near the earlier positions of a base point, as canonical
neighbourhoods near a controlled point give it, and let a path from the base point have
`R ≤ Q` along it at the present.  For a time of order `1/Q` backwards the whole path is then
unscathed, the scalar curvature along it is at most `2 Q` and its length grows by at most a fixed
factor, so it stays near the base point.  No constant of the history enters.

* `Riemannian.pathELength_le_mul_of_inner_le`: the length of a path for two metrics.
* `Riemannian.pathELength_comp`: isometries between open sets preserve the length of paths.
* `Riemannian.HamiltonIvey.IsPinched.derivSq_zero_le_of_scal_le`: the curvature tensor at a scale.
* `Riemannian.Surgery.History.IsBubblingOff.scalLEBack_of_path`: the control along a path none of
  whose points is made in the time considered.
* `Riemannian.Surgery.exists_scalLEBack_of_path`: the control along the path for `Q ≪ h⁻²`.

Route: where `R ≤ 2 Q` pinching bounds `|Rm|` by a multiple of `Q`, so lengths change at a rate of
order `Q`; in a stage the lengths change continuously, so in steps of small length the rate holds
along the whole path; the new points of a surgery have curvature of order `h⁻²`.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Manifold MeasureTheory

noncomputable section

set_option maxSynthPendingDepth 3

namespace Riemannian

section PathLength

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {g g' : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : N => TangentSpace (𝓡 n) x)}

/-- If `g' ≤ c² g` along a path, its `g'`-length is at most `c` times its `g`-length. -/
theorem pathELength_le_mul_of_inner_le {γ : ℝ → M} {a b c : ℝ} (hc : 0 ≤ c)
    (hle : ∀ p ∈ Icc a b, ∀ v : TangentSpace (𝓡 n) (γ p),
      g'.inner (γ p) v v ≤ c ^ 2 * g.inner (γ p) v v) :
    (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g'.toRiemannianMetric⟩
    pathELength (𝓡 n) γ a b) ≤ ENNReal.ofReal c *
      (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      pathELength (𝓡 n) γ a b) := by
  simp only [pathELength_eq_lintegral_mfderiv_Icc]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Icc fun p hp => ?_
  rw [enorm_tangentSpace_eq g', enorm_tangentSpace_eq g, ← ENNReal.ofReal_mul hc]
  refine ENNReal.ofReal_le_ofReal ((Real.sqrt_le_sqrt (hle p hp _)).trans_eq ?_)
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- An isometry between open sets preserves the length of a path. -/
theorem pathELength_comp {Φ : OpenPartialHomeomorph M N}
    (hΦ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source)
    (hiso : ∀ x ∈ Φ.source, ∀ v w, h.inner (Φ x) (mfderiv (𝓡 n) (𝓡 n) Φ x v)
      (mfderiv (𝓡 n) (𝓡 n) Φ x w) = g.inner x v w)
    {γ : ℝ → M} {a b : ℝ} (hγ : ContMDiffOn 𝓘(ℝ) (𝓡 n) 1 γ (Icc a b))
    (hmem : ∀ p ∈ Icc a b, γ p ∈ Φ.source) :
    (letI : RiemannianBundle (fun x : N => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
    pathELength (𝓡 n) (Φ ∘ γ) a b) =
      (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      pathELength (𝓡 n) γ a b) := by
  rcases le_or_gt b a with hab | hab
  · simp only [pathELength_eq_lintegral_mfderiv_Icc]
    rw [setLIntegral_measure_zero _ _ (by simp [hab]),
      setLIntegral_measure_zero _ _ (by simp [hab])]
  simp only [pathELength_eq_lintegral_mfderivWithin_Icc]
  refine setLIntegral_congr_fun measurableSet_Icc fun p hp => ?_
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc a b) p :=
    (uniqueDiffOn_Icc hab p hp).uniqueMDiffWithinAt
  rw [enorm_tangentSpace_eq h, enorm_tangentSpace_eq g,
    mfderiv_comp_mfderivWithin p
      ((hΦ.contMDiffAt (Φ.open_source.mem_nhds (hmem p hp))).mdifferentiableAt (by simp))
      ((hγ p hp).mdifferentiableWithinAt one_ne_zero) hu]
  congr 2
  exact hiso _ (hmem p hp) _ _

end PathLength

open Coord (Space)

/-- **The curvature tensor at a scale.** A pinched metric with `Q (1 + t) ≥ 1` has
`|Rm| ≤ (36 + 6 e⁴) Q` where `R ≤ 2 Q`. -/
theorem HamiltonIvey.IsPinched.derivSq_zero_le_of_scal_le {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
    {t Q : ℝ} (h : HamiltonIvey.IsPinched g t) (ht : 0 ≤ t) (hQ : 1 ≤ Q * (1 + t)) {x : M}
    (hx : Global.scal g x ≤ 2 * Q) :
    Global.derivSq g 0 x ≤ ((36 + 6 * Real.exp 4) * Q) ^ 2 := by
  have hQ0 : 0 < Q := pos_of_mul_pos_left (one_pos.trans_le hQ) (by linarith)
  have h1 : (1 + t)⁻¹ ≤ Q := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    exact hQ
  have h2 : -(3 * Q) ≤ Global.scal g x := by
    have := (h x).1
    rw [neg_div, div_eq_mul_inv] at this
    linarith [mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 3)]
  have h3 : Real.exp 4 / (1 + t) ≤ Real.exp 4 * Q := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos 4).le
  have h4 : curvatureNorm g x ≤ (36 + 6 * Real.exp 4) * Q := by
    have h5 : |Global.scal g x| ≤ 3 * Q := abs_le.2 ⟨h2, by linarith⟩
    nlinarith [h.curvatureNorm_le ht x]
  rw [Global.curvatureNorm_eq_sqrt_derivSq_zero] at h4
  exact (Real.sqrt_le_left (by positivity)).1 h4

namespace Surgery

universe u

/-- Within a stage the length of a path changes at most by `exp (3 B |t - u|)` where `|Rm| ≤ B`
along it. -/
theorem Stage.pathELength_le_mul {S : Stage.{u}} {γ : ℝ → S.space.carrier} {a B : ℝ} (hB0 : 0 ≤ B)
    (ha : S.start ≤ a)
    (hB : ∀ r ∈ Icc a S.finish, ∀ p ∈ Icc (0 : ℝ) 1,
      Global.derivSq (S.metric r) 0 (γ p) ≤ B ^ 2)
    {t u : ℝ} (ht : t ∈ Icc a S.finish) (hu : u ∈ Icc a S.finish) :
    (letI : RiemannianBundle (fun x : S.space.carrier => TangentSpace (𝓡 3) x) :=
      ⟨(S.metric t).toRiemannianMetric⟩
    pathELength (𝓡 3) γ 0 1) ≤ ENNReal.ofReal (Real.exp (3 * B * |t - u|)) *
      (letI : RiemannianBundle (fun x : S.space.carrier => TangentSpace (𝓡 3) x) :=
        ⟨(S.metric u).toRiemannianMetric⟩
      pathELength (𝓡 3) γ 0 1) := by
  refine pathELength_le_mul_of_inner_le (Real.exp_pos _).le fun p hp v => ?_
  rcases (ht.1.trans ht.2).eq_or_lt with hfin | hfin
  · obtain rfl : t = u := le_antisymm (by linarith [ht.2, hu.1]) (by linarith [hu.2, ht.1])
    simp
  refine (Shi.inner_le_exp_mul (S.flow.mono (Icc_subset_Icc_left ha) ordConnected_Icc
    ⟨a, left_mem_Icc.2 hfin.le, S.finish, right_mem_Icc.2 hfin.le, hfin.ne⟩)
    (fun r hr => hB r hr p hp) hu ht v).trans_eq ?_
  rw [Real.sqrt_sq hB0, ← Real.exp_nat_mul]
  push_cast
  ring_nf

/-- **Along one stage.** If `|∂R/∂t| ≤ C R²` where `R ≥ Q` within `D` of the base point of a path,
at times since which `R ≤ 3 Q` at the base point, and at the end `R` and the length obey the bounds,
they obey them at all times of the stage back to `a`, for a time of order `1/Q`. -/
theorem Stage.path_control {P : SurgeryParams} {S : Stage.{u}} (hS : S.IsValid P)
    {C Q a b L D : ℝ} (hC : 0 ≤ C) (hQ : 0 < Q) (hQt : 1 ≤ Q * (1 + a))
    (ha : a ∈ Icc S.start S.finish) (hb : S.finish ≤ b) (hsmall : C * Q * (b - a) ≤ 1 / 2)
    (hL : 0 < L) (hD : Real.exp ((108 + 18 * Real.exp 4) * Q * (b - a)) * L < D)
    {γ : ℝ → S.space.carrier} (hγ : ContMDiffOn 𝓘(ℝ) (𝓡 3) 1 γ (Icc 0 1))
    (hrate : ∀ u ∈ Ioo a S.finish,
      (∀ r ∈ Icc u S.finish, Global.scal (S.metric r) (γ 0) ≤ 3 * Q) →
      ∀ y ∈ ball (S.metric u) (γ 0) D,
      Q ≤ Global.scal (S.metric u) y →
      |Global.lap (S.metric u) (Global.scal (S.metric u)) y +
        2 * Global.ricNormSq (S.metric u) y| ≤ C * Global.scal (S.metric u) y ^ 2)
    (hR : ∀ p ∈ Icc (0 : ℝ) 1,
      Global.scal (S.metric S.finish) (γ p) ≤ Q / (1 - C * Q * (b - S.finish)))
    (hlen : (letI : RiemannianBundle (fun x : S.space.carrier => TangentSpace (𝓡 3) x) :=
        ⟨(S.metric S.finish).toRiemannianMetric⟩
            pathELength (𝓡 3) γ 0 1) ≤
        ENNReal.ofReal (Real.exp ((108 + 18 * Real.exp 4) * Q * (b - S.finish)) * L)) :
    ∀ t ∈ Icc a S.finish,
      (∀ p ∈ Icc (0 : ℝ) 1, Global.scal (S.metric t) (γ p) ≤ Q / (1 - C * Q * (b - t))) ∧
      (letI : RiemannianBundle (fun x : S.space.carrier => TangentSpace (𝓡 3) x) :=
          ⟨(S.metric t).toRiemannianMetric⟩
      pathELength (𝓡 3) γ 0 1) ≤
          ENNReal.ofReal (Real.exp ((108 + 18 * Real.exp 4) * Q * (b - t)) * L) := by
  set k := (108 + 18 * Real.exp 4) * Q with hk
  have hk0 : 0 < k := by positivity
  set ℓ : ℝ → ENNReal := fun t =>
    letI : RiemannianBundle (fun x : S.space.carrier => TangentSpace (𝓡 3) x) :=
      ⟨(S.metric t).toRiemannianMetric⟩
    pathELength (𝓡 3) γ 0 1
  have ha0 : 0 ≤ a := hS.start_nonneg.trans ha.1
  have hgood : ∀ t ∈ Icc a S.finish, (∀ u ∈ Ioo t S.finish,
      ℓ u < ENNReal.ofReal D ∧ Global.scal (S.metric u) (γ 0) ≤ 3 * Q) →
      (∀ p ∈ Icc (0 : ℝ) 1, Global.scal (S.metric t) (γ p) ≤ Q / (1 - C * Q * (b - t))) ∧
        ℓ t ≤ ENNReal.ofReal (Real.exp (k * (b - t)) * L) := by
    intro t ht hshort
    have hbound : ∀ r ∈ Icc t S.finish, ∀ p ∈ Icc (0 : ℝ) 1,
        Global.scal (S.metric r) (γ p) ≤ Q / (1 - C * Q * (b - r)) := fun r hr p hp =>
      scal_le_div_of_rate hC hQ hb ⟨(ha.1.trans ht.1).trans hr.1, hr.2⟩
        (le_trans (mul_le_mul_of_nonneg_left (by linarith [ht.1, hr.1]) (mul_nonneg hC hQ.le))
          hsmall)
        (fun u hu hQu => by
          refine hrate u ⟨(ht.1.trans hr.1).trans_lt hu.1, hu.2⟩ (fun w hw => ?_) (γ p) ?_ hQu
          · rcases hw.2.lt_or_eq with hlt | rfl
            · exact (hshort w ⟨(hr.1.trans_lt hu.1).trans_le hw.1, hlt⟩).2
            · linarith [(hR 0 (left_mem_Icc.2 zero_le_one)).trans (div_one_sub_le_two_mul hQ
                ((mul_le_mul_of_nonneg_left (by linarith [ha.2]) (mul_nonneg hC hQ.le)).trans
                  hsmall))]
          let _ : RiemannianBundle (fun x : S.space.carrier => TangentSpace (𝓡 3) x) :=
            ⟨(S.metric u).toRiemannianMetric⟩
          exact (riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc_right hp.2)) rfl rfl
            hp.1).trans_lt ((pathELength_mono le_rfl hp.2).trans_lt
              (hshort u ⟨hr.1.trans_lt hu.1, hu.2⟩).1))
        (hR p hp)
    refine ⟨hbound t ⟨le_rfl, ht.2⟩, ?_⟩
    have htwo : ∀ r ∈ Icc t S.finish, ∀ p ∈ Icc (0 : ℝ) 1,
        Global.derivSq (S.metric r) 0 (γ p) ≤ ((36 + 6 * Real.exp 4) * Q) ^ 2 := fun r hr p hp =>
      (hS.pinched r ⟨(ha.1.trans ht.1).trans hr.1, hr.2⟩).derivSq_zero_le_of_scal_le
        (by linarith [ha0, ht.1, hr.1])
        (hQt.trans (mul_le_mul_of_nonneg_left (by linarith [ht.1, hr.1]) hQ.le))
        ((hbound r hr p hp).trans (div_one_sub_le_two_mul hQ (le_trans
          (mul_le_mul_of_nonneg_left (by linarith [ht.1, hr.1]) (mul_nonneg hC hQ.le)) hsmall)))
    refine (Stage.pathELength_le_mul (by positivity) (ha.1.trans ht.1) htwo
      ⟨le_rfl, ht.2⟩ ⟨ht.2, le_rfl⟩).trans ?_
    refine (mul_le_mul' le_rfl hlen).trans_eq ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add,
      abs_of_nonpos (by linarith [ht.2]), hk]
    congr 3
    ring
  set E := Real.exp (k * (b - a)) * L with hE
  have hmax : ∀ t, a ≤ t → ENNReal.ofReal (Real.exp (k * (b - t)) * L) ≤ ENNReal.ofReal E :=
    fun t ht => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hk0.le)) hL.le)
  set B := 12 * (|P.Θ| + 3) + 6 * Real.exp 4 with hBdef
  have hB0 : 0 < B := by positivity
  have hcrude : ∀ r ∈ Icc a S.finish, ∀ p ∈ Icc (0 : ℝ) 1,
      Global.derivSq (S.metric r) 0 (γ p) ≤ B ^ 2 := fun r hr p _ => by
    have h1 := (hS.pinched r ⟨ha.1.trans hr.1, hr.2⟩).curvatureNorm_le_of_scal_le
      (ha0.trans hr.1) (hS.scal_le r ⟨ha.1.trans hr.1, hr.2⟩) (γ p)
    rw [Global.curvatureNorm_eq_sqrt_derivSq_zero] at h1
    exact (Real.sqrt_le_left hB0.le).1 h1
  have hE0 : 0 < E := by positivity
  have hlog : 0 < Real.log (D / E) := Real.log_pos (by rw [one_lt_div hE0]; exact hD)
  have hcont : ContinuousOn (fun r => Global.scal (S.metric r) (γ 0)) (Icc a S.finish) :=
    S.flow.continuousOn_scal.comp (f := fun r => (r, γ 0))
      (continuousOn_id.prodMk continuousOn_const) fun r hr => ⟨⟨ha.1.trans hr.1, hr.2⟩, mem_univ _⟩
  obtain ⟨η, hη, hclose⟩ := Metric.uniformContinuousOn_iff_le.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hcont) Q hQ
  set δ := min (Real.log (D / E) / (6 * B)) η with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) hη
  have hstep : Real.exp (3 * B * δ) * E < D := by
    rw [← lt_div_iff₀ hE0, ← Real.exp_log (div_pos (lt_trans hE0 hD) hE0), Real.exp_lt_exp]
    calc 3 * B * δ ≤ 3 * B * (Real.log (D / E) / (6 * B)) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ < Real.log (D / E) := by field_simp; linarith
  have hall : ∀ m : ℕ, ∀ t ∈ Icc a S.finish, S.finish - t ≤ m * δ →
      ℓ t < ENNReal.ofReal D ∧ Global.scal (S.metric t) (γ 0) ≤ 3 * Q := by
    intro m
    induction m with
    | zero =>
      intro t ht h
      obtain rfl : t = S.finish := le_antisymm ht.2 (by simpa using h)
      exact ⟨(hlen.trans (hmax _ ha.2)).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff (hE0.trans hD)).2 hD),
        by linarith [(hR 0 (left_mem_Icc.2 zero_le_one)).trans (div_one_sub_le_two_mul hQ
          ((mul_le_mul_of_nonneg_left (by linarith [ha.2]) (mul_nonneg hC hQ.le)).trans hsmall))]⟩
    | succ m ih =>
      intro t ht h
      set w := min S.finish (t + δ)
      have hw : w ∈ Icc a S.finish :=
        ⟨le_min ha.2 (by linarith [ht.1]), min_le_left _ _⟩
      have hwm : S.finish - w ≤ m * δ := by
        rcases min_cases S.finish (t + δ) with ⟨h1, -⟩ | ⟨h1, -⟩
        · simp only [w, h1, sub_self]
          positivity
        · simp only [w, h1]
          push_cast at h
          linarith
      obtain ⟨hRw, hlw⟩ := hgood w hw fun u hu =>
        ih u ⟨hw.1.trans hu.1.le, hu.2.le⟩ (by linarith [hu.1])
      have hdist : |t - w| ≤ δ := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (le_min ht.2 (by linarith)))]
        linarith [min_le_right S.finish (t + δ)]
      refine ⟨?_, ?_⟩
      swap
      · have h1 := (le_abs_self _).trans (hclose t ht w hw (hdist.trans (min_le_right _ _)))
        linarith [(hRw 0 (left_mem_Icc.2 zero_le_one)).trans (div_one_sub_le_two_mul hQ
          ((mul_le_mul_of_nonneg_left (by linarith [hw.1]) (mul_nonneg hC hQ.le)).trans hsmall))]
      refine ((Stage.pathELength_le_mul hB0.le ha.1 hcrude ht hw).trans
        (mul_le_mul' le_rfl (hlw.trans (hmax w hw.1)))).trans_lt ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine (ENNReal.ofReal_lt_ofReal_iff (hE0.trans hD)).2 (lt_of_le_of_lt ?_ hstep)
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hE0.le
      exact mul_le_mul_of_nonneg_left hdist (by positivity)
  intro t ht
  obtain ⟨m, hm⟩ := exists_nat_ge ((S.finish - a) / δ)
  rw [div_le_iff₀ hδ0] at hm
  exact hgood t ht fun u hu => hall m u ⟨ht.1.trans hu.1.le, hu.2.le⟩ (by linarith [ht.1, hu.1])

/-- **Backwards along a path of old points.** Let `|∂R/∂t| ≤ C R²` hold where `R ≥ Q` within `2 L`
of the base point of a path at the times after `s` since which `R ≤ 3 Q` along it, starts of stages
left out, and the time back to `s` be of order `1/Q`.  A
path of length less than `L` with `R ≤ Q` along it now is then unscathed back to `s`, with
`R ≤ 2 Q` along it, if none of its points was made at a time after `s` with this bound since. -/
theorem History.IsBubblingOff.scalLEBack_of_path {P : SurgeryParams} {C Q s L : ℝ} (hC : 0 ≤ C)
    (hQ : 0 < Q) (hs : 0 ≤ s) (hQt : 1 ≤ Q * (1 + s)) {S : Stage.{u}} {H : History S}
    (hbub : H.IsBubblingOff P) (hsf : s ≤ S.finish)
    (hsmall : (C + (216 + 36 * Real.exp 4)) * Q * (S.finish - s) ≤ 1 / 2)
    {γ : ℝ → S.space.carrier} (hγ : ContMDiffOn 𝓘(ℝ) (𝓡 3) 1 γ (Icc 0 1))
    (hlen : (letI : RiemannianBundle (fun x : S.space.carrier => TangentSpace (𝓡 3) x) :=
        ⟨(S.metric S.finish).toRiemannianMetric⟩
      pathELength (𝓡 3) γ 0 1) < ENNReal.ofReal L)
    (hR : ∀ p ∈ Icc (0 : ℝ) 1, Global.scal (S.metric S.finish) (γ p) ≤ Q)
    (hrate : ∀ u ∈ Ioo s S.finish, H.ScalLEBack u (fun _ => 3 * Q) (γ 0) →
      H.valueBack (fun S u z => S.start < u → ∀ y ∈ ball (S.metric u) z (2 * L),
        Q ≤ Global.scal (S.metric u) y →
        |Global.lap (S.metric u) (Global.scal (S.metric u)) y +
          2 * Global.ricNormSq (S.metric u) y| ≤ C * Global.scal (S.metric u) y ^ 2) u (γ 0))
    (hnew : ∀ p ∈ Icc (0 : ℝ) 1, ∀ u ∈ Ioc s S.finish,
      H.ScalLEBack u (fun _ => 2 * Q) (γ p) → ¬ H.IsNewAt u (γ p)) :
    ∀ p ∈ Icc (0 : ℝ) 1, H.ScalLEBack s (fun _ => 2 * Q) (γ p) := by
  set b := S.finish with hb
  set k := (108 + 18 * Real.exp 4) * Q with hk
  have hL : 0 < L := ENNReal.ofReal_pos.1 (lt_of_le_of_lt zero_le hlen)
  have hk0 : 0 < k := by positivity
  have hsplit : C * Q * (b - s) + 2 * (k * (b - s)) ≤ 1 / 2 := by
    rw [hk]
    linarith
  have hCs : C * Q * (b - s) ≤ 1 / 2 := by nlinarith
  have hks : k * (b - s) ≤ 1 / 4 := by
    have : 0 ≤ C * Q * (b - s) := mul_nonneg (mul_nonneg hC hQ.le) (sub_nonneg.2 hsf)
    linarith
  have hexp : Real.exp (k * (b - s)) * L < 2 * L := by
    refine mul_lt_mul_of_pos_right ?_ hL
    refine (Real.exp_le_exp.2 hks).trans_lt ?_
    rw [← Real.lt_log_iff_exp_lt two_pos]
    linarith [Real.log_two_gt_d9]
  suffices key : ∀ {S : Stage.{u}} {H : History S}, H.IsBubblingOff P → s ≤ S.finish →
      S.finish ≤ b → ∀ {γ : ℝ → S.space.carrier}, ContMDiffOn 𝓘(ℝ) (𝓡 3) 1 γ (Icc 0 1) →
      (letI : RiemannianBundle (fun x : S.space.carrier => TangentSpace (𝓡 3) x) :=
          ⟨(S.metric S.finish).toRiemannianMetric⟩
      pathELength (𝓡 3) γ 0 1) ≤ ENNReal.ofReal (Real.exp (k * (b - S.finish)) * L) →
      (∀ p ∈ Icc (0 : ℝ) 1,
        Global.scal (S.metric S.finish) (γ p) ≤ Q / (1 - C * Q * (b - S.finish))) →
      (∀ u ∈ Ioo s S.finish, H.ScalLEBack u (fun _ => 3 * Q) (γ 0) →
        H.valueBack (fun S u z => S.start < u → ∀ y ∈ ball (S.metric u) z (2 * L),
          Q ≤ Global.scal (S.metric u) y →
          |Global.lap (S.metric u) (Global.scal (S.metric u)) y +
            2 * Global.ricNormSq (S.metric u) y| ≤ C * Global.scal (S.metric u) y ^ 2) u (γ 0)) →
      (∀ p ∈ Icc (0 : ℝ) 1, ∀ u ∈ Ioc s S.finish,
        H.ScalLEBack u (fun _ => 2 * Q) (γ p) → ¬ H.IsNewAt u (γ p)) →
      ∀ p ∈ Icc (0 : ℝ) 1, H.ScalLEBack s (fun t => Q / (1 - C * Q * (b - t))) (γ p) by
    intro p hp
    refine History.ScalLEBack.mono (fun t ht => ?_) (key hbub hsf le_rfl hγ ?_ ?_ hrate hnew p hp)
    · exact div_one_sub_le_two_mul hQ ((mul_le_mul_of_nonneg_left (by linarith)
        (mul_nonneg hC hQ.le)).trans hCs)
    · simpa [hb] using hlen.le
    · simpa [hb] using hR
  intro S H
  induction H with
  | start S =>
    intro hbub hsf hfb γ hγ hlen hR hrate hnew p hp
    have hstart : S.start ≤ s := by rw [hbub.1]; exact hs
    refine ⟨hstart, fun t ht => ((Stage.path_control hbub.2.1 hC hQ hQt ⟨hstart, hsf⟩ hfb hCs
      hL hexp hγ (fun u hu hbase => hrate u hu ⟨(hstart.trans hu.1.le), hbase⟩
        (hstart.trans_lt hu.1)) hR hlen) t ht).1 p hp⟩
  | @surgery A H S old ih =>
    intro hbub hsf hfb γ hγ hlen hR hrate hnew p hp
    have hmax : max s S.start ∈ Icc S.start S.finish :=
      ⟨le_max_right _ _, max_le hsf S.start_lt_finish.le⟩
    have hCm : C * Q * (b - max s S.start) ≤ 1 / 2 := (mul_le_mul_of_nonneg_left
      (by linarith [le_max_left s S.start]) (mul_nonneg hC hQ.le)).trans hCs
    have hctrl := Stage.path_control hbub.2.2 hC hQ
      (hQt.trans (mul_le_mul_of_nonneg_left (by linarith [le_max_left s S.start]) hQ.le))
      hmax hfb hCm hL (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_left (by linarith [le_max_left s S.start]) hk0.le)) hL.le) hexp)
      hγ (fun u hu hbase y hy hQy => by
        have hSu : S.start < u := (le_max_right _ _).trans_lt hu.1
        have h := hrate u ⟨(le_max_left _ _).trans_lt hu.1, hu.2⟩
          ⟨by simpa [max_eq_left hSu.le] using hbase, .inl hSu.le⟩
        rw [History.valueBack_of_start_le _ hSu.le] at h
        exact h hSu y hy hQy) hR hlen
    refine ⟨fun t ht => (hctrl t ht).1 p hp, or_iff_not_imp_left.2 fun hlt => ?_⟩
    push Not at hlt
    have htime := hbub.2.1.time_eq
    obtain ⟨hRs, hls⟩ := hctrl S.start ⟨(max_eq_right hlt.le).le, S.start_lt_finish.le⟩
    have hlast : ∀ q ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc S.start S.finish,
        Global.scal (S.metric t) (γ q) ≤ 2 * Q := fun q hq t ht =>
      ((hctrl t ⟨(max_eq_right hlt.le).le.trans ht.1, ht.2⟩).1 q hq).trans
        (div_one_sub_le_two_mul hQ ((mul_le_mul_of_nonneg_left (by linarith [ht.1])
          (mul_nonneg hC hQ.le)).trans hCs))
    have hsrc : ∀ q ∈ Icc (0 : ℝ) 1, γ q ∈ old.source := fun q hq => by_contra fun hout =>
      hnew q hq S.start ⟨hlt, S.start_lt_finish.le⟩
        ⟨by simpa using hlast q hq, .inl le_rfl⟩ (.inl ⟨rfl, hout⟩)
    refine ⟨hsrc p hp, ih hbub.1 (htime ▸ hlt.le) (htime ▸ S.start_lt_finish.le.trans hfb)
      (γ := old ∘ γ) ((hbub.2.1.contMDiffOn_old.of_le (by simp)).comp hγ hsrc) ?_ ?_ ?_ ?_ p hp⟩
    · rw [pathELength_comp hbub.2.1.contMDiffOn_old hbub.2.1.isometry hγ hsrc, ← htime]
      exact hls
    · intro q hq
      rw [Function.comp_apply, ← Global.scal_comp_eq hbub.2.1.contMDiffOn_old hbub.2.1.isometry
        (hsrc q hq), ← htime]
      exact hRs q hq
    · intro u hu hback
      have hu' : u < S.start := htime ▸ hu.2
      have h := hrate u ⟨hu.1, hu'.trans S.start_lt_finish⟩
        ⟨fun t ht => (hlast 0 (left_mem_Icc.2 zero_le_one) t
          ⟨(le_max_right u S.start).trans ht.1, ht.2⟩).trans (by linarith),
          .inr ⟨hsrc 0 (left_mem_Icc.2 zero_le_one), hback⟩⟩
      simp only [History.valueBack, if_neg hu'.not_ge] at h
      exact h
    · intro q hq u hu hback hisnew
      have huA : u ≤ S.start := htime ▸ hu.2
      have hus : u < S.start :=
        (hisnew.le_start.trans_lt A.start_lt_finish).trans_eq htime.symm
      exact hnew q hq u ⟨hu.1, huA.trans S.start_lt_finish.le⟩
        ⟨by simpa [max_eq_right huA] using hlast q hq, .inr ⟨hsrc q hq, hback⟩⟩
        (.inr ⟨hus, hsrc q hq, hisnew⟩)

/-- A consequence of a quantity has a value along trajectories with it. -/
private theorem History.valueBack_imp {f f' : ∀ S : Stage.{u}, ℝ → S.space.carrier → Prop}
    (hff : ∀ S t x, f S t x → f' S t x) :
    ∀ {S : Stage.{u}} {H : History S} {t : ℝ} {x : S.space.carrier},
      H.valueBack f t x → H.valueBack f' t x
  | _, .start _, _, _, h => hff _ _ _ h
  | _, .surgery H B old, t, x, h => by
    simp only [History.valueBack] at h ⊢
    split_ifs at h ⊢
    · exact hff _ _ _ h
    · exact History.valueBack_imp hff h

/-- Points made by a surgery of small quality do not have curvature below a small multiple of
`h⁻²`. -/
theorem History.exists_not_isNewAt_of_scalLEBack :
    ∃ δ₀ > 0, ∃ c > 0, ∀ {P : SurgeryParams}, 0 < P.δ → P.δ ≤ δ₀ →
      ∀ {S : Stage.{u}} {H : History S}, H.IsBubblingOff P → ∀ {Q : ℝ}, 0 < Q →
        Q < c * (P.h ^ 2)⁻¹ → ∀ {u : ℝ} {x : S.space.carrier},
          H.ScalLEBack u (fun _ => Q) x → ¬ H.IsNewAt u x := by
  obtain ⟨δ₀, hδ₀, c, hc, hsource⟩ := exists_mem_source_of_scal_le.{u}
  refine ⟨δ₀, hδ₀, c, hc, fun {P} hδ hδle {S H} hbub {Q} hQ hQh {u x} hback hnew => ?_⟩
  induction H with
  | start S => exact hnew
  | @surgery A H B old ih =>
    rcases hnew with ⟨rfl, hx⟩ | ⟨hlt, hx, hnew⟩
    · exact hx (hsource hδ hδle hbub.2.1 hQ hQh x
        (hback.1 _ ⟨(max_self B.start).le, B.start_lt_finish.le⟩))
    · exact ih hbub.1 (hback.2.resolve_left hlt.not_ge).2 hnew

/-- **Backwards along a path.** For surgeries of small quality, let `|∂R/∂t| ≤ C R²` hold where
`R ≥ Q` within `2 L` of the base point of a path at the times after `s`, where `Q` is less than a
small multiple of `h⁻²` and the time back to `s` is of order `1/Q`.  A path of length less than `L`
with `R ≤ Q` along it now is then unscathed back to `s`, with `R ≤ 2 Q` along it. -/
theorem exists_scalLEBack_of_path :
    ∃ δ₀ > 0, ∃ c > 0, ∀ {P : SurgeryParams}, 0 < P.δ → P.δ ≤ δ₀ →
      ∀ {C Q s L : ℝ}, 0 ≤ C → 0 < Q → Q < c * (P.h ^ 2)⁻¹ → 0 ≤ s → 1 ≤ Q * (1 + s) →
      ∀ {S : Stage.{u}} {H : History S}, H.IsBubblingOff P → s ≤ S.finish →
        (C + (216 + 36 * Real.exp 4)) * Q * (S.finish - s) ≤ 1 / 2 →
      ∀ {γ : ℝ → S.space.carrier}, ContMDiffOn 𝓘(ℝ) (𝓡 3) 1 γ (Icc 0 1) →
        (letI : RiemannianBundle (fun x : S.space.carrier => TangentSpace (𝓡 3) x) :=
            ⟨(S.metric S.finish).toRiemannianMetric⟩
        pathELength (𝓡 3) γ 0 1) < ENNReal.ofReal L →
        (∀ p ∈ Icc (0 : ℝ) 1, Global.scal (S.metric S.finish) (γ p) ≤ Q) →
        (∀ u ∈ Ioo s S.finish, H.valueBack (fun S u z => ∀ y ∈ ball (S.metric u) z (2 * L),
          Q ≤ Global.scal (S.metric u) y →
          |Global.lap (S.metric u) (Global.scal (S.metric u)) y +
            2 * Global.ricNormSq (S.metric u) y| ≤ C * Global.scal (S.metric u) y ^ 2) u (γ 0)) →
        ∀ p ∈ Icc (0 : ℝ) 1, H.ScalLEBack s (fun _ => 2 * Q) (γ p) := by
  obtain ⟨δ₀, hδ₀, c, hc, hold⟩ := History.exists_not_isNewAt_of_scalLEBack.{u}
  refine ⟨δ₀, hδ₀, c / 2, by positivity,
    fun {P} hδ hδle {C Q s L} hC hQ hQh hs hQt {S H} hbub hsf hsmall {γ} hγ hlen hR hrate => ?_⟩
  exact hbub.scalLEBack_of_path hC hQ hs hQt hsf hsmall hγ hlen hR
    (fun u hu _ => by
      refine History.valueBack_imp ?_ (hrate u hu)
      exact fun _ _ _ h _ => h) fun p _ u _ hback =>
    hold hδ hδle hbub (by linarith : 0 < 2 * Q) (by linarith) hback

end Surgery

end Riemannian
