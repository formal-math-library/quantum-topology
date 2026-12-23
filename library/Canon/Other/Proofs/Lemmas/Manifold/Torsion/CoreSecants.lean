import Canon.Other.Proofs.Lemmas.Analysis.GraphCone
import Canon.Other.Proofs.Lemmas.Manifold.ClosedSimplex
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.LogTubeLift
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.StiefelFieldContinuous

/-!
# Segments of a triangulation leaving the core of a shifted tube

In the logarithmic coordinates of a shifted tube, the short segments of a smooth triangulation that
leave the graph of its curve towards vertices off it gain height where they stand still in the
other two coordinates.

## Main results

* `Canon.ShiftedTube.exists_segments_rise`.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff RealInnerProductSpace

namespace Canon

namespace ShiftedTube

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]
  [Nonempty M] (S : ShiftedTube M) (T : SmoothTriangulation 3 M)

/-- The points of the graph of the curve. -/
def core : Set M := range fun t => S.tube (t, S.curve t)

omit [IsManifold (𝓡 3) ∞ M] [Nonempty M] [T2Space M] in
theorem isCompact_core : IsCompact (S.core) := by
  have hc : Continuous fun t => S.tube (t, S.curve t) := by
    obtain ⟨K, hK⟩ := S.exists_lipschitz
    exact (continuous_iff_continuousAt.2 fun p =>
      (S.tube_localDiffeomorph p).contMDiffAt.continuousAt).comp
        (continuous_id.prodMk hK.continuous)
  have hp : Function.Periodic (fun t => S.tube (t, S.curve t)) 1 := fun t => by
    show S.tube (t + 1, S.curve (t + 1)) = S.tube (t, S.curve t)
    rw [← S.family_zero (t + 1), S.family_periodic, S.family_zero, S.tube_periodic]
  rw [core, ← hp.image_Icc one_pos 0]
  exact isCompact_Icc.image hc

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] [Nonempty M] in
theorem curve_add_int (t : ℝ) (k : ℤ) : S.curve (t + k) = S.curve t := by
  simpa using (show Function.Periodic S.curve 1 from fun t => by
    rw [← S.family_zero, S.family_periodic, S.family_zero]).int_mul k t

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] [Nonempty M] in
/-- The differential of the tube is periodic. -/
theorem mfderiv_tube_add_int (a : ℝ × ℂ) (k : ℤ) :
    mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) S.tube a =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) S.tube ((a.1 + k, a.2) : ℝ × ℂ) := by
  have htr : HasFDerivAt (fun q : ℝ × ℂ => ((q.1 + k : ℝ), q.2))
      (ContinuousLinearMap.id ℝ (ℝ × ℂ)) a :=
    ((hasFDerivAt_id (𝕜 := ℝ) a).add_const ((k : ℝ), (0 : ℂ))).congr_of_eventuallyEq
      (Eventually.of_forall fun q => by simp [Prod.ext_iff])
  have he : (fun q : ℝ × ℂ => S.tube (q.1 + k, q.2)) = S.tube := funext fun q => by
    simpa using (show Function.Periodic (fun s => S.tube (s, q.2)) 1 from
      fun s => S.tube_periodic s q.2).int_mul k q.1
  have hcomp := ((S.tube_localDiffeomorph (a.1 + k, a.2)).contMDiffAt.mdifferentiableAt
    (by simp)).hasMFDerivAt.comp a htr.hasMFDerivAt
  rw [Function.comp_def, he] at hcomp
  rw [hcomp.mfderiv]
  exact ContinuousLinearMap.comp_id _

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] [Nonempty M] in
/-- A point above another in the direction of its angle has the larger height. -/
theorem snd_lt_of_inner_pos {p p' : ℝ × ℝ × ℝ} {k k' : ℤ} (h1 : p.1 = p'.1) (h2 : p.2.1 = p'.2.1)
    (h : 0 < ⟪Complex.exp (p.2.1 * Complex.I),
      (((S.shift (logPolar p)).1 + k, (S.shift (logPolar p)).2) : ℝ × ℂ).2 -
        (((S.shift (logPolar p')).1 + k', (S.shift (logPolar p')).2) : ℝ × ℂ).2⟫) :
    p'.2.2 < p.2.2 := by
  set u : ℂ := Complex.exp (p.2.1 * Complex.I) with hu_def
  have hu : ‖u‖ = 1 := by simp [u]
  by_contra hle
  have hle' : Real.exp p.2.2 ≤ Real.exp p'.2.2 := Real.exp_le_exp.2 (not_lt.1 hle)
  have hL := S.family_lipschitz _ (Real.exp_pos p.2.2).le _ (Real.exp_pos p'.2.2).le p.1
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle')] at hL
  have hin := real_inner_le_norm u
    (S.family (Real.exp p.2.2, p.1) - S.family (Real.exp p'.2.2, p.1))
  rw [hu, one_mul] at hin
  have hw : (S.shift (logPolar p)).2 - (S.shift (logPolar p')).2 =
      (Real.exp p.2.2 - Real.exp p'.2.2) • u +
        (S.family (Real.exp p.2.2, p.1) - S.family (Real.exp p'.2.2, p.1)) := by
    simp only [shift_apply, norm_logPolar]
    simp only [logPolar, ← h1, ← h2, ← hu_def, Complex.real_smul]
    push_cast
    ring
  rw [hw, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu] at h
  nlinarith

/-- An infinitesimal motion outwards in the direction of the angle increases the height. -/
theorem pos_of_inner_pos {ρ θ x : ℝ} {d : ℂ} (hρ : 0 < ρ) (hd : ‖d‖ ≤ 3 / 4 * ρ * |x|)
    (h : 0 < ⟪Complex.exp (θ * Complex.I),
      (ρ : ℂ) * Complex.exp (θ * Complex.I) * ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) + d⟫) :
    0 < x := by
  set u : ℂ := Complex.exp (θ * Complex.I)
  have hu : ‖u‖ = 1 := by simp [u]
  rw [inner_add_right, show (ρ : ℂ) * u * ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) = (ρ * x) • u by
    simp [Complex.real_smul]; ring, real_inner_smul_right, real_inner_self_eq_norm_sq, hu] at h
  have hin := real_inner_le_norm u d
  rw [hu, one_mul] at hin
  by_contra hle
  rw [not_lt] at hle
  rw [abs_of_nonpos hle] at hd
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hρ.le hle]

/-- The conditions on the lifts of the segment from `κ` to the fraction `l` of the way to `ξ`. -/
def RisesAlong (s : Finset (Fin T.numVertices)) (κ ξ : Fin T.numVertices → ℝ) (l : ℝ) : Prop :=
  (∀ μ ∈ Ico (0 : ℝ) 1, ∀ p ∈ logDomain, ∀ p' ∈ logDomain,
    S.logTube p = T.extend ((1 - l) • κ + l • ξ) →
    S.logTube p' = T.extend ((1 - μ * l) • κ + (μ * l) • ξ) →
    p.1 = p'.1 → p.2.1 = p'.2.1 → p'.2.2 < p.2.2) ∧
  ∀ p ∈ logDomain, ∀ v : ℝ × ℝ × ℝ, S.logTube p = T.extend ((1 - l) • κ + l • ξ) →
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) S.logTube p v =
      mfderivWithin 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 3) T.extend (closedSimplex s)
        ((1 - l) • κ + l • ξ) (ξ - κ) → v.1 = 0 → v.2.1 = 0 → 0 < v.2.2

omit [T2Space M] in
/-- Short segments from the core rise. -/
theorem eventually_segments_rise {s : Finset (Fin T.numVertices)} (hs : s ∈ T.complex.faces)
    (D : Finset (Fin T.numVertices)) {π₀ : Fin T.numVertices → ℝ} (hπ₀ : π₀ ∈ closedSimplex s)
    (hπ₀K : T.extend π₀ ∈ S.core) :
    ∀ᶠ z : (Fin T.numVertices → ℝ) × ℝ in 𝓝 (π₀, 0), 0 < z.2 → z.1 ∈ closedSimplex s →
      T.extend z.1 ∈ S.core → (∀ v ∈ D, z.1 v = 0) → ∀ ξ ∈ closedSimplex s,
      (∀ v ∉ D, ξ v = 0) → S.RisesAlong T s z.1 ξ z.2 := by
  classical
  obtain ⟨t₀, ht₀⟩ := hπ₀K
  simp only at ht₀
  obtain ⟨Φ, hΦ₀, hΦ⟩ := S.tube_localDiffeomorph (t₀, S.curve t₀)
  have hsrc : {q : ℝ × ℂ | ‖q.2‖ < 1 ∧ |q.1 - t₀| < 1 / 4} ∈ 𝓝 (t₀, S.curve t₀) :=
    ((isOpen_lt continuous_snd.norm continuous_const).inter
      (isOpen_lt ((continuous_fst.sub continuous_const).abs) continuous_const)).mem_nhds
      ⟨(S.norm_curve_le t₀).trans_lt (by norm_num), by simp⟩
  -- the segment read in the tube
  let P : (Fin T.numVertices → ℝ) → ℝ × ℂ := fun y => Φ.symm (T.extend y)
  have htgt : T.extend π₀ ∈ Φ.target := by
    rw [← ht₀, hΦ hΦ₀]
    exact Φ.map_source hΦ₀
  have hext : ContMDiffWithinAt 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 3) 1 T.extend (closedSimplex s) π₀ :=
    T.contMDiffOn s hs π₀ hπ₀
  have hPd : ContDiffWithinAt ℝ 1 P (closedSimplex s) π₀ :=
    contMDiffWithinAt_iff_contDiffWithinAt.1
      (((Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds htgt)).of_le
        (by simp)).comp_contMDiffWithinAt π₀ hext)
  obtain ⟨U, hU, -, P', hP', hP'c⟩ :=
    (contDiffWithinAt_succ_iff_hasFDerivWithinAt (n := 0) (by simp)).1 (by simpa using hPd)
  rw [insert_eq_of_mem hπ₀] at hU
  have hP₀ : P π₀ = (t₀, S.curve t₀) := by
    show Φ.symm (T.extend π₀) = _
    rw [← ht₀]
    show Φ.symm (S.tube (t₀, S.curve t₀)) = _
    rw [hΦ hΦ₀]
    exact Φ.left_inv hΦ₀
  have hgood : ∀ᶠ y in 𝓝[closedSimplex s] π₀, y ∈ U ∧ T.extend y ∈ Φ.target ∧
      P y ∈ {q : ℝ × ℂ | ‖q.2‖ < 1 ∧ |q.1 - t₀| < 1 / 4} :=
    (eventually_of_mem hU fun y hy => hy).and
      ((hext.continuousWithinAt.eventually (Φ.open_target.mem_nhds htgt)).and
        (hPd.continuousWithinAt.eventually (by rw [hP₀]; exact hsrc)))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hgood)
  set B := closedSimplex s ∩ Metric.ball π₀ r
  have hconvs : Convex ℝ (closedSimplex s) := fun p hp q hq a b ha hb hab =>
    ⟨convex_stdSimplex ℝ _ hp.1 hq.1 ha hb hab, fun w hw => by simp [hp.2 w hw, hq.2 w hw]⟩
  have hBU : B ⊆ U := fun y hy => (hball hy.2 hy.1).1
  have hσP : ∀ y ∈ B, S.tube (P y) = T.extend y := fun y hy =>
    (hΦ (Φ.map_target (hball hy.2 hy.1).2.1)).trans (Φ.right_inv (hball hy.2 hy.1).2.1)
  have hPB : ∀ y ∈ B, HasFDerivWithinAt P (P' y) B y := fun y hy =>
    (hP' y (hBU hy)).mono hBU
  -- differentials of the tube carry those of the segment to those of the triangulation
  have hdiff : ∀ y ∈ B, ∀ w : Fin T.numVertices → ℝ, ∑ v, w v = 0 → (∀ v ∉ s, w v = 0) →
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) S.tube (P y) (P' y w) =
        mfderivWithin 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 3) T.extend (closedSimplex s) y w := by
    intro y hy w hw hws
    have hn : B ∈ 𝓝[closedSimplex s] y :=
      inter_mem_nhdsWithin _ (Metric.isOpen_ball.mem_nhds hy.2)
    have h1 : HasMFDerivWithinAt 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 3) T.extend B y
        ((mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) S.tube (P y)).comp (P' y)) :=
      (((S.tube_localDiffeomorph (P y)).contMDiffAt.mdifferentiableAt
        (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt y (hPB y hy).hasMFDerivWithinAt
          ).congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun z hz => (hσP z hz).symm)
          (hσP y hy).symm
    have h2 := ((T.contMDiffOn s hs y hy.1).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
    have h1' := (h1.mono_of_mem_nhdsWithin hn).2
    have h2' := h2.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, preimage_id_eq, id_eq, modelWithCornersSelf_coe, range_id,
      inter_univ] at h1' h2'
    exact hasFDerivWithinAt_closedSimplex_unique hy.1 h1' h2' hw hws
  -- a bound below
  obtain ⟨c, hc, hlow⟩ : ∃ c > 0, ∀ w : Fin T.numVertices → ℝ, ∑ v, w v = 0 →
      (∀ v ∉ s, w v = 0) → c * ‖w‖ ≤ ‖P' π₀ w‖ := by
    let W : Submodule ℝ (Fin T.numVertices → ℝ) :=
      { carrier := {w | ∑ v, w v = 0 ∧ ∀ v ∉ s, w v = 0}
        add_mem' := fun {p q} hp hq => ⟨by simp [Finset.sum_add_distrib, hp.1, hq.1],
          fun i hi => by simp [hp.2 i hi, hq.2 i hi]⟩
        zero_mem' := ⟨by simp, fun i _ => rfl⟩
        smul_mem' := fun a p hp => ⟨by simp [← Finset.mul_sum, hp.1],
          fun i hi => by simp [hp.2 i hi]⟩ }
    obtain ⟨K, hK, hA⟩ := ((P' π₀).toLinearMap ∘ₗ W.subtype).exists_antilipschitzWith
      (LinearMap.ker_eq_bot'.2 fun w hw => Subtype.ext (T.injective_mfderivWithin s hs π₀ hπ₀ _
        w.2.1 w.2.2 (by
          rw [← hdiff π₀ ⟨hπ₀, Metric.mem_ball_self hr⟩ _ w.2.1 w.2.2,
            show P' π₀ (w : Fin T.numVertices → ℝ) = 0 from hw]
          exact (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) S.tube (P π₀)).map_zero)))
    refine ⟨(K : ℝ)⁻¹, inv_pos.2 (NNReal.coe_pos.2 hK), fun w hw hws => ?_⟩
    rw [inv_mul_le_iff₀ (NNReal.coe_pos.2 hK)]
    exact hA.le_mul_norm (map_zero _) ⟨w, hw, hws⟩
  obtain ⟨Kf, hKf⟩ := S.exists_lipschitz
  have hN : (0 : ℝ) < T.numVertices + 1 := by positivity
  have hcone := eventually_inner_pos_of_segment_from_graph (hconvs.inter (convex_ball π₀ r))
    hPB (hP'c.continuousWithinAt.mono hBU) hKf (c := c / (T.numVertices + 1)) (R := 1) (L := 3 / 4)
    (by positivity) one_pos (by norm_num) (by norm_num)
  filter_upwards [hcone, prod_mem_nhds (Metric.ball_mem_nhds π₀ (half_pos hr))
    (Metric.ball_mem_nhds (0 : ℝ) (lt_min one_pos (half_pos hr)))] with z hz hzmem hl hκ hκK hκD ξ
    hω hωD
  obtain ⟨hz₁, hz₂⟩ := hzmem
  rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hl.le, lt_min_iff] at hz₂
  set κ := z.1
  set l := z.2
  set η := ξ - κ
  have hη0 : ∑ v, η v = 0 := by simp [η, Finset.sum_sub_distrib, hω.1.2, hκ.1.2]
  have hηs : ∀ v ∉ s, η v = 0 := fun v hv => by simp [η, hω.2 v hv, hκ.2 v hv]
  have hηn : ‖η‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun v => by
    have h₁ : ξ v ≤ 1 := stdSimplex.le_one ⟨ξ, hω.1⟩ v
    have h₂ : κ v ≤ 1 := stdSimplex.le_one ⟨κ, hκ.1⟩ v
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> simp only [η, Pi.sub_apply] <;> linarith [hω.1.1 v, hκ.1.1 v]
  have hηc : c / (T.numVertices + 1) ≤ ‖P' π₀ η‖ := by
    refine le_trans ?_ (hlow η hη0 hηs)
    have hone : (1 : ℝ) ≤ T.numVertices * ‖η‖ := by
      calc (1 : ℝ) = ∑ v ∈ D, η v := by
            simp only [η, Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_eq_zero hκD, sub_zero]
            rw [← hω.1.2]
            exact (Finset.sum_subset (Finset.subset_univ _) fun v _ hv => hωD v hv).symm
        _ ≤ ∑ _v ∈ D, ‖η‖ := Finset.sum_le_sum fun v _ =>
            (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm η v))
        _ ≤ T.numVertices * ‖η‖ := by
            rw [Finset.sum_const, nsmul_eq_mul]
            gcongr
            exact_mod_cast card_finset_fin_le D
    rw [div_le_iff₀ hN]
    nlinarith [norm_nonneg η]
  have hseg : ∀ μ ∈ Icc (0 : ℝ) 1, κ + (μ * l) • η ∈ B := fun μ hμ => by
    refine ⟨?_, ?_⟩
    · rw [show κ + (μ * l) • η = (1 - μ * l) • κ + (μ * l) • ξ by simp only [η]; module]
      exact hconvs hκ hω (by nlinarith [hμ.2, hz₂.1]) (mul_nonneg hμ.1 hl.le) (sub_add_cancel _ _)
    · rw [Metric.mem_ball, dist_eq_norm] at hz₁ ⊢
      rw [add_sub_right_comm]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hμ.1 hl.le)]
      have : μ * l * ‖η‖ ≤ l := mul_le_of_le_one_right (mul_nonneg hμ.1 hl.le) hηn |>.trans
        (mul_le_of_le_one_left hl.le hμ.2)
      linarith [hz₂.2]
  have hy : κ + l • η ∈ B := by simpa using hseg 1 ⟨zero_le_one, le_rfl⟩
  have hκB : κ ∈ B := by simpa using hseg 0 ⟨le_rfl, zero_le_one⟩
  have e : (1 - l) • κ + l • ξ = κ + l • η := by simp only [η]; module
  have e' : ∀ μ, (1 - μ * l) • κ + (μ * l) • ξ = κ + (μ * l) • η := fun μ => by
    simp only [η]; module
  have hfp := S.curve_add_int
  have hgraph : (P κ).2 = S.curve (P κ).1 := by
    obtain ⟨t, ht⟩ := hκK
    obtain ⟨h2, k, hk⟩ := S.tube_eq_imp (P κ) (t, S.curve t) (hball hκB.2 hκB.1).2.2.1
      ((S.norm_curve_le t).trans_lt (by norm_num)) ((hσP κ hκB).trans ht.symm)
    have hk' : t = (P κ).1 + k := hk
    rw [← h2, hk', hfp]
  -- the point of the segment in terms of logarithmic coordinates
  have hlift : ∀ μ ∈ Icc (0 : ℝ) 1, ∀ p ∈ logDomain,
      S.logTube p = T.extend (κ + (μ * l) • η) → ∃ k : ℤ,
        P (κ + (μ * l) • η) = ((S.shift (logPolar p)).1 + k, (S.shift (logPolar p)).2) := by
    intro μ hμ p hp hpe
    obtain ⟨h2, k, hk⟩ := S.tube_eq_imp (S.shift (logPolar p)) (P (κ + (μ * l) • η))
      (S.norm_shift_lt (by rw [norm_logPolar]; exact hp))
      (hball (hseg μ hμ).2 (hseg μ hμ).1).2.2.1 (hpe.trans (hσP _ (hseg μ hμ)).symm)
    exact ⟨k, Prod.ext hk h2⟩
  have hoff : ∀ p : ℝ × ℝ × ℝ, ∀ k : ℤ,
      ‖(S.shift (logPolar p)).2 - S.curve ((S.shift (logPolar p)).1 + k) -
        Real.exp p.2.2 • Complex.exp (p.2.1 * Complex.I)‖ ≤ 3 / 4 * Real.exp p.2.2 := fun p k => by
    rw [hfp]
    exact S.norm_sub_ofPolar_le p
  refine ⟨fun μ hμ p hp p' hp' hpe hpe' h1 h2 => ?_, fun p hp v hpe hv h1 h2 => ?_⟩
  · rw [e] at hpe
    rw [e'] at hpe'
    obtain ⟨k, hk⟩ := hlift 1 ⟨zero_le_one, le_rfl⟩ p hp (by rw [one_mul]; exact hpe)
    obtain ⟨k', hk'⟩ := hlift μ ⟨hμ.1, hμ.2.le⟩ p' hp' hpe'
    rw [one_mul] at hk
    have ha := (hball hy.2 hy.1).2.2.2
    have hb := (hball (hseg μ ⟨hμ.1, hμ.2.le⟩).2 (hseg μ ⟨hμ.1, hμ.2.le⟩).1).2.2.2
    rw [hk] at ha
    rw [hk'] at hb
    simp only [shift_apply, logPolar, h1] at ha hb
    have hkk : k = k' := by
      have : |(k : ℝ) - k'| < 1 := by
        rw [abs_lt]
        constructor <;>
          linarith [(abs_lt.1 ha).1, (abs_lt.1 ha).2, (abs_lt.1 hb).1, (abs_lt.1 hb).2]
      exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by exact_mod_cast this))
    set u : ℂ := Complex.exp (p.2.1 * Complex.I)
    have hpos := (hz η hηn hηc hl hκB hy hgraph u (Real.exp p.2.2) (by simp [u])
      (Real.exp_pos _).le (by rw [hk]; exact hoff p k)).2 μ hμ (by
        rw [hk, hk', hkk]
        simp [shift_apply, logPolar, h1])
    rw [hk, hk'] at hpos
    exact S.snd_lt_of_inner_pos h1 h2 hpos
  · rw [e] at hpe hv
    obtain ⟨k, hk⟩ := hlift 1 ⟨zero_le_one, le_rfl⟩ p hp (by rw [one_mul]; exact hpe)
    rw [one_mul] at hk
    obtain ⟨L, hL, hL1, hL2⟩ := S.hasFDerivAt_shift_logPolar p
    set a := S.shift (logPolar p)
    have hshift : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) S.tube a =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) S.tube (P (κ + l • η)) := by
      rw [hk]
      exact S.mfderiv_tube_add_int a k
    have hchain : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) S.logTube p v =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) S.tube a (L v) :=
      DFunLike.congr_fun (((S.tube_localDiffeomorph a).contMDiffAt.mdifferentiableAt
        (by simp)).hasMFDerivAt.comp p hL.hasMFDerivAt).mfderiv v
    have hLv : P' (κ + l • η) η = L v := by
      refine ((S.tube_localDiffeomorph (P (κ + l • η))).mfderivToContinuousLinearEquiv
        (by simp)).injective ?_
      rw [← ContinuousLinearEquiv.coe_coe, IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe]
      exact ((hdiff _ hy η hη0 hηs).trans hv.symm).trans
        (hchain.trans (DFunLike.congr_fun hshift (L v)))
    set u : ℂ := Complex.exp (p.2.1 * Complex.I)
    have hpos := (hz η hηn hηc hl hκB hy hgraph u (Real.exp p.2.2) (by simp [u])
      (Real.exp_pos _).le (by rw [hk]; exact hoff p k)).1 (by rw [hLv, hL1, h1])
    obtain ⟨d, hd, hLd⟩ := hL2 v h1
    rw [hLv, hLd, h2] at hpos
    exact pos_of_inner_pos (Real.exp_pos _) hd hpos

/-- All short segments from the core rise. -/
theorem exists_segments_rise (D : Finset (Fin T.numVertices)) :
    ∃ l₀ > 0, ∀ s ∈ T.complex.faces, ∀ κ ∈ closedSimplex s, T.extend κ ∈ S.core →
      (∀ v ∈ D, κ v = 0) → ∀ ξ ∈ closedSimplex s, (∀ v ∉ D, ξ v = 0) →
        ∀ l ∈ Ioc 0 l₀, S.RisesAlong T s κ ξ l := by
  classical
  have hface : ∀ s ∈ T.complex.faces, ∃ l₀ > 0, ∀ κ ∈ closedSimplex s, T.extend κ ∈ S.core →
      (∀ v ∈ D, κ v = 0) → ∀ ξ ∈ closedSimplex s, (∀ v ∉ D, ξ v = 0) →
        ∀ l ∈ Ioc 0 l₀, S.RisesAlong T s κ ξ l := by
    intro s hs
    have hA : IsCompact (closedSimplex s ∩ T.extend ⁻¹' S.core) :=
      ((isCompact_stdSimplex ℝ _).of_isClosed_subset (isClosed_closedSimplex s)
        fun y hy => hy.1).of_isClosed_subset
        ((T.contMDiffOn s hs).continuousOn.preimage_isClosed_of_isClosed (isClosed_closedSimplex s)
          S.isCompact_core.isClosed) inter_subset_left
    have h := hA.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun l π => 0 < l → π ∈ closedSimplex s → T.extend π ∈ S.core → (∀ v ∈ D, π v = 0) →
        ∀ ξ ∈ closedSimplex s, (∀ v ∉ D, ξ v = 0) → S.RisesAlong T s π ξ l) fun π hπ => by
      exact (continuous_swap.tendsto ((0 : ℝ), π)).eventually
        (S.eventually_segments_rise T hs D hπ.1 hπ.2)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h
    refine ⟨ε / 2, half_pos hε, fun κ hκ hK hD ξ hω hωD l hl => hball (y := l) ?_ κ ⟨hκ, hK⟩ hl.1
      hκ hK hD ξ hω hωD⟩
    rw [dist_zero_right, Real.norm_of_nonneg hl.1.le]
    linarith [hl.2]
  choose! l hl hrise using hface
  rcases (Finset.univ.filter (· ∈ T.complex.faces)).eq_empty_or_nonempty with h0 | hne
  · exact ⟨1, one_pos, fun s hs => absurd hs fun h => by
      simpa [h0] using Finset.mem_filter.2 ⟨Finset.mem_univ s, h⟩⟩
  · refine ⟨(Finset.univ.filter (· ∈ T.complex.faces)).inf' hne l,
      (Finset.lt_inf'_iff _).2 fun s hs => hl s (Finset.mem_filter.1 hs).2,
      fun s hs κ hκ hK hD ξ hω hωD m hm => hrise s hs κ hκ hK hD ξ hω hωD m
        ⟨hm.1, hm.2.trans (Finset.inf'_le _ (Finset.mem_filter.2 ⟨Finset.mem_univ s, hs⟩))⟩⟩

end ShiftedTube

end Canon

end
