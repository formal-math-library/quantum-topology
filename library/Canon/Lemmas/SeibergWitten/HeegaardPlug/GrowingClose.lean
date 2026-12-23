/-
The complexes along growing paths of exact fields.
-/
import Canon.Lemmas.MonopoleFloer.Levels.CloseTimes
import Canon.Lemmas.MonopoleFloer.Levels.LogFamilies
import Canon.Lemmas.MonopoleFloer.Levels.Values
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GrowingSlopes

/-!
# Complexes along growing paths

Along a growing path of exact fields the levels of the complexes of monopole Floer theory grow at a
bounded rate.  So those at the ends of the path are close, up to factors for the levels.

## Main result

* `SeibergWitten.HeegaardPlug.IsGrowing.areLogClose`
-/

open scoped ContDiff Manifold Topology
open Filter Manifold MeasureTheory MonopoleFloer MonopoleFloer.LevelComplex Set
open FarTopology.InstantonClosed (symmOps)
open FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface

noncomputable section

namespace MonopoleFloer.LevelComplex

variable {N : ℕ} {R : Type*} [CommRing R] {K K' : LevelComplex N R} {S : Set ℤ}

/-- Closeness depends only on the levels in the degrees of `S`. -/
private theorem IsClose.withLevel_congr {f f' g g' : ℝ → ℝ} {c η : ℝ}
    (h : IsClose S c η (K.withLevel f) (K'.withLevel f'))
    (hK : ∀ k ∈ S, ∀ x, K.degree x = k → f (K.level x k) = g (K.level x k))
    (hK' : ∀ k ∈ S, ∀ x, K'.degree x = k → f' (K'.level x k) = g' (K'.level x k)) :
    IsClose S c η (K.withLevel g) (K'.withLevel g') := by
  have h1 {K : LevelComplex N R} {f g : ℝ → ℝ} {k : ℤ}
      (h : ∀ x, K.degree x = k → f (K.level x k) = g (K.level x k)) (a : ℝ) :
      (K.withLevel f).chainsBelow k a = (K.withLevel g).chainsBelow k a :=
    congrArg (Finsupp.supported R R) (Set.ext fun x => and_congr_right fun hx =>
      iff_of_eq (congrArg (· ≤ a) (h x hx)))
  obtain ⟨F, G, H, H', hF, hG, hH, hH'⟩ := h
  refine ⟨F, G, H, H',
    ⟨hF.mem_chains, hF.map_differential, hF.map_action, fun {k} hk a ha x hx => ?_⟩,
    ⟨hG.mem_chains, hG.map_differential, hG.map_action, fun {k} hk a ha x hx => ?_⟩,
    ⟨hH.mem_chains, hH.sub_eq, fun {k} hk hk' a ha x hx => ?_⟩,
    ⟨hH'.mem_chains, hH'.sub_eq, fun {k} hk hk' a ha x hx => ?_⟩⟩
  · rw [← h1 (hK k hk)] at hx
    exact h1 (hK' k hk) _ ▸ hF.mem_chainsBelow hk ha hx
  · rw [← h1 (hK' k hk)] at hx
    exact h1 (hK k hk) _ ▸ hG.mem_chainsBelow hk ha hx
  · rw [← h1 (hK k hk)] at hx
    exact h1 (hK _ hk') _ ▸ hH.mem_chainsBelow hk hk' ha hx
  · rw [← h1 (hK' k hk)] at hx
    exact h1 (hK' _ hk') _ ▸ hH'.mem_chainsBelow hk hk' ha hx

end MonopoleFloer.LevelComplex

/-- Complexes with other levels, which are affine functions of the old ones. -/
private theorem FurtherProofs.MonopoleKnot.SliceDatum.withLevel_mem_complexes {D : SliceDatum}
    {κ c δ : ℝ} {m : ℤ} {N : ℕ} {R : Type*} [CommRing R] {K : LevelComplex N R}
    (hK : K ∈ D.complexes κ c m N R δ) (u v : ℝ) :
    K.withLevel (fun l => u * l + v) ∈ D.complexes (u * κ) (u * c + v) m N R δ := by
  obtain ⟨q, hq, hn, ha, hr, d, z, σ, i, hi⟩ := hK
  refine ⟨q, hq, hn, ha, hr, d, z, σ, i, hi.differential_apply, hi.action_apply, hi.degree_eq,
    fun hx hk l => ?_⟩
  refine (congrArg (fun l => u * l + v) (hi.level_eq hx hk l)).trans ?_
  ring

namespace SeibergWitten.HeegaardPlug

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  {F : ℝ → ExactField o} {m : ℝ → ℝ}

omit [T2Space M] in
/-- The periods grow along a growing path. -/
theorem IsGrowing.rate_nonneg [Nonempty M] (hF : IsGrowing F m) (t : ℝ) : 0 ≤ m t := by
  borelize M
  have := isOpenPosMeasure_frameVolume (F 0).isFrame
  obtain ⟨x, hx⟩ := hF.hasMildZeros.ae_ne_zero.exists
  have h1 := hF.deriv_mem_Icc t x
  exact nonneg_of_mul_nonneg_left (h1.1.trans h1.2) (hF.density_pos t x hx)

variable [ConnectedSpace M]

omit [T2Space M] in
/-- The factors of the levels along a growing path. -/
private theorem IsGrowing.exists_factor (hF : IsGrowing F m) :
    ∃ e : ℝ → ℝ, e 0 = Real.exp ((∫ t in (0 : ℝ)..1, m t) / 2) ∧ e 1 = 1 ∧ ContDiff ℝ 1 e ∧
      (∀ t, HasDerivAt e (-(m t / 2 * e t)) t) ∧ (∀ t, 0 < e t) ∧ ∀ t ≤ 1, 1 ≤ e t := by
  have hm := hF.continuous_rate
  set e : ℝ → ℝ := fun t => Real.exp ((∫ t in (0 : ℝ)..1, m t) / 2 - (∫ u in (0 : ℝ)..t, m u) / 2)
  have h (t : ℝ) : HasDerivAt e (-(m t / 2 * e t)) t :=
    (((hm.integral_hasStrictDerivAt 0 t).hasDerivAt.div_const 2).const_sub _).exp.congr_deriv
      (by simp only [e]; ring)
  refine ⟨e, by simp [e], by simp [e], ?_, h, fun t => Real.exp_pos _, fun t ht => ?_⟩
  · have h1 : Differentiable ℝ e := fun t => (h t).differentiableAt
    refine contDiff_one_iff_deriv.2 ⟨h1, ?_⟩
    rw [show deriv e = fun t => -(m t / 2 * e t) from funext fun t => (h t).deriv]
    exact ((hm.div_const 2).mul h1.continuous).neg
  · refine Real.one_le_exp ?_
    rw [← sub_div, intervalIntegral.integral_interval_sub_left (hm.intervalIntegrable _ _)
      (hm.intervalIntegrable _ _)]
    exact div_nonneg (intervalIntegral.integral_nonneg ht fun u _ => hF.rate_nonneg u) two_pos.le

/-- A level with a factor that falls, while the level grows. -/
private theorem levelAt_mul {Q : DataPath M} {κ B ε μ t : ℝ} {c e : ℝ → ℝ}
    {x : MonopoleFloer.Field M} (hx : IsSmoothField x) (j : ℤ)
    (he : HasDerivAt e (-(μ / 2 * e t)) t) (he0 : 0 < e t) (hc : DifferentiableAt ℝ c t)
    (hμ : 0 ≤ μ) (hε : 0 ≤ ε) (hB : 1 ≤ B)
    (h : let w := Q.levelAt (fun _ => κ) c t x j
      deriv w t ∈ Icc (-(ε * (w t + 1))) (μ * w t + ε * (w t + 1))) :
    let L := Q.levelAt (fun t => e t * κ) (fun t => e t * c t + e t * B) t x j
    L t = e t * (Q.levelAt (fun _ => κ) c t x j t + B) ∧ |deriv L t| ≤ (μ / 2 + ε) * L t := by
  intro L
  set w := Q.levelAt (fun _ => κ) c t x j
  have h1 : L = fun t => e t * (w t + B) := funext fun s => by
    simp only [L, w, DataPath.levelAt]
    ring
  have hw : DifferentiableAt ℝ w t :=
    ((Q.hasDerivAt_value hx t t j).differentiableAt.const_mul κ).add hc
  have h2 : HasDerivAt L (e t * (deriv w t - μ / 2 * (w t + B))) t := by
    rw [h1]
    exact (he.mul (hw.hasDerivAt.add_const B)).congr_deriv (by ring)
  have h3 : L t = e t * (w t + B) := congrFun h1 t
  refine ⟨h3, ?_⟩
  rw [h2.deriv, h3, abs_mul, abs_of_pos he0, mul_left_comm]
  have h4 : 0 ≤ μ * B := by positivity
  have h5 := mul_le_mul_of_nonneg_left hB hε
  refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) he0.le
  · linarith [h.1]
  · linarith [h.2]

/-- The complexes of a growing path with levels that have a factor. -/
private theorem IsGrowing.eventually_isClose_scale (hF : IsGrowing F m) {Q : DataPath M} {c : ℝ → ℝ}
    (hc : ContDiff ℝ 1 c) {N : ℕ} {S : Set ℤ} (hS : S.Finite) {B ε : ℝ} (hB : 2 ≤ B) (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 4) {e : ℝ → ℝ} (he : ContDiff ℝ 1 e)
    (he' : ∀ t, HasDerivAt e (-(m t / 2 * e t)) t) (he0 : ∀ t, 0 < e t) (he1 : ∀ t ≤ 1, 1 ≤ e t)
    {r : ℝ} (hr : 0 < r)
    (hN : ∀ t, ((Q.scale r).datum t).HasDegreePeriod N)
    (hh : ∀ t ∈ Icc (0 : ℝ) 1, ((Q.scale r).datum t).HasHighReducibles ⌊r⌋)
    (hSr : ∀ t, HasFlatConnection ((Q.scale r).datum t).isLocalFrameOn ((Q.scale r).datum t).field →
      N = 0 ∧ ∀ k ∈ S, k < ⌊r⌋) (h : ∀ t ∈ Icc (-1 : ℝ) 2, ∀ x,
      let D := (Q.scale r).datum t
      IsStationary D.isLocalFrameOn D.field D.perturbation x →
        ∀ T ∈ symmOps _, ‖T - D.zeroPart x‖ ≤ 1 → ∀ j, D.HasFlow T j → ∀ k ∈ S,
          let w := (Q.scale r).levelAt (fun _ => (Real.pi * r)⁻¹) c t x (j - k)
          0 ≤ w t + ε ∧ deriv w t ∈ Icc (-(ε * (w t + 1))) (m t * w t + ε * (w t + 1))) (a : ℝ) :
    let D := (Q.scale r).complexes (fun t => e t * (Real.pi * r)⁻¹) (fun t => e t * c t + e t * B)
      (fun _ => ⌊r⌋) N ℤ
    ∃ δ > 0, (∀ t ∈ ({0, 1} : Set ℝ), ∀ K ∈ D t δ, ∀ k ∈ S, ∀ x, K.degree x = k →
        e t * (B - 1) < K.level x k) ∧
      ∀ K ∈ D 0 δ, ∀ K' ∈ D 1 δ, IsClose S a ((∫ t in (0 : ℝ)..1, m t) / 2 + 2 * ε)
        (K.withLevel Real.log) (K'.withLevel Real.log) := by
  intro D
  have hm := hF.continuous_rate
  have hκ : 0 < (Real.pi * r)⁻¹ := by positivity
  have hL {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 2) {x : MonopoleFloer.Field M}
      (hx : IsStationary ((Q.scale r).datum t).isLocalFrameOn ((Q.scale r).datum t).field
        ((Q.scale r).datum t).perturbation x) {T} (hT : T ∈ symmOps _)
      (hT1 : ‖T - ((Q.scale r).datum t).zeroPart x‖ ≤ 1) {j : ℤ}
      (hj : ((Q.scale r).datum t).HasFlow T j) {k : ℤ} (hk : k ∈ S) :
      let L := (Q.scale r).levelAt (fun t => e t * (Real.pi * r)⁻¹)
        (fun t => e t * c t + e t * B) t x (j - k)
      e t * (B - ε) ≤ L t ∧ |deriv L t| ≤ (m t / 2 + ε) * L t := by
    intro L
    obtain ⟨h1, h2⟩ := h t ht x hx T hT hT1 j hj k hk
    obtain ⟨h3, h4⟩ := levelAt_mul (B := B) hx.smooth (j - k) (he' t) (he0 t)
      (hc.differentiable (by simp) t) (hF.rate_nonneg t) hε.le (by linarith) h2
    replace h1 : -ε ≤ (Q.scale r).levelAt (fun _ => (Real.pi * r)⁻¹) c t x (j - k) t :=
      neg_le_iff_add_nonneg.2 h1
    exact ⟨(mul_le_mul_of_nonneg_left ((sub_eq_neg_add B ε).trans_le (add_le_add h1 le_rfl))
      (he0 t).le).trans_eq h3.symm, h4⟩
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, ∃ δ > 0, ∀ K ∈ D t δ, ∀ k ∈ S, ∀ x, K.degree x = k →
      e t * (B - 1) < K.level x k := by
    intro t ht
    obtain ⟨δ, hδ, h1⟩ := (Q.scale r).exists_forall_levelAt_sub_le (ν := fun _ => ⌊r⌋) (N := N)
      (R := ℤ) (κ := fun t => e t * (Real.pi * r)⁻¹) (c₀ := fun t => e t * c t + e t * B) (s := t)
      (mul_pos (he0 t) hκ) (by norm_num : (0 : ℝ) < 1 / 4)
    refine ⟨δ, hδ, fun K hK k hk a _ => ?_⟩
    obtain ⟨x, hx, T, hT, hT1, j, hj, h2⟩ := h1 K hK a
    have h3 := (hL ⟨by linarith [ht.1], by linarith [ht.2]⟩ hx hT hT1 hj hk).1
    have h4 := mul_le_mul_of_nonneg_left (he1 t ht.2) (by linarith : 0 ≤ 1 - ε)
    linarith [(abs_le.1 (h2 k)).1]
  have he1' : ∀ t ∈ Icc (0 : ℝ) 1, 1 ≤ e t * (B - 1) := fun t ht =>
    one_le_mul_of_one_le_of_one_le (he1 t ht.2) (by linarith)
  obtain ⟨δ, hδ, h1⟩ := exists_isClose_of_rate (S := S) (D := D) (M := fun t => m t / 2 + ε)
    zero_le_one ((hm.div_const 2).add continuous_const).continuousOn
    (fun t _ => add_nonneg (div_nonneg (hF.rate_nonneg t) two_pos.le) hε.le)
    (fun t ht δ hδ => DataPath.complexes_nonempty (hN t) (hh t ht) hδ)
    (fun t _ => (Q.scale r).monotone_complexes _ _ _ _ _ _)
    (fun t ht => (hpos t ht).imp fun δ h => h.imp_right fun h K hK k hk x hx =>
      (he1' t ht).trans (h K hK k hk x hx).le)
    (fun a t _ η hη => by
      obtain ⟨ρ, hρ, h1⟩ := DataPath.exists_forall_isClose (P := Q.scale r) (N := N)
        (ν := fun _ => ⌊r⌋) (M := ⌊r⌋) (κ := fun t => e t * (Real.pi * r)⁻¹)
        (c₀ := fun t => e t * c t + e t * B) (he.continuous.mul continuous_const)
        (fun t => mul_pos (he0 t) hκ)
        ((he.continuous.mul hc.continuous).add (he.continuous.mul continuous_const))
        (.of_forall fun _ => le_rfl) hS (hSr t) a hη
      exact ⟨ρ, hρ, fun s _ => h1 s⟩)
    (fun a t ht => by
      refine (DataPath.exists_values_of_rate (P := Q.scale r) (ν := fun _ => ⌊r⌋) (N := N) (R := ℤ)
        (S := S) (t := t) (κ := fun t => e t * (Real.pi * r)⁻¹) (c₀ := fun t => e t * c t + e t * B)
        (M := fun t => m t / 2 + ε) (he.mul contDiff_const).contDiffAt (mul_pos (he0 t) hκ)
        ((he.mul hc).add (he.mul contDiff_const)).contDiffAt
        ((hm.div_const 2).add continuous_const).continuousAt ?_ a).imp fun V hV =>
          hV.imp_right fun h ε hε => (h ε hε).imp fun ρ h => h.imp_right fun h s _ => h s
      filter_upwards [Icc_mem_nhds (by linarith [ht.1] : -1 < t) (by linarith [ht.2] : t < 2)]
        with s hs x hx T hT hT1 j hj k hk
      obtain ⟨h1, h2⟩ := hL hs hx hT hT1 hj hk
      exact ⟨(mul_nonneg (he0 s).le (by linarith)).trans h1, h2⟩) a hε
  obtain ⟨δ₀, hδ₀, h2⟩ := hpos 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨δ₁, hδ₁, h3⟩ := hpos 1 (right_mem_Icc.2 zero_le_one)
  have hmono := fun t => (Q.scale r).monotone_complexes (fun t => e t * (Real.pi * r)⁻¹)
    (fun t => e t * c t + e t * B) (fun _ => ⌊r⌋) N ℤ t
  refine ⟨min δ (min δ₀ δ₁), by positivity, ?_, fun K hK K' hK' => ?_⟩
  · rintro t (rfl | rfl) K hK
    · exact h2 K (hmono 0 ((min_le_right _ _).trans (min_le_left _ _)) hK)
    · exact h3 K (hmono 1 ((min_le_right _ _).trans (min_le_right _ _)) hK)
  · refine (h1 K (hmono 0 (min_le_left _ _) hK) K' (hmono 1 (min_le_left _ _) hK')).mono
      subset_rfl le_rfl (le_of_eq ?_)
    rw [intervalIntegral.integral_add (hm.div_const 2 |>.intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_div, intervalIntegral.integral_const]
    simp only [sub_zero, one_smul]
    ring

/-- **Complexes along a growing path**: their levels agree up to factors, which are given by the
rates. -/
theorem IsGrowing.areLogClose (hF : IsGrowing F m) {P P' : DataPath M} (hP : IsFieldPath P (F 0))
    (hP' : IsFieldPath P' (F 1)) (hd : P'.direction = P.direction) {c c' : ℝ}
    (hc : (F 0).IsZeroEnergy P.direction c) (hc' : (F 1).IsZeroEnergy P.direction c') {N : ℕ}
    (hN : (P.datum 0).HasDegreePeriod N) (hN0 : (P.datum 0).HasDegreePeriod 0 → N = 0) :
    let s := (∫ t in (0 : ℝ)..1, m t) / 2
    AreLogClose (reebComplexes P N c) (reebComplexes P' N c') s s := by
  intro s S hS a B ε hB hε
  obtain ⟨Q, hQd, hQf, hQ⟩ := hF.exists_dataPath P.contMDiff_direction P.direction_ne_zero
  obtain ⟨c₁, hc₁, hc₁E, h⟩ := hF.exists_isZeroEnergy_slope hQf hQ (hQd ▸ hc)
  have h0 : c₁ 0 = c := (hc₁E 0).eq hF.hasMildZeros Q.contMDiff_direction Q.direction_ne_zero
    (hQd ▸ hc)
  have h1 : c₁ 1 = c' := (hc₁E 1).eq (hF.hasMildZeros_apply 1) Q.contMDiff_direction
    Q.direction_ne_zero (hQd ▸ hc')
  have hper {P P' : DataPath M} (h : P'.direction = P.direction) {N : ℕ} {s t : ℝ}
      (hN : (P.datum s).HasDegreePeriod N) : (P'.datum t).HasDegreePeriod N :=
    hasPeriod_of_conjugate (h := fun _ => 1) contMDiff_const (fun _ => norm_one) (fun y => by
      rw [star_one, one_mul, mul_one]
      exact congrArg (fun n => imQ (n y)) h) hN
  obtain ⟨e, he0, he1, he, he', hpos, hge⟩ := hF.exists_factor
  obtain ⟨ρ, hρ, hρ1, hρε⟩ : ∃ ρ > 0, ρ ≤ 1 / 4 ∧ 2 * ρ ≤ ε :=
    ⟨min (1 / 4) (ε / 2), by positivity, min_le_left _ _, by
      linarith [min_le_right (1 / 4) (ε / 2)]⟩
  obtain ⟨j, hj⟩ := hS.bddAbove
  filter_upwards [h S hS (-1) 2 ρ hρ, eventually_gt_atTop 0, eventually_ge_atTop (j + 1 : ℝ),
    hF.eventually_hasHighReducibles hQf hQ (isCompact_Icc (a := 0) (b := 1))] with r hr hr0 hrj hrh
  obtain ⟨δ, hδ, h2, h3⟩ := hF.eventually_isClose_scale hc₁ hS hB hρ hρ1 he he' hpos hge hr0
    (fun t => hper (P' := Q.scale r) hQd hN) hrh
    (fun t hf => ⟨hN0 (hper (P := Q.scale r) hQd.symm (SliceDatum.hasDegreePeriod_zero_iff.2 hf)),
      fun k hk => (hj hk).trans_lt (Int.le_floor.2 (by exact_mod_cast hrj))⟩) hr (a + s)
  have key {P : DataPath M} {t : ℝ} (hP : IsFieldPath P (F t)) (hPd : P.direction = Q.direction)
      {K} (hK : K ∈ reebComplexes P N (c₁ t) r δ) : K.withLevel (fun l => e t * l + e t * B) ∈
        (Q.scale r).complexes (fun t => e t * (Real.pi * r)⁻¹) (fun t => e t * c₁ t + e t * B)
          (fun _ => ⌊r⌋) N ℤ t δ := by
    have h4 : P.opposite.datum r = (Q.scale r).datum t := DataPath.datum_eq
      (funext fun i => funext fun y =>
        (congrArg (fun f => -f i y) (hP.frame_eq r)).trans (hQ t i y).symm) hPd
      (funext fun y => (hP.form_eq r y).trans (congrArg (fun f => r • f y) (hQf t)).symm)
    have h5 := SliceDatum.withLevel_mem_complexes (D := P.opposite.datum r) hK (e t) (e t * B)
    rwa [h4] at h5
  have hlog {t l : ℝ} (h : e t * (B - 1) < e t * l + e t * B) :
      -1 < l ∧ Real.log (e t * l + e t * B) = Real.log (l + B) + Real.log (e t) := by
    rw [← mul_add] at h ⊢
    have h4 := lt_of_mul_lt_mul_left h (hpos t).le
    exact ⟨by linarith, by rw [Real.log_mul (hpos t).ne' (by linarith), add_comm]⟩
  refine ⟨δ, hδ, fun K hK K' hK' => ?_⟩
  have hK₁ := key hP hQd.symm (h0 ▸ hK)
  have hK₁' := key hP' (hd.trans hQd.symm) (h1 ▸ hK')
  have h4 (k) (hk : k ∈ S) (x) (hx : K.degree x = k) := hlog (h2 0 (by simp) _ hK₁ k hk x hx)
  have h5 (k) (hk : k ∈ S) (x) (hx : K'.degree x = k) := hlog (h2 1 (by simp) _ hK₁' k hk x hx)
  refine ⟨fun k hk x hx => (h4 k hk x hx).1, fun k hk x hx => (h5 k hk x hx).1, ?_⟩
  have h6 := (IsClose.withLevel_congr (K := K) (K' := K')
    (f := fun l => Real.log (e 0 * l + e 0 * B)) (f' := fun l => Real.log (e 1 * l + e 1 * B))
    (g := fun l => Real.log (l + B) + Real.log (e 0))
    (g' := fun l => Real.log (l + B) + Real.log (e 1))
    ((h3 _ hK₁ _ hK₁').mono subset_rfl le_rfl (add_le_add le_rfl hρε))
    (fun k hk x hx => (h4 k hk x hx).2) fun k hk x hx => (h5 k hk x hx).2).withLevel_add (-s)
  simpa [he0, he1, s, ← sub_eq_add_neg] using h6

end SeibergWitten.HeegaardPlug
