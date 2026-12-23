/-
Forms with a width which in the coordinates at a seam have base parts as limits.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.FlatParts
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.SeamData
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.SeamFamily

/-!
# Forms continuous up to width zero

A family of forms which is bounded, and whose slices without width velocity are continuous up to
width zero, tends to its slice at width zero read at the stratum.  Near a configuration in the
image of the coordinates at a seam the points moved by the relative coordinates of a stratum stay
in the patches and charts; so forms with a width which are continuous there have base parts.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.SeamCentring.coordsDomain`: the configurations with all
  positions in the patches and charts.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.hasFlatParts_of_slice`
* `QuantisationTheory.BVBFV.ClusterLimit.SeamCentring.exists_compact_moves`
* `QuantisationTheory.BVBFV.ClusterLimit.SeamCentring.hasFlatParts_of_continuousOn`
* `QuantisationTheory.BVBFV.ClusterLimit.SeamCentring.hasFlatParts_pointReading_of_continuousOn`,
  `hasFlatParts_pairReading_of_continuousOn`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Filter Set Metric Function BVBFV
open scoped Manifold ContDiff Topology
open QuantisationTheory.BVBFV.SeamRegularisation

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

section Limit

variable {n : ℕ} {J K : Type*} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z] {k : ℕ}
  {R : Z →L[ℝ] Z} {H : J → Z →L[ℝ] ℝ} {D : K → Z →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
  {S : Set Z}

/-- **A bounded family with slices continuous up to width zero** tends to the slice at width zero
read at the stratum. -/
theorem exists_isFlatLimit_slice (hR : ∀ w, R (R w) = R w) (hS : IsCompact S) {W : Set Z}
    {ρ δ B : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (hmove : ∀ x ∈ S, ∀ y, R y = y → ‖y‖ ≤ ρ → x + y ∈ W)
    {η : ℝ → Z → (Z × ℝ) [⋀^Fin k]→L[ℝ] ℝ}
    (hslice : ContinuousOn
      (fun p : ℝ × Z => (η p.1 p.2).compContinuousLinearMap (ContinuousLinearMap.inl ℝ Z ℝ))
      (Icc 0 δ ×ˢ W))
    (hB : ∀ h ∈ Ioc 0 δ, ∀ w ∈ W, ‖η h w‖ ≤ B) :
    ∃ a₀ : Z → Z [⋀^Fin k]→L[ℝ] ℝ, (∀ v, Measurable fun x => a₀ x v) ∧
      (∃ M, ∀ x ∈ S, ‖a₀ x‖ ≤ M) ∧ IsFlatLimit R H D S η (baseFamily R a₀) := by
  classical
  set G : ℝ × Z → Z [⋀^Fin k]→L[ℝ] ℝ := fun p =>
    (η p.1 p.2).compContinuousLinearMap (ContinuousLinearMap.inl ℝ Z ℝ)
  have hSW : S ⊆ W := fun x hx => by simpa using hmove x hx 0 (map_zero R) (by simpa using hρ.le)
  have hzero : ContinuousOn (fun x => G (0, x)) S :=
    hslice.comp (Continuous.continuousOn (by fun_prop)) fun x hx => ⟨⟨le_rfl, hδ.le⟩, hSW hx⟩
  refine ⟨S.indicator fun x => G (0, x), fun v => ?_, ?_, fun C => ?_⟩
  · have heq : (fun x => S.indicator (fun x => G (0, x)) x v) =
        S.piecewise (fun x => G (0, x) v) 0 := funext fun x => by
      by_cases hx : x ∈ S <;> simp [hx]
    rw [heq]
    exact ((continuous_eval_const v).comp_continuousOn hzero).measurable_piecewise
      continuousOn_const hS.measurableSet
  · obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hzero
    exact ⟨M, fun x hx => by rw [indicator_of_mem hx]; exact hM x hx⟩
  set Q : Set Z := closedBall 0 1 ∩ {y | R y = y}
  have hQ : IsCompact Q :=
    (isCompact_closedBall 0 1).inter_right (isClosed_eq R.continuous continuous_id)
  set r₀ := min (min ρ δ) 1
  have hr₀ : 0 < r₀ := lt_min (lt_min hρ hδ) one_pos
  set P : Set ((ℝ × ℝ) × (Z × Z) × (Fin k → Z)) :=
    (Icc 0 r₀ ×ˢ Icc 0 r₀) ×ˢ ((S ×ˢ Q) ×ˢ univ.pi fun _ => closedBall 0 C)
  have hmaps : MapsTo (fun p : (ℝ × ℝ) × (Z × Z) × (Fin k → Z) =>
      (p.1.2, p.2.1.1 + p.1.1 • p.2.1.2)) P (Icc 0 δ ×ˢ W) := fun p hp => by
    refine ⟨⟨hp.1.2.1, hp.1.2.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩,
      hmove _ hp.2.1.1 _ (by rw [map_smul, hp.2.1.2.2]) ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp.1.1.1]
    exact (mul_le_of_le_one_right hp.1.1.1 (mem_closedBall_zero_iff.1 hp.2.1.2.1)).trans
      (hp.1.1.2.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hG : ContinuousOn (fun p : (ℝ × ℝ) × (Z × Z) × (Fin k → Z) =>
      G (p.1.2, p.2.1.1 + p.1.1 • p.2.1.2) fun i =>
        p.2.2 i - R (p.2.2 i) + p.1.1 • R (p.2.2 i)) P :=
    continuous_eval.comp_continuousOn ((hslice.comp (Continuous.continuousOn (by fun_prop))
      hmaps).prodMk (Continuous.continuousOn (by fun_prop)))
  obtain ⟨μ, hμ, -, hd⟩ := exists_modulus ((isCompact_Icc.prod isCompact_Icc).prod
    ((hS.prod hQ).prod (isCompact_univ_pi fun _ => isCompact_closedBall 0 C))) hG
  set T := (2 + 2 * ‖R‖) * |C|
  refine ⟨r₀, hr₀, fun r => μ r + |B| * k * T ^ (k - 1) * (r * |C|), ?_,
    fun w hw hw1 σ hσ u hu r hr => ?_⟩
  · have h : Tendsto (fun r : ℝ => |B| * k * T ^ (k - 1) * (r * |C|)) (𝓝[>] 0) (𝓝 0) := by
      have h' : Continuous fun r : ℝ => |B| * k * T ^ (k - 1) * (r * |C|) := by fun_prop
      simpa using (h'.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using hμ.add h
  have hr1 : r ≤ 1 := hr.2.trans (min_le_right _ _)
  have hrσ : r * σ ≤ r := mul_le_of_le_one_right hr.1.le hσ.2
  have hp : ((w - R w, R w), fun i => (u i).1) ∈
      (S ×ˢ Q) ×ˢ univ.pi fun _ => closedBall (0 : Z) C :=
    ⟨⟨hw, mem_closedBall_zero_iff.2 hw1, hR w⟩, fun i _ => mem_closedBall_zero_iff.2 (hu i).1⟩
  have hmem : ((r, r * σ), (w - R w, R w), fun i => (u i).1) ∈ P :=
    ⟨⟨⟨hr.1.le, hr.2⟩, mul_nonneg hr.1.le hσ.1.le, hrσ.trans hr.2⟩, hp⟩
  have key := hd r _ hmem ((0, 0), (w - R w, R w), fun i => (u i).1)
    ⟨⟨⟨le_rfl, hr₀.le⟩, le_rfl, hr₀.le⟩, hp⟩ (by
      simp [Prod.dist_eq, abs_of_pos hr.1, abs_of_pos hσ.1, hr.1.le, hrσ])
  set w' := radiusScale R r w with hw'
  set v : Fin k → Z × ℝ := fun i => scaleVelocity R r (u i) with hv
  have hwidth : |η (r * σ) w' v - G (r * σ, w') fun i => (v i).1| ≤
      |B| * k * T ^ (k - 1) * (r * |C|) := by
    have hsl : (G (r * σ, w') fun i => (v i).1) = η (r * σ) w' fun i => ((v i).1, 0) := rfl
    have hT : ∀ i, ‖(v i).1‖ ≤ T ∧ |(v i).2| ≤ r * |C| := fun i => by
      have h1 : ‖(u i).1‖ ≤ |C| := (hu i).1.trans (le_abs_self C)
      have h2 : ‖R (u i).1‖ ≤ ‖R‖ * |C| :=
        (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
      refine ⟨?_, ?_⟩
      · show ‖radiusScale R r (u i).1‖ ≤ T
        rw [radiusScale_apply]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]
        have h3 := (norm_sub_le (u i).1 (R (u i).1)).trans (add_le_add h1 h2)
        have h4 := mul_le_of_le_one_left (norm_nonneg (R (u i).1)) hr1
        show _ ≤ (2 + 2 * ‖R‖) * |C|
        linarith [abs_nonneg C]
      · rw [show (v i).2 = r * (u i).2 by simp [hv, scaleVelocity], abs_mul, abs_of_pos hr.1]
        exact mul_le_mul_of_nonneg_left ((hu i).2.1.trans (le_abs_self C)) hr.1.le
    have hC : r * |C| ≤ T := by
      show _ ≤ (2 + 2 * ‖R‖) * |C|
      exact mul_le_mul_of_nonneg_right (hr1.trans (by linarith [norm_nonneg R])) (abs_nonneg C)
    have hT0 : 0 ≤ T := by positivity
    rw [hsl, ← Real.norm_eq_abs]
    refine ((η (r * σ) w').1.norm_image_sub_le v fun i => ((v i).1, 0)).trans ?_
    rw [ContinuousAlternatingMap.norm_toContinuousMultilinearMap, Fintype.card_fin]
    have hmax : max ‖v‖ ‖fun i => ((v i).1, (0 : ℝ))‖ ≤ T := max_le
      ((pi_norm_le_iff_of_nonneg hT0).2 fun i => max_le (hT i).1 ((hT i).2.trans hC))
      ((pi_norm_le_iff_of_nonneg hT0).2 fun i => max_le (hT i).1 (by simpa using hT0))
    have hdiff : ‖v - fun i => ((v i).1, (0 : ℝ))‖ ≤ r * |C| :=
      (pi_norm_le_iff_of_nonneg (mul_nonneg hr.1.le (abs_nonneg C))).2 fun i => by
        simp only [Pi.sub_apply, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero,
          sub_zero, Real.norm_eq_abs]
        exact max_le (mul_nonneg hr.1.le (abs_nonneg C)) (hT i).2
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right
      ((hB _ ⟨mul_pos hr.1 hσ.1, hrσ.trans (hr.2.trans ((min_le_left _ _).trans
        (min_le_right _ _)))⟩ _ (hw' ▸ (radiusScale_apply R r w ▸ (hmaps hmem).2))).trans
        (le_abs_self B)) (Nat.cast_nonneg k))
      (pow_le_pow_left₀ (by positivity) hmax _) (by positivity) (by positivity)) hdiff
      (norm_nonneg _) (by positivity)
  have hbase : |(G (r * σ, w') fun i => (v i).1) -
      baseFamily R (S.indicator fun x => G (0, x)) σ w u| ≤ μ r := by
    simpa [Real.dist_eq, baseFamily_apply, indicator_of_mem hw, hv, hw', scaleVelocity,
      radiusScale_apply] using key
  exact (abs_sub_le _ (G (r * σ, w') fun i => (v i).1) _).trans
    ((add_le_add hwidth hbase).trans_eq (add_comm _ _))

end Limit

section Parts

variable {n N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {V Q : Type*} [Fintype V] {q : ℕ}
  {l : Coord (n + 2) →L[ℝ] ℝ} {e : Coord (n + 2)} {cls : V → Q}
  {z : (V → Coord (n + 2)) × E} {J K : Type} {H : J → (V → Coord (n + 2)) × E →L[ℝ] ℝ}
  {D : K → (V → Coord (n + 2)) × E →L[ℝ] Coord (n + 2)}
  {S : Set ((V → Coord (n + 2)) × E)}
  {A : (V → Coord (n + 2)) × E → V → Coord (n + 2) →L[ℝ] Coord N}
  {M : (V → Coord (n + 2)) × E → V → (V → Coord (n + 2)) × E →L[ℝ] NormalMotions n N}
  {Sh : (V → Coord (n + 2)) × E → V →
    Coord (n + 2) →L[ℝ] ((V → Coord (n + 2)) × E) →L[ℝ] Coord (n + 2)}
  {ends : V × V}
  {η : ℝ → (V → Coord (n + 2)) × E → (((V → Coord (n + 2)) × E) × ℝ) [⋀^Fin q]→L[ℝ] ℝ}

/-- **A bounded family with slices continuous up to width zero has flat parts**: its limit is one
base part. -/
theorem hasFlatParts_of_slice (he : l e = 1) (hS : IsCompact S)
    {W : Set ((V → Coord (n + 2)) × E)} {ρ δ B : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (hmove : ∀ x ∈ S, ∀ y, stratumRel l e cls z y = y → ‖y‖ ≤ ρ → x + y ∈ W)
    (hslice : ContinuousOn (fun p : ℝ × ((V → Coord (n + 2)) × E) =>
      (η p.1 p.2).compContinuousLinearMap (ContinuousLinearMap.inl ℝ _ ℝ)) (Icc 0 δ ×ˢ W))
    (hB : ∀ h ∈ Ioc 0 δ, ∀ w ∈ W, ‖η h w‖ ≤ B) :
    HasFlatParts l e cls z H D S A M Sh ends η := by
  obtain ⟨a₀, hm, ⟨C, hC⟩, hlim⟩ :=
    exists_isFlatLimit_slice (stratumRel_stratumRel he) hS hρ hδ hmove hslice hB
  exact hasFlatParts_of_base (isFlatFamily_baseFamily (stratumRel_stratumRel he) hm hC) hlim
    fun x _ hx => isBasePart_baseFamily (stratumRel_stratumRel he) a₀ hx

end Parts

variable {n k m N q : ℕ} {P : PolarisedManifold (n + 1)} {seam Wn : Set P.M} {t : P.M → ℝ}
  {c : Fin k → P.M} {e : Fin m → P.N} {s : Set (ConfigurationVector (n + 1) k m)}
  {K : SeamCentring P seam Wn t c e s} {z : ConfigurationVector (n + 1) k m}

/-- The configurations with all positions in the patches and the charts. -/
def SeamCentring.coordsDomain (K : SeamCentring P seam Wn t c e s) :
    Set (ConfigurationVector (n + 1) k m) :=
  {w | ∀ p, patchPosition p w ∈ (K.patch p).target ∧
    (K.patch p).symm (patchPosition p w) ∈ (extChartAt (𝓡∂ (n + 2)) (K.centre p)).target}

/-- The image of the coordinates lies there. -/
theorem SeamCentring.image_subset_coordsDomain : K.coords '' s ⊆ K.coordsDomain := by
  rintro w ⟨u, hu, rfl⟩ p
  refine ⟨?_, K.symm_patchPosition_mem (mem_image_of_mem _ hu) p⟩
  rw [SeamCentring.patchPosition_coords hu]
  exact (K.patch p).map_source (K.mem_patch u hu p)

/-- **Configurations of the image moved by the relative coordinates** stay in a compact part of
any neighbourhood, with positions in the patches and charts. -/
theorem SeamCentring.exists_compact_moves (hW : IsSeamHeight P seam Wn t) (hs : IsCompact s)
    (hz : z ∈ K.coords '' s) {O : Set (ConfigurationVector (n + 1) k m)} (hO : O ∈ 𝓝 z) :
    ∃ S ∈ 𝓝 z, IsCompact (S ∩ K.coords '' s) ∧
      ∃ (C : Set (ConfigurationVector (n + 1) k m)) (ρ : ℝ), 0 < ρ ∧ IsCompact C ∧
        C ⊆ O ∩ K.coordsDomain ∧ ∀ x ∈ S ∩ K.coords '' s, ∀ y,
          stratumRel (coordsHeight n) (EuclideanSpace.single 0 1)
            (fun v => K.base (Sum.inl v)) z y = y → ‖y‖ ≤ ρ → x + y ∈ C := by
  classical
  set R := stratumRel (coordsHeight n) (EuclideanSpace.single 0 1)
    (fun v => K.base (Sum.inl v)) z with hR
  have hmoved : {w : ConfigurationVector (n + 1) k m | ∀ v ∈ seamSet (coordsHeight n) z,
      w.1 v ∈ (K.patch (Sum.inl v)).target} ∈ 𝓝 z := by
    refine (eventually_all_finset _).2 fun v hv => ?_
    have hcont : Continuous fun x : ConfigurationVector (n + 1) k m => x.1 v := by fun_prop
    exact hcont.continuousAt.preimage_mem_nhds ((K.patch _).open_target.mem_nhds
      (K.base_mem_of_mem_seamSet hW hz hv).2)
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.1 (inter_mem hO hmoved)
  set T := closedBall z (r / 4) ∩ K.coords '' s
  have hT : IsCompact T :=
    (isCompact_closedBall z (r / 4)).inter_right
      (hs.image_of_continuousOn K.continuousOn_coords).isClosed
  set Q : Set (ConfigurationVector (n + 1) k m) := closedBall 0 (r / 4) ∩ {y | R y = y}
  have hQ : IsCompact Q :=
    (isCompact_closedBall 0 (r / 4)).inter_right (isClosed_eq R.continuous continuous_id)
  refine ⟨closedBall z (r / 4), closedBall_mem_nhds z (by positivity), hT,
    (fun p => p.1 + p.2) '' (T ×ˢ Q), r / 4, by positivity,
    (hT.prod hQ).image continuous_add, ?_,
    fun x hx y hy hyρ => ⟨(x, y), ⟨hx, mem_closedBall_zero_iff.2 hyρ, hy⟩, rfl⟩⟩
  rintro _ ⟨⟨x, y⟩, ⟨⟨hxb, hxT⟩, hyb, hy⟩, rfl⟩
  have hball : x + y ∈ ball z r := by
    rw [mem_ball, dist_eq_norm, add_sub_right_comm]
    have h1 := mem_closedBall_iff_norm.1 hxb
    have h2 := mem_closedBall_zero_iff.1 hyb
    linarith [norm_add_le (x - z) y]
  obtain ⟨hxyO, hxyT⟩ := hrO hball
  refine ⟨hxyO, fun p => ?_⟩
  have hx := K.image_subset_coordsDomain hxT p
  have hstay : patchPosition p y = 0 → patchPosition p (x + y) ∈ (K.patch p).target ∧
      (K.patch p).symm (patchPosition p (x + y)) ∈
        (extChartAt (𝓡∂ (n + 2)) (K.centre p)).target := fun h0 => by
    rw [map_add, h0, add_zero]
    exact hx
  rcases p with v | b
  · by_cases hv : v ∈ seamSet (coordsHeight n) z
    · refine ⟨hxyT v hv, interior_subset (K.seam_patch _
        (K.base_mem_of_mem_seamSet hW hz hv).1 _ ((K.patch _).map_target (hxyT v hv))).1⟩
    · refine hstay ?_
      show y.1 v = 0
      rw [← show R y = y from hy, hR]
      exact stratumRel_of_notMem y hv
  · refine hstay ?_
    have h2 : y.2 = 0 := by rw [← show R y = y from hy, hR, stratumRel_snd]
    simp [patchPosition, configurationPosition_inr, h2]

variable {A : ConfigurationVector (n + 1) k m → Fin k → Coord (n + 2) →L[ℝ] Coord N}
  {M : ConfigurationVector (n + 1) k m → Fin k →
    ConfigurationVector (n + 1) k m →L[ℝ] NormalMotions n N}
  {Sh : ConfigurationVector (n + 1) k m → Fin k →
    Coord (n + 2) →L[ℝ] ConfigurationVector (n + 1) k m →L[ℝ] Coord (n + 2)}
  {ends : Fin k × Fin k} (hW : IsSeamHeight P seam Wn t) (hs : IsCompact s)
  (hz : z ∈ K.coords '' s)

include hW hs hz

/-- **Families continuous up to width zero near a configuration have flat parts** there. -/
theorem SeamCentring.hasFlatParts_of_continuousOn {O : Set (ConfigurationVector (n + 1) k m)}
    (hO : O ∈ 𝓝 z) {δ : ℝ} (hδ : 0 < δ)
    {η : ℝ → ConfigurationVector (n + 1) k m →
      (ConfigurationVector (n + 1) k m × ℝ) [⋀^Fin q]→L[ℝ] ℝ}
    (hη : ContinuousOn (fun p : ℝ × ConfigurationVector (n + 1) k m => η p.1 p.2)
      (Icc 0 δ ×ˢ (O ∩ K.coordsDomain))) :
    ∃ S ∈ 𝓝 z, HasFlatParts (coordsHeight n) (EuclideanSpace.single 0 1)
      (fun v => K.base (Sum.inl v)) z seamHeights pointSeparations (S ∩ K.coords '' s)
      A M Sh ends η := by
  obtain ⟨S, hS, hSc, C, ρ, hρ, hC, hCO, hmove⟩ := K.exists_compact_moves hW hs hz hO
  have hη' : ContinuousOn (fun p : ℝ × ConfigurationVector (n + 1) k m => η p.1 p.2)
      (Icc 0 δ ×ˢ C) := hη.mono (prod_mono subset_rfl hCO)
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hC).exists_bound_of_continuousOn hη'
  exact ⟨S, hS, hasFlatParts_of_slice (coordsHeight_single n) hSc hρ hδ hmove
    ((ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM.comp
      continuous_const).continuousOn.clm_apply hη')
    fun h hh w hw => hB (h, w) ⟨⟨hh.1.le, hh.2⟩, hw⟩⟩

omit hW hs hz in
/-- The differentials of the inverse patches are continuous along the positions. -/
theorem SeamCentring.continuousOn_patchVelocity (p : Fin k ⊕ Fin m) :
    ContinuousOn (fun w => (fderiv ℝ (K.patch p).symm (patchPosition p w)).comp (patchPosition p))
      K.coordsDomain :=
  (((K.isPatch p).contDiffOn_symm.continuousOn_fderiv_of_isOpen (K.patch p).open_target
    (by simp)).comp (patchPosition p).continuous.continuousOn fun _ hw => (hw p).1).clm_comp
      continuousOn_const

omit hW hs hz in
/-- The positions in the charts are continuous. -/
theorem SeamCentring.continuousOn_symm_patchPosition (p : Fin k ⊕ Fin m) :
    ContinuousOn (fun w => (K.patch p).symm (patchPosition p w)) K.coordsDomain :=
  (K.patch p).continuousOn_symm.comp (patchPosition p).continuous.continuousOn fun _ hw => (hw p).1

/-- **A form on points and widths which is continuous up to width zero in the chart has flat
parts.** -/
theorem SeamCentring.hasFlatParts_pointReading_of_continuousOn
    {σ : (x : P.M × ℝ) → TangentSpace ((𝓡∂ (n + 2)).prod 𝓘(ℝ)) x [⋀^Fin q]→L[ℝ] ℝ}
    (p : Fin k ⊕ Fin m) {O : Set (EuclideanSpace ℝ (Fin (n + 2)))}
    (hO : O ∈ 𝓝 ((K.patch p).symm (patchPosition p z))) {δ : ℝ} (hδ : 0 < δ)
    (hσ : ContinuousOn (Manifold.formInChartB ((𝓡∂ (n + 2)).prod 𝓘(ℝ)) (K.centre p, (0 : ℝ)) σ)
      ((O ∩ (extChartAt (𝓡∂ (n + 2)) (K.centre p)).target) ×ˢ Icc 0 δ)) :
    ∃ S ∈ 𝓝 z, HasFlatParts (coordsHeight n) (EuclideanSpace.single 0 1)
      (fun v => K.base (Sum.inl v)) z seamHeights pointSeparations (S ∩ K.coords '' s)
      A M Sh ends (K.pointReading σ p) := by
  have hzd := K.image_subset_coordsDomain hz p
  have hcont : ContinuousAt (fun w => (K.patch p).symm (patchPosition p w)) z :=
    ((K.patch p).continuousAt_symm hzd.1).comp (patchPosition p).continuous.continuousAt
  refine K.hasFlatParts_of_continuousOn hW hs hz (hcont.preimage_mem_nhds hO) hδ ?_
  set U := Icc 0 δ ×ˢ (((fun w => (K.patch p).symm (patchPosition p w)) ⁻¹' O) ∩ K.coordsDomain)
  have hU : MapsTo Prod.snd U K.coordsDomain := fun x hx => hx.2.2
  have hL := ((K.continuousOn_patchVelocity p).comp continuousOn_snd hU).prod_mapL ℝ
    (continuousOn_const (c := ContinuousLinearMap.id ℝ ℝ))
  exact (ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM.comp_continuousOn
    hL).clm_apply (hσ.comp (((K.continuousOn_symm_patchPosition p).comp continuousOn_snd
      hU).prodMk continuousOn_fst) fun x hx => ⟨⟨hx.2.1, (hx.2.2 p).2⟩, hx.1⟩)

/-- **A form on pairs and widths which is continuous up to width zero in the charts has flat
parts.** -/
theorem SeamCentring.hasFlatParts_pairReading_of_continuousOn
    {σ : (x : (P.M × P.M) × ℝ) →
      TangentSpace (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) x [⋀^Fin q]→L[ℝ] ℝ}
    (p p' : Fin k ⊕ Fin m)
    {O : Set (EuclideanSpace ℝ (Fin (n + 2)) × EuclideanSpace ℝ (Fin (n + 2)))}
    (hO : O ∈ 𝓝 ((K.patch p).symm (patchPosition p z), (K.patch p').symm (patchPosition p' z)))
    {δ : ℝ} (hδ : 0 < δ)
    (hσ : ContinuousOn (Manifold.formInChartB (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
        ((K.centre p, K.centre p'), (0 : ℝ)) σ)
      ((O ∩ (extChartAt (𝓡∂ (n + 2)) (K.centre p)).target ×ˢ
        (extChartAt (𝓡∂ (n + 2)) (K.centre p')).target) ×ˢ Icc 0 δ)) :
    ∃ S ∈ 𝓝 z, HasFlatParts (coordsHeight n) (EuclideanSpace.single 0 1)
      (fun v => K.base (Sum.inl v)) z seamHeights pointSeparations (S ∩ K.coords '' s)
      A M Sh ends (K.pairReading σ p p') := by
  have hcont : ∀ p, ContinuousAt (fun w => (K.patch p).symm (patchPosition p w)) z := fun p =>
    ((K.patch p).continuousAt_symm (K.image_subset_coordsDomain hz p).1).comp
      (patchPosition p).continuous.continuousAt
  refine K.hasFlatParts_of_continuousOn hW hs hz
    (((hcont p).prodMk (hcont p')).preimage_mem_nhds hO) hδ ?_
  set U := Icc 0 δ ×ˢ (((fun w => ((K.patch p).symm (patchPosition p w),
    (K.patch p').symm (patchPosition p' w))) ⁻¹' O) ∩ K.coordsDomain)
  have hU : MapsTo Prod.snd U K.coordsDomain := fun x hx => hx.2.2
  have hL : ∀ p : Fin k ⊕ Fin m, ContinuousOn (fun x : ℝ × ConfigurationVector (n + 1) k m =>
      (fderiv ℝ (K.patch p).symm (patchPosition p x.2)).comp (patchPosition p)) U := fun p =>
    (K.continuousOn_patchVelocity p).comp continuousOn_snd hU
  exact (ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM.comp_continuousOn
    (((ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp_continuousOn
      ((hL p).prodMk (hL p'))).prod_mapL ℝ
      (continuousOn_const (c := ContinuousLinearMap.id ℝ ℝ)))).clm_apply
    (hσ.comp ((((K.continuousOn_symm_patchPosition p).comp continuousOn_snd hU).prodMk
      ((K.continuousOn_symm_patchPosition p').comp continuousOn_snd hU)).prodMk continuousOn_fst)
      fun x hx => ⟨⟨hx.2.1, (hx.2.2 p).2, (hx.2.2 p').2⟩, hx.1⟩)

end QuantisationTheory.BVBFV.ClusterLimit

end
