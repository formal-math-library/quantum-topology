/-
One bulk point integrated out in the half space.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.BulkPoint.ConeZone
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.BulkPoint.Reduction

/-!
# One bulk point integrated out in the half space

At vanishing scales of a tree the half space of the new point is cut up by levels: the ball of
radius a large multiple of the scale about the centre of a level, less those of its children.  In
units of the level this is the part away from the children and the parts near each of them.  So
integrating out one point by a weight with compact support keeps logarithmic corners, and the
integral converges absolutely at every configuration.  Forms are required to see velocities of the
points on the hyperplane through their projections alone, as coordinates of trees do.

## Main results

* `QuantisationTheory.BVBFV.integrableOn_fibreIntegrand`: the integral converges.
* `QuantisationTheory.BVBFV.isHalfSpaceLogForm_halfSpaceFibre`: **it has logarithmic corners**.
* `QuantisationTheory.BVBFV.halfSpaceFibre_compContinuousLinearMap_wallTangent`: it sees velocities
  of points on the hyperplane through their projections again.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function MeasureTheory
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {P : Type} [DecidableEq P] [Fintype P] {wall : Finset P} {n q : ℕ}
  {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} {ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
  {Ω : (Option P → EuclideanSpace ℝ (Fin (n + 1))) →
    (Option P → EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin (q + (n + 1))]→L[ℝ] ℝ}

namespace ModelTree

variable (𝒯 : ModelTree P wall) {E : WithTop (PointCluster P)} {c : TreeCoords P n}

/-- The cut-off of the ball of a cluster in the half space. -/
def ballCutoff (K : ℝ) (B : PointCluster P) (c : TreeCoords P n)
    (u : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  unitBump n ((K * 𝒯.ratio B ⊤ c)⁻¹ • (u - 𝒯.offset B ⊤ c))

/-- The cut-off of a level less its children in the half space. -/
def levelRegion (E : WithTop (PointCluster P)) (K : ℝ) (c : TreeCoords P n)
    (u : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  (E.recTopCoe 1 fun Q => 𝒯.ballCutoff K Q c u) -
    ∑ B ∈ 𝒯.nodes.filter (fun B => 𝒯.upperLevel B = E), 𝒯.ballCutoff K B c u

/-- The clusters of the tree and the whole space. -/
def levels : Finset (WithTop (PointCluster P)) :=
  insert ⊤ (𝒯.nodes.image ((↑) : PointCluster P → WithTop (PointCluster P)))

omit [Fintype P] in
theorem isTreeLevel_of_mem_levels (hE : E ∈ 𝒯.levels) : 𝒯.IsTreeLevel E := by
  rintro Q rfl
  simpa [levels] using hE

/-- **The regions cover the half space once.** -/
theorem sum_levelRegion (K : ℝ) (c : TreeCoords P n) (u : EuclideanSpace ℝ (Fin (n + 1))) :
    ∑ E ∈ 𝒯.levels, 𝒯.levelRegion E K c u = 1 := by
  have hmaps : ∀ B ∈ 𝒯.nodes, 𝒯.upperLevel B ∈ 𝒯.levels := fun B hB => by
    rcases 𝒯.upperLevel_spec (𝒯.node_mem_items hB) with ⟨h, -⟩ | ⟨Q, hQ, -, h, -⟩
    · simp [levels, h]
    · simp [levels, h, hQ]
  simp only [levelRegion]
  rw [Finset.sum_sub_distrib, Finset.sum_fiberwise_of_maps_to hmaps, levels,
    Finset.sum_insert (by simp), Finset.sum_image fun _ _ _ _ h => WithTop.coe_inj.1 h]
  simp

/-- **The substitution** of the vector in units of a level. -/
theorem setIntegral_levelPoint {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hc : ∀ B ∈ 𝒯.nodes, 0 < c.1 B) (f : EuclideanSpace ℝ (Fin (n + 1)) → W) :
    (∫ u in {u | 0 < u 0}, f u) =
        ∫ v in 𝒯.levelSet E c, 𝒯.levelScale E c ^ (n + 1) • f (𝒯.levelPoint E c v) ∧
      (IntegrableOn f {u | 0 < u 0} ↔ IntegrableOn
        (fun v => 𝒯.levelScale E c ^ (n + 1) • f (𝒯.levelPoint E c v)) (𝒯.levelSet E c)) := by
  have hR := 𝒯.levelScale_pos hc E
  have himage : 𝒯.levelPoint E c '' 𝒯.levelSet E c = {u | 0 < u 0} := by
    refine subset_antisymm (image_subset_iff.2 fun v hv => hv) fun u hu => ?_
    refine ⟨(𝒯.levelScale E c)⁻¹ • (u - 𝒯.levelCentre E c), ?_, ?_⟩
    · rw [levelSet, mem_ofPred_eq, levelPoint, smul_smul, mul_inv_cancel₀ hR.ne', one_smul,
        add_sub_cancel]
      exact hu
    · simp [levelPoint, smul_smul, mul_inv_cancel₀ hR.ne']
  have hinj : InjOn (𝒯.levelPoint E c) (𝒯.levelSet E c) := fun v _ v' _ h =>
    (smul_right_injective _ hR.ne') (add_left_cancel h)
  have hderiv : ∀ v ∈ 𝒯.levelSet E c, HasFDerivWithinAt (𝒯.levelPoint E c)
      (𝒯.levelScale E c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1))))
      (𝒯.levelSet E c) v := fun v _ =>
    (((hasFDerivAt_id v).const_smul (𝒯.levelScale E c)).const_add
      (𝒯.levelCentre E c)).hasFDerivWithinAt
  have hdet : |(𝒯.levelScale E c •
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1)))).det| =
        𝒯.levelScale E c ^ (n + 1) := by
    rw [ContinuousLinearMap.det]
    simp [LinearMap.det_smul, abs_of_pos hR]
  rw [← himage, integral_image_eq_integral_abs_det_fderiv_smul volume
      (𝒯.measurableSet_levelSet E c) hderiv hinj,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      (𝒯.measurableSet_levelSet E c) hderiv hinj, hdet]
  exact ⟨rfl, Iff.rfl⟩

/-- In units of the level the region is the part away from the children and those near them. -/
theorem levelRegion_levelPoint (hE : 𝒯.IsTreeLevel E) {δ K : ℝ} (hK : 0 < K)
    (hc : ∀ B ∈ 𝒯.nodes, 0 < c.1 B) (hδ : 0 < δ)
    (hbig : ∀ A ∈ 𝒯.levelChildren E, ‖placedPosition c A‖ + 2 * δ ≤ K)
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    𝒯.levelRegion E K c (𝒯.levelPoint E c v) =
      𝒯.farWeight E δ K c v + ∑ A ∈ 𝒯.levelChildren E, 𝒯.nearWeight A δ K c v := by
  have hball : ∀ B ∈ 𝒯.nodes.filter (fun B => 𝒯.upperLevel B = E),
      𝒯.ballCutoff K B c (𝒯.levelPoint E c v) = 𝒯.innerCutoff B K c v := by
    intro B hB
    obtain ⟨hBn, hup⟩ := Finset.mem_filter.1 hB
    have hoff := 𝒯.offset_upperLevel (n := n) (𝒯.node_mem_items hBn) c
    have hrat := 𝒯.ratio_upperLevel (n := n) hBn c
    rw [hup] at hoff hrat
    have hle : (B : WithTop (PointCluster P)) ≤ E := hup ▸ 𝒯.le_upperLevel B
    rw [ballCutoff, innerCutoff, if_pos hBn]
    rcases eq_or_ne_top E with rfl | ⟨Q, rfl⟩
    · rw [hoff, hrat, levelPoint, levelCentre, levelScale]
      simp
    · have hne : B.1.Nonempty := 𝒯.nonempty_fst B hBn
      have e1 := 𝒯.offset_add_ratio_smul_offset (n := n) hne (WithTop.coe_le_coe.1 hle) le_top c
      have e2 := 𝒯.ratio_mul_ratio (n := n) (WithTop.coe_le_coe.1 hle) le_top c
      rw [hoff] at e1
      rw [hrat] at e2
      have hR : (0 : ℝ) < 𝒯.ratio Q ⊤ c := 𝒯.ratio_pos hc
      congr 1
      rw [← e1, ← e2, levelPoint, levelCentre, levelScale, WithTop.recTopCoe_coe,
        WithTop.recTopCoe_coe, add_sub_add_left_eq_sub, ← smul_sub, smul_smul]
      congr 1
      field_simp
  have hlevel : (E.recTopCoe 1 fun Q => 𝒯.ballCutoff K Q c (𝒯.levelPoint E c v)) =
      levelCutoff E K v := by
    rcases eq_or_ne_top E with rfl | ⟨Q, rfl⟩
    · rfl
    · have hR : (0 : ℝ) < 𝒯.ratio Q ⊤ c := 𝒯.ratio_pos hc
      simp only [WithTop.recTopCoe_coe, ballCutoff, levelCutoff, levelPoint, levelCentre,
        levelScale, add_sub_cancel_left, smul_smul]
      congr 2
      field_simp
  have hinner : ∑ A ∈ 𝒯.levelChildren E, 𝒯.innerCutoff A K c v =
      ∑ B ∈ 𝒯.nodes.filter (fun B => 𝒯.upperLevel B = E), 𝒯.innerCutoff B K c v := by
    refine (Finset.sum_subset (fun B hB => ?_) fun A hA hA' => ?_).symm
    · exact 𝒯.mem_levelChildren.2
        ⟨𝒯.node_mem_items (Finset.mem_filter.1 hB).1, (Finset.mem_filter.1 hB).2⟩
    · refine if_neg fun hAn => hA' (Finset.mem_filter.2 ⟨hAn, (𝒯.mem_levelChildren.1 hA).2⟩)
  have hsub : ∀ A ∈ 𝒯.levelChildren E,
      levelCutoff E K v * childCutoff δ A c v = childCutoff δ A c v := by
    intro A hA
    by_cases h : 2 ≤ ‖δ⁻¹ • (v - placedPosition c A)‖
    · simp [childCutoff, unitBump_eq_zero h]
    rw [not_le, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hδ, inv_mul_lt_iff₀ hδ] at h
    suffices levelCutoff E K v = 1 by rw [this, one_mul]
    rcases eq_or_ne_top E with rfl | ⟨Q, rfl⟩
    · rfl
    · refine unitBump_eq_one ?_
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hK, inv_mul_le_iff₀ hK, mul_one]
      linarith [norm_le_norm_add_norm_sub' v (placedPosition c A), hbig A hA,
        norm_sub_rev v (placedPosition c A)]
  rw [levelRegion, hlevel, Finset.sum_congr rfl hball, farWeight, mul_sub, mul_one, Finset.mul_sum,
    Finset.sum_congr rfl hsub]
  simp only [nearWeight, Finset.sum_sub_distrib, hinner]
  ring

/-- **The integral over the new point at vanishing scales.** -/
theorem exists_isLogSmoothOn_pulledIntegral
    (hΩ : IsHalfSpaceLogForm (wall.map Embedding.some) U Ω) (hρ : ContDiff ℝ ∞ ρ)
    (hρc : HasCompactSupport ρ) (hρU : tsupport ρ ⊆ U) {c₀ : TreeCoords P n}
    (hc₀ : 𝒯.IsAdmissible c₀) (hzero : ∀ B ∈ 𝒯.nodes, c₀.1 B = 0)
    (hU : ∀ i, 𝒯.position c₀ i ∈ U) :
    ∃ V : Set (TreeCoords P n), IsOpen V ∧ c₀ ∈ V ∧
      (∀ c ∈ V ∩ 𝒯.positiveCoords n,
        IntegrableOn (fun u => 𝒯.pulledIntegrand ρ Ω c u) {u | 0 < u 0}) ∧
      IsLogSmoothOn 𝒯.scaleLog V (V ∩ 𝒯.positiveCoords n) fun c =>
        ∫ u in {u | 0 < u 0}, 𝒯.pulledIntegrand ρ Ω c u := by
  classical
  obtain ⟨hd, -⟩ := (𝒯.isAdmissible_iff_of_eq_zero hzero).1 hc₀
  have hsep : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ A ∈ 𝒯.items, ∀ B ∈ 𝒯.items, A ≠ B →
      𝒯.upperLevel A = 𝒯.upperLevel B →
        3 * δ ≤ ‖placedPosition c₀ A - placedPosition c₀ B‖ := by
    refine (Finset.eventually_all _).2 fun A hA => (Finset.eventually_all _).2 fun B hB => ?_
    by_cases h : A ≠ B ∧ 𝒯.upperLevel A = 𝒯.upperLevel B
    · have hpos := norm_pos_iff.2 (sub_ne_zero.2 (hd A hA B hB h.1 h.2))
      filter_upwards [Ioo_mem_nhdsGT (div_pos hpos (three_pos (α := ℝ)))] with δ hδ _ _
      have := hδ.2
      rw [lt_div_iff₀ three_pos] at this
      linarith
    · exact Eventually.of_forall fun δ h1 h2 => absurd ⟨h1, h2⟩ h
  have hnear : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ A ∈ 𝒯.items, ∀ᶠ K in atTop,
      ∃ V : Set (TreeCoords P n), IsOpen V ∧ c₀ ∈ V ∧
        (∀ c ∈ V ∩ 𝒯.positiveCoords n, IntegrableOn
          (fun v => 𝒯.nearWeight A δ K c v • 𝒯.levelIntegrand ρ Ω (𝒯.upperLevel A) c v)
          (𝒯.levelSet (𝒯.upperLevel A) c)) ∧
        IsLogSmoothOn 𝒯.scaleLog V (V ∩ 𝒯.positiveCoords n) fun c =>
          ∫ v in 𝒯.levelSet (𝒯.upperLevel A) c,
            𝒯.nearWeight A δ K c v • 𝒯.levelIntegrand ρ Ω (𝒯.upperLevel A) c v :=
    (Finset.eventually_all _).2 fun A hA => 𝒯.exists_isLogSmoothOn_nearPart
      (𝒯.isTreeLevel_upperLevel hA) hA rfl hΩ hρ hc₀ hzero hU
  obtain ⟨δ, ⟨hδsep, hδnear⟩, hδ⟩ :=
    ((hsep.and hnear).and self_mem_nhdsWithin).exists
  have hbig : ∀ᶠ K in atTop, 0 < K ∧ ∀ A ∈ 𝒯.items, ‖placedPosition c₀ A‖ + 2 * δ < K :=
    (eventually_gt_atTop 0).and ((Finset.eventually_all _).2 fun A _ => eventually_gt_atTop _)
  obtain ⟨K, hKnear, hK, hKbig⟩ :=
    (((Finset.eventually_all _).2 hδnear).and hbig).exists
  choose V hV hcV hint hlog using hKnear
  have hfar := fun E (hE : E ∈ 𝒯.levels) => 𝒯.exists_isLogSmoothOn_farPart (δ := δ) (K := K)
    (𝒯.isTreeLevel_of_mem_levels hE) hΩ hρ hρc hρU hc₀ hzero hU hδ hK fun A hA B hB hne =>
      hδsep A (𝒯.mem_levelChildren.1 hA).1 B (𝒯.mem_levelChildren.1 hB).1 hne
        ((𝒯.mem_levelChildren.1 hA).2.trans (𝒯.mem_levelChildren.1 hB).2.symm)
  choose Vf hVf hcVf hintf hlogf using hfar
  have hev : ∀ᶠ c in 𝓝 c₀, (∀ A ∈ 𝒯.items, ‖placedPosition c A‖ + 2 * δ ≤ K) ∧
      (∀ A : {A // A ∈ 𝒯.items}, c ∈ V A.1 A.2) ∧
        ∀ E : {E // E ∈ 𝒯.levels}, c ∈ Vf E.1 E.2 :=
    ((Finset.eventually_all _).2 fun A hA =>
      (((contDiff_placedPosition A).continuous.norm.add continuous_const).tendsto c₀
        |>.eventually (gt_mem_nhds (hKbig A hA))).mono fun c hc => le_of_lt hc).and
      ((eventually_all.2 fun A : {A // A ∈ 𝒯.items} =>
          Filter.eventually_iff.2 ((hV A.1 A.2).mem_nhds (hcV A.1 A.2))).and
        (eventually_all.2 fun E : {E // E ∈ 𝒯.levels} =>
          Filter.eventually_iff.2 ((hVf E.1 E.2).mem_nhds (hcVf E.1 E.2))))
  obtain ⟨O, hO, hOo, hcO⟩ := eventually_nhds_iff.1 hev
  -- the part of a level
  have hpart : ∀ E ∈ 𝒯.levels, ∀ c ∈ O ∩ 𝒯.positiveCoords n,
      IntegrableOn (fun u => 𝒯.levelRegion E K c u • 𝒯.pulledIntegrand ρ Ω c u) {u | 0 < u 0} ∧
      ∫ u in {u | 0 < u 0}, 𝒯.levelRegion E K c u • 𝒯.pulledIntegrand ρ Ω c u =
        (∫ v in 𝒯.levelSet E c, 𝒯.farWeight E δ K c v • 𝒯.levelIntegrand ρ Ω E c v) +
          ∑ A ∈ 𝒯.levelChildren E, ∫ v in 𝒯.levelSet (𝒯.upperLevel A) c,
            𝒯.nearWeight A δ K c v • 𝒯.levelIntegrand ρ Ω (𝒯.upperLevel A) c v := by
    intro E hE c hc
    obtain ⟨hb, hVmem, hVfmem⟩ := hO c hc.1
    have h := 𝒯.setIntegral_levelPoint (E := E) hc.2.2
      fun u => 𝒯.levelRegion E K c u • 𝒯.pulledIntegrand ρ Ω c u
    have heq : (fun v => 𝒯.levelScale E c ^ (n + 1) •
        (𝒯.levelRegion E K c (𝒯.levelPoint E c v) •
          𝒯.pulledIntegrand ρ Ω c (𝒯.levelPoint E c v))) = fun v =>
        𝒯.farWeight E δ K c v • 𝒯.levelIntegrand ρ Ω E c v +
          ∑ A ∈ 𝒯.levelChildren E, 𝒯.nearWeight A δ K c v • 𝒯.levelIntegrand ρ Ω E c v := by
      funext v
      rw [← Finset.sum_smul, ← add_smul, ← 𝒯.levelRegion_levelPoint (𝒯.isTreeLevel_of_mem_levels hE)
        hK hc.2.2 hδ (fun A hA => hb A (𝒯.mem_levelChildren.1 hA).1), levelIntegrand, smul_comm]
    have hA : ∀ A ∈ 𝒯.levelChildren E, IntegrableOn
        (fun v => 𝒯.nearWeight A δ K c v • 𝒯.levelIntegrand ρ Ω E c v) (𝒯.levelSet E c) ∧
        ∫ v in 𝒯.levelSet E c, 𝒯.nearWeight A δ K c v • 𝒯.levelIntegrand ρ Ω E c v =
          ∫ v in 𝒯.levelSet (𝒯.upperLevel A) c,
            𝒯.nearWeight A δ K c v • 𝒯.levelIntegrand ρ Ω (𝒯.upperLevel A) c v := fun A hA => by
      obtain ⟨hAi, rfl⟩ := 𝒯.mem_levelChildren.1 hA
      exact ⟨hint A hAi c ⟨hVmem ⟨A, hAi⟩, hc.2⟩, rfl⟩
    have hF := hintf E hE c ⟨hVfmem ⟨E, hE⟩, hc.2⟩
    rw [heq] at h
    refine ⟨h.2.2 (hF.add (integrable_finsetSum _ fun A hA' => (hA A hA').1)), ?_⟩
    rw [h.1, integral_add hF (integrable_finsetSum _ fun A hA' => (hA A hA').1),
      integral_finsetSum _ fun A hA' => (hA A hA').1]
    exact congrArg _ (Finset.sum_congr rfl fun A hA' => (hA A hA').2)
  have hone : ∀ c, (fun u => ∑ E ∈ 𝒯.levels, 𝒯.levelRegion E K c u • 𝒯.pulledIntegrand ρ Ω c u) =
      fun u => 𝒯.pulledIntegrand ρ Ω c u := fun c => funext fun u => by
    rw [← Finset.sum_smul, sum_levelRegion, one_smul]
  refine ⟨O, hOo, hcO, fun c hc => ?_, ?_⟩
  · rw [← hone c]
    exact integrable_finsetSum _ fun E hE => (hpart E hE c hc).1
  refine (IsLogSmoothOn.finsetSum 𝒯.levels fun E hE => ((hlogf E hE).mono
    (fun c hc => (hO c hc).2.2 ⟨E, hE⟩) fun c hc => ⟨(hO c hc.1).2.2 ⟨E, hE⟩, hc.2⟩).add
      (IsLogSmoothOn.finsetSum (𝒯.levelChildren E) fun A hA =>
        (hlog A (𝒯.mem_levelChildren.1 hA).1).mono
          (fun c hc => (hO c hc).2.1 ⟨A, (𝒯.mem_levelChildren.1 hA).1⟩)
          fun c hc => ⟨(hO c hc.1).2.1 ⟨A, (𝒯.mem_levelChildren.1 hA).1⟩, hc.2⟩)).congr
    fun c hc => ?_
  rw [← hone c, integral_finsetSum _ fun E hE => (hpart E hE c hc).1]
  exact Finset.sum_congr rfl fun E hE => (hpart E hE c hc).2

end ModelTree

/-- The integrand sees velocities of points on the hyperplane through their projections. -/
theorem fibreIntegrand_compContinuousLinearMap_wallTangent
    (hwall : ∀ X, (Ω X).compContinuousLinearMap (wallTangent (wall.map Embedding.some) n) = Ω X)
    (X : P → EuclideanSpace ℝ (Fin (n + 1))) (u : EuclideanSpace ℝ (Fin (n + 1))) :
    (fibreIntegrand ρ Ω X u).compContinuousLinearMap (wallTangent wall n) =
      fibreIntegrand ρ Ω X u := by
  ext v
  simp only [fibreIntegrand, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.smul_apply, _root_.BVBFV.frameContraction_apply, smul_eq_mul]
  congr 1
  conv_rhs => rw [← hwall, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext a
  refine Fin.addCases (fun i => ?_) (fun l => ?_) a <;> funext o <;> cases o with
  | none => simp [oldPointsInclusion, wallTangent, newPointFrame]
  | some j =>
    by_cases h : j ∈ wall <;> simp [oldPointsInclusion, wallTangent, newPointFrame, h]

/-- **The fibre integral sees velocities of points on the hyperplane through their
projections.** -/
theorem halfSpaceFibre_compContinuousLinearMap_wallTangent
    (hwall : ∀ X, (Ω X).compContinuousLinearMap (wallTangent (wall.map Embedding.some) n) = Ω X)
    (X : P → EuclideanSpace ℝ (Fin (n + 1))) :
    (halfSpaceFibre ρ Ω X).compContinuousLinearMap (wallTangent wall n) =
      halfSpaceFibre ρ Ω X := by
  by_cases h : IntegrableOn (fun u => fibreIntegrand ρ Ω X u) {u | 0 < u 0}
  · refine ((ContinuousAlternatingMap.compContinuousLinearMapCLM
      (wallTangent wall n)).integral_comp_comm h).symm.trans ?_
    exact integral_congr_ae (ae_of_all _ fun u =>
      fibreIntegrand_compContinuousLinearMap_wallTangent hwall X u)
  · rw [halfSpaceFibre, integral_undef h]
    ext v
    simp

/-- **The integral over the new point converges** at every configuration in the open set. -/
theorem integrableOn_fibreIntegrand
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) (hρU : tsupport ρ ⊆ U)
    (hΩ : IsHalfSpaceLogForm (wall.map Embedding.some) U Ω)
    (hwall : ∀ X, (Ω X).compContinuousLinearMap (wallTangent (wall.map Embedding.some) n) = Ω X)
    {X : P → EuclideanSpace ℝ (Fin (n + 1))} (hX : ∀ i, X i ∈ U)
    (hbulk : ∀ i ∉ wall, 0 < X i 0) (hwall0 : ∀ i ∈ wall, X i 0 = 0) (hinj : Injective X) :
    IntegrableOn (fun u => fibreIntegrand ρ Ω X u) {u | 0 < u 0} := by
  classical
  let 𝒯 : ModelTree P wall := ⟨∅, by simp, by simp, by simp, by simp⟩
  let L : (P → EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ] TreeCoords P n :=
    (0 : _ →L[ℝ] (PointCluster P → ℝ)).prod (ContinuousLinearMap.pi fun A =>
      if h : ∃ i, leafCluster wall i = A then ContinuousLinearMap.proj h.choose else 0)
  have hnodes : ∀ B, B ∉ 𝒯.nodes := fun B => Finset.notMem_empty B
  have hupper : ∀ i, 𝒯.upperLevel (leafCluster wall i) = ⊤ := fun i => by
    rcases 𝒯.upperLevel_spec (𝒯.leafCluster_mem_items i) with ⟨h, -⟩ | ⟨Q, hQ, -⟩
    exacts [h, absurd hQ (hnodes Q)]
  have hplaced : ∀ Y i, placedPosition (L Y) (leafCluster wall i) =
      if i ∈ wall then hyperplaneProjection n (Y i) else Y i := by
    intro Y i
    have h : ∃ j, leafCluster wall j = leafCluster wall i := ⟨i, rfl⟩
    have hc : h.choose = i := by
      simpa [leafCluster] using congrArg Prod.fst h.choose_spec
    have : (L Y).2 (leafCluster wall i) = Y i := by simp [L, hc]
    rw [placedPosition, this]
    simp [leafCluster]
  have hposition : ∀ c : TreeCoords P n,
      𝒯.position c = fun i => placedPosition c (leafCluster wall i) := fun c => funext fun i => by
    rw [ModelTree.position, ← hupper i, 𝒯.offset_upperLevel (𝒯.leafCluster_mem_items i)]
  have hself : ∀ i, placedPosition (L X) (leafCluster wall i) = X i := fun i => by
    rw [hplaced]
    split_ifs with h
    exacts [hyperplaneProjection_eq_self (hwall0 i h), rfl]
  have hpos : 𝒯.position (L X) = X := (hposition _).trans (funext hself)
  have hzero : ∀ B ∈ 𝒯.nodes, (L X).1 B = 0 := fun B hB => absurd hB (hnodes B)
  have hitems : ∀ A ∈ 𝒯.items, ∃ i, leafCluster wall i = A := fun A hA =>
    (𝒯.mem_items.1 hA).resolve_left (hnodes A)
  have hadm : 𝒯.IsAdmissible (L X) :=
    (𝒯.isAdmissible_iff_of_eq_zero hzero).2 ⟨fun A hA B hB hne _ => by
      obtain ⟨i, rfl⟩ := hitems A hA
      obtain ⟨j, rfl⟩ := hitems B hB
      rw [hself, hself]
      exact fun h => hne (congrArg _ (hinj h)), fun A hA hA2 _ => by
      obtain ⟨i, rfl⟩ := hitems A hA
      rw [hself]
      exact hbulk i fun hi => by simp [leafCluster, hi] at hA2⟩
  obtain ⟨V, -, hV, hint, -⟩ := 𝒯.exists_isLogSmoothOn_pulledIntegral hΩ hρ hρc hρU hadm hzero
    fun i => by rw [hpos]; exact hX i
  have h := (ContinuousAlternatingMap.compContinuousLinearMapCLM L).integrable_comp
    (hint (L X) ⟨hV, hadm, fun B hB => absurd hB (hnodes B)⟩)
  have hderiv : (fderiv ℝ 𝒯.position (L X)).comp L = wallTangent wall n := by
    have hd := ((contDiff_pi.2 𝒯.contDiff_position).differentiable (by simp) (L X)).hasFDerivAt.comp
      X L.hasFDerivAt
    refine hd.unique ?_
    have : 𝒯.position ∘ L = wallTangent wall n := funext fun Y => by
      rw [comp_apply, hposition]
      funext i
      rw [hplaced]
      by_cases hi : i ∈ wall <;> simp [wallTangent, hi]
    rw [this]
    exact (wallTangent wall n).hasFDerivAt
  refine h.congr (ae_of_all _ fun u => ?_)
  dsimp only
  conv_rhs => rw [← fibreIntegrand_compContinuousLinearMap_wallTangent hwall X u, ← hderiv]
  simp only [ModelTree.pulledIntegrand, hpos]
  ext v
  simp
  rfl

/-- **Integrating out one bulk point keeps logarithmic corners.** -/
theorem isHalfSpaceLogForm_halfSpaceFibre (hU : IsOpen U)
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) (hρU : tsupport ρ ⊆ U)
    (hΩ : IsHalfSpaceLogForm (wall.map Embedding.some) U Ω)
    (hwall : ∀ X, (Ω X).compContinuousLinearMap (wallTangent (wall.map Embedding.some) n) = Ω X) :
    IsHalfSpaceLogForm wall U (halfSpaceFibre ρ Ω) := by
  refine isHalfSpaceLogForm_of_eq_zero fun 𝒯 c₀ hc₀ hzero hpos => ?_
  obtain ⟨V, hV, hcV, hint, hlog⟩ :=
    𝒯.exists_isLogSmoothOn_pulledIntegral hΩ hρ hρc hρU hc₀ hzero hpos
  have hOo : IsOpen (⋂ i, {c | 𝒯.position (n := n) c i ∈ U}) :=
    isOpen_iInter_of_finite fun i => hU.preimage (𝒯.contDiff_position i).continuous
  refine ⟨V ∩ ⋂ i, {c | 𝒯.position c i ∈ U}, hV.inter hOo, ⟨hcV, mem_iInter.2 hpos⟩,
    (hlog.mono inter_subset_left fun c hc => ⟨hc.1.1, hc.2⟩).congr fun c hc => ?_⟩
  have hmem : ∀ i, 𝒯.position c i ∈ U := mem_iInter.1 hc.1.2
  have hfib : IntegrableOn (fun u => fibreIntegrand ρ Ω (𝒯.position c) u) {u | 0 < u 0} :=
    integrableOn_fibreIntegrand (X := 𝒯.position c) hρ hρc hρU hΩ hwall hmem
      (fun i hi => 𝒯.position_apply_zero_pos hc.2.1 hc.2.2 hi)
      (fun i hi => 𝒯.position_apply_zero_of_mem hi c) (𝒯.position_injective hc.2.1 hc.2.2)
  have e := (ContinuousAlternatingMap.compContinuousLinearMapCLM (F := ℝ) (ι := Fin q)
    (fderiv ℝ 𝒯.position c)).integral_comp_comm hfib
  simp only [ContinuousAlternatingMap.compContinuousLinearMapCLM_apply] at e
  simp only [ModelTree.pullbackForm, ModelTree.pulledIntegrand, halfSpaceFibre]
  exact e.symm

end QuantisationTheory.BVBFV

end
