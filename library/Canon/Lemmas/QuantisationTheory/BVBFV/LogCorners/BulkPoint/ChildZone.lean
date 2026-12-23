/-
The integral over the new point away from the children of a level.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.BulkPoint.Contraction

/-!
# The integral away from the children of a level

In units of a level, the new point ranges over a bounded set, or the compact support of the weight
for the whole space.  Away from fixed small balls about the children of the level the integral over
it is smooth up to the logarithms of the scales and converges absolutely.

## Main definitions

* `QuantisationTheory.BVBFV.ModelTree.levelChildren`: the children of a level.
* `QuantisationTheory.BVBFV.ModelTree.farWeight`: the cut-off away from them.

## Main results

* `QuantisationTheory.BVBFV.ModelTree.exists_isLogSmoothOn_farPart`: the integral.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function MeasureTheory
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- Sets agreeing where a function does not vanish give it the same indicator. -/
theorem indicator_eq_indicator_of_iff {α β : Type*} [Zero β] {f : α → β} {s t : Set α}
    (h : ∀ x, f x ≠ 0 → (x ∈ s ↔ x ∈ t)) : s.indicator f = t.indicator f := by
  funext x
  by_cases hx : f x = 0
  · simp [indicator, hx]
  · by_cases hs : x ∈ s
    · rw [indicator_of_mem hs, indicator_of_mem ((h x hx).1 hs)]
    · rw [indicator_of_notMem hs, indicator_of_notMem fun ht => hs ((h x hx).2 ht)]

/-- An integral over a set agreeing with another where the integrand does not vanish. -/
theorem integral_eq_and_integrableOn_iff {α W : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : α → W} {s t : Set α} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (h : ∀ x, f x ≠ 0 → (x ∈ s ↔ x ∈ t)) :
    ∫ x in s, f x ∂μ = ∫ x in t, f x ∂μ ∧ (IntegrableOn f s μ ↔ IntegrableOn f t μ) := by
  rw [← integral_indicator hs, ← integral_indicator ht, ← integrable_indicator_iff hs,
    ← integrable_indicator_iff ht, indicator_eq_indicator_of_iff h]
  exact ⟨rfl, Iff.rfl⟩

variable {P : Type} [DecidableEq P] [Fintype P] {wall : Finset P} {n q : ℕ}
  {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} {ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
  {Ω : (Option P → EuclideanSpace ℝ (Fin (n + 1))) →
    (Option P → EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin (q + (n + 1))]→L[ℝ] ℝ}

namespace ModelTree

variable (𝒯 : ModelTree P wall) {E : WithTop (PointCluster P)}

/-- The children of a level. -/
def levelChildren (E : WithTop (PointCluster P)) : Finset (PointCluster P) :=
  𝒯.items.filter fun A => 𝒯.upperLevel A = E

/-- The cut-off equal to one near a child. -/
def childCutoff (δ : ℝ) (A : PointCluster P) (c : TreeCoords P n)
    (v : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  unitBump n (δ⁻¹ • (v - placedPosition c A))

/-- The cut-off of a level, one for the whole space. -/
def levelCutoff (E : WithTop (PointCluster P)) (K : ℝ) (v : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  E.recTopCoe 1 fun _ => unitBump n (K⁻¹ • v)

/-- The cut-off of a level away from its children. -/
def farWeight (E : WithTop (PointCluster P)) (δ K : ℝ) (c : TreeCoords P n)
    (v : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  levelCutoff E K v * (1 - ∑ A ∈ 𝒯.levelChildren E, childCutoff δ A c v)

/-- The vectors giving points above the hyperplane. -/
def levelSet (E : WithTop (PointCluster P)) (c : TreeCoords P n) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {v | 0 < 𝒯.levelPoint E c v 0}

theorem mem_levelChildren {A : PointCluster P} :
    A ∈ 𝒯.levelChildren E ↔ A ∈ 𝒯.items ∧ 𝒯.upperLevel A = E :=
  Finset.mem_filter

omit [DecidableEq P] in
theorem contDiff_childCutoff (δ : ℝ) (A : PointCluster P) :
    ContDiff ℝ ∞ fun z : TreeCoords P n × EuclideanSpace ℝ (Fin (n + 1)) =>
      childCutoff δ A z.1 z.2 :=
  (unitBump n).contDiff.comp
    ((contDiff_snd.sub ((contDiff_placedPosition A).comp contDiff_fst)).const_smul δ⁻¹)

theorem contDiff_farWeight (E : WithTop (PointCluster P)) (δ K : ℝ) :
    ContDiff ℝ ∞ fun z : TreeCoords P n × EuclideanSpace ℝ (Fin (n + 1)) =>
      𝒯.farWeight E δ K z.1 z.2 := by
  refine ContDiff.mul ?_ (contDiff_const.sub (ContDiff.sum fun A _ => contDiff_childCutoff δ A))
  cases E
  · exact contDiff_const
  · exact (unitBump n).contDiff.comp (contDiff_snd.const_smul K⁻¹)

theorem measurableSet_levelSet (E : WithTop (PointCluster P)) (c : TreeCoords P n) :
    MeasurableSet (𝒯.levelSet E c) :=
  (isOpen_lt continuous_const (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous).comp
    ((𝒯.contDiff_levelPoint E).continuous.comp (Continuous.prodMk_right c)))).measurableSet

omit [Fintype P] [DecidableEq P] in
theorem measurableSet_levelDomain (E : WithTop (PointCluster P)) :
    MeasurableSet (levelDomain (n := n) E) := by
  by_cases h : ∀ Q : PointCluster P, E = Q → Q.2 = true
  · rw [show levelDomain (n := n) E = {v | 0 < v 0} from ext fun v =>
      ⟨fun hv => hv h, fun hv _ => hv⟩]
    exact (isOpen_lt continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous).measurableSet
  · rw [show levelDomain (n := n) E = univ from eq_univ_of_forall fun v hv => absurd hv h]
    exact MeasurableSet.univ

/-- Where the level is bound to the hyperplane the height is that of the vector times the scale. -/
theorem levelPoint_apply_zero (hflat : ∀ Q : PointCluster P, E = Q → Q.2 = true)
    (c : TreeCoords P n) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    𝒯.levelPoint E c v 0 = 𝒯.levelScale E c * v 0 := by
  rcases eq_or_ne_top E with rfl | ⟨Q, rfl⟩
  · simp [levelPoint, levelCentre, levelScale]
  · simp [levelPoint, levelCentre, levelScale, 𝒯.offset_apply_zero (hflat Q rfl)]

theorem levelIntegrand_eq (hE : 𝒯.IsTreeLevel E) (c : TreeCoords P n)
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    𝒯.levelIntegrand ρ Ω E c v = ρ (𝒯.levelPoint E c v) • contractParameters
      (configurationPullback Ω (𝒯.levelConfiguration E) (c, v))
      (ContinuousLinearMap.id ℝ _) := by
  have h := 𝒯.det_smul_levelIntegrand (ρ := ρ) (Ω := Ω) hE
    (f := fun z : TreeCoords P n × EuclideanSpace ℝ (Fin (n + 1)) => z.2) contDiff_snd (z := (c, v))
  simp only at h
  rw [← h, show fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (n + 1)) => y) v =
    ContinuousLinearMap.id ℝ _ from fderiv_fun_id]
  simp [ContinuousLinearMap.det]

/-- **The integral away from the children.** -/
theorem exists_isLogSmoothOn_farPart (hE : 𝒯.IsTreeLevel E)
    (hΩ : IsHalfSpaceLogForm (wall.map Embedding.some) U Ω) (hρ : ContDiff ℝ ∞ ρ)
    (hρc : HasCompactSupport ρ) (hρU : tsupport ρ ⊆ U) {c₀ : TreeCoords P n}
    (hc₀ : 𝒯.IsAdmissible c₀) (hzero : ∀ B ∈ 𝒯.nodes, c₀.1 B = 0)
    (hU : ∀ i, 𝒯.position c₀ i ∈ U) {δ K : ℝ} (hδ : 0 < δ) (hK : 0 < K)
    (hsep : ∀ A ∈ 𝒯.levelChildren E, ∀ B ∈ 𝒯.levelChildren E, A ≠ B →
      3 * δ ≤ ‖placedPosition c₀ A - placedPosition c₀ B‖) :
    ∃ V : Set (TreeCoords P n), IsOpen V ∧ c₀ ∈ V ∧
      (∀ c ∈ V ∩ 𝒯.positiveCoords n, IntegrableOn
        (fun v => 𝒯.farWeight E δ K c v • 𝒯.levelIntegrand ρ Ω E c v) (𝒯.levelSet E c)) ∧
      IsLogSmoothOn 𝒯.scaleLog V (V ∩ 𝒯.positiveCoords n) fun c =>
        ∫ v in 𝒯.levelSet E c, 𝒯.farWeight E δ K c v • 𝒯.levelIntegrand ρ Ω E c v := by
  classical
  set F : TreeCoords P n × EuclideanSpace ℝ (Fin (n + 1)) → TreeCoords P n [⋀^Fin q]→L[ℝ] ℝ :=
    fun z => 𝒯.farWeight E δ K z.1 z.2 • 𝒯.levelIntegrand ρ Ω E z.1 z.2
  set D : Set (EuclideanSpace ℝ (Fin (n + 1))) := levelDomain E
  set base : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    E.recTopCoe (tsupport ρ) fun _ => Metric.closedBall 0 (2 * K)
  set balls := ⋃ A ∈ 𝒯.levelChildren E, Metric.ball (placedPosition c₀ A) (δ / 4)
  have hS : IsCompact (base \ balls) := by
    refine IsCompact.diff ?_ (isOpen_biUnion fun A _ => Metric.isOpen_ball)
    rcases eq_or_ne_top E with rfl | ⟨Q, rfl⟩
    exacts [hρc, isCompact_closedBall _ _]
  have hvan : ∀ᶠ c in 𝓝 c₀, ∀ v, v ∉ base \ balls → F (c, v) = 0 := by
    have hnear : ∀ᶠ c in 𝓝 c₀, ∀ A ∈ 𝒯.levelChildren E,
        ‖placedPosition c A - placedPosition c₀ A‖ < δ / 4 :=
      (Finset.eventually_all _).2 fun A _ =>
        ((contDiff_placedPosition A).continuous.sub continuous_const).norm.tendsto c₀
          |>.eventually (gt_mem_nhds (by simpa using div_pos hδ four_pos))
    filter_upwards [hnear] with c hc v hv
    by_cases hb : v ∈ base
    · obtain ⟨A, hA, hvA⟩ := mem_iUnion₂.1 (not_not.1 fun h => hv ⟨hb, h⟩)
      rw [Metric.mem_ball, dist_eq_norm] at hvA
      have hA1 : childCutoff δ A c v = 1 := unitBump_eq_one (by
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hδ, inv_mul_le_iff₀ hδ, mul_one]
        linarith [norm_sub_le_norm_sub_add_norm_sub v (placedPosition c₀ A) (placedPosition c A),
          norm_sub_rev (placedPosition c A) (placedPosition c₀ A), hc A hA])
      have hsum : ∑ B ∈ 𝒯.levelChildren E, childCutoff δ B c v = 1 := by
        rw [Finset.sum_eq_single_of_mem A hA fun B hB hne =>
          (show childCutoff δ B c v = 0 from unitBump_eq_zero ?_), hA1]
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hδ, le_inv_mul_iff₀ hδ]
        have h3 := hsep A hA B hB hne.symm
        linarith [norm_sub_le_norm_sub_add_norm_sub (placedPosition c₀ A) v (placedPosition c₀ B),
          norm_sub_le_norm_sub_add_norm_sub v (placedPosition c B) (placedPosition c₀ B),
          norm_sub_rev v (placedPosition c₀ A), hc B hB]
      simp [F, farWeight, hsum]
    · rcases eq_or_ne_top E with rfl | ⟨Q, rfl⟩
      · have : ρ v = 0 := image_eq_zero_of_notMem_tsupport hb
        have hu : 𝒯.levelPoint (⊤ : WithTop (PointCluster P)) c v = v :=
          (zero_add _).trans (one_smul ℝ v)
        simp [F, 𝒯.levelIntegrand_eq hE, hu, this]
      · have h2K : 2 * K < ‖v‖ := by simpa [base] using hb
        have : levelCutoff (Q : WithTop (PointCluster P)) K v = 0 := unitBump_eq_zero (by
          rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hK, le_inv_mul_iff₀ hK]
          linarith)
        simp [F, farWeight, this]
  have hclosure : ∀ v ∈ closure D, (∀ Q : PointCluster P, E = Q → Q.2 = true) → 0 ≤ v 0 :=
    fun v hv hflat => closure_minimal (fun x (hx : x ∈ levelDomain E) => le_of_lt (hx hflat))
      (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous) hv
  -- near each vector the integrand is smooth up to logarithms and lives above the hyperplane
  have hloc : ∀ v ∈ (base \ balls) ∩ closure D, ∃ O, IsOpen O ∧ (c₀, v) ∈ O ∧
      IsLogSmoothOn (coordinateLogs 𝒯.scaleLog (n + 1)) O (O ∩ 𝒯.positiveCoords n ×ˢ D) F ∧
        ∀ z ∈ O ∩ 𝒯.positiveCoords n ×ˢ D, F z ≠ 0 → z.2 ∈ 𝒯.levelSet E z.1 := by
    intro v hv
    have hcont := (𝒯.contDiff_levelPoint (n := n) E).continuous
    by_cases hu : 𝒯.levelPoint E c₀ v ∈ tsupport ρ
    · obtain ⟨O, hO, hzO, hF, hp⟩ := 𝒯.exists_isLogSmoothOn_levelConfiguration hE hΩ hc₀ hzero hU
        (hρU hu) (fun A hA hup he => hv.1.2 (mem_iUnion₂.2 ⟨A, 𝒯.mem_levelChildren.2 ⟨hA, hup⟩,
          by rw [Metric.mem_ball, he, dist_self]; linarith⟩)) (hclosure v hv.2)
      refine ⟨O, hO, hzO, ((isLogSmoothOn_of_contDiffOn ((𝒯.contDiff_farWeight E δ K).mul
        (hρ.comp (𝒯.contDiff_levelPoint E))).contDiffOn).smul
          (hF.contractParameters (P := P) (n := n) (contDiffOn_const
            (c := ContinuousLinearMap.id ℝ _)))).congr fun z _ => ?_, fun z hz _ => hp z hz⟩
      simp only [F, 𝒯.levelIntegrand_eq hE, smul_smul]
      rfl
    · have h0 : ∀ z ∈ (fun z : TreeCoords P n × EuclideanSpace ℝ (Fin (n + 1)) =>
          𝒯.levelPoint E z.1 z.2) ⁻¹' (tsupport ρ)ᶜ, F z = 0 := fun z hz => by
        simp [F, 𝒯.levelIntegrand_eq hE, image_eq_zero_of_notMem_tsupport hz]
      exact ⟨_, (isClosed_tsupport ρ).isOpen_compl.preimage hcont, hu,
        (isLogSmoothOn_of_contDiffOn (contDiffOn_const (c := 0))).congr fun z hz => h0 z hz.1,
        fun z hz hne => absurd (h0 z hz.1) hne⟩
  choose O hO hzO hF hP using hloc
  obtain ⟨V₁, T, hV₁, -, hc₁, hST, hVT⟩ := generalized_tube_lemma (isCompact_singleton (x := c₀))
    (hS.inter_right isClosed_closure)
    (isOpen_iUnion fun v => isOpen_iUnion (hO v))
    (show ({c₀} : Set _) ×ˢ ((base \ balls) ∩ closure D) ⊆ ⋃ v, ⋃ hv, O v hv from
      fun z hz => mem_iUnion₂.2 ⟨z.2, hz.2, (mem_singleton_iff.1 hz.1) ▸ hzO z.2 hz.2⟩)
  obtain ⟨V₂, hV₂, hV₂o, hc₂⟩ := eventually_nhds_iff.1 hvan
  obtain ⟨V, hV, hcV, hint, hlog⟩ := exists_isLogSmoothOn_setIntegral (F := F)
    (ℓ := 𝒯.scaleLog) (s₀ := 𝒯.positiveCoords n) (C := {c₀})
    (measurableSet_levelDomain E) isCompact_singleton hS
    (by
      rw [nhdsSet_singleton]
      exact hvan.mono fun c hc _ y _ hy => hc y hy)
    fun x hx v hv => by
      obtain rfl := mem_singleton_iff.1 hx
      exact ⟨O v hv, hO v hv, hzO v hv, hF v hv⟩
  have hsame : ∀ c ∈ (V₁ ∩ V₂) ∩ 𝒯.positiveCoords n, ∀ v, F (c, v) ≠ 0 →
      (v ∈ 𝒯.levelSet E c ↔ v ∈ D) := by
    intro c hc v hne
    refine ⟨fun hv hflat => ?_, fun hv => ?_⟩
    · have h : 0 < 𝒯.levelPoint E c v 0 := hv
      rw [𝒯.levelPoint_apply_zero hflat] at h
      exact (pos_iff_pos_of_mul_pos h).1 (𝒯.levelScale_pos hc.2.2 E)
    · have hvS : v ∈ base \ balls := not_not.1 fun h => hne (hV₂ c hc.1.2 v h)
      obtain ⟨w, hw, hmem⟩ := mem_iUnion₂.1
        (hVT (show (c, v) ∈ V₁ ×ˢ T from ⟨hc.1.1, hST ⟨hvS, subset_closure hv⟩⟩))
      exact hP w hw (c, v) ⟨hmem, hc.2, hv⟩ hne
  refine ⟨V ∩ (V₁ ∩ V₂), hV.inter (hV₁.inter hV₂o), ⟨hcV rfl, hc₁ rfl, hc₂⟩, fun c hc => ?_,
    (hlog.mono inter_subset_left fun c hc => ⟨hc.1.1, hc.2⟩).congr fun c hc => ?_⟩
  · exact (integral_eq_and_integrableOn_iff (𝒯.measurableSet_levelSet E c)
      (measurableSet_levelDomain E) (hsame c ⟨hc.1.2, hc.2⟩)).2.2 (hint c ⟨hc.1.1, hc.2⟩)
  · exact (integral_eq_and_integrableOn_iff (𝒯.measurableSet_levelSet E c)
      (measurableSet_levelDomain E) (hsame c ⟨hc.1.2, hc.2⟩)).1

end ModelTree

end QuantisationTheory.BVBFV

end
