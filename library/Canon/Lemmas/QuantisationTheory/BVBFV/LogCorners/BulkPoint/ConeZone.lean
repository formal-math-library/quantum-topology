/-
The integral over the new point near a child of a level.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.BulkPoint.ChildZone

/-!
# The integral near a child of a level

In units of a level the new point is at most `δ` from a child and, if this is a cluster of the
tree, not nearer than its radius times a large factor.  In the cones about the child the integral
is that over two scales with the product the scale of the child, or over one scale and a direction
for a single point, so it is smooth up to the logarithms of the scales and converges absolutely.

## Main definitions

* `QuantisationTheory.BVBFV.ModelTree.nearWeight`: the cut-off of the region.

## Main results

* `QuantisationTheory.BVBFV.ModelTree.exists_isLogSmoothOn_nearPart`: the integral.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function MeasureTheory
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

theorem configurationPullback_congr {P : Type} [Fintype P] {n q : ℕ} {Z : Type}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {Ω : (P → EuclideanSpace ℝ (Fin (n + 1))) →
      (P → EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin q]→L[ℝ] ℝ}
    {g g' : Z → P → EuclideanSpace ℝ (Fin (n + 1))} {z : Z} (h : g =ᶠ[𝓝 z] g') :
    configurationPullback Ω g z = configurationPullback Ω g' z := by
  simp only [configurationPullback, h.fderiv_eq, h.eq_of_nhds]

variable {P : Type} [DecidableEq P] [Fintype P] {wall : Finset P} {n q : ℕ}
  {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} {ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
  {Ω : (Option P → EuclideanSpace ℝ (Fin (n + 1))) →
    (Option P → EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin (q + (n + 1))]→L[ℝ] ℝ}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

namespace ModelTree

variable (𝒯 : ModelTree P wall) {E : WithTop (PointCluster P)} {M : PointCluster P}
  {k : Fin (n + 1)} {σ : Bool}

/-- The cut-off inside a child of the tree, in units of its scale. -/
def innerCutoff (M : PointCluster P) (K : ℝ) (c : TreeCoords P n)
    (v : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  if M ∈ 𝒯.nodes then unitBump n ((K * c.1 M)⁻¹ • (v - placedPosition c M)) else 0

/-- The cut-off between a child and its level. -/
def nearWeight (M : PointCluster P) (δ K : ℝ) (c : TreeCoords P n)
    (v : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  childCutoff δ M c v - 𝒯.innerCutoff M K c v

/-- The coordinates of a cone about a child giving points above the hyperplane. -/
def coneParameters (M : PointCluster P) (k : Fin (n + 1)) (σ : Bool) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {y | 0 < y k ∧ removeCoord k y ∈ coneDomain M k σ}

omit [DecidableEq P] [Fintype P] in
theorem measurableSet_coneDomain (M : PointCluster P) (k : Fin (n + 1)) (σ : Bool) :
    MeasurableSet (coneDomain (n := n) M k σ) := by
  by_cases h : M.2 = true
  · rw [show coneDomain (n := n) M k σ = {w | 0 < coneVector k σ w 0} from Set.ext fun w =>
      ⟨fun hw => hw h, fun hw _ => hw⟩]
    exact (isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ)
      (0 : Fin (n + 1))).continuous.comp (contDiff_coneVector k σ).continuous)).measurableSet
  · rw [show coneDomain (n := n) M k σ = univ from eq_univ_of_forall fun w hw => absurd hw h]
    exact MeasurableSet.univ

omit [DecidableEq P] [Fintype P] in
theorem measurableSet_coneParameters : MeasurableSet (coneParameters (n := n) M k σ) :=
  (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) k).continuous).measurableSet.inter
    ((removeCoord k).continuous.measurable (measurableSet_coneDomain M k σ))

omit [DecidableEq P] [Fintype P] in
theorem preimage_insertCoord_coneParameters :
    insertCoord k ⁻¹' coneParameters M k σ = Ioi (0 : ℝ) ×ˢ coneDomain M k σ := by
  ext ⟨a, w⟩
  simp [coneParameters]

variable (hE : 𝒯.IsTreeLevel E) (hM : M ∈ 𝒯.items) (hup : 𝒯.upperLevel M = E)

include hup in
omit [Fintype P] in
theorem flat_of_child (hM2 : M.2 = true) : ∀ Q : PointCluster P, E = Q → Q.2 = true := by
  intro Q hQ
  have hle : M ≤ Q := WithTop.coe_le_coe.1 (hQ ▸ hup ▸ 𝒯.le_upperLevel M)
  exact Bool.eq_true_of_true_le (hM2 ▸ hle.2)

include hup in
/-- **Integrals weighted by a cone** in its coordinates. -/
theorem setIntegral_coneWeight {c : TreeCoords P n} (hc : ∀ B ∈ 𝒯.nodes, 0 < c.1 B)
    (f : EuclideanSpace ℝ (Fin (n + 1)) → W)
    (hpos : ∀ y ∈ coneParameters M k σ, coneWeight k σ (coneMap k σ y) ≠ 0 →
      f (coneChild M k σ (c, y)) ≠ 0 → coneChild M k σ (c, y) ∈ 𝒯.levelSet E c) :
    (∫ v in 𝒯.levelSet E c, coneWeight k σ (v - placedPosition c M) • f v) =
        ∫ y in coneParameters M k σ,
          y k ^ n • coneWeight k σ (coneMap k σ y) • f (coneChild M k σ (c, y)) ∧
      (IntegrableOn (fun v => coneWeight k σ (v - placedPosition c M) • f v) (𝒯.levelSet E c) ↔
        IntegrableOn
          (fun y => y k ^ n • coneWeight k σ (coneMap k σ y) • f (coneChild M k σ (c, y)))
          (coneParameters M k σ)) := by
  set u := placedPosition c M
  set S := (fun v => u + v) ⁻¹' 𝒯.levelSet E c
  have hmp := measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) u
  have hS : MeasurableSet S :=
    (measurable_const_add u) (𝒯.measurableSet_levelSet E c)
  have hhalf : MeasurableSet {v : EuclideanSpace ℝ (Fin (n + 1)) | 0 < coneSign σ * v k} :=
    (isOpen_lt continuous_const
      (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) k).continuous)).measurableSet
  set g : EuclideanSpace ℝ (Fin (n + 1)) → W := fun v => coneWeight k σ v • f (u + v)
  have h1 := integral_eq_and_integrableOn_iff (μ := volume) (f := g) hS (hS.inter hhalf) fun v hv =>
    ⟨fun h => ⟨h, coneSign_mul_pos_of_coneWeight_ne_zero k σ fun h0 => hv (by simp [g, h0])⟩,
      fun h => h.1⟩
  have hcone : MeasurableSet ({y : EuclideanSpace ℝ (Fin (n + 1)) | 0 < y k} ∩
      coneMap k σ ⁻¹' S) :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) k).continuous).measurableSet.inter
      ((contDiff_coneMap k σ).continuous.measurable hS)
  have h2 := integral_eq_and_integrableOn_iff (μ := volume)
    (f := fun y => y k ^ n • g (coneMap k σ y)) hcone measurableSet_coneParameters fun y hy => by
      refine ⟨fun h => ⟨h.1, fun hM2 => ?_⟩, fun h => ⟨h.1, hpos y h ?_ ?_⟩⟩
      · have hlt : 0 < 𝒯.levelPoint E c (u + coneMap k σ y) 0 := h.2
        rw [𝒯.levelPoint_apply_zero (𝒯.flat_of_child hup hM2), PiLp.add_apply,
          placedPosition_apply_zero c hM2, zero_add, coneMap, PiLp.smul_apply, smul_eq_mul] at hlt
        exact (pos_iff_pos_of_mul_pos ((pos_iff_pos_of_mul_pos hlt).1 (𝒯.levelScale_pos hc E))).1
          h.1
      · exact fun h0 => hy (by simp [g, h0])
      · exact fun h0 => hy (by
          simp only [coneChild] at h0
          simp [g, u, h0])
  constructor
  · rw [← hmp.setIntegral_preimage_emb (measurableEmbedding_addLeft u)]
    simp only [add_sub_cancel_left]
    rw [h1.1, setIntegral_cone k σ hS, h2.1]
    rfl
  · rw [← hmp.integrableOn_comp_preimage (measurableEmbedding_addLeft u)]
    simp only [Function.comp_def, add_sub_cancel_left]
    rw [h1.2, integrableOn_cone_iff k σ hS, h2.2]
    rfl

include hE in
theorem pow_smul_levelIntegrand_coneChild {c : TreeCoords P n}
    {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y k ≠ 0) :
    y k ^ n • 𝒯.levelIntegrand ρ Ω E c (coneChild M k σ (c, y)) =
      (coneSign σ * ρ (𝒯.levelPoint E c (coneChild M k σ (c, y)))) • contractParameters
        (configurationPullback Ω (fun z => 𝒯.levelConfiguration E (z.1, coneChild M k σ z)) (c, y))
        (ContinuousLinearMap.id ℝ _) := by
  have h := 𝒯.pow_smul_levelIntegrand_coneMap (ρ := ρ) (Ω := Ω) (M := M) (σ := σ) hE
    (z := (c, y)) hy
  dsimp only at h
  rw [mul_smul (coneSign σ) (ρ _), ← h, smul_smul, ← mul_assoc, coneSign_mul_self, one_mul]

omit [DecidableEq P] [Fintype P] in
theorem coneChild_eq (c : TreeCoords P n) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    coneChild M k σ (c, y) = placedPosition c M + y k • coneVector k σ (removeCoord k y) :=
  rfl

omit [DecidableEq P] [Fintype P] in
theorem childCutoff_coneChild (δ : ℝ) (c : TreeCoords P n)
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    childCutoff δ M c (coneChild M k σ (c, y)) =
      unitBump n ((y k / δ) • coneVector k σ (removeCoord k y)) := by
  rw [childCutoff, coneChild_eq, add_sub_cancel_left, smul_smul, inv_mul_eq_div]

omit [Fintype P] in
/-- In a cone the cut-off is a product of one in the distance and one in the quotient. -/
theorem nearWeight_coneChild (hMn : M ∈ 𝒯.nodes) {δ K : ℝ} (hδ : 0 < δ) (hK : 0 < K)
    {c : TreeCoords P n} (ht : 0 < c.1 M) (hsmall : 2 * (K * c.1 M) ≤ δ)
    {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : 0 < y k) :
    𝒯.nearWeight M δ K c (coneChild M k σ (c, y)) =
      unitBump n ((y k / δ) • coneVector k σ (removeCoord k y)) *
        annulusCutoff (K * (c.1 M / y k), coneVector k σ (removeCoord k y)) := by
  have hinner : 𝒯.innerCutoff M K c (coneChild M k σ (c, y)) =
      unitBump n ((K * (c.1 M / y k))⁻¹ • coneVector k σ (removeCoord k y)) := by
    rw [innerCutoff, if_pos hMn, coneChild_eq, add_sub_cancel_left, smul_smul]
    congr 2
    field_simp
  rw [nearWeight, childCutoff_coneChild, hinner, annulusCutoff,
    if_neg (mul_pos hK (div_pos ht hy)).ne', mul_sub, mul_one]
  congr 1
  by_cases h : ‖(K * (c.1 M / y k))⁻¹ • coneVector k σ (removeCoord k y)‖ < 2
  · rw [unitBump_eq_one (v := (y k / δ) • _), one_mul]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (mul_pos hK (div_pos ht hy))),
      inv_mul_lt_iff₀ (mul_pos hK (div_pos ht hy))] at h
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hy hδ), div_mul_eq_mul_div,
      div_le_one hδ]
    calc y k * ‖coneVector k σ (removeCoord k y)‖ ≤ y k * (K * (c.1 M / y k) * 2) := by gcongr
      _ = 2 * (K * c.1 M) := by field_simp
      _ ≤ δ := hsmall
  · rw [unitBump_eq_zero (not_lt.1 h), mul_zero]

/-- A cluster not in the tree has no scale in it. -/
theorem levelConfiguration_update (hMn : M ∉ 𝒯.nodes) (hE : 𝒯.IsTreeLevel E) (t : ℝ)
    (c : TreeCoords P n) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    𝒯.levelConfiguration E ((update c.1 M t, c.2), v) = 𝒯.levelConfiguration E (c, v) := by
  rw [← 𝒯.position_childCoords hE, ← 𝒯.position_childCoords hE]
  refine (𝒯.insertChild E hE).position_congr (fun X hX => ?_) fun X _ => rfl
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hX
  rw [childCoords_fst_liftCluster, childCoords_fst_liftCluster]
  exact update_of_ne (fun h : B = M => hMn (h ▸ hB)) _ _

variable {c₀ : TreeCoords P n}

include hE hM hup in
/-- Near vanishing scales the middle configurations are controlled uniformly in the direction. -/
theorem exists_forall_isLogSmoothOn_splitMap
    (hΩ : IsHalfSpaceLogForm (wall.map Embedding.some) U Ω) (hc₀ : 𝒯.IsAdmissible c₀)
    (hzero : ∀ B ∈ 𝒯.nodes, c₀.1 B = 0) (hU : ∀ i, 𝒯.position c₀ i ∈ U) {b₀ : ℝ}
    (hb₀ : M ∈ 𝒯.nodes → b₀ = 0) :
    ∃ ε > 0, ∀ (c : TreeCoords P n) (a b : ℝ), ∀ w ∈ Metric.closedBall 0 ((n : ℝ) + 2),
      dist c c₀ < ε → |a| < ε → |b - b₀| < ε → w ∈ closure (coneDomain M k σ) →
        ∃ O : Set ((TreeCoords P n × ℝ × ℝ) × EuclideanSpace ℝ (Fin n)), IsOpen O ∧
          ((c, a, b), w) ∈ O ∧
          IsLogSmoothOn (coordinateLogs (scalePairLogs 𝒯.scaleLog) n) O
              (O ∩ scalePairPositive (𝒯.positiveCoords n) ×ˢ coneDomain M k σ)
              (configurationPullback Ω (𝒯.levelConfiguration E ∘ splitMap M k σ)) ∧
            ∀ z ∈ O ∩ scalePairPositive (𝒯.positiveCoords n) ×ˢ coneDomain M k σ,
              (splitMap M k σ z).2 ∈ 𝒯.levelSet E (splitMap M k σ z).1 := by
  set S := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ((n : ℝ) + 2) ∩
    closure (coneDomain M k σ)
  have hS : IsCompact S := (isCompact_closedBall _ _).inter_right isClosed_closure
  have hclosure : ∀ w ∈ S, M.2 = true → 0 ≤ coneVector k σ w 0 := fun w hw h =>
    closure_minimal (fun x (hx : x ∈ coneDomain M k σ) => le_of_lt (hx h))
      (isClosed_le continuous_const ((EuclideanSpace.proj (𝕜 := ℝ)
        (0 : Fin (n + 1))).continuous.comp (contDiff_coneVector k σ).continuous)) hw.2
  choose O hO hzO hF hp using fun w : ↥S =>
    𝒯.exists_isLogSmoothOn_splitMap hE hM hup hΩ hc₀ hzero hU k σ hb₀ (w₀ := w.1)
      (hclosure w.1 w.2)
  obtain ⟨N, T, hN, -, hcN, hST, hNT⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (c₀, (0 : ℝ), b₀))) hS (isOpen_iUnion hO)
    (show ({(c₀, (0 : ℝ), b₀)} : Set _) ×ˢ S ⊆ ⋃ w, O w from fun z hz =>
      mem_iUnion.2 ⟨⟨z.2, hz.2⟩, by
        obtain ⟨z₁, z₂⟩ := z
        obtain rfl : z₁ = (c₀, (0 : ℝ), b₀) := hz.1
        exact hzO ⟨z₂, hz.2⟩⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hN _ (hcN rfl)
  refine ⟨ε, hε, fun c a b w hw hc ha hb hwD => ?_⟩
  have hmem : ((c, a, b), w) ∈ N ×ˢ T := ⟨hball (by
    rw [Metric.mem_ball, Prod.dist_eq (x := (c, a, b)), Prod.dist_eq (x := (a, b))]
    exact max_lt hc (max_lt (by simpa [Real.dist_eq] using ha) (by simpa [Real.dist_eq] using hb))),
    hST ⟨hw, hwD⟩⟩
  obtain ⟨w', hw'⟩ := mem_iUnion.1 (hNT hmem)
  exact ⟨O w', hO w', hw', hF w', hp w'⟩

include hE hM hup in
/-- One cone about a cluster of the tree. -/
theorem exists_isLogSmoothOn_coneNode (hMn : M ∈ 𝒯.nodes)
    (hΩ : IsHalfSpaceLogForm (wall.map Embedding.some) U Ω) (hρ : ContDiff ℝ ∞ ρ)
    (hc₀ : 𝒯.IsAdmissible c₀) (hzero : ∀ B ∈ 𝒯.nodes, c₀.1 B = 0)
    (hU : ∀ i, 𝒯.position c₀ i ∈ U) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ K in atTop, ∃ V : Set (TreeCoords P n), IsOpen V ∧ c₀ ∈ V ∧
      (∀ c ∈ V ∩ 𝒯.positiveCoords n, IntegrableOn
        (fun v => coneWeight k σ (v - placedPosition c M) •
          (𝒯.nearWeight M δ K c v • 𝒯.levelIntegrand ρ Ω E c v)) (𝒯.levelSet E c)) ∧
      IsLogSmoothOn 𝒯.scaleLog V (V ∩ 𝒯.positiveCoords n) fun c => ∫ v in 𝒯.levelSet E c,
        coneWeight k σ (v - placedPosition c M) •
          (𝒯.nearWeight M δ K c v • 𝒯.levelIntegrand ρ Ω E c v) := by
  obtain ⟨ε, hε, htube⟩ := 𝒯.exists_forall_isLogSmoothOn_splitMap (k := k) (σ := σ) hE hM hup hΩ
    hc₀ hzero hU (b₀ := 0) fun _ => rfl
  have hδmem : Ioo (0 : ℝ) (ε / 2) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (half_pos hε)
  filter_upwards [hδmem] with δ hδ
  filter_upwards [eventually_gt_atTop (((n : ℝ) + 2) / ε), eventually_gt_atTop (0 : ℝ)]
    with K hKε hK
  have hn2 : (0 : ℝ) < n + 2 := by positivity
  set L : (TreeCoords P n × ℝ × ℝ) × EuclideanSpace ℝ (Fin n) → _ :=
    configurationPullback Ω (𝒯.levelConfiguration E ∘ splitMap M k σ)
  let w₁ : (TreeCoords P n × ℝ × ℝ) × EuclideanSpace ℝ (Fin n) → ℝ := fun z =>
    coneSign σ * coneWeight k σ (coneVector k σ z.2) *
      unitBump n ((z.1.2.1 / δ) • coneVector k σ z.2) *
        annulusCutoff (K * z.1.2.2, coneVector k σ z.2) *
          ρ (𝒯.levelPoint E (splitMap M k σ z).1 (splitMap M k σ z).2)
  let F : (TreeCoords P n × ℝ × ℝ) × EuclideanSpace ℝ (Fin n) →
      TreeCoords P n [⋀^Fin q]→L[ℝ] ℝ := fun z =>
    w₁ z • (contractParameters (L z) (coneFrame M k z.1.2.1 0 (-z.1.2.2)) +
      contractParameters (L z) (coneFrame M k 1 1 0) +
        (-1 : ℝ) • contractParameters (L z) (coneFrame M k 1 0 0))
  have hw₁ : ContDiff ℝ ∞ w₁ := by
    refine (((contDiff_const.mul ((contDiff_coneWeight_coneVector k σ).comp contDiff_snd)).mul
      ((unitBump n).contDiff.comp ((contDiff_fst.snd.fst.div_const δ).smul
        ((contDiff_coneVector k σ).comp contDiff_snd)))).mul
          (contDiff_iff_contDiffAt.2 fun z => ?_)).mul
            (hρ.comp ((𝒯.contDiff_levelPoint E).comp (contDiff_splitMap M k σ)))
    exact (contDiffAt_annulusCutoff (p := (K * z.1.2.2, coneVector k σ z.2))
      (coneVector_ne_zero k z.2 σ)).comp z ((contDiff_const.mul contDiff_fst.snd.snd).prodMk
        ((contDiff_coneVector k σ).comp contDiff_snd)).contDiffAt
  have hframe : ∀ α β γ : (TreeCoords P n × ℝ × ℝ) × EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ α → ContDiff ℝ ∞ β → ContDiff ℝ ∞ γ →
        ContDiff ℝ ∞ fun z => coneFrame M k (α z) (β z) (γ z) := fun α β γ hα hβ hγ =>
    contDiff_clm_apply_iff.2 fun y => by
      simp only [coneFrame_apply]
      fun_prop
  have hzeroF : ∀ (x : TreeCoords P n) (a b : ℝ) (w : EuclideanSpace ℝ (Fin n)), 0 < a → 0 < b →
      (2 * δ < a ∨ ((n : ℝ) + 2) / K < b ∨ w ∉ Metric.closedBall 0 ((n : ℝ) + 2)) →
        w₁ ((x, a, b), w) = 0 := by
    intro x a b w ha hb h
    by_cases hκ : coneWeight k σ (coneVector k σ w) = 0
    · simp [w₁, hκ]
    obtain ⟨hw, hθ⟩ := norm_le_of_coneWeight_ne_zero k w σ hκ
    rcases h with h | h | h
    · have : unitBump n ((a / δ) • coneVector k σ w) = 0 := unitBump_eq_zero (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos ha hδ.1)]
        calc (2 : ℝ) ≤ a / δ * 1 := by rw [mul_one, le_div_iff₀ hδ.1]; linarith
          _ ≤ _ := mul_le_mul_of_nonneg_left (one_le_norm_coneVector k w σ)
            (div_pos ha hδ.1).le)
      simp [w₁, this]
    · have : annulusCutoff (K * b, coneVector k σ w) = 0 := by
        rw [annulusCutoff, if_neg (mul_pos hK hb).ne', unitBump_eq_one, sub_self]
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (mul_pos hK hb),
          inv_mul_le_iff₀ (mul_pos hK hb), mul_one]
        rw [div_lt_iff₀ hK] at h
        linarith
      simp [w₁, this]
    · exact absurd (mem_closedBall_zero_iff.2 hw) h
  have hB : ((n : ℝ) + 2) / K < ε := by
    rw [div_lt_iff₀ hK]
    rw [div_lt_iff₀ hε] at hKε
    linarith
  obtain ⟨V, hV, hcV, hint, hlog⟩ := exists_isLogSmoothOn_scalePairIntegral (F := F)
    (ℓ := 𝒯.scaleLog) (s₀ := 𝒯.positiveCoords n) (measurableSet_coneDomain M k σ)
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) ((n : ℝ) + 2))
    (t := fun c => c.1 M) ((contDiff_apply ℝ ℝ M).comp contDiff_fst) (M := ⟨M, hMn⟩)
    (fun c _ => rfl) (fun c hc => hc.2 M hMn) (x₀ := c₀) (mul_pos two_pos hδ.1) (div_pos hn2 hK)
    (Eventually.of_forall fun x _ a b ha hb w _ h => by simp [F, hzeroF x a b w ha hb h])
    fun a ha b hb w hw => by
      obtain ⟨O, hO, hzO, hF, -⟩ := htube c₀ a b w hw.1 (by simpa using hε)
        (by rw [abs_of_nonneg ha.1]; linarith [ha.2, hδ.2])
        (by rw [sub_zero, abs_of_nonneg hb.1]; linarith [hb.2]) hw.2
      exact ⟨O, hO, hzO, (isLogSmoothOn_of_contDiffOn hw₁.contDiffOn).smul
        (((hF.contractParameters (hframe _ _ _ contDiff_fst.snd.fst contDiff_const
          contDiff_fst.snd.snd.neg).contDiffOn).add (hF.contractParameters contDiffOn_const)).add
            ((isLogSmoothOn_of_contDiffOn (contDiffOn_const (c := (-1 : ℝ)))).smul
              (hF.contractParameters contDiffOn_const)))⟩
  -- the parameters near the limit
  have hnear : ∀ᶠ c in 𝓝 c₀, dist c c₀ < ε ∧ 2 * (K * c.1 M) ≤ δ := by
    refine (show ∀ᶠ c in 𝓝 c₀, dist c c₀ < ε from Metric.ball_mem_nhds c₀ hε).and ?_
    have : Tendsto (fun c : TreeCoords P n => 2 * (K * c.1 M)) (𝓝 c₀) (𝓝 0) := by
      have hcont : Continuous fun c : TreeCoords P n => 2 * (K * c.1 M) := by fun_prop
      simpa [hzero M hMn] using hcont.tendsto c₀
    exact (this.eventually (gt_mem_nhds hδ.1)).mono fun c hc => hc.le
  obtain ⟨V', hV', hV'o, hcV'⟩ := eventually_nhds_iff.1 hnear
  have key : ∀ c ∈ (V ∩ V') ∩ 𝒯.positiveCoords n,
      (∫ v in 𝒯.levelSet E c, coneWeight k σ (v - placedPosition c M) •
          (𝒯.nearWeight M δ K c v • 𝒯.levelIntegrand ρ Ω E c v)) =
        ∫ p in Ioi (0 : ℝ) ×ˢ coneDomain M k σ, p.1⁻¹ • F ((c, p.1, c.1 M / p.1), p.2) ∧
      IntegrableOn (fun v => coneWeight k σ (v - placedPosition c M) •
        (𝒯.nearWeight M δ K c v • 𝒯.levelIntegrand ρ Ω E c v)) (𝒯.levelSet E c) := by
    intro c hc
    obtain ⟨hdist, hsmall⟩ := hV' c hc.1.2
    have ht : 0 < c.1 M := hc.2.2 M hMn
    have hq : ∀ a : ℝ, a ≠ 0 → ∀ w, (splitMap M k σ ((c, a, c.1 M / a), w)).1 = c := fun a ha w =>
      Prod.ext (by simp [splitMap, mul_div_cancel₀ _ ha]) rfl
    have h := 𝒯.setIntegral_coneWeight (k := k) (σ := σ) hup hc.2.2
      (fun v => 𝒯.nearWeight M δ K c v • 𝒯.levelIntegrand ρ Ω E c v) fun y hy hκ hf => by
        obtain ⟨hy, hyD⟩ := hy
        rw [coneMap, coneWeight_smul k σ hy] at hκ
        have hne : 𝒯.nearWeight M δ K c (coneChild M k σ (c, y)) ≠ 0 :=
          fun h0 => hf (by simp [h0])
        rw [𝒯.nearWeight_coneChild hMn hδ.1 hK ht hsmall hy] at hne
        obtain ⟨hw, hθ⟩ := norm_le_of_coneWeight_ne_zero k (removeCoord k y) σ hκ
        have ha : y k < ε := by
          by_contra h'
          refine hne (mul_eq_zero_of_left (unitBump_eq_zero ?_) _)
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hy hδ.1)]
          calc (2 : ℝ) ≤ y k / δ * 1 := by
                rw [mul_one, le_div_iff₀ hδ.1]; linarith [not_lt.1 h', hδ.2]
            _ ≤ _ := mul_le_mul_of_nonneg_left (one_le_norm_coneVector k _ σ) (div_pos hy hδ.1).le
        have hb : c.1 M / y k ≤ ((n : ℝ) + 2) / K := by
          by_contra h'
          refine hne (mul_eq_zero_of_right _ ?_)
          rw [annulusCutoff, if_neg (mul_pos hK (div_pos ht hy)).ne', unitBump_eq_one, sub_self]
          rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (mul_pos hK (div_pos ht hy)),
            inv_mul_le_iff₀ (mul_pos hK (div_pos ht hy)), mul_one]
          have := not_le.1 h'
          rw [div_lt_iff₀ hK] at this
          linarith
        obtain ⟨O, -, hzO, -, hpos⟩ := htube c (y k) (c.1 M / y k) (removeCoord k y)
          (mem_closedBall_zero_iff.2 hw) hdist (by rwa [abs_of_pos hy])
          (by rw [sub_zero, abs_of_pos (div_pos ht hy)]; linarith) (subset_closure hyD)
        have := hpos _ ⟨hzO, ⟨hc.2, hy, div_pos ht hy⟩, hyD⟩
        rwa [hq _ hy.ne'] at this
    have hcongr : ∀ p ∈ Ioi (0 : ℝ) ×ˢ coneDomain M k σ,
        (insertCoord k p) k ^ n • coneWeight k σ (coneMap k σ (insertCoord k p)) •
            (𝒯.nearWeight M δ K c (coneChild M k σ (c, insertCoord k p)) •
              𝒯.levelIntegrand ρ Ω E c (coneChild M k σ (c, insertCoord k p))) =
          p.1⁻¹ • F ((c, p.1, c.1 M / p.1), p.2) := by
      rintro ⟨a, w⟩ ⟨ha, -⟩
      have ha' : 0 < (insertCoord k (a, w)) k := by simpa using ha
      have hcfg : configurationPullback Ω
          (fun z => 𝒯.levelConfiguration E (z.1, coneChild M k σ z)) (c, insertCoord k (a, w)) =
          (L ((c, a, c.1 M / a), w)).compContinuousLinearMap
            (coneFrame M k 1 a⁻¹ (-(c.1 M / a / a))) := by
        let φ : TreeCoords P n × EuclideanSpace ℝ (Fin (n + 1)) →
            (TreeCoords P n × ℝ × ℝ) × EuclideanSpace ℝ (Fin n) := fun z =>
          ((z.1, z.2 k, z.1.1 M / z.2 k), removeCoord k z.2)
        have hφz : φ (c, insertCoord k (a, w)) = ((c, a, c.1 M / a), w) := by simp [φ]
        have hproj : HasFDerivAt
            (fun z : TreeCoords P n × EuclideanSpace ℝ (Fin (n + 1)) => z.2 k)
            ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (ContinuousLinearMap.snd ℝ _ _))
            (c, insertCoord k (a, w)) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) k).comp
            (ContinuousLinearMap.snd ℝ (TreeCoords P n) _)).hasFDerivAt
        have hscale : HasFDerivAt
            (fun z : TreeCoords P n × EuclideanSpace ℝ (Fin (n + 1)) => z.1.1 M)
            ((ContinuousLinearMap.proj M).comp ((ContinuousLinearMap.fst ℝ
              (PointCluster P → ℝ) _).comp (ContinuousLinearMap.fst ℝ (TreeCoords P n) _)))
            (c, insertCoord k (a, w)) :=
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : PointCluster P => ℝ) M).comp
            ((ContinuousLinearMap.fst ℝ (PointCluster P → ℝ)
              (PointCluster P → EuclideanSpace ℝ (Fin (n + 1)))).comp
              (ContinuousLinearMap.fst ℝ (TreeCoords P n)
                (EuclideanSpace ℝ (Fin (n + 1)))))).hasFDerivAt
        have hφ : HasFDerivAt φ (coneFrame M k 1 a⁻¹ (-(c.1 M / a / a)))
            (c, insertCoord k (a, w)) := by
          refine ((hasFDerivAt_fst.prodMk (hproj.prodMk
            (hscale.mul ((hasDerivAt_inv ha'.ne').comp_hasFDerivAt
              (x := (c, insertCoord k (a, w))) hproj)))).prodMk
              (((removeCoord k).comp (ContinuousLinearMap.snd ℝ _ _)).hasFDerivAt)).congr_fderiv ?_
          refine ContinuousLinearMap.ext fun z => ?_
          simp [div_eq_mul_inv]
          ring
        rw [configurationPullback_congr (g' := (𝒯.levelConfiguration E ∘ splitMap M k σ) ∘ φ),
          configurationPullback_comp (((𝒯.contDiff_levelConfiguration E).comp
            (contDiff_splitMap M k σ)).differentiable (by simp) _) hφ.differentiableAt, hφ.fderiv,
          hφz]
        filter_upwards [((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp
          continuous_snd).continuousAt.eventually_ne
            (show ((fun v : EuclideanSpace ℝ (Fin (n + 1)) => v k) ∘ Prod.snd)
              (c, insertCoord k (a, w)) ≠ 0 from ha'.ne')] with z hz
        simp only [Function.comp_apply] at hz ⊢
        refine congrArg (𝒯.levelConfiguration E) (Prod.ext (Prod.ext ?_ rfl) rfl)
        simp [φ, splitMap, mul_div_cancel₀ _ (show z.2 k ≠ 0 from hz)]
      have hcontract : contractParameters ((L ((c, a, c.1 M / a), w)).compContinuousLinearMap
          (coneFrame M k 1 a⁻¹ (-(c.1 M / a / a)))) (ContinuousLinearMap.id ℝ _) =
          contractParameters (L ((c, a, c.1 M / a), w))
            (coneFrame M k 1 a⁻¹ (-(c.1 M / a / a))) := by
        ext v
        simp only [contractParameters_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
        congr 1
        funext l
        refine Fin.addCases (fun i => ?_) (fun i => ?_) l <;> simp
      have hsub : coneChild M k σ (c, insertCoord k (a, w)) =
          (splitMap M k σ ((c, a, c.1 M / a), w)).2 := by
        simp [coneChild, coneMap, splitMap]
      rw [smul_comm (coneWeight k σ _) (𝒯.nearWeight M δ K c _),
        smul_comm (_ ^ n) (𝒯.nearWeight M δ K c _), smul_comm (_ ^ n) (coneWeight k σ _),
        𝒯.pow_smul_levelIntegrand_coneChild hE ha'.ne', hcfg, hcontract,
        contractParameters_coneFrame M k (ne_of_gt ha),
        𝒯.nearWeight_coneChild hMn hδ.1 hK ht hsmall ha', hsub]
      simp only [F, w₁, insertCoord_apply_same, removeCoord_insertCoord, coneMap,
        coneWeight_smul k σ ha, hq a (ne_of_gt ha), smul_smul, smul_add, smul_sub, neg_smul,
        one_smul]
      module
    refine ⟨?_, h.2.2 ?_⟩
    · rw [h.1, ← (measurePreserving_insertCoord k).setIntegral_preimage_emb
        (measurableEmbedding_insertCoord k), preimage_insertCoord_coneParameters]
      exact setIntegral_congr_fun (measurableSet_Ioi.prod (measurableSet_coneDomain M k σ)) hcongr
    · rw [← (measurePreserving_insertCoord k).integrableOn_comp_preimage
        (measurableEmbedding_insertCoord k), preimage_insertCoord_coneParameters]
      exact (hint c ⟨hc.1.1, hc.2⟩).congr_fun (fun p hp => (hcongr p hp).symm)
        (measurableSet_Ioi.prod (measurableSet_coneDomain M k σ))
  exact ⟨V ∩ V', hV.inter hV'o, ⟨hcV, hcV'⟩, fun c hc => (key c hc).2,
    (hlog.mono inter_subset_left fun c hc => ⟨hc.1.1, hc.2⟩).congr fun c hc => (key c hc).1⟩

include hE hM hup in
/-- One cone about a single point. -/
theorem exists_isLogSmoothOn_coneLeaf (hMn : M ∉ 𝒯.nodes)
    (hΩ : IsHalfSpaceLogForm (wall.map Embedding.some) U Ω) (hρ : ContDiff ℝ ∞ ρ)
    (hc₀ : 𝒯.IsAdmissible c₀) (hzero : ∀ B ∈ 𝒯.nodes, c₀.1 B = 0)
    (hU : ∀ i, 𝒯.position c₀ i ∈ U) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ K : ℝ, ∃ V : Set (TreeCoords P n), IsOpen V ∧ c₀ ∈ V ∧
      (∀ c ∈ V ∩ 𝒯.positiveCoords n, IntegrableOn
        (fun v => coneWeight k σ (v - placedPosition c M) •
          (𝒯.nearWeight M δ K c v • 𝒯.levelIntegrand ρ Ω E c v)) (𝒯.levelSet E c)) ∧
      IsLogSmoothOn 𝒯.scaleLog V (V ∩ 𝒯.positiveCoords n) fun c => ∫ v in 𝒯.levelSet E c,
        coneWeight k σ (v - placedPosition c M) •
          (𝒯.nearWeight M δ K c v • 𝒯.levelIntegrand ρ Ω E c v) := by
  obtain ⟨ε, hε, htube⟩ := 𝒯.exists_forall_isLogSmoothOn_splitMap (k := k) (σ := σ) hE hM hup hΩ
    hc₀ hzero hU (b₀ := 1) fun h => absurd h hMn
  have hδmem : Ioo (0 : ℝ) (ε / 2) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (half_pos hε)
  filter_upwards [hδmem] with δ hδ
  intro K
  let φ : TreeCoords P n × EuclideanSpace ℝ (Fin (n + 1)) →
      (TreeCoords P n × ℝ × ℝ) × EuclideanSpace ℝ (Fin n) := fun z =>
    ((z.1, z.2 k, 1), removeCoord k z.2)
  have hφ : ContDiff ℝ ∞ φ := by fun_prop
  let w₁ : TreeCoords P n × EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z =>
    coneSign σ * coneWeight k σ (coneVector k σ (removeCoord k z.2)) *
      unitBump n ((z.2 k / δ) • coneVector k σ (removeCoord k z.2)) *
        ρ (𝒯.levelPoint E z.1 (coneChild M k σ z))
  let G : TreeCoords P n × EuclideanSpace ℝ (Fin (n + 1)) → _ :=
    configurationPullback Ω fun z => 𝒯.levelConfiguration E (z.1, coneChild M k σ z)
  let F : TreeCoords P n × EuclideanSpace ℝ (Fin (n + 1)) → TreeCoords P n [⋀^Fin q]→L[ℝ] ℝ :=
    fun z => w₁ z • contractParameters (G z) (ContinuousLinearMap.id ℝ _)
  have hcfg : (fun z => 𝒯.levelConfiguration E (z.1, coneChild M k σ z)) =
      (𝒯.levelConfiguration E ∘ splitMap M k σ) ∘ φ := funext fun z => by
    simp only [Function.comp_apply, φ, splitMap]
    rw [𝒯.levelConfiguration_update hMn hE]
    rfl
  have hw₁ : ContDiff ℝ ∞ w₁ :=
    ((contDiff_const.mul ((contDiff_coneWeight_coneVector k σ).comp
      ((removeCoord k).contDiff.comp contDiff_snd))).mul
        ((unitBump n).contDiff.comp ((((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp
          contDiff_snd).div_const δ).smul ((contDiff_coneVector k σ).comp
            ((removeCoord k).contDiff.comp contDiff_snd))))).mul
      (hρ.comp ((𝒯.contDiff_levelPoint E).comp (contDiff_fst.prodMk contDiff_coneChild)))
  set S := insertCoord k '' (Icc (0 : ℝ) (2 * δ) ×ˢ
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ((n : ℝ) + 2))
  have hsupp : ∀ c : TreeCoords P n, ∀ y ∈ coneParameters (n := n) M k σ,
      coneWeight k σ (coneVector k σ (removeCoord k y)) ≠ 0 →
      unitBump n ((y k / δ) • coneVector k σ (removeCoord k y)) ≠ 0 →
        y ∈ S ∧ y k < ε ∧ ‖removeCoord k y‖ ≤ n + 2 := by
    intro c y hy hκ hb
    have hw := (norm_le_of_coneWeight_ne_zero k _ σ hκ).1
    have ha : y k ≤ 2 * δ := by
      by_contra h
      refine hb (unitBump_eq_zero ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hy.1 hδ.1)]
      calc (2 : ℝ) ≤ y k / δ * 1 := by rw [mul_one, le_div_iff₀ hδ.1]; linarith [not_le.1 h]
        _ ≤ _ := mul_le_mul_of_nonneg_left (one_le_norm_coneVector k _ σ) (div_pos hy.1 hδ.1).le
    exact ⟨⟨(y k, removeCoord k y), ⟨⟨hy.1.le, ha⟩, mem_closedBall_zero_iff.2 hw⟩,
      insertCoord_removeCoord k y⟩, by linarith [hδ.2], hw⟩
  obtain ⟨V, hV, hcV, hint, hlog⟩ := exists_isLogSmoothOn_setIntegral (F := F)
    (ℓ := 𝒯.scaleLog) (s₀ := 𝒯.positiveCoords n) (C := {c₀})
    (measurableSet_coneParameters (M := M) (k := k) (σ := σ)) isCompact_singleton
    ((isCompact_Icc.prod (isCompact_closedBall _ _)).image (insertCoord k).continuous : IsCompact S)
    (Eventually.of_forall fun c _ y hy hyS => by
      by_cases hκ : coneWeight k σ (coneVector k σ (removeCoord k y)) = 0
      · simp [F, w₁, hκ]
      by_cases hb : unitBump n ((y k / δ) • coneVector k σ (removeCoord k y)) = 0
      · simp [F, w₁, hb]
      exact absurd (hsupp c y hy hκ hb).1 hyS)
    fun x hx y hy => by
      obtain rfl := mem_singleton_iff.1 hx
      obtain ⟨⟨⟨a, w⟩, ⟨ha, hw⟩, rfl⟩, hcl⟩ := hy
      have hwD : w ∈ closure (coneDomain (n := n) M k σ) := by
        have := map_mem_closure (removeCoord k).continuous hcl
          (t := coneDomain (n := n) M k σ) fun y hy => hy.2
        simpa using this
      obtain ⟨O, hO, hzO, hF, -⟩ := htube x a 1 w hw (by simpa using hε)
        (by rw [abs_of_nonneg ha.1]; linarith [ha.2, hδ.2]) (by simpa using hε) hwD
      refine ⟨φ ⁻¹' O, hO.preimage hφ.continuous, by simpa [φ] using hzO, ?_⟩
      have hmaps : MapsTo φ (φ ⁻¹' O ∩ 𝒯.positiveCoords n ×ˢ coneParameters M k σ)
          (O ∩ scalePairPositive (𝒯.positiveCoords n) ×ˢ coneDomain M k σ) := fun z hz =>
        ⟨hz.1, ⟨hz.2.1, hz.2.2.1, one_pos⟩, hz.2.2.2⟩
      have hcomp := hF.comp (ℓ' := coordinateLogs 𝒯.scaleLog (n + 1)) (t := φ ⁻¹' O)
        hφ.contDiffOn (fun z hz => hz) hmaps fun i => by
          rcases i with (B | b) | j
          · exact (isLogSmoothOn_apply (ℓ := coordinateLogs 𝒯.scaleLog (n + 1))
              (Sum.inl B)).congr fun z _ => rfl
          · cases b
            · exact (isLogSmoothOn_of_contDiffOn (contDiffOn_const (c := (0 : ℝ)))).congr
                fun z _ => by simp [φ, coordinateLogs, scalePairLogs]
            · exact (isLogSmoothOn_apply (ℓ := coordinateLogs 𝒯.scaleLog (n + 1))
                (Sum.inr k)).congr fun z _ => by simp [φ, coordinateLogs, scalePairLogs]
          · exact (isLogSmoothOn_apply (ℓ := coordinateLogs 𝒯.scaleLog (n + 1))
              (Sum.inr (k.succAbove j))).congr fun z _ => by simp [φ, coordinateLogs]
      refine ((isLogSmoothOn_of_contDiffOn hw₁.contDiffOn).smul
        (hcomp.contractParameters (hφ.fderiv_right (m := ∞) (by simp)).contDiffOn)).congr
          fun z _ => ?_
      simp only [F, G, hcfg]
      rw [configurationPullback_comp (((𝒯.contDiff_levelConfiguration E).comp
        (contDiff_splitMap M k σ)).differentiable (by simp) _) (hφ.differentiable (by simp) z)]
      rfl
  obtain ⟨V', hV', hV'o, hcV'⟩ := eventually_nhds_iff.1
    (Metric.ball_mem_nhds c₀ hε : ∀ᶠ c in 𝓝 c₀, dist c c₀ < ε)
  have hnear : ∀ c y, 𝒯.nearWeight M δ K c (coneChild M k σ (c, y)) =
      unitBump n ((y k / δ) • coneVector k σ (removeCoord k y)) := fun c y => by
    rw [nearWeight, childCutoff_coneChild, innerCutoff, if_neg hMn, sub_zero]
  have key : ∀ c ∈ (V ∩ V') ∩ 𝒯.positiveCoords n,
      (∫ v in 𝒯.levelSet E c, coneWeight k σ (v - placedPosition c M) •
          (𝒯.nearWeight M δ K c v • 𝒯.levelIntegrand ρ Ω E c v)) =
        ∫ y in coneParameters M k σ, F (c, y) ∧
      IntegrableOn (fun v => coneWeight k σ (v - placedPosition c M) •
        (𝒯.nearWeight M δ K c v • 𝒯.levelIntegrand ρ Ω E c v)) (𝒯.levelSet E c) := by
    intro c hc
    have h := 𝒯.setIntegral_coneWeight (k := k) (σ := σ) hup hc.2.2
      (fun v => 𝒯.nearWeight M δ K c v • 𝒯.levelIntegrand ρ Ω E c v) fun y hy hκ hf => by
        rw [coneMap, coneWeight_smul k σ hy.1] at hκ
        have hne : unitBump n ((y k / δ) • coneVector k σ (removeCoord k y)) ≠ 0 :=
          fun h0 => hf (by simp [hnear, h0])
        obtain ⟨-, ha, hw⟩ := hsupp c y hy hκ hne
        obtain ⟨O, -, hzO, -, hpos⟩ := htube c (y k) 1 (removeCoord k y)
          (mem_closedBall_zero_iff.2 hw) (hV' c hc.1.2) (by rwa [abs_of_pos hy.1])
          (by simpa using hε) (subset_closure hy.2)
        have hlt : 0 < (𝒯.levelConfiguration E ∘ splitMap M k σ) (φ (c, y)) none 0 :=
          hpos _ ⟨hzO, ⟨hc.2, hy.1, one_pos⟩, hy.2⟩
        rw [← Function.comp_apply (f := 𝒯.levelConfiguration E ∘ splitMap M k σ) (g := φ),
          ← hcfg] at hlt
        exact hlt
    have hcongr : ∀ y ∈ coneParameters (n := n) M k σ, y k ^ n • coneWeight k σ (coneMap k σ y) •
        (𝒯.nearWeight M δ K c (coneChild M k σ (c, y)) •
          𝒯.levelIntegrand ρ Ω E c (coneChild M k σ (c, y))) = F (c, y) := by
      intro y hy
      rw [smul_comm (coneWeight k σ _) (𝒯.nearWeight M δ K c _),
        smul_comm (_ ^ n) (𝒯.nearWeight M δ K c _), smul_comm (_ ^ n) (coneWeight k σ _),
        𝒯.pow_smul_levelIntegrand_coneChild hE (ne_of_gt hy.1), hnear]
      simp only [F, w₁, G, coneMap, coneWeight_smul k σ hy.1, smul_smul]
      congr 1
      ring
    refine ⟨h.1.trans (setIntegral_congr_fun measurableSet_coneParameters hcongr), h.2.2 ?_⟩
    exact (hint c ⟨hc.1.1, hc.2⟩).congr_fun (fun y hy => (hcongr y hy).symm)
      measurableSet_coneParameters
  exact ⟨V ∩ V', hV.inter hV'o, ⟨hcV rfl, hcV'⟩, fun c hc => (key c hc).2,
    (hlog.mono inter_subset_left fun c hc => ⟨hc.1.1, hc.2⟩).congr fun c hc => (key c hc).1⟩

include hE hM hup in
/-- **The integral near a child.** -/
theorem exists_isLogSmoothOn_nearPart
    (hΩ : IsHalfSpaceLogForm (wall.map Embedding.some) U Ω) (hρ : ContDiff ℝ ∞ ρ)
    (hc₀ : 𝒯.IsAdmissible c₀) (hzero : ∀ B ∈ 𝒯.nodes, c₀.1 B = 0)
    (hU : ∀ i, 𝒯.position c₀ i ∈ U) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ K in atTop, ∃ V : Set (TreeCoords P n), IsOpen V ∧ c₀ ∈ V ∧
      (∀ c ∈ V ∩ 𝒯.positiveCoords n, IntegrableOn
        (fun v => 𝒯.nearWeight M δ K c v • 𝒯.levelIntegrand ρ Ω E c v) (𝒯.levelSet E c)) ∧
      IsLogSmoothOn 𝒯.scaleLog V (V ∩ 𝒯.positiveCoords n) fun c =>
        ∫ v in 𝒯.levelSet E c, 𝒯.nearWeight M δ K c v • 𝒯.levelIntegrand ρ Ω E c v := by
  classical
  have hcone : ∀ i : Fin (n + 1) × Bool, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ K in atTop,
      ∃ V : Set (TreeCoords P n), IsOpen V ∧ c₀ ∈ V ∧
        (∀ c ∈ V ∩ 𝒯.positiveCoords n, IntegrableOn
          (fun v => coneWeight i.1 i.2 (v - placedPosition c M) •
            (𝒯.nearWeight M δ K c v • 𝒯.levelIntegrand ρ Ω E c v)) (𝒯.levelSet E c)) ∧
        IsLogSmoothOn 𝒯.scaleLog V (V ∩ 𝒯.positiveCoords n) fun c => ∫ v in 𝒯.levelSet E c,
          coneWeight i.1 i.2 (v - placedPosition c M) •
            (𝒯.nearWeight M δ K c v • 𝒯.levelIntegrand ρ Ω E c v) := fun i => by
    by_cases hMn : M ∈ 𝒯.nodes
    · exact 𝒯.exists_isLogSmoothOn_coneNode hE hM hup hMn hΩ hρ hc₀ hzero hU
    · exact (𝒯.exists_isLogSmoothOn_coneLeaf hE hM hup hMn hΩ hρ hc₀ hzero hU).mono
        fun δ h => Eventually.of_forall h
  filter_upwards [eventually_all.2 hcone] with δ hδ
  filter_upwards [eventually_all.2 hδ] with K hK
  choose V hV hcV hint hlog using hK
  have hsum : ∀ c, (fun v => ∑ i : Fin (n + 1) × Bool, coneWeight i.1 i.2 (v - placedPosition c M) •
      (𝒯.nearWeight M δ K c v • 𝒯.levelIntegrand ρ Ω E c v)) =ᵐ[volume.restrict (𝒯.levelSet E c)]
      fun v => 𝒯.nearWeight M δ K c v • 𝒯.levelIntegrand ρ Ω E c v := fun c => by
    refine ae_restrict_of_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (placedPosition c M))] with v hv
    rw [← Finset.sum_smul, sum_coneWeight (sub_ne_zero.2 hv), one_smul]
  refine ⟨⋂ i, V i, isOpen_iInter_of_finite hV, mem_iInter.2 hcV, fun c hc => ?_, ?_⟩
  · exact (integrable_finsetSum _ fun i _ => hint i c ⟨mem_iInter.1 hc.1 i, hc.2⟩).congr (hsum c)
  refine (IsLogSmoothOn.finsetSum Finset.univ fun i _ => (hlog i).mono (iInter_subset V i)
    fun c hc => ⟨mem_iInter.1 hc.1 i, hc.2⟩).congr fun c hc => ?_
  rw [← integral_congr_ae (hsum c),
    integral_finsetSum _ fun i _ => hint i c ⟨mem_iInter.1 hc.1 i, hc.2⟩]

end ModelTree

end QuantisationTheory.BVBFV

end
