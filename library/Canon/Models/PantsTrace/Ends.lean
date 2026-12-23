import Canon.Models.PantsTrace.Boundary

open Set Function Metric Topology Module Manifold ClosedOrientedManifold PlaneCircles
open scoped Manifold ContDiff

noncomputable section

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E1" => EuclideanSpace ℝ (Fin 1)
local notation "HM" => ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)

namespace PantsTrace

/-- Membership in the three circles in coordinates. -/
theorem mem_boundarySet_iff_coords (w : E2) : w ∈ boundarySet ↔
    w 0 ^ 2 + w 1 ^ 2 = R ^ 2 ∨ (w 0 - a) ^ 2 + w 1 ^ 2 = 1 ∨ (w 0 + a) ^ 2 + w 1 ^ 2 = 1 := by
  have hR : (0 : ℝ) ≤ R := by norm_num [R]
  have h1 : ∀ d : ℝ, 0 ≤ d → (d = 1 ↔ d ^ 2 = 1) := fun d hd =>
    ⟨fun h => by rw [h, one_pow], fun h => (sq_eq_sq₀ hd zero_le_one).1 (h.trans (one_pow 2).symm)⟩
  rw [← norm_sq_coords, ← dist_cP_sq, ← dist_cM_sq, sq_eq_sq₀ (norm_nonneg _) hR,
    ← h1 _ dist_nonneg, ← h1 _ dist_nonneg]
  simp only [boundarySet, mem_union, mem_sphere, dist_zero_right, or_assoc]

/-- The interior of the range of the model: the second coordinate positive. -/
theorem interior_range_model : interior (range (𝓑 1)) = {w : E1 × E1 | 0 < w.2 0} := by
  rw [ModelWithCorners.range_prod, interior_prod_eq, ModelWithCorners.Boundaryless.range_eq_univ,
    interior_univ, interior_range_modelWithCornersEuclideanHalfSpace]
  ext w
  simp only [mem_prod, mem_univ, mem_ofPred_eq, true_and]

/-- A point lies on the boundary iff the second coordinate of its own chart is `≤ 0`. -/
theorem mem_boundary_iff_chartFormula [ChartedSpace HM Pants] (hS : ChartSpec) (x : Pants) :
    x ∈ (𝓑 1).boundary Pants ↔ (chartFormula x.1 x.1).2 0 ≤ 0 := by
  have hx : extChartAt (𝓑 1) x x = chartFormula x.1 x.1 := (hS x).2 x (mem_chart_source HM x)
  change (𝓑 1).IsBoundaryPoint x ↔ _
  rw [← not_iff_not, ← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, not_le]
  change extChartAt (𝓑 1) x x ∈ interior (range (𝓑 1)) ↔ _
  rw [hx, interior_range_model, mem_ofPred_eq]

/-- The outer collar sees the three circles. -/
theorem chartFormula_self_outer {x : E2} (hx : x ∈ pantsSet) (ho : 4 < ‖x‖) :
    (chartFormula x x).2 0 ≤ 0 ↔ x ∈ boundarySet := by
  have hk : chartKind x = .outer := if_pos ho
  have hX := norm_sq_coords x
  have h16 : 16 < x 0 ^ 2 + x 1 ^ 2 := by nlinarith [norm_nonneg x]
  rw [mem_pantsSet_iff] at hx
  obtain ⟨h1, h2, h3⟩ := hx
  rw [mem_boundarySet_iff_coords]
  simp only [chartFormula, hk, PiLp.single_apply, if_true, hX]
  norm_num [R, a] at *
  constructor
  · intro h; left; linarith
  · rintro (h | h | h) <;> nlinarith

/-- The right hole collar sees the three circles. -/
theorem chartFormula_self_right {x : E2} (hx : x ∈ pantsSet) (ho : ¬ 4 < ‖x‖)
    (hr : dist x cP < 21 / 20) : (chartFormula x x).2 0 ≤ 0 ↔ x ∈ boundarySet := by
  have hk : chartKind x = .right := by rw [chartKind, if_neg ho, if_pos hr]
  have hX := norm_sq_coords x
  have hP := dist_cP_sq x
  have h16 : x 0 ^ 2 + x 1 ^ 2 ≤ 16 := by nlinarith [norm_nonneg x]
  have hr' : (x 0 - a) ^ 2 + x 1 ^ 2 < (21 / 20) ^ 2 := by
    rw [← hP]; exact pow_lt_pow_left₀ hr dist_nonneg two_ne_zero
  rw [mem_pantsSet_iff] at hx
  obtain ⟨h1, h2, h3⟩ := hx
  rw [mem_boundarySet_iff_coords]
  simp only [chartFormula, hk, PiLp.single_apply, if_true, ← dist_eq_norm, hP]
  norm_num [R, a] at *
  constructor
  · intro h; right; left; linarith
  · rintro (h | h | h) <;> nlinarith

/-- The left hole collar sees the three circles. -/
theorem chartFormula_self_left {x : E2} (hx : x ∈ pantsSet) (ho : ¬ 4 < ‖x‖)
    (hr : ¬ dist x cP < 21 / 20) (hl : dist x cM < 21 / 20) :
    (chartFormula x x).2 0 ≤ 0 ↔ x ∈ boundarySet := by
  have hk : chartKind x = .left := by rw [chartKind, if_neg ho, if_neg hr, if_pos hl]
  have hX := norm_sq_coords x
  have hM := dist_cM_sq x
  have h16 : x 0 ^ 2 + x 1 ^ 2 ≤ 16 := by nlinarith [norm_nonneg x]
  have hl' : (x 0 + a) ^ 2 + x 1 ^ 2 < (21 / 20) ^ 2 := by
    rw [← hM]; exact pow_lt_pow_left₀ hl dist_nonneg two_ne_zero
  rw [mem_pantsSet_iff] at hx
  obtain ⟨h1, h2, h3⟩ := hx
  rw [mem_boundarySet_iff_coords]
  simp only [chartFormula, hk, PiLp.single_apply, if_true, ← dist_eq_norm, hM]
  norm_num [R, a] at *
  constructor
  · intro h; right; right; linarith
  · rintro (h | h | h) <;> nlinarith

/-- The interior chart sees none of the three circles. -/
theorem chartFormula_self_inner {x : E2} (ho : ¬ 4 < ‖x‖)
    (hr : ¬ dist x cP < 21 / 20) (hl : ¬ dist x cM < 21 / 20) :
    (chartFormula x x).2 0 ≤ 0 ↔ x ∈ boundarySet := by
  have hk : chartKind x = .inner := by rw [chartKind, if_neg ho, if_neg hr, if_neg hl]
  have hX := norm_sq_coords x
  have hP := dist_cP_sq x
  have hM := dist_cM_sq x
  have h16 : x 0 ^ 2 + x 1 ^ 2 ≤ 16 := by nlinarith [norm_nonneg x]
  have hr' : (21 / 20) ^ 2 ≤ (x 0 - a) ^ 2 + x 1 ^ 2 := by
    rw [← hP]; exact pow_le_pow_left₀ (by norm_num) (not_lt.1 hr) 2
  have hl' : (21 / 20) ^ 2 ≤ (x 0 + a) ^ 2 + x 1 ^ 2 := by
    rw [← hM]; exact pow_le_pow_left₀ (by norm_num) (not_lt.1 hl) 2
  rw [mem_boundarySet_iff_coords]
  simp only [chartFormula, hk, PiLp.single_apply, if_true]
  norm_num [R, a] at *
  constructor
  · intro h; nlinarith
  · rintro (h | h | h) <;> nlinarith

/-- At a point of the pants, the second coordinate of its own chart is `≤ 0` iff the point is on
one of the three circles. -/
theorem chartFormula_self_le_iff {x : E2} (hx : x ∈ pantsSet) :
    (chartFormula x x).2 0 ≤ 0 ↔ x ∈ boundarySet := by
  by_cases ho : 4 < ‖x‖
  · exact chartFormula_self_outer hx ho
  by_cases hr : dist x cP < 21 / 20
  · exact chartFormula_self_right hx ho hr
  by_cases hl : dist x cM < 21 / 20
  · exact chartFormula_self_left hx ho hr hl
  · exact chartFormula_self_inner ho hr hl

/-- A continuous map from a `1`-manifold into the pants is an immersion at `y` if, on the chart
of `y`, the chart formula at `f y` reads `f` as `t ↦ L (t, 0)`. -/
theorem isImmersionAt_of_chartFormula {M : Type} [TopologicalSpace M] [ChartedSpace E1 M]
    [IsManifold (𝓡 1) ∞ M] [ChartedSpace HM Pants] [IsManifold (𝓑 1) ∞ Pants] (hS : ChartSpec)
    {f : M → Pants} (hf : Continuous f) (y : M) (L : (E1 × E1) ≃L[ℝ] E1 × E1)
    (h : ∀ x ∈ (chartAt E1 y).source, f x ∈ (chartAt HM (f y)).source →
      chartFormula (f y).1 (f x).1 = L (chartAt E1 y x, 0)) :
    IsImmersionAtOfComplement E1 (𝓡 1) (𝓑 1) ∞ f y := by
  set U := f ⁻¹' (chartAt HM (f y)).source with hUdef
  have hU : IsOpen U := (chartAt HM (f y)).open_source.preimage hf
  set e := (chartAt E1 y).restr U with he
  have hes : e.source = (chartAt E1 y).source ∩ U := by
    rw [he, OpenPartialHomeomorph.restr_source, hU.interior_eq]
  refine IsImmersionAtOfComplement.mk_of_continuousAt hf.continuousAt L e (chartAt HM (f y))
    ?_ (mem_chart_source HM (f y))
    (restr_mem_maximalAtlas _ (IsManifold.chart_mem_maximalAtlas y) hU)
    (IsManifold.chart_mem_maximalAtlas (f y)) ?_
  · rw [hes]; exact ⟨mem_chart_source E1 y, mem_chart_source HM (f y)⟩
  · intro u hu
    have hx := (e.extend (𝓡 1)).map_target hu
    rw [OpenPartialHomeomorph.extend_source, hes] at hx
    have hxu : e.extend (𝓡 1) ((e.extend (𝓡 1)).symm u) = u := (e.extend (𝓡 1)).right_inv hu
    set x := (e.extend (𝓡 1)).symm u
    have hfx : extChartAt (𝓑 1) (f y) (f x) = chartFormula (f y).1 (f x).1 :=
      (hS (f y)).2 (f x) hx.2
    change extChartAt (𝓑 1) (f y) (f x) = L (u, 0)
    rw [hfx, h x hx.1 hx.2, ← hxu]
    rfl

/-- A point of `Σ₁` lies on the unit circle about `(3, 0)`, the centre of its chart. -/
theorem sigma1_circle (q : sigmaCircles 1) : (q.1 0 - 3) ^ 2 + q.1 1 ^ 2 = 1 ∧ cx q.1 = 3 := by
  obtain ⟨h, k, hk1, hk2, hc⟩ := circle_of_mem q.2
  obtain rfl : k = 1 := le_antisymm hk2 hk1
  have h3 : (3 : ℝ) * ((1 : ℕ) : ℝ) = 3 := by norm_num
  rw [hc, h3] at h
  exact ⟨h, hc.trans h3⟩

/-- `inclIn` is `inclInAmb` on `Σ₁`. -/
theorem inclIn_val (q : sigmaCircles 1) : (inclIn q : E2) = inclInAmb q.1 :=
  toPants_val (inclInAmb_mem (sigma1_circle q).1).1

/-- `inclInAmb` is continuous. -/
theorem continuous_inclInAmb : Continuous inclInAmb := by
  have c0 := (contDiff_c2 0).continuous
  have c1 := (contDiff_c2 1).continuous
  unfold inclInAmb pt
  fun_prop

/-- The incoming end is continuous. -/
theorem continuous_inclIn : Continuous inclIn := by
  refine continuous_induced_rng.2 ?_
  have h : (Subtype.val ∘ inclIn) = inclInAmb ∘ Subtype.val := funext inclIn_val
  rw [h]
  exact continuous_inclInAmb.comp continuous_subtype_val

/-- The incoming end is injective. -/
theorem injective_inclIn : Injective inclIn := by
  intro x y h
  have h' := congrArg Subtype.val h
  rw [inclIn_val, inclIn_val] at h'
  have e0 := congrArg (· 0) h'
  have e1 := congrArg (· 1) h'
  simp only [inclInAmb, pt_zero, pt_one] at e0 e1
  norm_num [R] at e0 e1
  exact Subtype.ext (ext2 (by linarith) e0)

/-- The linear automorphism `(s, t) ↦ (R s, t)` of `ℝ¹ × ℝ¹`. -/
def scaleR : (E1 × E1) ≃L[ℝ] E1 × E1 :=
  have hR : R ≠ 0 := by norm_num [R]
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun w => (R • w.1, w.2)
      invFun := fun w => (R⁻¹ • w.1, w.2)
      map_add' v w := Prod.ext (smul_add _ _ _) rfl
      map_smul' c w := Prod.ext (smul_comm _ _ _) rfl
      left_inv w := Prod.ext (inv_smul_smul₀ hR _) rfl
      right_inv w := Prod.ext (smul_inv_smul₀ hR _) rfl }

/-- `scaleR` in formula. -/
theorem scaleR_apply (w : E1 × E1) : scaleR w = (R • w.1, w.2) := rfl

/-- In the outer collar chart at `inclIn y`, `inclIn` reads `t ↦ (R t, 0)`. -/
theorem chartFormula_inclIn (y x : sigmaCircles 1) :
    chartFormula (inclIn y).1 (inclIn x).1 = scaleR (chartAt E1 y x, 0) := by
  obtain ⟨hy, hcy⟩ := sigma1_circle y
  obtain ⟨hx, -⟩ := sigma1_circle x
  obtain ⟨-, hny⟩ := inclInAmb_mem hy
  obtain ⟨-, hnx⟩ := inclInAmb_mem hx
  have hk : chartKind (inclInAmb y.1) = .outer := if_pos (by rw [hny]; norm_num [R])
  have hd : chartDir (inclInAmb y.1) = R⁻¹ • inclInAmb y.1 := by
    rw [chartDir, hk]
    simp only [kindCentre, sub_zero, hny]
  rw [inclIn_val, inclIn_val, scaleR_apply]
  simp only [chartFormula, hk, hd, hnx, sub_self]
  change _ = (R • (tco y.1 x.1 • eT), (0 : E1))
  have hR : R ≠ 0 := by norm_num [R]
  refine Prod.ext (ext1 ?_) (ext1 ?_)
  · simp only [PiLp.single_apply, if_true, PiLp.smul_apply, eT_zero, smul_eq_mul, inner_coords,
      perp_zero, perp_one, inclInAmb, pt_zero, pt_one, tco, hcy]
    field_simp
    ring
  · simp only [PiLp.single_apply, if_true, PiLp.zero_apply]

/-- The incoming end is a smooth embedding. -/
theorem isSmoothEmbedding_inclIn [ChartedSpace HM Pants] [IsManifold (𝓑 1) ∞ Pants]
    (hS : ChartSpec) : IsSmoothEmbedding (𝓡 1) (𝓑 1) ∞ inclIn :=
  ⟨⟨E1, inferInstance, inferInstance, fun y => isImmersionAt_of_chartFormula hS
      continuous_inclIn y scaleR fun x _ _ => chartFormula_inclIn y x⟩,
    (continuous_inclIn.isClosedEmbedding injective_inclIn).isEmbedding⟩

/-- A point of `Σ₂` lies on the unit circle about `(3, 0)` or about `(6, 0)`, the centre of its
chart. -/
theorem sigma2_circle (q : sigmaCircles 2) :
    ((q.1 0 - 3) ^ 2 + q.1 1 ^ 2 = 1 ∧ cx q.1 = 3) ∨
      ((q.1 0 - 6) ^ 2 + q.1 1 ^ 2 = 1 ∧ cx q.1 = 6) := by
  obtain ⟨h, k, hk1, hk2, hc⟩ := circle_of_mem q.2
  interval_cases k
  · have h3 : (3 : ℝ) * ((1 : ℕ) : ℝ) = 3 := by norm_num
    rw [hc, h3] at h
    exact Or.inl ⟨h, hc.trans h3⟩
  · have h6 : (3 : ℝ) * ((2 : ℕ) : ℝ) = 6 := by norm_num
    rw [hc, h6] at h
    exact Or.inr ⟨h, hc.trans h6⟩

/-- `inclOutAmb` on the first circle of `Σ₂`: the point reflection onto the right hole circle. -/
theorem inclOutAmb_one {q : E2} (hq : (q 0 - 3) ^ 2 + q 1 ^ 2 = 1) :
    inclOutAmb q = pt (a + 3 - q 0) (-q 1) :=
  if_pos (by nlinarith [sq_nonneg (q 1)])

/-- `inclOutAmb` on the second circle of `Σ₂`: the translation onto the left hole circle. -/
theorem inclOutAmb_two {q : E2} (hq : (q 0 - 6) ^ 2 + q 1 ^ 2 = 1) :
    inclOutAmb q = pt (q 0 - 6 - a) (q 1) :=
  if_neg (by nlinarith [sq_nonneg (q 1)])

/-- `inclOut` lands: it is `inclOutAmb` on `Σ₂`. -/
theorem inclOut_val (q : sigmaCircles 2) : (inclOut q : E2) = inclOutAmb q.1 := by
  rcases sigma2_circle q with ⟨h, -⟩ | ⟨h, -⟩
  · exact toPants_val (inclOutAmb_mem_one h).1
  · exact toPants_val (inclOutAmb_mem_two h).1

/-- On `Σ₂`, the points left of `x₀ = 9/2` (the first circle) form a clopen set. -/
theorem isClopen_sigma2_one : IsClopen {q : sigmaCircles 2 | q.1 0 < 9 / 2} := by
  have c : Continuous fun q : sigmaCircles 2 => q.1 0 :=
    (contDiff_c2 0).continuous.comp continuous_subtype_val
  refine ⟨?_, isOpen_lt c continuous_const⟩
  have h : {q : sigmaCircles 2 | q.1 0 < 9 / 2} = {q | q.1 0 ≤ 9 / 2} := by
    ext q
    simp only [mem_ofPred_eq]
    refine ⟨le_of_lt, fun h => ?_⟩
    rcases sigma2_circle q with ⟨h1, -⟩ | ⟨h1, -⟩ <;> nlinarith [sq_nonneg (q.1 1)]
  rw [h]
  exact isClosed_le c continuous_const

/-- The outgoing end is continuous. -/
theorem continuous_inclOut : Continuous inclOut := by
  refine continuous_induced_rng.2 ?_
  have h : (Subtype.val ∘ inclOut) = fun q : sigmaCircles 2 => inclOutAmb q.1 :=
    funext inclOut_val
  rw [h]
  have c0 := (contDiff_c2 0).continuous
  have c1 := (contDiff_c2 1).continuous
  unfold inclOutAmb pt
  refine continuous_if (fun q hq => ?_) (Continuous.continuousOn (by fun_prop))
    (Continuous.continuousOn (by fun_prop))
  rw [isClopen_sigma2_one.frontier_eq] at hq
  exact absurd hq (notMem_empty q)

/-- No point is on both hole circles. -/
theorem not_both_holes (w : E2) :
    ¬ ((w 0 - a) ^ 2 + w 1 ^ 2 = 1 ∧ (w 0 + a) ^ 2 + w 1 ^ 2 = 1) := by
  rintro ⟨h1, h2⟩
  norm_num [a] at h1 h2
  nlinarith [sq_nonneg (w 1)]

/-- The outgoing end is injective. -/
theorem injective_inclOut : Injective inclOut := by
  intro x y h
  have h' := congrArg Subtype.val h
  rw [inclOut_val, inclOut_val] at h'
  have hP := dist_cP_sq (inclOutAmb x.1)
  have hM := dist_cM_sq (inclOutAmb x.1)
  rcases sigma2_circle x with ⟨hx, -⟩ | ⟨hx, -⟩ <;> rcases sigma2_circle y with ⟨hy, -⟩ | ⟨hy, -⟩
  · rw [inclOutAmb_one hx, inclOutAmb_one hy] at h'
    have e0 := congrArg (· 0) h'
    have e1 := congrArg (· 1) h'
    simp only [pt_zero, pt_one] at e0 e1
    exact Subtype.ext (ext2 (by linarith) (by linarith))
  · have d1 := (inclOutAmb_mem_one hx).2
    have d2 := (inclOutAmb_mem_two hy).2
    rw [← h'] at d2
    rw [d1, one_pow] at hP
    rw [d2, one_pow] at hM
    exact absurd ⟨hP.symm, hM.symm⟩ (not_both_holes _)
  · have d1 := (inclOutAmb_mem_two hx).2
    have d2 := (inclOutAmb_mem_one hy).2
    rw [← h'] at d2
    rw [d2, one_pow] at hP
    rw [d1, one_pow] at hM
    exact absurd ⟨hP.symm, hM.symm⟩ (not_both_holes _)
  · rw [inclOutAmb_two hx, inclOutAmb_two hy] at h'
    have e0 := congrArg (· 0) h'
    have e1 := congrArg (· 1) h'
    simp only [pt_zero, pt_one] at e0 e1
    exact Subtype.ext (ext2 (by linarith) (by linarith))

/-- The first circle of `Σ₂` lands where the chart is the right hole collar. -/
theorem chartKind_inclOutAmb_one {q : E2} (hq : (q 0 - 3) ^ 2 + q 1 ^ 2 = 1) :
    chartKind (inclOutAmb q) = .right := by
  have hd := (inclOutAmb_mem_one hq).2
  have hX : ‖inclOutAmb q‖ ^ 2 = (a + 3 - q 0) ^ 2 + (-q 1) ^ 2 := by
    rw [norm_sq_coords, inclOutAmb_one hq, pt_zero, pt_one]
  obtain ⟨h0, -⟩ := abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (q 1)]) :
    |q 0 - 3| ≤ 1)
  have hn : ¬ 4 < ‖inclOutAmb q‖ := fun h => by
    have h16 : 16 < ‖inclOutAmb q‖ ^ 2 := by nlinarith [norm_nonneg (inclOutAmb q)]
    norm_num [a] at hX
    nlinarith
  rw [chartKind, if_neg hn, if_pos (by rw [hd]; norm_num)]

/-- The second circle of `Σ₂` lands where the chart is the left hole collar. -/
theorem chartKind_inclOutAmb_two {q : E2} (hq : (q 0 - 6) ^ 2 + q 1 ^ 2 = 1) :
    chartKind (inclOutAmb q) = .left := by
  have hd := (inclOutAmb_mem_two hq).2
  have hX : ‖inclOutAmb q‖ ^ 2 = (q 0 - 6 - a) ^ 2 + q 1 ^ 2 := by
    rw [norm_sq_coords, inclOutAmb_two hq, pt_zero, pt_one]
  have hP : dist (inclOutAmb q) cP ^ 2 = (q 0 - 6 - a - a) ^ 2 + q 1 ^ 2 := by
    rw [dist_cP_sq, inclOutAmb_two hq, pt_zero, pt_one]
  obtain ⟨h0, h0'⟩ := abs_le.1 (abs_le_one_iff_mul_self_le_one.2
    (by nlinarith [sq_nonneg (q 1)]) : |q 0 - 6| ≤ 1)
  have hn : ¬ 4 < ‖inclOutAmb q‖ := fun h => by
    have h16 : 16 < ‖inclOutAmb q‖ ^ 2 := by nlinarith [norm_nonneg (inclOutAmb q)]
    norm_num [a] at hX
    nlinarith
  have hr : ¬ dist (inclOutAmb q) cP < 21 / 20 := fun h => by
    norm_num [a] at hP
    nlinarith [dist_nonneg (x := inclOutAmb q) (y := cP), sq_nonneg (q 1)]
  rw [chartKind, if_neg hn, if_neg hr, if_pos (by rw [hd]; norm_num)]

/-- In the right hole collar chart at `inclOut y`, `inclOut` reads `t ↦ (t, 0)`. -/
theorem chartFormula_inclOutAmb_one {y x : E2} (hy : (y 0 - 3) ^ 2 + y 1 ^ 2 = 1)
    (hx : (x 0 - 3) ^ 2 + x 1 ^ 2 = 1) (hcy : cx y = 3) :
    chartFormula (inclOutAmb y) (inclOutAmb x) = (tco y x • eT, 0) := by
  have hk := chartKind_inclOutAmb_one hy
  have hdy := (inclOutAmb_mem_one hy).2
  have hdx := (inclOutAmb_mem_one hx).2
  have hd : chartDir (inclOutAmb y) = inclOutAmb y - cP := by
    rw [chartDir, hk]
    simp only [kindCentre, ← dist_eq_norm, hdy, inv_one, one_smul]
  simp only [chartFormula, hk, hd, ← dist_eq_norm, hdx, one_pow, sub_self]
  refine Prod.ext (ext1 ?_) (ext1 ?_)
  · simp only [PiLp.single_apply, if_true, PiLp.smul_apply, eT_zero, smul_eq_mul, mul_one,
      inner_coords, perp_zero, perp_one, PiLp.sub_apply, inclOutAmb_one hy, inclOutAmb_one hx,
      pt_zero, pt_one, cP, eX_zero, eX_one, tco, hcy]
    ring
  · simp only [PiLp.single_apply, if_true, PiLp.zero_apply]

/-- In the left hole collar chart at `inclOut y`, `inclOut` reads `t ↦ (t, 0)`. -/
theorem chartFormula_inclOutAmb_two {y x : E2} (hy : (y 0 - 6) ^ 2 + y 1 ^ 2 = 1)
    (hx : (x 0 - 6) ^ 2 + x 1 ^ 2 = 1) (hcy : cx y = 6) :
    chartFormula (inclOutAmb y) (inclOutAmb x) = (tco y x • eT, 0) := by
  have hk := chartKind_inclOutAmb_two hy
  have hdy := (inclOutAmb_mem_two hy).2
  have hdx := (inclOutAmb_mem_two hx).2
  have hd : chartDir (inclOutAmb y) = inclOutAmb y - cM := by
    rw [chartDir, hk]
    simp only [kindCentre, ← dist_eq_norm, hdy, inv_one, one_smul]
  simp only [chartFormula, hk, hd, ← dist_eq_norm, hdx, one_pow, sub_self]
  refine Prod.ext (ext1 ?_) (ext1 ?_)
  · simp only [PiLp.single_apply, if_true, PiLp.smul_apply, eT_zero, smul_eq_mul, mul_one,
      inner_coords, perp_zero, perp_one, PiLp.sub_apply, inclOutAmb_two hy, inclOutAmb_two hx,
      pt_zero, pt_one, cM, eX_zero, eX_one, tco, hcy]
    ring
  · simp only [PiLp.single_apply, if_true, PiLp.zero_apply]

/-- On the chart of `y`, in the hole collar chart at `inclOut y`, `inclOut` reads `t ↦ (t, 0)`. -/
theorem chartFormula_inclOut (y x : sigmaCircles 2) (hx : x ∈ (chartAt E1 y).source) :
    chartFormula (inclOut y).1 (inclOut x).1 = (chartAt E1 y x, 0) := by
  have hc : cx x.1 = cx y.1 := cx_eq_cx y.2 x.2 hx.2
  change _ = (tco y.1 x.1 • eT, 0)
  rw [inclOut_val, inclOut_val]
  rcases sigma2_circle y with ⟨hy, hcy⟩ | ⟨hy, hcy⟩ <;>
    rcases sigma2_circle x with ⟨hx', hcx⟩ | ⟨hx', hcx⟩
  · exact chartFormula_inclOutAmb_one hy hx' hcy
  · rw [hcx, hcy] at hc; norm_num at hc
  · rw [hcx, hcy] at hc; norm_num at hc
  · exact chartFormula_inclOutAmb_two hy hx' hcy

/-- The outgoing end is a smooth embedding. -/
theorem isSmoothEmbedding_inclOut [ChartedSpace HM Pants] [IsManifold (𝓑 1) ∞ Pants]
    (hS : ChartSpec) : IsSmoothEmbedding (𝓡 1) (𝓑 1) ∞ inclOut :=
  ⟨⟨E1, inferInstance, inferInstance, fun y => isImmersionAt_of_chartFormula hS
      continuous_inclOut y (ContinuousLinearEquiv.refl ℝ _) fun x hx _ =>
        chartFormula_inclOut y x hx⟩,
    (continuous_inclOut.isClosedEmbedding injective_inclOut).isEmbedding⟩

/-- The incoming end lands on the outer circle. -/
theorem norm_inclIn (q : sigmaCircles 1) : ‖(inclIn q : E2)‖ = R := by
  rw [inclIn_val]
  exact (inclInAmb_mem (sigma1_circle q).1).2

/-- The outgoing end lands on a hole circle. -/
theorem inclOut_hole (q : sigmaCircles 2) :
    dist (inclOut q : E2) cP = 1 ∨ dist (inclOut q : E2) cM = 1 := by
  rw [inclOut_val]
  rcases sigma2_circle q with ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl (inclOutAmb_mem_one h).2
  · exact Or.inr (inclOutAmb_mem_two h).2

/-- The ranges of the two ends are disjoint. -/
theorem disjoint_range_ends : Disjoint (range inclIn) (range inclOut) := by
  rw [Set.disjoint_iff_forall_ne]
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
  have hn := norm_inclIn x
  rw [h] at hn
  have hX := norm_sq_coords (inclOut y : E2)
  have hP := dist_cP_sq (inclOut y : E2)
  have hM := dist_cM_sq (inclOut y : E2)
  rw [hn] at hX
  rcases inclOut_hole y with hd | hd
  · rw [hd] at hP
    norm_num [R, a] at hX hP
    nlinarith [sq_nonneg ((inclOut y : E2) 1)]
  · rw [hd] at hM
    norm_num [R, a] at hX hM
    nlinarith [sq_nonneg ((inclOut y : E2) 1)]

/-- The ranges of the two ends are the three circles. -/
theorem range_union_ends : range inclIn ∪ range inclOut = Subtype.val ⁻¹' boundarySet := by
  have hR : R ≠ 0 := by norm_num [R]
  ext w
  simp only [mem_union, mem_range, mem_preimage]
  constructor
  · rintro (⟨x, rfl⟩ | ⟨y, rfl⟩)
    · exact Or.inl (Or.inl (mem_sphere_zero_iff_norm.2 (norm_inclIn x)))
    · rcases inclOut_hole y with hd | hd
      · exact Or.inl (Or.inr hd)
      · exact Or.inr hd
  · intro hw
    rw [mem_boundarySet_iff_coords] at hw
    rcases hw with h | h | h
    · have hq : (pt (3 - w.1 1 / R) (w.1 0 / R) 0 - 3 * ((1 : ℕ) : ℝ)) ^ 2 +
          pt (3 - w.1 1 / R) (w.1 0 / R) 1 ^ 2 = 1 := by
        rw [pt_zero, pt_one, Nat.cast_one, mul_one]
        calc (3 - w.1 1 / R - 3) ^ 2 + (w.1 0 / R) ^ 2 = (w.1 0 ^ 2 + w.1 1 ^ 2) / R ^ 2 := by
                ring
          _ = 1 := by rw [h]; exact div_self (pow_ne_zero 2 hR)
      let q : sigmaCircles 1 := ⟨_, mem_circlesSet_iff.2 ⟨1, le_rfl, le_rfl, hq⟩⟩
      refine Or.inl ⟨q, Subtype.ext ((inclIn_val q).trans ?_)⟩
      change inclInAmb (pt (3 - w.1 1 / R) (w.1 0 / R)) = w.1
      refine ext2 ?_ ?_
      · simp only [inclInAmb, pt_zero, pt_one]
        exact mul_div_cancel₀ _ hR
      · simp only [inclInAmb, pt_zero, pt_one]
        rw [show -(R * (3 - w.1 1 / R - 3)) = R * (w.1 1 / R) by ring]
        exact mul_div_cancel₀ _ hR
    · have hq : (pt (a + 3 - w.1 0) (-w.1 1) 0 - 3 * ((1 : ℕ) : ℝ)) ^ 2 +
          pt (a + 3 - w.1 0) (-w.1 1) 1 ^ 2 = 1 := by
        rw [pt_zero, pt_one, Nat.cast_one]
        linear_combination h
      have hq' : (pt (a + 3 - w.1 0) (-w.1 1) 0 - 3) ^ 2 +
          pt (a + 3 - w.1 0) (-w.1 1) 1 ^ 2 = 1 := by
        rw [Nat.cast_one, mul_one] at hq
        exact hq
      let q : sigmaCircles 2 := ⟨_, mem_circlesSet_iff.2 ⟨1, le_rfl, by norm_num, hq⟩⟩
      refine Or.inr ⟨q, Subtype.ext ((inclOut_val q).trans ?_)⟩
      change inclOutAmb (pt (a + 3 - w.1 0) (-w.1 1)) = w.1
      rw [inclOutAmb_one hq']
      refine ext2 ?_ ?_
      · rw [pt_zero, pt_zero]; ring
      · rw [pt_one, pt_one]; ring
    · have hq : (pt (w.1 0 + 6 + a) (w.1 1) 0 - 3 * ((2 : ℕ) : ℝ)) ^ 2 +
          pt (w.1 0 + 6 + a) (w.1 1) 1 ^ 2 = 1 := by
        rw [pt_zero, pt_one]
        push_cast
        linear_combination h
      have hq' : (pt (w.1 0 + 6 + a) (w.1 1) 0 - 6) ^ 2 + pt (w.1 0 + 6 + a) (w.1 1) 1 ^ 2 = 1 := by
        rw [pt_zero, pt_one]
        linear_combination h
      let q : sigmaCircles 2 := ⟨_, mem_circlesSet_iff.2 ⟨2, by norm_num, le_rfl, hq⟩⟩
      refine Or.inr ⟨q, Subtype.ext ((inclOut_val q).trans ?_)⟩
      change inclOutAmb (pt (w.1 0 + 6 + a) (w.1 1)) = w.1
      rw [inclOutAmb_two hq']
      refine ext2 ?_ ?_
      · rw [pt_zero, pt_zero]; ring
      · rw [pt_one, pt_one]

/-- The ends of the pants: for any atlas with the chart formulas, `inclIn` and `inclOut` are
smooth embeddings with disjoint ranges whose union is the boundary. -/
theorem pantsEnds : PantsEnds := by
  intro _ _ hS _
  exact ⟨isSmoothEmbedding_inclIn hS, isSmoothEmbedding_inclOut hS, disjoint_range_ends,
    range_union_ends.trans (boundary_pants hS).symm⟩

end PantsTrace
