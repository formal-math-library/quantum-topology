import Canon.Models.TetrahedralCone
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# The suspended edge graph of a tetrahedron

The suspension of the six edges of a tetrahedron is a special polyhedron with two vertices, four
edges and six regions.  It is the dual spine of the triangulation of the 3-sphere by two
tetrahedra.

## Main results

* `SuspendedTetrahedronGraph.isSpecialPolyhedron`: it is special.
* `SuspendedTetrahedronGraph.spineVertices_eq`: its vertices are the two suspension points.
-/

noncomputable section

open Set Topology Function SpineModel SpinePointKinds

namespace SuspendedTetrahedronGraph

/-- The suspension, in `ℝ³ × ℝ`. -/
def space : Set ((Fin 3 → ℝ) × ℝ) :=
  {p | p.1 ∈ TetrahedralCone.space ∧ ‖p.1‖ + |p.2| = 1}

/-- The suspension is compact. -/
theorem isCompact_space : IsCompact space := by
  refine (isCompact_closedBall (0 : (Fin 3 → ℝ) × ℝ) 1).of_isClosed_subset
    ((TetrahedralCone.isClosed_space.preimage continuous_fst).inter
      (isClosed_eq (by fun_prop) continuous_const)) fun p hp => ?_
  rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs]
  exact max_le (by linarith [hp.2, abs_nonneg p.2]) (by linarith [hp.2, norm_nonneg p.1])

instance : CompactSpace space := isCompact_iff_compactSpace.1 isCompact_space

/-- The north chart of a point of the cone. -/
def northMap (y : TetrahedralCone.space) : space :=
  ⟨(((max 1 ‖y.1‖) ^ 2)⁻¹ • y.1, (max 1 ‖y.1‖)⁻¹ - min 1 ‖y.1‖),
    TetrahedralCone.smul_mem (by positivity) y.2, by
      rw [norm_smul, norm_inv, norm_pow, Real.norm_of_nonneg (by positivity)]
      rcases le_total ‖y.1‖ 1 with h | h
      · simp [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]
      · have h0 : 0 < ‖y.1‖ := by linarith
        rw [max_eq_right h, min_eq_left h, abs_of_nonpos (by
          rw [sub_nonpos]; exact inv_le_one_of_one_le₀ h)]
        field_simp
        ring⟩

/-- The north chart misses the south pole. -/
theorem northMap_gt (y : TetrahedralCone.space) : -1 < (northMap y).1.2 := by
  have : 0 < (max 1 ‖y.1‖)⁻¹ := by positivity
  change -1 < _ - min 1 ‖y.1‖
  linarith [min_le_left 1 ‖y.1‖]

/-- The north chart, onto the complement of the south pole. -/
def northHomeo : TetrahedralCone.space ≃ₜ {p : space | -1 < p.1.2} where
  toFun y := ⟨northMap y, northMap_gt y⟩
  invFun p := ⟨(((1 + min p.1.1.2 0) ^ 2)⁻¹) • p.1.1.1,
    TetrahedralCone.smul_mem (by positivity) p.1.2.1⟩
  left_inv y := by
    refine Subtype.ext ?_
    change ((1 + min ((max 1 ‖y.1‖)⁻¹ - min 1 ‖y.1‖) 0) ^ 2)⁻¹ • ((max 1 ‖y.1‖) ^ 2)⁻¹ • y.1 = y.1
    rcases le_total ‖y.1‖ 1 with h | h
    · simp [max_eq_left h, min_eq_right h, min_eq_right (sub_nonneg.2 h)]
    · have h0 : 0 < ‖y.1‖ := by linarith
      rw [max_eq_right h, min_eq_left h,
        min_eq_left (by rw [sub_nonpos]; exact inv_le_one_of_one_le₀ h), smul_smul]
      convert one_smul ℝ y.1 using 2
      field_simp
      ring
  right_inv p := by
    obtain ⟨⟨⟨x, t⟩, hx, hn⟩, ht⟩ := p
    change ‖x‖ + |t| = 1 at hn
    change -1 < t at ht
    have key : ‖((1 + min t 0) ^ 2)⁻¹ • x‖ = ((1 + min t 0) ^ 2)⁻¹ * ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine Subtype.ext (Subtype.ext ?_)
    change (((max 1 ‖((1 + min t 0) ^ 2)⁻¹ • x‖) ^ 2)⁻¹ • ((1 + min t 0) ^ 2)⁻¹ • x,
      (max 1 ‖((1 + min t 0) ^ 2)⁻¹ • x‖)⁻¹ - min 1 ‖((1 + min t 0) ^ 2)⁻¹ • x‖) = (x, t)
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h] at hn
      have h1 : ‖x‖ ≤ 1 := by linarith
      simp [min_eq_right h, max_eq_left h1, min_eq_right h1]
      linarith
    · rw [abs_of_nonpos h] at hn
      have h0 : 0 < 1 + t := by linarith
      have e : ((1 + t) ^ 2)⁻¹ * ‖x‖ = (1 + t)⁻¹ := by
        rw [show ‖x‖ = 1 + t by linarith]; field_simp
      rw [key, min_eq_left h, e]
      have h1 : 1 ≤ (1 + t)⁻¹ := (one_le_inv₀ h0).2 (by linarith)
      rw [max_eq_right h1, min_eq_left h1, inv_inv, smul_smul]
      refine Prod.ext ?_ (by ring)
      convert one_smul ℝ x using 2
      field_simp
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have hm : Continuous fun y : TetrahedralCone.space => max 1 ‖y.1‖ := by fun_prop
    have h0 : ∀ y : TetrahedralCone.space, max 1 ‖y.1‖ ≠ 0 := fun y => by positivity
    exact (((hm.pow 2).inv₀ fun y => pow_ne_zero 2 (h0 y)).smul continuous_subtype_val).prodMk
      ((hm.inv₀ h0).sub (continuous_const.min continuous_subtype_val.norm))
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have h : Continuous fun p : {p : space | -1 < p.1.2} => (1 + min p.1.1.2 0) ^ 2 := by fun_prop
    exact (h.inv₀ fun p => pow_ne_zero 2 (by
      rcases min_choice p.1.1.2 0 with e | e <;> rw [e] <;> linarith [p.2.out])).smul (by fun_prop)

/-- The north chart is an open embedding. -/
theorem isOpenEmbedding_northMap : IsOpenEmbedding northMap :=
  ((isOpen_lt continuous_const (continuous_subtype_val.snd)).isOpenEmbedding_subtypeVal).comp
    northHomeo.isOpenEmbedding

/-- The reflection in the equator. -/
def flip : space ≃ₜ space where
  toFun p := ⟨(p.1.1, -p.1.2), p.2.1, by rw [abs_neg]; exact p.2.2⟩
  invFun p := ⟨(p.1.1, -p.1.2), p.2.1, by rw [abs_neg]; exact p.2.2⟩
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Each point is in one of the two charts. -/
theorem exists_chart (p : space) : ∃ (e : TetrahedralCone.space → space) (y : TetrahedralCone.space)
    (c : ℝ), IsOpenEmbedding e ∧ e y = p ∧ 0 < c ∧ y.1 = c • p.1.1 := by
  by_cases h : -1 < p.1.2
  · refine ⟨northMap, northHomeo.symm ⟨p, h⟩, ((1 + min p.1.2 0) ^ 2)⁻¹, isOpenEmbedding_northMap,
      congrArg Subtype.val (northHomeo.apply_symm_apply ⟨p, h⟩), ?_, rfl⟩
    have : 0 < 1 + min p.1.2 0 := by rcases min_choice p.1.2 0 with e | e <;> rw [e] <;> linarith
    positivity
  · have h' : -1 < (flip p).1.2 := by
      change -1 < -p.1.2
      push Not at h
      linarith
    refine ⟨flip ∘ northMap, northHomeo.symm ⟨flip p, h'⟩, ((1 + min (-p.1.2) 0) ^ 2)⁻¹,
      flip.isOpenEmbedding.comp isOpenEmbedding_northMap, ?_, ?_, rfl⟩
    · have e := congrArg Subtype.val (northHomeo.apply_symm_apply ⟨flip p, h'⟩)
      change flip (northMap _) = p
      rw [show northMap _ = flip p from e]
      exact flip.left_inv p
    · have : 0 < 1 + min (-p.1.2) 0 := by
        rcases min_choice (-p.1.2) 0 with e | e <;> rw [e] <;> linarith [h']
      positivity

/-- The suspension is a simple polyhedron. -/
theorem isSimpleSpine : IsSimpleSpine space := by
  have h0 : (0 : Fin 3 → ℝ) ∈ TetrahedralCone.space := by
    simpa using TetrahedralCone.smul_corner_mem le_rfl 0
  refine ⟨⟨⟨(0, 1), h0, by simp⟩⟩, inferInstance, inferInstance, fun p => ?_⟩
  obtain ⟨e, y, -, he, rfl, -, -⟩ := exists_chart p
  rw [kind_openEmbedding_iff he isConeModel_disc, kind_openEmbedding_iff he
    TetrahedralCone.isConeModel_tripleLine, kind_openEmbedding_iff he
    TetrahedralCone.isConeModel_vertexCone]
  exact TetrahedralCone.exists_kind y

/-- The vertices are the two suspension points. -/
theorem mem_spineVertices_iff (p : space) : p ∈ spineVertices space ↔ p.1.1 = 0 := by
  obtain ⟨e, y, c, he, rfl, hc, hy⟩ := exists_chart p
  rw [spineVertices, mem_ofPred_eq, kind_openEmbedding_iff he
    TetrahedralCone.isConeModel_vertexCone]
  refine (TetrahedralCone.mem_spineVertices_iff y).trans ?_
  rw [hy, smul_eq_zero, or_iff_right hc.ne']

/-- The singular set lies over the four rays. -/
theorem mem_spineSingularSet_iff (p : space) :
    p ∈ spineSingularSet space ↔ ∃ i, p.1.1 = ‖p.1.1‖ • tetrahedronCorner i := by
  obtain ⟨e, y, c, he, rfl, hc, hy⟩ := exists_chart p
  rw [spineSingularSet, mem_ofPred_eq, kind_openEmbedding_iff he
    TetrahedralCone.isConeModel_tripleLine, kind_openEmbedding_iff he
    TetrahedralCone.isConeModel_vertexCone]
  refine (TetrahedralCone.mem_spineSingularSet_iff y).trans ⟨?_, ?_⟩
  · rintro ⟨a, ha, i, rfl⟩
    refine ⟨i, ?_⟩
    change a • tetrahedronCorner i = c • (e _).1.1 at hy
    have hx : (e (TetrahedralCone.onRay ha i)).1.1 = (a / c) • tetrahedronCorner i := by
      rw [div_eq_inv_mul, mul_smul, hy, inv_smul_smul₀ hc.ne']
    have h := TetrahedralCone.norm_combination (b := 0)
      (show i ≠ i + 1 by fin_cases i <;> decide) (div_nonneg ha hc.le) le_rfl
    simp only [zero_smul, add_zero] at h
    rw [hx, h]
  · rintro ⟨i, hi⟩
    exact ⟨c * ‖(e y).1.1‖, by positivity, i, Subtype.ext
      (hy.trans (by
        change c • (e y).1.1 = (c * ‖(e y).1.1‖) • tetrahedronCorner i
        rw [mul_smul, ← hi]))⟩

/-- Positivity of two weights means a point inside a sheet, off the singular set. -/
theorem not_mem_singular_iff (p : space) : p ∉ spineSingularSet space ↔
    ∃ i j, i ≠ j ∧ 0 < TetrahedralCone.weight i p.1.1 ∧ 0 < TetrahedralCone.weight j p.1.1 := by
  rw [mem_spineSingularSet_iff]
  constructor
  · intro h
    rcases TetrahedralCone.ray_or_sheet ⟨p.1.1, p.2.1⟩ with ⟨a, ha, i, e⟩ | h'
    · have e' : p.1.1 = a • tetrahedronCorner i := congrArg Subtype.val e
      have hn := TetrahedralCone.norm_combination (b := 0)
        (show i ≠ i + 1 by fin_cases i <;> decide) ha le_rfl
      simp only [zero_smul, add_zero] at hn
      exact absurd ⟨i, by rw [e', hn]⟩ h
    · exact h'
  · rintro ⟨i, j, hij, hi, hj⟩ ⟨k, hk⟩
    rw [hk, TetrahedralCone.weight_smul (norm_nonneg _)] at hi hj
    by_cases hik : i = k
    · rw [if_neg (hik ▸ hij.symm)] at hj
      exact lt_irrefl _ hj
    · rw [if_neg hik] at hi
      exact lt_irrefl _ hi

/-- A piece of a set cut out by an open set that is separated from the rest is a component. -/
theorem componentIn_eq {α : Type*} [TopologicalSpace α] {F U V : Set α} (hU : IsOpen U)
    (hV : IsOpen V) (hd : Disjoint (F ∩ U) V) (hcov : F ⊆ U ∪ V)
    (hpre : IsPreconnected (F ∩ U)) {x : α} (hx : x ∈ F ∩ U) :
    connectedComponentIn F x = F ∩ U := by
  refine Subset.antisymm (subset_inter (connectedComponentIn_subset _ _) fun y hy => ?_)
    (hpre.subset_connectedComponentIn hx inter_subset_left)
  by_contra hyU
  obtain ⟨z, hz, hzU, hzV⟩ := isPreconnected_connectedComponentIn U V hU hV
    ((connectedComponentIn_subset F x).trans hcov) ⟨x, mem_connectedComponentIn hx.1, hx.2⟩
    ⟨y, hy, (hcov (connectedComponentIn_subset _ _ hy)).resolve_left hyU⟩
  exact Set.disjoint_left.1 hd ⟨connectedComponentIn_subset _ _ hz, hzU⟩ hzV

/-- The open interval is a line. -/
def intervalHomeo : ℝ ≃ₜ Metric.ball (0 : ℝ) 1 := Homeomorph.unitBall

/-- The open square is a plane. -/
def squareHomeo : EuclideanSpace ℝ (Fin 2) ≃ₜ Metric.ball (0 : Fin 2 → ℝ) 1 :=
  (PiLp.homeomorph 2 _).trans Homeomorph.unitBall

/-- The point of the edge over a corner at height `t`. -/
def edgeMap (i : Fin 4) (t : Metric.ball (0 : ℝ) 1) : space :=
  ⟨((1 - |t.1|) • tetrahedronCorner i, t.1), by
    have ht : 0 ≤ 1 - |t.1| := by
      have := mem_ball_zero_iff.1 t.2
      rw [Real.norm_eq_abs] at this
      linarith
    refine ⟨TetrahedralCone.smul_corner_mem ht i, ?_⟩
    have h := TetrahedralCone.norm_combination (b := 0)
      (show i ≠ i + 1 by fin_cases i <;> decide) ht le_rfl
    simp only [zero_smul, add_zero] at h
    change ‖(1 - |t.1|) • tetrahedronCorner i‖ + |t.1| = 1
    rw [h]; ring⟩

/-- The edge over a corner is an interval. -/
def edgeHomeo (i : Fin 4) : Metric.ball (0 : ℝ) 1 ≃ₜ
    ↥((spineSingularSet space \ spineVertices space) ∩
      {p : space | 0 < TetrahedralCone.weight i p.1.1}) where
  toFun t := ⟨edgeMap i t, by
    have ht : 0 < 1 - |t.1| := by
      have := mem_ball_zero_iff.1 t.2
      rw [Real.norm_eq_abs] at this
      linarith
    have hn : ‖(edgeMap i t).1.1‖ = 1 - |t.1| := by
      have := (edgeMap i t).2.2
      change _ + |t.1| = 1 at this
      linarith
    have hv : tetrahedronCorner i ≠ 0 := fun h => by
      have := congrFun h 0
      fin_cases i <;> simp [tetrahedronCorner] at this
    refine ⟨⟨(mem_spineSingularSet_iff _).2 ⟨i, ?_⟩, ?_⟩, ?_⟩
    · rw [hn]; rfl
    · rw [mem_spineVertices_iff]
      exact smul_ne_zero ht.ne' hv
    · change 0 < TetrahedralCone.weight i ((1 - |t.1|) • tetrahedronCorner i)
      rw [TetrahedralCone.weight_smul ht.le, if_pos rfl]
      exact ht⟩
  invFun p := ⟨p.1.1.2, by
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    have h : p.1.1.1 ≠ 0 := fun h => p.2.1.2 ((mem_spineVertices_iff _).2 h)
    linarith [norm_pos_iff.2 h, p.1.2.2]⟩
  left_inv t := rfl
  right_inv p := by
    obtain ⟨k, hk⟩ := (mem_spineSingularSet_iff _).1 p.2.1.1
    have hw : 0 < TetrahedralCone.weight i p.1.1.1 := p.2.2
    rw [hk, TetrahedralCone.weight_smul (norm_nonneg _)] at hw
    obtain rfl : i = k := by by_contra e; simp [e] at hw
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ rfl))
    change (1 - |p.1.1.2|) • tetrahedronCorner i = p.1.1.1
    rw [hk, show 1 - |p.1.1.2| = ‖p.1.1.1‖ by linarith [p.1.2.2]]
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact ((continuous_const.sub continuous_subtype_val.abs).smul continuous_const).prodMk
      continuous_subtype_val
  continuous_invFun := by fun_prop

/-- The coefficients at a corner of a point of a region. -/
theorem regionMap_coeff (u : Metric.ball (0 : Fin 2 → ℝ) 1) :
    0 < (1 - |u.1 1|) * ((1 + u.1 0) / 2) ∧ 0 < (1 - |u.1 1|) * ((1 - u.1 0) / 2) := by
  have h := mem_ball_zero_iff.1 u.2
  have h0 := abs_lt.1 ((norm_le_pi_norm u.1 0).trans_lt h)
  have h1 : |u.1 1| < 1 := (norm_le_pi_norm u.1 1).trans_lt h
  exact ⟨mul_pos (by linarith) (by linarith), mul_pos (by linarith) (by linarith)⟩

/-- A point of the region over an edge. -/
def regionMap {i j : Fin 4} (hij : i ≠ j) (u : Metric.ball (0 : Fin 2 → ℝ) 1) : space :=
  ⟨(((1 - |u.1 1|) * ((1 + u.1 0) / 2)) • tetrahedronCorner i +
      ((1 - |u.1 1|) * ((1 - u.1 0) / 2)) • tetrahedronCorner j, u.1 1),
    ⟨i, j, hij, _, _, (regionMap_coeff u).1.le, (regionMap_coeff u).2.le, rfl⟩, by
      change ‖_ + _‖ + |u.1 1| = 1
      rw [TetrahedralCone.norm_combination hij (regionMap_coeff u).1.le (regionMap_coeff u).2.le]
      ring⟩

/-- The set over the interior of an edge. -/
def sheetSet (i j : Fin 4) : Set space :=
  {p | 0 < TetrahedralCone.weight i p.1.1 ∧ 0 < TetrahedralCone.weight j p.1.1}

/-- The region over an edge is a disc. -/
def regionHomeo {i j : Fin 4} (hij : i ≠ j) :
    Metric.ball (0 : Fin 2 → ℝ) 1 ≃ₜ ↥((spineSingularSet space)ᶜ ∩ sheetSet i j) where
  toFun u := ⟨regionMap hij u, by
    have h : regionMap hij u ∈ sheetSet i j := by
      constructor <;>
        · rw [regionMap, TetrahedralCone.weight_combination hij (regionMap_coeff u).1.le
            (regionMap_coeff u).2.le]
          simp [hij, hij.symm, regionMap_coeff u]
    exact ⟨(not_mem_singular_iff _).2 ⟨i, j, hij, h.1, h.2⟩, h⟩⟩
  invFun p := ⟨![(TetrahedralCone.weight i p.1.1.1 - TetrahedralCone.weight j p.1.1.1) /
      ‖p.1.1.1‖, p.1.1.2], by
    obtain ⟨hi, hj⟩ := p.2.2.out
    have e := TetrahedralCone.eq_combination p.1.2.1 hij fun k hki hkj =>
      TetrahedralCone.weight_eq_zero p.1.2.1 hij hi hj hki hkj
    have hn : ‖p.1.1.1‖ = TetrahedralCone.weight i p.1.1.1 + TetrahedralCone.weight j p.1.1.1 := by
      conv_lhs => rw [e]
      exact TetrahedralCone.norm_combination hij hi.le hj.le
    rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos]
    intro l
    fin_cases l
    · simp only [Real.norm_eq_abs, Fin.zero_eta, Matrix.cons_val_zero]
      rw [abs_div, abs_norm, div_lt_one (by linarith), abs_lt]
      constructor <;> linarith
    · simp only [Real.norm_eq_abs, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      linarith [p.1.2.2]⟩
  left_inv u := by
    have h := regionMap_coeff u
    have hn : ‖(regionMap hij u).1.1‖ = 1 - |u.1 1| := by
      have := (regionMap hij u).2.2
      change _ + |u.1 1| = 1 at this
      linarith
    refine Subtype.ext (funext fun l => ?_)
    fin_cases l
    · change (TetrahedralCone.weight i (regionMap hij u).1.1 -
        TetrahedralCone.weight j (regionMap hij u).1.1) / ‖(regionMap hij u).1.1‖ = u.1 0
      rw [hn]
      simp only [regionMap, TetrahedralCone.weight_combination hij h.1.le h.2.le, hij, hij.symm,
        if_true, if_false, add_zero, zero_add]
      have hne : 1 - |u.1 1| ≠ 0 := left_ne_zero_of_mul h.1.ne'
      field_simp
      ring
    · rfl
  right_inv p := by
    obtain ⟨hi, hj⟩ := p.2.2.out
    have e := TetrahedralCone.eq_combination p.1.2.1 hij fun k hki hkj =>
      TetrahedralCone.weight_eq_zero p.1.2.1 hij hi hj hki hkj
    have hn : ‖p.1.1.1‖ = TetrahedralCone.weight i p.1.1.1 + TetrahedralCone.weight j p.1.1.1 := by
      conv_lhs => rw [e]
      exact TetrahedralCone.norm_combination hij hi.le hj.le
    have ht : 1 - |p.1.1.2| = ‖p.1.1.1‖ := by linarith [p.1.2.2]
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ rfl))
    refine Eq.trans ?_ e.symm
    simp only [regionMap, Matrix.cons_val_zero, Matrix.cons_val_one, ht]
    have : 0 < TetrahedralCone.weight i p.1.1.1 + TetrahedralCone.weight j p.1.1.1 := by linarith
    congr 2 <;> (rw [hn]; field_simp; ring)
  continuous_toFun := by
    have hp : ∀ l, Continuous fun u : Metric.ball (0 : Fin 2 → ℝ) 1 => u.1 l := fun l =>
      (continuous_apply l).comp continuous_subtype_val
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact ((((continuous_const.sub (hp 1).abs).mul
      ((continuous_const.add (hp 0)).div_const 2)).smul continuous_const).add
      (((continuous_const.sub (hp 1).abs).mul
      ((continuous_const.sub (hp 0)).div_const 2)).smul continuous_const)).prodMk (hp 1)
  continuous_invFun := by
    have hc : Continuous fun p : ↥((spineSingularSet space)ᶜ ∩ sheetSet i j) => p.1.1.1 := by
      fun_prop
    refine Continuous.subtype_mk (continuous_pi fun l => ?_) _
    fin_cases l
    · refine ((((TetrahedralCone.continuous_weight i).comp hc).sub
        ((TetrahedralCone.continuous_weight j).comp hc)).div hc.norm fun p => ?_ : _)
      intro h
      have hi := p.2.2.out.1
      rw [norm_eq_zero] at h
      rw [h] at hi
      simp [TetrahedralCone.weight] at hi
    · exact (show Continuous fun p : ↥((spineSingularSet space)ᶜ ∩ sheetSet i j) => p.1.1.2 by
        fun_prop)

/-- The suspension is a special polyhedron. -/
theorem isSpecialPolyhedron : IsSpecialPolyhedron space := by
  have hc : ∀ k, Continuous fun p : space => TetrahedralCone.weight k p.1.1 := fun k =>
    (TetrahedralCone.continuous_weight k).comp continuous_subtype_val.fst
  refine ⟨isSimpleSpine, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨i, j, hij, hi, hj⟩ := (not_mem_singular_iff x).1 hx
    have hpre : IsPreconnected ((spineSingularSet space)ᶜ ∩ sheetSet i j) := by
      rw [isPreconnected_iff_preconnectedSpace]
      exact (squareHomeo.trans (regionHomeo hij)).surjective.denseRange.preconnectedSpace
        (squareHomeo.trans (regionHomeo hij)).continuous
    rw [componentIn_eq (U := sheetSet i j)
      (V := ⋃ k ∈ ({i, j}ᶜ : Set (Fin 4)), {p | 0 < TetrahedralCone.weight k p.1.1})
      ((isOpen_lt continuous_const (hc i)).inter (isOpen_lt continuous_const (hc j)))
      (isOpen_biUnion fun k _ => isOpen_lt continuous_const (hc k)) ?_ ?_ hpre ⟨hx, hi, hj⟩]
    · exact ⟨(squareHomeo.trans (regionHomeo hij)).symm⟩
    · rw [Set.disjoint_left]
      rintro p ⟨-, hpi, hpj⟩ hp
      obtain ⟨k, hk, hpk⟩ := mem_iUnion₂.1 hp
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hk
      exact hpk.out.ne' (TetrahedralCone.weight_eq_zero p.2.1 hij hpi hpj hk.1 hk.2)
    · intro p hp
      obtain ⟨k, l, hkl, hk, hl⟩ := (not_mem_singular_iff p).1 hp
      by_cases h : (k = i ∨ k = j) ∧ (l = i ∨ l = j)
      · left
        rcases h.1 with rfl | rfl <;> rcases h.2 with rfl | rfl
        exacts [absurd rfl hkl, ⟨hk, hl⟩, ⟨hl, hk⟩, absurd rfl hkl]
      · right
        rw [mem_iUnion₂]
        by_cases h' : k = i ∨ k = j
        · exact ⟨l, fun hl' => h ⟨h', by simpa using hl'⟩, hl⟩
        · exact ⟨k, fun hk' => h' (by simpa using hk'), hk⟩
  · obtain ⟨i, hxi⟩ := (mem_spineSingularSet_iff x).1 hx.1
    have hne : x.1.1 ≠ 0 := fun h => hx.2 ((mem_spineVertices_iff x).2 h)
    have hi : 0 < TetrahedralCone.weight i x.1.1 := by
      rw [hxi, TetrahedralCone.weight_smul (norm_nonneg _), if_pos rfl]
      exact norm_pos_iff.2 hne
    have hpre : IsPreconnected ((spineSingularSet space \ spineVertices space) ∩
        {p : space | 0 < TetrahedralCone.weight i p.1.1}) := by
      rw [isPreconnected_iff_preconnectedSpace]
      exact (intervalHomeo.trans (edgeHomeo i)).surjective.denseRange.preconnectedSpace
        (intervalHomeo.trans (edgeHomeo i)).continuous
    rw [componentIn_eq (U := {p : space | 0 < TetrahedralCone.weight i p.1.1})
      (V := ⋃ k ∈ ({i}ᶜ : Set (Fin 4)), {p | 0 < TetrahedralCone.weight k p.1.1})
      (isOpen_lt continuous_const (hc i))
      (isOpen_biUnion fun k _ => isOpen_lt continuous_const (hc k)) ?_ ?_ hpre ⟨hx, hi⟩]
    · exact ⟨(intervalHomeo.trans (edgeHomeo i)).symm⟩
    · rw [Set.disjoint_left]
      rintro p ⟨⟨hp, -⟩, hpi⟩ hp'
      obtain ⟨k, hk, hpk⟩ := mem_iUnion₂.1 hp'
      obtain ⟨l, hl⟩ := (mem_spineSingularSet_iff p).1 hp
      have h1 := hpi.out
      have h2 := hpk.out
      rw [hl, TetrahedralCone.weight_smul (norm_nonneg _)] at h1 h2
      have e1 : i = l := by by_contra e; simp [e] at h1
      have e2 : k = l := by by_contra e; simp [e] at h2
      exact hk (e2.trans e1.symm)
    · intro p hp
      obtain ⟨l, hl⟩ := (mem_spineSingularSet_iff p).1 hp.1
      have hn : p.1.1 ≠ 0 := fun h => hp.2 ((mem_spineVertices_iff p).2 h)
      have hpl : 0 < TetrahedralCone.weight l p.1.1 := by
        rw [hl, TetrahedralCone.weight_smul (norm_nonneg _), if_pos rfl]
        exact norm_pos_iff.2 hn
      by_cases h : l = i
      · exact Or.inl (h ▸ hpl)
      · exact Or.inr (mem_iUnion₂.2 ⟨l, h, hpl⟩)

/-- The north pole. -/
def north : space := ⟨(0, 1), by
  refine ⟨?_, by simp⟩
  simpa using TetrahedralCone.smul_corner_mem le_rfl 0⟩

/-- The south pole. -/
def south : space := flip north

/-- The vertices are exactly the two poles. -/
theorem spineVertices_eq : spineVertices space = {north, south} := by
  ext p
  rw [mem_spineVertices_iff]
  constructor
  · intro h
    have h2 : |p.1.2| = 1 := by
      have := p.2.2
      rwa [h, norm_zero, zero_add] at this
    rcases abs_choice p.1.2 with e | e <;> rw [e] at h2
    · exact Or.inl (Subtype.ext (Prod.ext h h2))
    · exact Or.inr (Subtype.ext (Prod.ext h (by change p.1.2 = -1; linarith)))
  · rintro (rfl | rfl) <;> rfl

/-- There are two vertices. -/
theorem spineVertices_nontrivial : (spineVertices space).Nontrivial := by
  rw [spineVertices_eq]
  refine nontrivial_pair fun h => ?_
  have h2 := congrArg (fun p : space => p.1.2) h
  change (1 : ℝ) = -1 at h2
  norm_num at h2

end SuspendedTetrahedronGraph
