/-
Forms integrated over a seam point, read on other vectors.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.CrossSmooth

/-!
# Fibre integrals of crossing forms on other vectors

For points off the seam, boundary points included, the forms joined at a seam point are continuous
in the seam point, so their integrals commute with linear maps of the vectors of the two points.

## Main results

* `QuantisationTheory.BVBFV.seamFibre_comp`: a fibre integral of continuous forms on other vectors.
* `QuantisationTheory.BVBFV.continuousOn_seamReading_crossEdges`, `crossLeafA`, `crossLeafB`,
  `representatives`: the forms at a seam point are continuous in it.
* `QuantisationTheory.BVBFV.seamFibre_crossEdges_comp`
* `QuantisationTheory.BVBFV.seamFibre_crossLeafA_comp`
* `QuantisationTheory.BVBFV.seamFibre_crossLeafB_comp`
-/

open MeasureTheory Set Function
open scoped Manifold ContDiff
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

section Fibre

variable {n q : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin n)) S]
  [IsManifold (𝓡 n) ∞ S] [T2Space S] [CompactSpace S] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {oS : Manifold.Orientation (𝓡 n) S}
  {F : S → List (HomForm (E' × EuclideanSpace ℝ (Fin n)))}

omit [T2Space S] [CompactSpace S] in
/-- Forms on other vectors are read as the pulled back reading. -/
theorem seamReading_map_comp (A : E →L[ℝ] E') (c : S) (z : EuclideanSpace ℝ (Fin n)) :
    seamReading q (fun s => (F s).map
        (·.comp (A.prodMap (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))))) c z =
      (seamReading q F c z).compContinuousLinearMap
        (A.prodMap (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp only [seamReading, ContinuousAlternatingMap.compContinuousLinearMap_apply, wedgeForm_apply,
    wedgeValue_map_comp]
  rfl

omit [T2Space S] [CompactSpace S] in
/-- Forms continuous in the point stay so on other vectors. -/
theorem continuousOn_seamReading_map_comp {c : S}
    (hF : ContinuousOn (seamReading q F c) (extChartAt (𝓡 n) c).target) (A : E →L[ℝ] E') :
    ContinuousOn (seamReading q (fun s => (F s).map
        (·.comp (A.prodMap (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))))) c)
      (extChartAt (𝓡 n) c).target :=
  ((ContinuousAlternatingMap.compContinuousLinearMapCLM
    (A.prodMap (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))).continuous.comp_continuousOn
      hF).congr fun z _ => seamReading_map_comp A c z

omit [T2Space S] [CompactSpace S] in
/-- A scalar in the forms at every point comes out of the reading. -/
theorem seamReading_eq_smul {F' : S → List (HomForm (E' × EuclideanSpace ℝ (Fin n)))} (r : ℝ)
    (h : ∀ (s : S) (N : ℕ) (w : Fin N → E' × EuclideanSpace ℝ (Fin n)),
      wedgeValue (F' s) w = r * wedgeValue (F s) w) (c : S) (z : EuclideanSpace ℝ (Fin n)) :
    seamReading q F' c z = r • seamReading q F c z := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp only [seamReading, ContinuousAlternatingMap.compContinuousLinearMap_apply, wedgeForm_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, h]

/-- A scalar in the forms at every point comes out of the integral. -/
theorem seamFibre_eq_smul {F' : S → List (HomForm (E' × EuclideanSpace ℝ (Fin n)))} (r : ℝ)
    (h : ∀ (s : S) (N : ℕ) (w : Fin N → E' × EuclideanSpace ℝ (Fin n)),
      wedgeValue (F' s) w = r * wedgeValue (F s) w) :
    seamFibre oS q F' = r • seamFibre oS q F := by
  simp only [seamFibre_eq_sum, Finset.smul_sum, ← integral_smul]
  refine Finset.sum_congr rfl fun c _ => integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ (extChartAt (𝓡 n) c).target
  · simp only [seamDensity, indicator_of_mem hz, seamReading_eq_smul r h, ← standardSlot_apply,
      map_smul, smul_comm r]
  · simp only [seamDensity, indicator_of_notMem hz, smul_zero]

/-- **The integral of forms continuous in the point commutes with linear maps of the vectors.** -/
theorem seamFibre_comp
    (hF : ∀ c, ContinuousOn (seamReading q F c) (extChartAt (𝓡 n) c).target) (A : E →L[ℝ] E') :
    seamFibre oS q (fun s => (F s).map
        (·.comp (A.prodMap (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))))) =
      (seamFibre oS q F).compContinuousLinearMap A := by
  rw [seamFibre_eq_sum, seamFibre_eq_sum,
    ← ContinuousAlternatingMap.compContinuousLinearMapCLM_apply, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← ContinuousLinearMap.integral_comp_comm _ (integrable_seamDensity (hF c))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ (extChartAt (𝓡 n) c).target
  swap
  · simp only [seamDensity, indicator_of_notMem hz, map_zero]
  simp only [seamDensity, indicator_of_mem hz, map_smul]
  refine congrArg _ (ContinuousAlternatingMap.ext fun v => ?_)
  rw [secondSlot_apply, ContinuousAlternatingMap.compContinuousLinearMapCLM_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, secondSlot_apply, seamReading_map_comp,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  refine congrArg _ (funext fun i => ?_)
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [pairFrame]

end Fibre

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The forms joined at a seam point are those in the charts at the two points themselves. -/
theorem crossEdgesInChart_self (x : P₂.M) (y : P₁.M) :
    crossEdgesInChart G c₁ c₂ x y
        (extChartAt (𝓡∂ (n + 1)) x x, extChartAt (𝓡∂ (n + 1)) y y) =
      crossEdges G c₁ c₂ x y := by
  funext s
  have h : ((tangentCoordChange (𝓡∂ (n + 1)) x x x).prodMap
      (tangentCoordChange (𝓡∂ (n + 1)) y y y)).prodMap
        (ContinuousLinearMap.id ℝ (SeamVector n)) = ContinuousLinearMap.id ℝ _ :=
    ContinuousLinearMap.ext fun v => Prod.ext (Prod.ext
      (tangentCoordChange_self (I := 𝓡∂ (n + 1)) (mem_extChartAt_source x))
      (tangentCoordChange_self (I := 𝓡∂ (n + 1)) (mem_extChartAt_source y))) rfl
  simp only [crossEdgesInChart, extChartAt_to_inv]
  rw [h]
  exact List.map_id' _

/-- The propagator from a point of the second piece off the seam is continuous in the seam
point. -/
theorem continuousOn_legSnd_self {x : P₂.M} (hx : x ∉ range (seamPointSnd G)) (c : G.S) :
    ContinuousOn (fun z => legSnd G c₂ x c (extChartAt (𝓡∂ (n + 1)) x x, z))
      (extChartAt (𝓡 n) c).target := by
  refine (contDiffOn_formInChartB_pullback gf₂.isPropagator.1
    (contMDiff_id.prodMap (contMDiff_seamPointSnd G)) (x, c)
    (s := ({extChartAt (𝓡∂ (n + 1)) x x} : Set (PointVector n)) ×ˢ (extChartAt (𝓡 n) c).target)
    ?_ ?_).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
    fun z hz => ⟨rfl, hz⟩
  · rw [extChartAt_prod]
    exact prod_mono (singleton_subset_iff.2 (mem_extChartAt_target x)) subset_rfl
  · rintro ⟨u, z⟩ ⟨rfl, -⟩
    rw [extChartAt_prod]
    show (extChartAt (𝓡∂ (n + 1)) x).symm _ ≠ seamPointSnd G _
    rw [extChartAt_to_inv]
    exact fun h => hx ⟨_, h.symm⟩

/-- The propagator to a point of the first piece off the seam is continuous in the seam point. -/
theorem continuousOn_legFst_self {y : P₁.M} (hy : y ∉ range (seamPointFst G)) (c : G.S) :
    ContinuousOn (fun z => legFst G c₁ y c (z, extChartAt (𝓡∂ (n + 1)) y y))
      (extChartAt (𝓡 n) c).target := by
  refine (contDiffOn_formInChartB_pullback gf₁.isPropagator.1
    ((contMDiff_seamPointFst G).prodMap contMDiff_id) (c, y)
    (s := (extChartAt (𝓡 n) c).target ×ˢ ({extChartAt (𝓡∂ (n + 1)) y y} : Set (PointVector n)))
    ?_ ?_).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
    fun z hz => ⟨hz, rfl⟩
  · rw [extChartAt_prod]
    exact prod_mono subset_rfl (singleton_subset_iff.2 (mem_extChartAt_target y))
  · rintro ⟨z, u⟩ ⟨-, rfl⟩
    rw [extChartAt_prod]
    show seamPointFst G _ ≠ (extChartAt (𝓡∂ (n + 1)) y).symm _
    rw [extChartAt_to_inv]
    exact fun h => hy ⟨_, h⟩

/-- A representative pulled back to the seam in coordinates. -/
theorem formInChartB_representative {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] {p : ℕ}
    (χ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ) (f : G.S → M) (c : G.S)
    (z : SeamVector n) :
    Manifold.formInChartB (𝓡 n) c (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) f χ) z =
      (show PointVector n [⋀^Fin p]→L[ℝ] ℝ from
        χ (f ((extChartAt (𝓡 n) c).symm z))).compContinuousLinearMap
        ((show SeamVector n →L[ℝ] PointVector n from
          mfderiv (𝓡 n) (𝓡∂ (n + 1)) f ((extChartAt (𝓡 n) c).symm z)).comp
          (tangentCoordChange (𝓡 n) c ((extChartAt (𝓡 n) c).symm z)
            ((extChartAt (𝓡 n) c).symm z))) :=
  ContinuousAlternatingMap.ext fun _ => Manifold.pullback_apply _ _ _ _

/-- The forms of two propagators at a seam point are continuous in it. -/
theorem continuousOn_seamReading_crossEdges {x : P₂.M} {y : P₁.M}
    (hx : x ∉ range (seamPointSnd G)) (hy : y ∉ range (seamPointFst G)) (c : G.S) :
    ContinuousOn (seamReading n (crossEdges G c₁ c₂ x y) c) (extChartAt (𝓡 n) c).target := by
  let a : Bool → SeamVector n →
      ((PointVector n × PointVector n) × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ := fun b z =>
    bif b then (legSnd G c₂ x c (extChartAt (𝓡∂ (n + 1)) x x, z)).compContinuousLinearMap
      pairVectorSnd
    else (legFst G c₁ y c (z, extChartAt (𝓡∂ (n + 1)) y y)).compContinuousLinearMap pairVectorFst
  have ha : ∀ b ∈ [true, false], ContDiffOn ℝ 0 (a b) (extChartAt (𝓡 n) c).target := by
    intro b _
    cases b
    · exact contDiffOn_zero.2 ((ContinuousAlternatingMap.compContinuousLinearMapCLM
        pairVectorFst).continuous.comp_continuousOn (continuousOn_legFst_self G c₁ hy c))
    · exact contDiffOn_zero.2 ((ContinuousAlternatingMap.compContinuousLinearMapCLM
        pairVectorSnd).continuous.comp_continuousOn (continuousOn_legSnd_self G c₂ hx c))
  refine (contDiffOn_wedgeForm (fun _ : Bool => n) a (N := n + n) [true, false] ha).continuousOn
    |>.congr fun z hz => ?_
  rw [← crossEdgesInChart_self G c₁ c₂ x y, seamReading_crossEdgesInChart G c₁ c₂ x y c
    (mem_extChartAt_target x) (mem_extChartAt_target y) hz]
  simp only [List.map_cons, List.map_nil, a, cond_true, cond_false]

/-- The propagator between the pieces on other vectors. -/
theorem seamFibre_crossEdges_comp {x : P₂.M} {y : P₁.M} (hx : x ∉ range (seamPointSnd G))
    (hy : y ∉ range (seamPointFst G)) (A : E →L[ℝ] PointVector n × PointVector n) :
    seamFibre G.seamOrientation n (fun s => (crossEdges G c₁ c₂ x y s).map
        (·.comp (A.prodMap (ContinuousLinearMap.id ℝ (SeamVector n))))) =
      (seamFibre G.seamOrientation n (crossEdges G c₁ c₂ x y)).compContinuousLinearMap A :=
  seamFibre_comp (continuousOn_seamReading_crossEdges G c₁ c₂ hx hy) A

/-- A propagator and a representative of the first piece at a seam point are continuous in it. -/
theorem continuousOn_seamReading_crossLeafA (r : c₁.gaugeData.Res) {x : P₂.M}
    (hx : x ∉ range (seamPointSnd G)) (c : G.S) :
    ContinuousOn (seamReading (c₁.gaugeData.deg r) (crossLeafA G c₁ c₂ r x) c)
      (extChartAt (𝓡 n) c).target := by
  let χ := Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) (seamPointFst G) (c₁.gaugeData.chi r)
  have hχ : Manifold.IsSmoothForm (𝓡∂ (n + 1)) (c₁.gaugeData.chi r) :=
    (gf₁.repA _ (c₁.basisA r.1 r.2)).1.2.1
  let d : Bool → ℕ := fun b => bif b then n else c₁.gaugeData.deg r
  let a : ∀ b, SeamVector n → (PointVector n × SeamVector n) [⋀^Fin (d b)]→L[ℝ] ℝ :=
    fun b z => match b with
    | true => legSnd G c₂ x c (extChartAt (𝓡∂ (n + 1)) x x, z)
    | false => (Manifold.formInChartB (𝓡 n) c χ z).compContinuousLinearMap
        (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n))
  have ha : ∀ b ∈ [true, false], ContDiffOn ℝ 0 (a b) (extChartAt (𝓡 n) c).target := by
    intro b _
    cases b
    · exact contDiffOn_zero.2 ((ContinuousAlternatingMap.compContinuousLinearMapCLM
        (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n))).continuous.comp_continuousOn
          ((hχ.pullback (contMDiff_seamPointFst G)) c).continuousOn)
    · exact contDiffOn_zero.2 (continuousOn_legSnd_self G c₂ hx c)
  refine (contDiffOn_wedgeForm d a (N := c₁.gaugeData.deg r + n) [true, false] ha).continuousOn
    |>.congr fun z hz => ?_
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [seamReading, ContinuousAlternatingMap.compContinuousLinearMap_apply, wedgeForm_apply,
    wedgeForm_apply, ← wedgeValue_map_comp]
  refine congrArg (fun l => wedgeValue l v) ?_
  simp only [crossLeafA, List.map_cons, List.map_nil, HomForm.comp, propagatorAt, representativeAt]
  have hxs : (extChartAt (𝓡∂ (n + 1)) x).symm (extChartAt (𝓡∂ (n + 1)) x x) ∈
      (extChartAt (𝓡∂ (n + 1)) x).source := by
    rw [extChartAt_to_inv]
    exact mem_extChartAt_source x
  simp only [a, d, cond_true, cond_false, formInChartB_representative G, χ,
    legSnd_eq G c₂ hxs ((extChartAt (𝓡 n) c).map_target hz)]
  rw [extChartAt_to_inv, show tangentCoordChange (𝓡∂ (n + 1)) x x x =
    ContinuousLinearMap.id ℝ (PointVector n) from ContinuousLinearMap.ext fun v =>
      tangentCoordChange_self (I := 𝓡∂ (n + 1)) (mem_extChartAt_source x)]
  rfl

/-- A representative of the first piece carried to the second on other vectors. -/
theorem seamFibre_crossLeafA_comp (r : c₁.gaugeData.Res) {x : P₂.M}
    (hx : x ∉ range (seamPointSnd G)) (A : E →L[ℝ] PointVector n) :
    seamFibre G.seamOrientation (c₁.gaugeData.deg r) (fun s => (crossLeafA G c₁ c₂ r x s).map
        (·.comp (A.prodMap (ContinuousLinearMap.id ℝ (SeamVector n))))) =
      (seamFibre G.seamOrientation (c₁.gaugeData.deg r)
        (crossLeafA G c₁ c₂ r x)).compContinuousLinearMap A :=
  seamFibre_comp (continuousOn_seamReading_crossLeafA G c₁ c₂ r hx) A

/-- A representative of the second piece and a propagator at a seam point are continuous in it. -/
theorem continuousOn_seamReading_crossLeafB (r : c₂.gaugeData.Res) {y : P₁.M}
    (hy : y ∉ range (seamPointFst G)) (c : G.S) :
    ContinuousOn (seamReading (n + 1 - c₂.gaugeData.deg r) (crossLeafB G c₁ c₂ r y) c)
      (extChartAt (𝓡 n) c).target := by
  let χ := Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) (seamPointSnd G) (c₂.gaugeData.chiDual r)
  have hχ : Manifold.IsSmoothForm (𝓡∂ (n + 1)) (c₂.gaugeData.chiDual r) :=
    (gf₂.repB _ (c₂.basisB r.1 r.2)).1.2.1
  let d : Bool → ℕ := fun b => bif b then n + 1 - c₂.gaugeData.deg r else n
  let flip : PointVector n × SeamVector n →L[ℝ] SeamVector n × PointVector n :=
    (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n)).prod
      (ContinuousLinearMap.fst ℝ (PointVector n) (SeamVector n))
  let a : ∀ b, SeamVector n → (PointVector n × SeamVector n) [⋀^Fin (d b)]→L[ℝ] ℝ :=
    fun b z => match b with
    | true => (Manifold.formInChartB (𝓡 n) c χ z).compContinuousLinearMap
        (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n))
    | false => (legFst G c₁ y c (z, extChartAt (𝓡∂ (n + 1)) y y)).compContinuousLinearMap flip
  have ha : ∀ b ∈ [true, false], ContDiffOn ℝ 0 (a b) (extChartAt (𝓡 n) c).target := by
    intro b _
    cases b
    · exact contDiffOn_zero.2 ((ContinuousAlternatingMap.compContinuousLinearMapCLM
        flip).continuous.comp_continuousOn (continuousOn_legFst_self G c₁ hy c))
    · exact contDiffOn_zero.2 ((ContinuousAlternatingMap.compContinuousLinearMapCLM
        (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n))).continuous.comp_continuousOn
          ((hχ.pullback (contMDiff_seamPointSnd G)) c).continuousOn)
  refine (contDiffOn_wedgeForm d a (N := n + 1 - c₂.gaugeData.deg r + n) [true, false]
    ha).continuousOn |>.congr fun z hz => ?_
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [seamReading, ContinuousAlternatingMap.compContinuousLinearMap_apply, wedgeForm_apply,
    wedgeForm_apply, ← wedgeValue_map_comp]
  refine congrArg (fun l => wedgeValue l v) ?_
  simp only [crossLeafB, List.map_cons, List.map_nil, HomForm.comp, propagatorAt, representativeAt]
  have hys : (extChartAt (𝓡∂ (n + 1)) y).symm (extChartAt (𝓡∂ (n + 1)) y y) ∈
      (extChartAt (𝓡∂ (n + 1)) y).source := by
    rw [extChartAt_to_inv]
    exact mem_extChartAt_source y
  simp only [a, d, cond_true, cond_false, formInChartB_representative G, χ,
    legFst_eq G c₁ ((extChartAt (𝓡 n) c).map_target hz) hys]
  rw [extChartAt_to_inv, show tangentCoordChange (𝓡∂ (n + 1)) y y y =
    ContinuousLinearMap.id ℝ (PointVector n) from ContinuousLinearMap.ext fun v =>
      tangentCoordChange_self (I := 𝓡∂ (n + 1)) (mem_extChartAt_source y)]
  rfl

/-- A representative of the second piece carried to the first on other vectors. -/
theorem seamFibre_crossLeafB_comp (r : c₂.gaugeData.Res) {y : P₁.M}
    (hy : y ∉ range (seamPointFst G)) (A : E →L[ℝ] PointVector n) :
    seamFibre G.seamOrientation (n + 1 - c₂.gaugeData.deg r) (fun s =>
        (crossLeafB G c₁ c₂ r y s).map
          (·.comp (A.prodMap (ContinuousLinearMap.id ℝ (SeamVector n))))) =
      (seamFibre G.seamOrientation (n + 1 - c₂.gaugeData.deg r)
        (crossLeafB G c₁ c₂ r y)).compContinuousLinearMap A :=
  seamFibre_comp (continuousOn_seamReading_crossLeafB G c₁ c₂ r hy) A

/-- Two representatives at a seam point are continuous in it. -/
theorem continuousOn_seamReading_representatives (q : ℕ) {p₂ p₁ : ℕ}
    {χ₂ : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p₂]→L[ℝ] ℝ}
    {χ₁ : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p₁]→L[ℝ] ℝ}
    (h₂ : Manifold.IsSmoothForm (𝓡∂ (n + 1)) χ₂) (h₁ : Manifold.IsSmoothForm (𝓡∂ (n + 1)) χ₁)
    (c : G.S) :
    ContinuousOn (seamReading q (fun s =>
      ([representativeAt χ₂ (seamPointSnd G s) ((seamTangentSnd G s).comp
          (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n))),
        representativeAt χ₁ (seamPointFst G s) ((seamTangentFst G s).comp
          (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n)))] :
        List (HomForm (PointVector n × SeamVector n)))) c) (extChartAt (𝓡 n) c).target := by
  let χ₂' := Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) (seamPointSnd G) χ₂
  let χ₁' := Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) (seamPointFst G) χ₁
  let d : Bool → ℕ := fun b => bif b then p₂ else p₁
  let a : ∀ b, SeamVector n → (PointVector n × SeamVector n) [⋀^Fin (d b)]→L[ℝ] ℝ :=
    fun b z => match b with
    | true => (Manifold.formInChartB (𝓡 n) c χ₂' z).compContinuousLinearMap
        (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n))
    | false => (Manifold.formInChartB (𝓡 n) c χ₁' z).compContinuousLinearMap
        (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n))
  have ha : ∀ b ∈ [true, false], ContDiffOn ℝ 0 (a b) (extChartAt (𝓡 n) c).target := by
    intro b _
    cases b
    · exact contDiffOn_zero.2 ((ContinuousAlternatingMap.compContinuousLinearMapCLM
        (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n))).continuous.comp_continuousOn
          ((h₁.pullback (contMDiff_seamPointFst G)) c).continuousOn)
    · exact contDiffOn_zero.2 ((ContinuousAlternatingMap.compContinuousLinearMapCLM
        (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n))).continuous.comp_continuousOn
          ((h₂.pullback (contMDiff_seamPointSnd G)) c).continuousOn)
  refine (contDiffOn_wedgeForm d a (N := q + n) [true, false] ha).continuousOn
    |>.congr fun z _ => ?_
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [seamReading, ContinuousAlternatingMap.compContinuousLinearMap_apply, wedgeForm_apply,
    wedgeForm_apply, ← wedgeValue_map_comp]
  refine congrArg (fun l => wedgeValue l v) ?_
  simp only [List.map_cons, List.map_nil, HomForm.comp, representativeAt, a, d, cond_true,
    cond_false, formInChartB_representative G, χ₁', χ₂']
  rfl

end QuantisationTheory.BVBFV
