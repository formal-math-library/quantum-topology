import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ProjectiveLineChart
import Canon.Lemmas.StatementNotions.ChernForm.RegularFunctions
import Canon.Lemmas.StatementNotions.CompactSupport.ProperPoints

/-!
# The complex points of the projective line

The quotients of the two homogeneous coordinates identify the complex points of the two affine
charts of the projective line with the plane.  They make the complex points of the line a smooth
surface.

## Main definitions

* `StatementNotions.LinePoints`: the complex points of the projective line.
* `StatementNotions.lineCoord i`: the complex coordinate of a chart.
* `StatementNotions.linePointsChartedSpace`: the two charts.
-/

open AlgebraicGeometry CategoryTheory HomogeneousLocalization Scheme.ValuedPoints Set Filter
open scoped Manifold ContDiff Topology

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace StatementNotions

open SchemePoints

/-- The complex points of the projective line. -/
abbrev LinePoints : Type := analyticPoints (projectiveLine ℂ)

/-- The complex points of the projective line as an open set of themselves. -/
abbrev lineInclusion : LinePoints → analyticPoints (projectiveLine ℂ) := id

/-- The chart of the projective line on which a homogeneous coordinate does not vanish. -/
abbrev lineChart (i : Fin 2) : (projectiveLine ℂ).left.Opens :=
  Proj.basicOpen (grading 1 ℂ) (MvPolynomial.X i)

theorem isAffineOpen_lineChart (i : Fin 2) : IsAffineOpen (lineChart i) :=
  (projectiveSpaceChartData 1 ℂ).isAffineOpen_chart i

/-- The functions on a chart as polynomials in the quotient of the homogeneous coordinates. -/
def linePresentation (i : Fin 2) :
    MvPolynomial (Fin 1) ℂ →+* Γ((projectiveLine ℂ).left, lineChart i) :=
  (Proj.awayToSection (grading 1 ℂ) (MvPolynomial.X i)).hom.comp (projectiveLine.chartHom ℂ i)

theorem linePresentation_bijective (i : Fin 2) : Function.Bijective (linePresentation i) :=
  (Proj.basicOpenIsoAway (grading 1 ℂ) (MvPolynomial.X i)
    (coordinate_mem 1 ℂ i) one_pos).commRingCatIsoToRingEquiv.bijective.comp
      (projectiveLine.chartEquiv ℂ i).bijective

theorem linePresentation_comp_C (i : Fin 2) :
    (linePresentation i).comp MvPolynomial.C = constHom (X := projectiveLine ℂ) (lineChart i) :=
  RingHom.ext fun c => (congrArg (Proj.awayToSection (grading 1 ℂ) (MvPolynomial.X i)).hom
    (MvPolynomial.eval₂Hom_C _ _ c)).trans (baseHom_projectiveSpaceToBase 1 ℂ i c).symm

/-- The quotient of the homogeneous coordinates on a chart. -/
def lineRatio (i : Fin 2) : Γ((projectiveLine ℂ).left, lineChart i) :=
  coordinateRatio 1 ℂ i (i + 1)

theorem linePresentation_X (i : Fin 2) (k : Fin 1) :
    linePresentation i (MvPolynomial.X k) = lineRatio i :=
  congrArg (Proj.awayToSection (grading 1 ℂ) (MvPolynomial.X i)).hom
    (MvPolynomial.eval₂Hom_X' _ _ k)

theorem basicOpen_lineRatio (i : Fin 2) :
    (projectiveLine ℂ).left.basicOpen (lineRatio i) = lineChart i ⊓ lineChart (i + 1) :=
  basicOpen_coordinateRatio 1 ℂ i (i + 1)

theorem lineRatio_mul (i : Fin 2) :
    (projectiveLine ℂ).left.presheaf.map
        (homOfLE (inf_le_left : lineChart i ⊓ lineChart (i + 1) ≤ _)).op (lineRatio i) *
      (projectiveLine ℂ).left.presheaf.map
        (homOfLE (inf_le_right : lineChart i ⊓ lineChart (i + 1) ≤ _)).op (lineRatio (i + 1)) =
      1 := by
  have hi : i + 1 + 1 = i := by fin_cases i <;> rfl
  have h := coordinateRatio_mul 1 ℂ i (i + 1) (i + 1 + 1)
  have h1 : coordinateRatio 1 ℂ i (i + 1 + 1) = 1 := by
    rw [hi]
    exact (projectiveSpaceChartData 1 ℂ).ratio_self i
  rw [h1, map_one] at h
  exact h

/-- The quotient of the homogeneous coordinates as a complex coordinate on a chart. -/
def lineCoord (i : Fin 2) (p : LinePoints) : ℂ :=
  evalOrZero (lineRatio i) p

/-- The points of a chart are the complex numbers. -/
def lineHomeomorph (i : Fin 2) : pointsIn (X := projectiveLine ℂ) (lineChart i) ≃ₜ ℂ :=
  (chart (isAffineOpen_lineChart i) (linePresentation_bijective i).2
      (linePresentation_comp_C i)).trans <|
    (Homeomorph.setCongr (by
      rw [(RingHom.injective_iff_ker_eq_bot _).1 (linePresentation_bijective i).1]
      exact eq_univ_of_forall fun a q hq => by rw [Ideal.mem_bot.1 hq, map_zero])).trans <|
    (Homeomorph.Set.univ (Fin 1 → ℂ)).trans (Homeomorph.funUnique (Fin 1) ℂ)

theorem lineHomeomorph_apply (i : Fin 2) (p : pointsIn (X := projectiveLine ℂ) (lineChart i)) :
    lineHomeomorph i p = lineCoord i p.1 := by
  refine Eq.trans ?_ (evalOrZero_of_mem _ p.2).symm
  exact congrArg (evalHom p.1 p.2) (linePresentation_X i 0)

/-- A chart of the complex points of the projective line. -/
def linePointsChart (i : Fin 2) : OpenPartialHomeomorph LinePoints ℂ where
  toFun := lineCoord i
  invFun z := ((lineHomeomorph i).symm z).1
  source := pointsIn (X := projectiveLine ℂ) (lineChart i)
  target := univ
  map_source' _ _ := trivial
  map_target' z _ := ((lineHomeomorph i).symm z).2
  left_inv' p hp := by
    rw [← lineHomeomorph_apply i ⟨p, hp⟩, Homeomorph.symm_apply_apply]
  right_inv' z _ := by
    rw [← lineHomeomorph_apply, Homeomorph.apply_symm_apply]
  open_source := isOpen_pointsIn _
  open_target := isOpen_univ
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (lineHomeomorph i).continuous.congr fun p => ?_
    exact lineHomeomorph_apply i p
  continuousOn_invFun :=
    (continuous_subtype_val.comp (lineHomeomorph i).symm.continuous).continuousOn

/-- A point of a chart lies in the other chart where the coordinate does not vanish. -/
theorem mem_lineChart_succ_iff (i : Fin 2) {p : LinePoints}
    (hp : p ∈ pointsIn (X := projectiveLine ℂ) (lineChart i)) :
    p ∈ pointsIn (X := projectiveLine ℂ) (lineChart (i + 1)) ↔ lineCoord i p ≠ 0 := by
  rw [lineCoord, evalOrZero_of_mem _ hp,
    ← mem_pointsIn_basicOpen (isAffineOpen_lineChart i) (lineRatio i) p hp, basicOpen_lineRatio,
    pointsIn_inf]
  exact ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩

/-- The coordinates of the two charts are inverse to each other. -/
theorem lineCoord_succ (i : Fin 2) {p : LinePoints}
    (hp : p ∈ pointsIn (X := projectiveLine ℂ) (lineChart i))
    (hp' : p ∈ pointsIn (X := projectiveLine ℂ) (lineChart (i + 1))) :
    lineCoord (i + 1) p = (lineCoord i p)⁻¹ := by
  have hpp : p ∈ pointsIn (X := projectiveLine ℂ) (lineChart i ⊓ lineChart (i + 1)) := by
    rw [pointsIn_inf]
    exact ⟨hp, hp'⟩
  have h := congrArg (evalHom p hpp) (lineRatio_mul i)
  rw [map_one, map_mul, evalHom_res, evalHom_res] at h
  refine eq_inv_of_mul_eq_one_right ?_
  rwa [lineCoord, lineCoord, evalOrZero_of_mem _ hp, evalOrZero_of_mem _ hp']

/-- Every point lies in a chart. -/
theorem mem_lineChart_zero_or_one (p : LinePoints) :
    p ∈ pointsIn (X := projectiveLine ℂ) (lineChart 0) ∨
      p ∈ pointsIn (X := projectiveLine ℂ) (lineChart 1) := by
  have h := (iUnion_pointsIn (X := projectiveLine ℂ) (U := lineChart)
    (projectiveSpaceChartData 1 ℂ).iSup_chart).ge (mem_univ p)
  obtain ⟨i, hi⟩ := mem_iUnion.1 h
  fin_cases i
  exacts [Or.inl hi, Or.inr hi]

open Classical in
/-- The complex points of the projective line as a manifold with two complex charts. -/
@[reducible] def linePointsChartedSpace : ChartedSpace ℂ LinePoints where
  atlas := range linePointsChart
  chartAt p := if p ∈ pointsIn (X := projectiveLine ℂ) (lineChart 0) then linePointsChart 0 else
    linePointsChart 1
  mem_chart_source p := by
    split_ifs with h
    exacts [h, (mem_lineChart_zero_or_one p).resolve_left h]
  chart_mem_atlas p := by
    split_ifs
    exacts [mem_range_self 0, mem_range_self 1]

attribute [local instance] linePointsChartedSpace

/-- The preferred chart at a point is one of the two charts. -/
theorem exists_chartAt_eq (p : LinePoints) : ∃ i, chartAt ℂ p = linePointsChart i ∧
    p ∈ pointsIn (X := projectiveLine ℂ) (lineChart i) := by
  obtain ⟨i, hi⟩ := chart_mem_atlas ℂ p
  refine ⟨i, hi.symm, ?_⟩
  have := mem_chart_source ℂ p
  rwa [← hi] at this

/-- A single point of the projective line is not open. -/
theorem not_isOpenEmbedding_const (p : LinePoints) :
    ¬ Topology.IsOpenEmbedding fun _ : Unit => p := fun h => by
  have h1 : IsOpen ({p} : Set LinePoints) := by
    simpa using h.isOpen_range
  have h2 := (chartAt ℂ p).isOpen_image_of_subset_source h1
    (singleton_subset_iff.2 (mem_chart_source ℂ p))
  rw [image_singleton] at h2
  exact not_isOpen_singleton _ h2

/-- The two charts are smoothly compatible. -/
theorem isManifold_linePoints : IsManifold 𝓘(ℝ, ℂ) ∞ LinePoints := by
  refine isManifold_of_contDiffOn 𝓘(ℝ, ℂ) ∞ LinePoints ?_
  rintro _ _ ⟨i, rfl⟩ ⟨k, rfl⟩
  have hz : ∀ z : ℂ, lineCoord i ((linePointsChart i).symm z) = z := fun z =>
    (linePointsChart i).right_inv (mem_univ z)
  by_cases hk : k = i
  · subst hk
    refine contDiffOn_id.congr fun z _ => ?_
    exact hz z
  · have hk' : k = i + 1 := by revert hk; fin_cases i <;> fin_cases k <;> simp
    subst hk'
    have hs : ∀ z ∈ ((linePointsChart i).symm ≫ₕ linePointsChart (i + 1)).source, z ≠ 0 ∧
        lineCoord (i + 1) ((linePointsChart i).symm z) = z⁻¹ := fun z hz' => by
      have h1 := (linePointsChart i).map_target (mem_univ z)
      have h2 : (linePointsChart i).symm z ∈ (linePointsChart (i + 1)).source := hz'.2
      have h3 := (mem_lineChart_succ_iff i h1).1 h2
      rw [hz] at h3
      exact ⟨h3, (lineCoord_succ i h1 h2).trans (by rw [hz])⟩
    refine ContDiffOn.congr (f := fun z : ℂ => z⁻¹) ?_ fun z hz' => (hs z hz'.1).2
    exact fun z hz' => (contDiffAt_inv ℝ (hs z hz'.1).1).contDiffWithinAt

end StatementNotions
