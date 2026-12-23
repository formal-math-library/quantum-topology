import Canon.Lemmas.StatementNotions.ChernForm.LinePoints
import Canon.Lemmas.StatementNotions.ChernForm.Pluriharmonic

/-!
# The complex structure of the projective line

Regular functions on the projective line are holomorphic in the coordinates of its charts, and
multiplication by `i` is the only field of endomorphisms for which their differentials are
complex-linear.

## Main definitions

* `StatementNotions.lineI`: multiplication by `i` on the tangent spaces.

## Main results

* `StatementNotions.mvfderiv_evalOrZero_lineI`: regular functions are holomorphic.
* `StatementNotions.eq_lineI`: uniqueness.
-/

open AlgebraicGeometry CategoryTheory Scheme.ValuedPoints Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace StatementNotions

open SchemePoints

attribute [local instance] linePointsChartedSpace isManifold_linePoints

/-- A regular function on the projective line is a holomorphic function of the coordinate. -/
theorem exists_eq_comp_lineCoord (i : Fin 2) {V : (projectiveLine ℂ).left.Opens} {x : LinePoints}
    (hx : x ∈ pointsIn (X := projectiveLine ℂ) (lineChart i)) (f : Γ((projectiveLine ℂ).left, V))
    (hxV : x ∈ pointsIn (X := projectiveLine ℂ) V) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G (lineCoord i x) ∧
      (fun y : LinePoints => evalOrZero f y) =ᶠ[𝓝 x] G ∘ lineCoord i := by
  obtain ⟨G, hG, e⟩ := exists_eq_comp_coordinates (isAffineOpen_lineChart i)
    (linePresentation_bijective i).2 (linePresentation_comp_C i) (M := LinePoints) (j := id)
    (x := x) continuousAt_id hx f hxV
  have ht : ∀ y : LinePoints, (fun k => evalOrZero (linePresentation i (MvPolynomial.X k)) y) =
      fun _ : Fin 1 => lineCoord i y := fun y => funext fun k => by
    rw [linePresentation_X]
    rfl
  refine ⟨fun w => G fun _ => w, ?_, ?_⟩
  · have h1 : AnalyticAt ℂ (fun (w : ℂ) (_ : Fin 1) => w) (lineCoord i x) :=
      (ContinuousLinearMap.pi (R := ℂ) fun _ : Fin 1 => ContinuousLinearMap.id ℂ ℂ).analyticAt _
    refine AnalyticAt.comp_of_eq hG h1 (ht x).symm
  · filter_upwards [e] with y hy
    exact hy.trans (congrArg G (ht y))

/-- The coordinate of a chart is smooth. -/
theorem contMDiffAt_lineCoord (i : Fin 2) {x : LinePoints}
    (hx : x ∈ pointsIn (X := projectiveLine ℂ) (lineChart i)) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (lineCoord i) x :=
  (contMDiffOn_of_mem_maximalAtlas (e := linePointsChart i)
    (IsManifold.subset_maximalAtlas (mem_range_self i))).contMDiffAt
      ((isOpen_pointsIn _).mem_nhds hx)

/-- The differential of the coordinate of the preferred chart at a point is the identity. -/
theorem mvfderiv_lineCoord {i : Fin 2} {x : LinePoints} (hx : chartAt ℂ x = linePointsChart i)
    (v : ℂ) : mvfderiv 𝓘(ℝ, ℂ) (lineCoord i) x v = v := by
  have h := mfderiv_chartAt_eq_tangentCoordChange (I := 𝓘(ℝ, ℂ)) (mem_chart_source ℂ x)
  have e : lineCoord i = chartAt ℂ x := by rw [hx]; rfl
  rw [e]
  exact (congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h).trans
    (tangentCoordChange_self (mem_extChartAt_source x))

/-- Multiplication by `i` on the tangent spaces of the projective line. -/
def lineI (x : LinePoints) : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x :=
  (Complex.I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ

section Regular

variable {V : (projectiveLine ℂ).left.Opens} {x : LinePoints} (f : Γ((projectiveLine ℂ).left, V))
  (hx : x ∈ pointsIn (X := projectiveLine ℂ) V)

include hx

/-- Regular functions are smooth on the complex points of the projective line. -/
theorem contMDiffAt_evalOrZero_linePoints :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun y : LinePoints => evalOrZero f y) x := by
  obtain ⟨i, -, hi⟩ := exists_chartAt_eq x
  obtain ⟨G, hG, e⟩ := exists_eq_comp_lineCoord i hi f hx
  exact ((hG.contDiffAt.restrict_scalars ℝ).contMDiffAt.comp x
    (contMDiffAt_lineCoord i hi)).congr_of_eventuallyEq e

/-- The differential of a regular function is complex-linear. -/
theorem mvfderiv_evalOrZero_lineI (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    mvfderiv 𝓘(ℝ, ℂ) (fun y : LinePoints => evalOrZero f y) x (lineI x v) =
      Complex.I * mvfderiv 𝓘(ℝ, ℂ) (fun y : LinePoints => evalOrZero f y) x v := by
  obtain ⟨i, hi, hxi⟩ := exists_chartAt_eq x
  obtain ⟨G, hG, e⟩ := exists_eq_comp_lineCoord i hxi f hx
  rw [mvfderiv_congr e]
  exact mvfderiv_comp_apply_eq_smul (A := lineI x)
    (fun w => (mvfderiv_lineCoord hi _).trans
      (congrArg (Complex.I • ·) (mvfderiv_lineCoord hi w).symm)) hG.differentiableAt
    ((contMDiffAt_lineCoord i hxi).mdifferentiableAt (by simp)) v

end Regular

/-- The differentials of the coordinates separate tangent vectors. -/
theorem eq_zero_of_mvfderiv_lineRatio {x : LinePoints} {v : TangentSpace 𝓘(ℝ, ℂ) x}
    (h : ∀ {W : (projectiveLine ℂ).left.Opens} (f : Γ((projectiveLine ℂ).left, W)),
      x ∈ pointsIn (X := projectiveLine ℂ) W →
        mvfderiv 𝓘(ℝ, ℂ) (fun y : LinePoints => evalOrZero f y) x v = 0) : v = 0 := by
  obtain ⟨i, hi, hxi⟩ := exists_chartAt_eq x
  exact (mvfderiv_lineCoord hi v).symm.trans (h (lineRatio i) hxi)

/-- Multiplication by `i` is the only endomorphism for which the differentials of the coordinates
are complex-linear. -/
theorem eq_lineI {x : LinePoints} {A : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x}
    (h : ∀ i, x ∈ pointsIn (X := projectiveLine ℂ) (lineChart i) → ∀ v,
      mvfderiv 𝓘(ℝ, ℂ) (lineCoord i) x (A v) = Complex.I * mvfderiv 𝓘(ℝ, ℂ) (lineCoord i) x v) :
    A = lineI x := by
  obtain ⟨i, hi, hxi⟩ := exists_chartAt_eq x
  refine ContinuousLinearMap.ext fun v => ?_
  exact (mvfderiv_lineCoord hi _).symm.trans
    ((h i hxi v).trans (congrArg (Complex.I * ·) (mvfderiv_lineCoord hi v)))

/-- Multiplication by `i` is constant in the charts. -/
theorem endomorphismInChart_lineI (x : LinePoints) (z : ℂ) :
    endomorphismInChart lineI x z = (Complex.I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ := by
  obtain ⟨i, hi, hxi⟩ := exists_chartAt_eq x
  have hz : z ∈ (extChartAt 𝓘(ℝ, ℂ) x).target := by
    rw [extChartAt_target, hi]
    exact ⟨trivial, z, rfl⟩
  set y := (extChartAt 𝓘(ℝ, ℂ) x).symm z with hy
  have hys : y ∈ (extChartAt 𝓘(ℝ, ℂ) x).source := (extChartAt 𝓘(ℝ, ℂ) x).map_target hz
  have hyi : y ∈ pointsIn (X := projectiveLine ℂ) (lineChart i) := by
    rw [extChartAt_source, hi] at hys
    exact hys
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 : ∀ w, tangentCoordChange 𝓘(ℝ, ℂ) y x y w = mvfderiv 𝓘(ℝ, ℂ) (lineCoord i) y w := by
    intro w
    have e : lineCoord i = chartAt ℂ x := by rw [hi]; rfl
    have h := mfderiv_chartAt_eq_tangentCoordChange (I := 𝓘(ℝ, ℂ)) (x := y) (y := x)
      (by rwa [extChartAt_source] at hys)
    rw [e]
    exact (congrArg (fun L : ℂ →L[ℝ] ℂ => L w) h).symm
  have h2 := mvfderiv_evalOrZero_lineI (lineRatio i) hyi (tangentCoordChange 𝓘(ℝ, ℂ) x y y v)
  have h3 : tangentCoordChange 𝓘(ℝ, ℂ) y x y (tangentCoordChange 𝓘(ℝ, ℂ) x y y v) = v :=
    (tangentCoordChange_comp ⟨⟨hys, mem_extChartAt_source _⟩, hys⟩).trans
      (tangentCoordChange_self hys)
  refine (h1 _).trans (h2.trans ?_)
  exact congrArg (Complex.I * ·) ((h1 _).symm.trans h3)

end StatementNotions
