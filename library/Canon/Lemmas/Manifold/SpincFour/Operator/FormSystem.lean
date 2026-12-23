/-
The operator `a ↦ ((da)⁺, d*a)` on one-forms in positive orthonormal frames.
-/
import Canon.Lemmas.Manifold.SpincFour.Operator.Forms

/-!
# The half de Rham complex as a first order system

In the positive orthonormal frame of a chart the pair of the self-dual part of `da` and of `d*a`
comes from `d - ⋆d⋆` on the one-form `a`, so it is a first order system whose symbol is
multiplication by quaternions.

## Main definitions

* `Manifold.halfDiracSymbol g o c i`, `Manifold.halfDiracZero g o c`: the system.
* `Manifold.oneFormReading`, `Manifold.selfDualReading`: the coefficients in a chart.

## Main results

* `Manifold.selfDualReading_extDeriv`: the operator in a frame.
* `Manifold.inner_halfDiracSymbol_add`: its symbol is conformal for the inverse metric.
-/

open Module Set Filter Bundle
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace FormCoeff

/-- On coefficients of degree two the projection does not see the star. -/
theorem selfDualProj_star {u : Coeff 4} (hu : degree 2 u = u) :
    selfDualProj (star u) = selfDualProj u := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := starSign_pairs
  have h0 : u Finset.univ = 0 := by rw [← hu, degree_apply]; simp
  have he : u ∅ = 0 := by rw [← hu, degree_apply]; simp
  have c0 : (∅ : Finset (Fin 4))ᶜ = Finset.univ := by decide
  have c1 : ({0, 1} : Finset (Fin 4))ᶜ = {2, 3} := by decide
  have c2 : ({2, 3} : Finset (Fin 4))ᶜ = {0, 1} := by decide
  have c3 : ({0, 2} : Finset (Fin 4))ᶜ = {1, 3} := by decide
  have c4 : ({1, 3} : Finset (Fin 4))ᶜ = {0, 2} := by decide
  have c5 : ({0, 3} : Finset (Fin 4))ᶜ = {1, 2} := by decide
  have c6 : ({1, 2} : Finset (Fin 4))ᶜ = {0, 3} := by decide
  simp only [selfDualProj_apply, star_apply, c0, c1, c2, c3, c4, c5, c6, h0, he, h1, h2, h3, h4,
    h5, h6, mul_zero, one_mul, neg_one_mul]
  ext k
  fin_cases k <;> simp <;> ring

end FormCoeff

namespace Manifold

/-- Euclidean four-space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ E4 (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Manifold.Orientation (𝓡 4) M}

/-- Taking the self-dual part does not change the coefficients. -/
theorem selfDualCoeff_selfDualPart {x : M} {L : E4 →L[ℝ] TangentSpace (𝓡 4) x}
    (hL : IsPosOrthoFrame g o x L) (β : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ)
    (r : ℝ) : selfDualCoeff L (selfDualPart g o β x, r) = selfDualCoeff L (β x, r) := by
  have h2 : selfDualCoeff L (hodgeStar g o 2 β x, 0) = selfDualCoeff L (β x, 0) := by
    have hpair : ∀ γ : TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ, selfDualCoeff L (γ, 0) =
        FormCoeff.selfDualProj (pointCoeff L (singleDegree 2 γ)) := fun γ => by
      simp [selfDualCoeff]
    have hst : pointStar g o x (singleDegree 2 (β x)) 2 = hodgeStar g o 2 β x := by
      simp [pointStar, hodgeStar]
    rw [hpair, hpair, ← hst, ← degree_pointCoeff, pointCoeff_apply, hL.formCoeff_pointStar,
      FormCoeff.degree_two_star, ← pointCoeff_apply, degree_pointCoeff]
    simp only [LinearMap.single_apply, Pi.single_eq_same]
    refine FormCoeff.selfDualProj_star ?_
    rw [degree_pointCoeff]
    simp
  have hs : selfDualPart g o β x = (2 : ℝ)⁻¹ • (β x + hodgeStar g o 2 β x) := rfl
  have hp : ∀ γ : TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ,
      selfDualCoeff L (γ, r) = selfDualCoeff L (γ, 0) + selfDualCoeff L (0, r) := fun γ => by
    rw [← map_add]
    simp
  rw [hp, hp (β x), hs, show ((2 : ℝ)⁻¹ • (β x + hodgeStar g o 2 β x), (0 : ℝ)) =
    (2 : ℝ)⁻¹ • ((β x, (0 : ℝ)) + (hodgeStar g o 2 β x, (0 : ℝ))) by simp, map_smul, map_add, h2]
  module

variable (g o)

/-- The coefficients of a family of one-forms in the frame of the chart at `c`. -/
def oneFormReading (c : M) (a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ) (z : E4) : E4 :=
  oneFormCoeff (positiveFrameMap g o c ((extChartAt (𝓡 4) c).symm z))
    (a ((extChartAt (𝓡 4) c).symm z))

/-- The coefficients of a family of two-forms and a function in the frame of the chart at `c`. -/
def selfDualReading (c : M) (β : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) (f : M → ℝ)
    (z : E4) : E4 :=
  selfDualCoeff (positiveFrameMap g o c ((extChartAt (𝓡 4) c).symm z))
    (β ((extChartAt (𝓡 4) c).symm z), f ((extChartAt (𝓡 4) c).symm z))

/-- The symbol of `a ↦ ((da)⁺, d*a)` in a frame. -/
def halfDiracSymbol (c : M) (i : Fin 4) (z : E4) : E4 →L[ℝ] E4 :=
  ∑ k, positiveFrameInChart g o c z (FormCoeff.stdBasis 4 k) i • FormCoeff.halfDiracUnit k

/-- The term of order zero of `a ↦ ((da)⁺, d*a)` in a frame. -/
def halfDiracZero (c : M) (z : E4) : E4 →L[ℝ] E4 :=
  FormCoeff.selfDualProj ∘L (derivZero g o c z -
    FormCoeff.star ∘L derivZero g o c z ∘L FormCoeff.star) ∘L FormCoeff.oneEmbed

variable {g o}

/-- The symbol is conformal for the inverse metric of the chart. -/
theorem inner_halfDiracSymbol_add (c : M) (i j : Fin 4) (z : E4) (p q : E4) :
    ⟪halfDiracSymbol g o c i z p, halfDiracSymbol g o c j z q⟫ +
        ⟪halfDiracSymbol g o c j z p, halfDiracSymbol g o c i z q⟫ =
      2 * (∑ k, positiveFrameInChart g o c z (FormCoeff.stdBasis 4 k) i *
        positiveFrameInChart g o c z (FormCoeff.stdBasis 4 k) j) * ⟪p, q⟫ := by
  simp only [halfDiracSymbol, sum_apply, smul_apply, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_eq_single k]
  · linear_combination (positiveFrameInChart g o c z (FormCoeff.stdBasis 4 k) i *
      positiveFrameInChart g o c z (FormCoeff.stdBasis 4 k) j) *
        ((FormCoeff.inner_halfDiracUnit_add k k p q).trans (if_pos rfl))
  · intro l _ hl
    linear_combination (positiveFrameInChart g o c z (FormCoeff.stdBasis 4 k) i *
      positiveFrameInChart g o c z (FormCoeff.stdBasis 4 l) j) *
        ((FormCoeff.inner_halfDiracUnit_add k l p q).trans (if_neg (Ne.symm hl)))
  · simp

/-- A smooth one-form is a smooth family of forms. -/
theorem IsSmoothForm.singleDegree_one {a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ}
    (ha : IsSmoothForm (𝓡 4) a) : ∀ q, IsSmoothForm (𝓡 4) fun x => singleDegree 1 (a x) q := by
  intro q
  by_cases hq : q = 1
  · subst hq
    simpa using ha
  · have : (fun x => singleDegree 1 (a x) q) = fun x : M =>
        (0 : TangentSpace (𝓡 4) x [⋀^Fin q]→L[ℝ] ℝ) :=
      funext fun x => Pi.single_eq_of_ne hq _
    rw [this]
    exact isSmoothForm_zero

/-- In every frame the pair of `(da)⁺` and `d*a` comes from `d - ⋆d⋆` on the one-form. -/
theorem selfDualCoeff_extDeriv {x : M} {L : E4 →L[ℝ] TangentSpace (𝓡 4) x}
    (hL : IsPosOrthoFrame g o x L) (a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ) :
    selfDualCoeff L (selfDualPart g o (extDeriv (𝓡 4) a) x, codifferentialOne g o a x) =
      FormCoeff.selfDualProj (pointCoeff L (totalD (fun y => singleDegree 1 (a y)) x) -
        FormCoeff.star (pointCoeff L
          (totalD (fun y => pointStar g o y (singleDegree 1 (a y))) x))) := by
  have hone : (fun y : M => singleDegree (x := y) 1 (a y) 1) = a :=
    funext fun y => by rw [LinearMap.single_apply, Pi.single_eq_same]
  have hstar : FormCoeff.star (pointCoeff L
      (totalD (fun y => pointStar g o y (singleDegree 1 (a y))) x)) =
      pointCoeff L (pointStar g o x (totalD (fun y => pointStar g o y (singleDegree 1 (a y))) x)) :=
    (hL.formCoeff_pointStar _).symm
  rw [hstar, ← map_sub, ← selfDualCoeff_eq_selfDualProj, selfDualCoeff_selfDualPart hL]
  refine congrArg (selfDualCoeff L) (Prod.ext ?_ ?_)
  · show extDeriv (𝓡 4) a x = totalD (fun y => singleDegree 1 (a y)) x 2 -
      hodgeStar g o 2 (fun y => totalD (fun y => pointStar g o y (singleDegree 1 (a y))) y 2) x
    have h3 : (fun y => pointStar g o y (singleDegree 1 (a y)) 1) = 0 := by
      show (fun y => hodgeStar g o 1 (fun y => singleDegree 1 (a y) (4 - 1)) y) = 0
      rw [show (fun y : M => singleDegree (x := y) 1 (a y) (4 - 1)) = 0 from
        funext fun y => by rw [LinearMap.single_apply, Pi.single_eq_of_ne (by decide)]; rfl,
        map_zero]
    have hd : (fun y => totalD (fun y => pointStar g o y (singleDegree 1 (a y))) y 2) = 0 := by
      show extDeriv (𝓡 4) (fun y => pointStar g o y (singleDegree 1 (a y)) 1) = 0
      rw [h3, ← zero_smul ℝ (0 : (y : M) → TangentSpace (𝓡 4) y [⋀^Fin 1]→L[ℝ] ℝ), extDeriv_smul,
        zero_smul]
    rw [hd, map_zero, Pi.zero_apply, sub_zero]
    exact congrArg (fun β => extDeriv (𝓡 4) β x) hone.symm
  · show codifferentialOne g o a x = scalarPart (0 -
      hodgeStar g o 0 (fun y => totalD (fun y => pointStar g o y (singleDegree 1 (a y))) y 4) x)
    have h3 : (fun y => pointStar g o y (singleDegree 1 (a y)) 3) = hodgeStar g o 3 a := by
      rw [← hone]
      rfl
    have hd : (fun y => totalD (fun y => pointStar g o y (singleDegree 1 (a y))) y 4) =
        extDeriv (𝓡 4) (hodgeStar g o 3 a) := by
      show extDeriv (𝓡 4) (fun y => pointStar g o y (singleDegree 1 (a y)) 3) = _
      rw [h3]
    rw [hd, zero_sub, map_neg]
    simp [codifferentialOne, codiff, scalarPart]

/-- **The pair of `(da)⁺` and `d*a` of a smooth one-form in a frame.** -/
theorem selfDualReading_extDeriv {a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ}
    (ha : IsSmoothForm (𝓡 4) a) {c : M} {z : E4} (hz : z ∈ (extChartAt (𝓡 4) c).target) :
    selfDualReading g o c (selfDualPart g o (extDeriv (𝓡 4) a)) (codifferentialOne g o a) z =
      (∑ i, halfDiracSymbol g o c i z
        (fderiv ℝ (oneFormReading g o c a) z (FormCoeff.stdBasis 4 i))) +
      halfDiracZero g o c z (oneFormReading g o c a z) := by
  set s := fun y : M => singleDegree (x := y) 1 (a y)
  set u := (formCharts g o).reading c s
  set v := oneFormReading g o c a
  have hs := ha.singleDegree_one
  have huv : u = fun y => FormCoeff.oneEmbed (v y) :=
    funext fun y => (IsPosOrthoFrame.oneEmbed_oneFormCoeff _ _).symm
  have hu : DifferentiableAt ℝ u z :=
    (((mem_sections_formCharts_iff g o s).2 hs).2 c).differentiableOn (by simp) |>.differentiableAt
      ((isOpen_extChartAt_target c).mem_nhds hz)
  have hv : DifferentiableAt ℝ v z := by
    refine (FormCoeff.oneProj.differentiableAt.comp z hu).congr_of_eventuallyEq
      (Eventually.of_forall fun y => ?_)
    simp [huv]
  have hstar : (formCharts g o).reading c (totalStar g o s) =ᶠ[𝓝 z]
      fun y => (FormCoeff.star ∘L FormCoeff.oneEmbed) (v y) := by
    filter_upwards [(isOpen_extChartAt_target c).mem_nhds hz] with y hy
    rw [reading_totalStar s c hy, show (formCharts g o).reading c s = u from rfl, huv]
    rfl
  have h1 := (FormCoeff.oneEmbed.hasFDerivAt.comp z hv.hasFDerivAt).fderiv
  have h2 := ((FormCoeff.star ∘L FormCoeff.oneEmbed).hasFDerivAt.comp z hv.hasFDerivAt).fderiv
  rw [selfDualReading, selfDualCoeff_extDeriv
    (isPosOrthoFrame_positiveFrameMap ((extChartAt (𝓡 4) c).map_target hz))]
  show FormCoeff.selfDualProj ((formCharts g o).reading c (totalD s) z - FormCoeff.star
    ((formCharts g o).reading c (totalD (totalStar g o s)) z)) = _
  rw [reading_totalD hs c hz, reading_totalD (isSmoothForm_totalStar hs) c hz, readingExtDeriv,
    readingExtDeriv, hstar.fderiv_eq,
    hstar.self_of_nhds, show (formCharts g o).reading c (fun x => singleDegree 1 (a x)) =
      FormCoeff.oneEmbed ∘ v from huv, h1]
  simp only [Function.comp_def] at h2
  rw [h2]
  simp only [halfDiracSymbol, halfDiracZero, FormCoeff.halfDiracUnit, derivSymbol,
    Function.comp_apply, ContinuousLinearMap.comp_apply, sum_apply, smul_apply, sub_apply,
    map_add, map_sub, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib]
  abel


end Manifold

end
