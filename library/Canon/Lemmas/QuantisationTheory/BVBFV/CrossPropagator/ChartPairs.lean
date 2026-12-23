/-
Forms on pairs read in coordinates of two points of a piece.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.CollarForm
import Canon.Lemmas.FieldTheoryResults.BVBFV.SwapPairs

/-!
# Forms on pairs in coordinates

Coordinates of a piece are a map `Φ` of the model space followed by the inverse of a chart.  A
form on pairs is read in them at two points and on two vectors.  A map of manifolds which in two
systems of coordinates is a linear map `L` of a half-space carries the vectors of one to those of
the other composed with `L`, so it pulls readings back by `L` in both points.

## Main definitions

* `QuantisationTheory.BVBFV.CrossPropagator.chartReading`: the reading.
* `QuantisationTheory.BVBFV.CrossPropagator.IsLinearReading`: a map linear in two coordinates.

## Main results

* `QuantisationTheory.BVBFV.CrossPropagator.IsLinearReading.mfderiv_comp`: the vectors of a map.
* `QuantisationTheory.BVBFV.CrossPropagator.chartReading_pullback`: the pull-back by it.
* `QuantisationTheory.BVBFV.CrossPropagator.contDiffOn_chartReading`: smoothness.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology
open BVBFV
open FieldTheoryResults.BVBFV (transposeForm transposeForm_apply)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.CrossPropagator

variable {n r : ℕ} {Q P : PolarisedManifold n}

/-- **A form on pairs in coordinates** of the two points. -/
def chartReading (x₀ : Q.M) (Φ : PointVector n → PointVector n) (η : Q.PairForm r)
    (y : PointVector n × PointVector n) : (PointVector n × PointVector n) [⋀^Fin r]→L[ℝ] ℝ :=
  (show (PointVector n × PointVector n) [⋀^Fin r]→L[ℝ] ℝ from
      η ((extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ y.1),
        (extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ y.2))).compContinuousLinearMap
    ((collarTangent x₀ Φ y.1).prodMap (collarTangent x₀ Φ y.2))

variable {x₀ : Q.M} {Φ : PointVector n → PointVector n}

/-- The coordinates have their vectors as derivative within a set mapped into the half-space. -/
theorem hasMFDerivWithinAt_collarPoint {S : Set (PointVector n)} {u : PointVector n}
    (hu : Φ u ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target) (hd : DifferentiableAt ℝ Φ u)
    (hS : MapsTo Φ S (range (𝓡∂ (n + 1)))) :
    HasMFDerivWithinAt 𝓘(ℝ, PointVector n) (𝓡∂ (n + 1))
      ((extChartAt (𝓡∂ (n + 1)) x₀).symm ∘ Φ) S u (collarTangent x₀ Φ u) := by
  set I := 𝓡∂ (n + 1)
  set e := extChartAt I x₀
  have h := (mdifferentiableWithinAt_extChartAt_symm hu).hasMFDerivWithinAt
  have hT : mfderivWithin 𝓘(ℝ, PointVector n) I e.symm (range I) (Φ u) =
      tangentCoordChange I x₀ (e.symm (Φ u)) (e.symm (Φ u)) := by
    have h' := Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := I) (x₀ := x₀)
      (x := e.symm (Φ u))
      (by rw [← extChartAt_source (I := I)]; exact e.map_target hu)
    rwa [e.right_inv hu] at h'
  rw [hT] at h
  exact h.comp u hd.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt hS

/-- A form read in the chart of pairs, on the vectors of the coordinates. -/
theorem formInChartB_comp_coordinates (η : Q.PairForm r) {a b : PointVector n}
    (ha : Φ a ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target)
    (hb : Φ b ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target) :
    (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀) η
      (Φ a, Φ b)).compContinuousLinearMap ((fderiv ℝ Φ a).prodMap (fderiv ℝ Φ b)) =
      chartReading x₀ Φ η (a, b) := by
  set I := 𝓡∂ (n + 1)
  set e := extChartAt I x₀
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp only [chartReading, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Manifold.formInChartB, extChartAt_prod, PartialEquiv.prod_coe_symm]
  have hT := tangentCoordChange_prod (I := I) (J := I) (p := (x₀, x₀))
    (q := (e.symm (Φ a), e.symm (Φ b))) (z := (e.symm (Φ a), e.symm (Φ b)))
    ⟨e.map_target ha, mem_extChartAt_source _⟩ ⟨e.map_target hb, mem_extChartAt_source _⟩
  exact congrArg (η (e.symm (Φ a), e.symm (Φ b))) (funext fun i =>
    DFunLike.congr_fun hT ((fderiv ℝ Φ a (v i).1, fderiv ℝ Φ b (v i).2)))

/-- **Forms are read smoothly** in smooth coordinates. -/
theorem contDiffOn_chartReading {η : Q.PairForm r}
    (hη : Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η) {O T : Set (PointVector n)}
    (hO : IsOpen O) (hΦ : ContDiffOn ℝ ∞ Φ O) (hTO : T ⊆ O)
    (hT : MapsTo Φ T (extChartAt (𝓡∂ (n + 1)) x₀).target) :
    ContDiffOn ℝ ∞ (chartReading x₀ Φ η) (T ×ˢ T) := by
  have hd := hΦ.fderiv_of_isOpen hO (m := ∞) le_rfl
  refine (Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
    ((hη (x₀, x₀)).comp
      (((hΦ.mono hTO).comp contDiffOn_fst fun y hy => hy.1).prodMk
        ((hΦ.mono hTO).comp contDiffOn_snd fun y hy => hy.2))
      (fun y hy => by rw [extChartAt_prod]; exact ⟨hT hy.1, hT hy.2⟩) |>.prodMk
      (((ContinuousLinearMap.prodMapL ℝ (PointVector n) (PointVector n) (PointVector n)
        (PointVector n)).contDiff).comp_contDiffOn
          (((hd.mono hTO).comp contDiffOn_fst fun y hy => hy.1).prodMk
            ((hd.mono hTO).comp contDiffOn_snd fun y hy => hy.2))))).congr
    fun y hy => ?_
  exact (formInChartB_comp_coordinates η (hT hy.1) (hT hy.2)).symm

/-- Readings of transposed forms are read with the points exchanged. -/
theorem chartReading_transposeForm (η : Q.PairForm r) (y : PointVector n × PointVector n)
    (v : Fin r → PointVector n × PointVector n) :
    chartReading x₀ Φ (transposeForm η) y v =
      chartReading x₀ Φ η y.swap fun i => (v i).swap := by
  refine (transposeForm_apply η _ _).trans ?_
  rfl

variable {y₀ : P.M} {ψ : PointVector n → PointVector n}

/-- In the coordinates on a set `S` around `u` with unique derivatives `f` is the linear map `L`. -/
structure IsLinearReading (f : Q.M → P.M) (x₀ : Q.M) (Φ : PointVector n → PointVector n) (y₀ : P.M)
    (ψ : PointVector n → PointVector n) (L : PointVector n →L[ℝ] PointVector n)
    (S : Set (PointVector n)) (u : PointVector n) : Prop where
  mem : u ∈ S
  uniqueDiff : UniqueDiffWithinAt ℝ S u
  differentiableAt : DifferentiableAt ℝ Φ u
  differentiableAt_image : DifferentiableAt ℝ ψ (L u)
  eq_on : ∀ z ∈ S, Φ z ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target ∧
    ψ (L z) ∈ (extChartAt (𝓡∂ (n + 1)) y₀).target ∧
    f ((extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ z)) =
      (extChartAt (𝓡∂ (n + 1)) y₀).symm (ψ (L z))

variable {f g : Q.M → P.M} {L L' : PointVector n →L[ℝ] PointVector n} {S S' : Set (PointVector n)}

/-- **A map which is linear in coordinates** carries their vectors to those of the image after
it. -/
theorem IsLinearReading.mfderiv_comp {u : PointVector n}
    (h : IsLinearReading f x₀ Φ y₀ ψ L S u)
    (hf : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f
      ((extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ u))) (v : PointVector n) :
    mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f ((extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ u))
        (collarTangent x₀ Φ u v) = collarTangent y₀ ψ (L u) (L v) := by
  set I := 𝓡∂ (n + 1)
  obtain ⟨h1, h3, h4⟩ := h.eq_on u h.mem
  have hQ := hasMFDerivWithinAt_collarPoint (x₀ := x₀) (S := S) h1 h.differentiableAt
    fun z hz => extChartAt_target_subset_range x₀ (h.eq_on z hz).1
  have hfQ := hf.hasMFDerivAt.comp_hasMFDerivWithinAt u hQ
  have hψd : HasFDerivAt (ψ ∘ L) ((fderiv ℝ ψ (L u)).comp L) u :=
    h.differentiableAt_image.hasFDerivAt.comp u L.hasFDerivAt
  have hP := hasMFDerivWithinAt_collarPoint (Φ := ψ ∘ L) (x₀ := y₀) (S := S) h3
    hψd.differentiableAt fun z hz => extChartAt_target_subset_range y₀ (h.eq_on z hz).2.1
  have heq := (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 h.uniqueDiff).eq
    (hfQ.congr_of_eventuallyEq
      (eventually_of_mem self_mem_nhdsWithin fun z hz => ((h.eq_on z hz).2.2).symm) h4.symm) hP
  refine (DFunLike.congr_fun heq v).trans ?_
  rw [collarTangent, collarTangent, hψd.fderiv]
  rfl

/-- **The pull-back by two such maps**, one in each point. -/
theorem chartReading_pullback (F : P.PairForm r) {a b : PointVector n}
    (ha : IsLinearReading f x₀ Φ y₀ ψ L S a) (hb : IsLinearReading g x₀ Φ y₀ ψ L' S' b)
    (hf : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f
      ((extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ a)))
    (hg : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) g
      ((extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ b))) :
    chartReading x₀ Φ (Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map f g) F) (a, b) =
      (chartReading y₀ ψ F (L a, L' b)).compContinuousLinearMap (L.prodMap L') := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp only [chartReading, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  refine (Manifold.pullback_apply _ _ _ _).trans ?_
  rw [mfderiv_prodMap hf hg]
  show F (f _, g _) (fun i => (mfderiv _ _ f _ (collarTangent x₀ Φ a (v i).1),
    mfderiv _ _ g _ (collarTangent x₀ Φ b (v i).2))) = _
  simp only [ha.mfderiv_comp hf, hb.mfderiv_comp hg]
  exact congrArg (fun p => (show (PointVector n × PointVector n) [⋀^Fin r]→L[ℝ] ℝ from F p)
    fun i => (collarTangent y₀ ψ (L a) (L (v i).1), collarTangent y₀ ψ (L' b) (L' (v i).2)))
    (Prod.ext (ha.eq_on a ha.mem).2.2 (hb.eq_on b hb.mem).2.2)

end QuantisationTheory.BVBFV.CrossPropagator

end
