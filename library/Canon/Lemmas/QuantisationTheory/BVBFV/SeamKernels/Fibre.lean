/-
The integrand of a product over configurations, split at the seam points.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.Split

/-!
# The fibre integrand of a product

A product of forms at the first `k` boundary points and of a list `R` of forms on configurations
is, in a product of charts, a constant times the product of the forms at these points with the
contraction of `R` with the frame of the other points.

## Main definitions

* `QuantisationTheory.BVBFV.frontIntegrand`: the product.
* `QuantisationTheory.BVBFV.fibreValue`: the contraction, weighted.
* `QuantisationTheory.BVBFV.frontValue`: the product with a form on the tuples of the first points.

## Main results

* `QuantisationTheory.BVBFV.configurationIntegrand_frontIntegrand`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Function Manifold
open scoped Manifold ContDiff
open _root_.BVBFV (HomForm degreeSum wedgeValue wedgeForm PowerVector ConfigurationVector seamBasis
  configurationBasis configurationFrame configurationSign configurationIntegrand chartTangent
  configurationBulkPoint configurationBoundaryPoint configurationTarget partitionWeight
  powerTangent)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable (n k K m : ℕ)

/-- The constant between the frames of configurations and of their two parts. -/
def frameConstant : ℝ :=
  (exists_frame_seamJoin (n := n) (k := k) (K := K) (m := m)).choose

/-- The constant is not zero. -/
theorem frameConstant_ne_zero : frameConstant n k K m ≠ 0 :=
  (exists_frame_seamJoin (n := n) (k := k) (K := K) (m := m)).choose_spec.1

/-- The frames differ by the constant. -/
theorem apply_configurationBasis (Ω : ConfigurationVector n K (k + m)
    [⋀^Fin (K * (n + 1) + (k + m) * n)]→ₗ[ℝ] ℝ) :
    Ω (configurationBasis n K (k + m)) = frameConstant n k K m * Ω (⇑seamJoin ∘
      pairFrame (seamBasis n k) (configurationBasis n K m) ∘
        Fin.cast (splitDimension n k K m).symm) :=
  (exists_frame_seamJoin (n := n) (k := k) (K := K) (m := m)).choose_spec.2 Ω

variable {n k K m}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N)
  (R : (Fin K → M) → (Fin (k + m) → N) → List (HomForm (ConfigurationVector n K (k + m))))

/-- Forms at the points of a tuple, as forms on tuples of vectors. -/
def tupleFactors {q : Fin k → ℕ} (θ : ∀ r, (z : N) → TangentSpace (𝓡 n) z [⋀^Fin (q r)]→L[ℝ] ℝ)
    (y : Fin k → N) : List (HomForm (PowerVector n k)) :=
  List.ofFn fun r => ⟨q r, (show EuclideanSpace ℝ (Fin n) [⋀^Fin (q r)]→L[ℝ] ℝ from
    θ r (y r)).compContinuousLinearMap (ContinuousLinearMap.proj r)⟩

/-- The product of forms at the first boundary points with the list `R`, as an integrand. -/
def frontIntegrand {q : Fin k → ℕ}
    (θ : ∀ r, (z : N) → TangentSpace (𝓡 n) z [⋀^Fin (q r)]→L[ℝ] ℝ) :
    (Fin K → M) → (Fin (k + m) → N) →
      (Fin (K * (n + 1) + (k + m) * n) → ConfigurationVector n K (k + m)) → ℂ := fun x y w =>
  (wedgeValue (List.ofFn (fun r => (⟨q r, (show EuclideanSpace ℝ (Fin n) [⋀^Fin (q r)]→L[ℝ] ℝ
      from θ r (y (Fin.castAdd m r))).compContinuousLinearMap
    ((ContinuousLinearMap.proj (Fin.castAdd m r)).comp (ContinuousLinearMap.snd ℝ _ _))⟩ :
      HomForm (ConfigurationVector n K (k + m)))) ++ R x y) w : ℂ)

/-- The weight and sign of a product of charts on the first boundary points. -/
def seamWeight (e : Fin k → N) (y : Fin k → N) : ℝ :=
  (∏ r, (Manifold.chartPartition (𝓡 n) N).1 (e r) (y r)) *
    ∏ r, Manifold.frameSign (oN.toFun (y r)) fun a => tangentCoordChange (𝓡 n) (e r) (y r) (y r)
      (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1)

/-- The weighted contraction of `R` with the frame of the points not in front. -/
def fibreValue (D : ℕ) (c : Fin K → M) (e' : Fin m → N) (y : Fin k → N)
    (u : ConfigurationVector n K m) : PowerVector n k [⋀^Fin D]→L[ℝ] ℝ :=
  (partitionWeight (n := n) (c, e') (configurationBulkPoint c u) (configurationBoundaryPoint e' u) *
      configurationSign oM oN c (configurationBulkPoint c u) e'
        (configurationBoundaryPoint e' u)) •
    secondSlot (wedgeForm (D + (K * (n + 1) + m * n))
      ((R (configurationBulkPoint c u) (Fin.append y (configurationBoundaryPoint e' u))).map
        (·.comp seamJoin)))
      (configurationFrame c (configurationBulkPoint c u) e' (configurationBoundaryPoint e' u))

/-- The product with a form on tuples of vectors, on the frame of a product of charts. -/
def frontValue {q : Fin k → ℕ} (θ : ∀ r, (z : N) → TangentSpace (𝓡 n) z [⋀^Fin (q r)]→L[ℝ] ℝ)
    {D : ℕ} (e : Fin k → N) (v : PowerVector n k) (a : PowerVector n k [⋀^Fin D]→L[ℝ] ℝ) : ℝ :=
  wedgeValue (tupleFactors θ (fun r => (extChartAt (𝓡 n) (e r)).symm (v r)) ++ [⟨D, a⟩])
    (powerTangent e v ∘ seamBasis n k)

variable {oM oN R}
  {q : Fin k → ℕ} {θ : ∀ r, (z : N) → TangentSpace (𝓡 n) z [⋀^Fin (q r)]→L[ℝ] ℝ} {D : ℕ}
  {c : Fin K → M} {e : Fin k → N} {e' : Fin m → N}

omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
/-- The product with a form is linear in the form. -/
theorem frontValue_smul (v : PowerVector n k) (s : ℝ) (a : PowerVector n k [⋀^Fin D]→L[ℝ] ℝ) :
    frontValue θ e v (s • a) = s * frontValue θ e v a :=
  _root_.BVBFV.wedgeValue_smul _ [] s a _

omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
/-- The product of forms and of `R` on the frame of a product of charts. -/
theorem frontIntegrand_seamJoin (hq : (∑ r, q r) + D = 0 * (n + 1) + k * n) (v : PowerVector n k)
    (u : ConfigurationVector n K m) :
    frontIntegrand R θ (configurationBulkPoint c (seamJoin (v, u)))
        (configurationBoundaryPoint (Fin.append e e') (seamJoin (v, u)))
        (configurationFrame c (configurationBulkPoint c (seamJoin (v, u))) (Fin.append e e')
          (configurationBoundaryPoint (Fin.append e e') (seamJoin (v, u)))) =
      (frameConstant n k K m * frontValue θ e v (secondSlot (wedgeForm (D + (K * (n + 1) + m * n))
        ((R (configurationBulkPoint c u) (Fin.append (fun r => (extChartAt (𝓡 n) (e r)).symm (v r))
          (configurationBoundaryPoint e' u))).map (·.comp seamJoin)))
        (configurationFrame c (configurationBulkPoint c u) e'
          (configurationBoundaryPoint e' u))) : ℝ) := by
  set y : Fin k → N := fun r => (extChartAt (𝓡 n) (e r)).symm (v r) with hy
  set x := configurationBulkPoint c u with hx
  set L : List (HomForm (ConfigurationVector n K (k + m))) := List.ofFn (fun r => (⟨q r, (show EuclideanSpace ℝ (Fin n) [⋀^Fin (q r)]→L[ℝ] ℝ
      from θ r (y r)).compContinuousLinearMap
    ((ContinuousLinearMap.proj (Fin.castAdd m r)).comp (ContinuousLinearMap.snd ℝ _ _))⟩ :
      HomForm (ConfigurationVector n K (k + m)))) ++
    R x (Fin.append y (configurationBoundaryPoint e' u))
  have hpt : configurationBoundaryPoint (Fin.append e e') (seamJoin (v, u)) =
      Fin.append y (configurationBoundaryPoint e' u) :=
    configurationBoundaryPoint_seamJoin v u
  have hframe : configurationFrame c (configurationBulkPoint c (seamJoin (v, u))) (Fin.append e e')
      (configurationBoundaryPoint (Fin.append e e') (seamJoin (v, u))) =
      ⇑(chartTangent c (Fin.append e e') (seamJoin (v, u))) ∘
        ⇑(configurationBasis n K (k + m)) := funext fun i =>
    (_root_.BVBFV.configurationFrame_eq_chartTangent c (Fin.append e e') (seamJoin (v, u)) i).trans
      (congrArg (chartTangent c (Fin.append e e') (seamJoin (v, u)))
        (_root_.BVBFV.configurationBasis_apply i).symm)
  have hfib : configurationFrame c x e' (configurationBoundaryPoint e' u) =
      ⇑(chartTangent c e' u) ∘ ⇑(configurationBasis n K m) := funext fun i =>
    (_root_.BVBFV.configurationFrame_eq_chartTangent c e' u i).trans
      (congrArg (chartTangent c e' u) (_root_.BVBFV.configurationBasis_apply i).symm)
  have hjoin : ⇑(chartTangent c (Fin.append e e') (seamJoin (v, u))) ∘ ⇑seamJoin ∘
      pairFrame (seamBasis n k) (configurationBasis n K m) =
      ⇑seamJoin ∘ pairFrame (powerTangent e v ∘ seamBasis n k)
        (configurationFrame c x e' (configurationBoundaryPoint e' u)) := by
    rw [hfib, ← map_pairFrame]
    funext a
    exact chartTangent_seamJoin v u _
  obtain ⟨Ω, hΩ⟩ :=
    _root_.BVBFV.exists_alternatingMap_eq_wedgeValue L (K * (n + 1) + (k + m) * n)
  have hL : frontIntegrand R θ (configurationBulkPoint c (seamJoin (v, u)))
      (configurationBoundaryPoint (Fin.append e e') (seamJoin (v, u)))
      (configurationFrame c (configurationBulkPoint c (seamJoin (v, u))) (Fin.append e e')
        (configurationBoundaryPoint (Fin.append e e') (seamJoin (v, u)))) =
      (frameConstant n k K m * wedgeValue L (⇑seamJoin ∘ pairFrame (powerTangent e v ∘ seamBasis n k)
        (configurationFrame c x e' (configurationBoundaryPoint e' u)) ∘
          Fin.cast (splitDimension n k K m).symm) : ℝ) := by
    have h1 := apply_configurationBasis n k K m
      (Ω.compLinearMap (chartTangent c (Fin.append e e') (seamJoin (v, u))).toLinearMap)
    have h2 : ⇑(chartTangent c (Fin.append e e') (seamJoin (v, u))) ∘ ⇑seamJoin ∘
        pairFrame (seamBasis n k) (configurationBasis n K m) ∘
          Fin.cast (splitDimension n k K m).symm =
        ⇑seamJoin ∘ pairFrame (powerTangent e v ∘ seamBasis n k)
          (configurationFrame c x e' (configurationBoundaryPoint e' u)) ∘
            Fin.cast (splitDimension n k K m).symm :=
      congrArg (· ∘ Fin.cast (splitDimension n k K m).symm) hjoin
    rw [← hΩ, ← h2]
    refine congrArg Complex.ofReal (Eq.trans ?_ h1)
    rw [hframe, AlternatingMap.compLinearMap_apply, hΩ, hpt, configurationBulkPoint_seamJoin]
    have key : ∀ r (z z' : N), z = z' → (⟨q r, (show EuclideanSpace ℝ (Fin n) [⋀^Fin (q r)]→L[ℝ] ℝ
        from θ r z).compContinuousLinearMap
      ((ContinuousLinearMap.proj (Fin.castAdd m r)).comp (ContinuousLinearMap.snd ℝ _ _))⟩ :
        HomForm (ConfigurationVector n K (k + m))) = ⟨q r,
      (show EuclideanSpace ℝ (Fin n) [⋀^Fin (q r)]→L[ℝ] ℝ from θ r z').compContinuousLinearMap
      ((ContinuousLinearMap.proj (Fin.castAdd m r)).comp (ContinuousLinearMap.snd ℝ _ _))⟩ := by
      rintro r z z' rfl
      rfl
    refine congrArg (fun l : List (HomForm (ConfigurationVector n K (k + m))) => wedgeValue l _)
      (congrArg (· ++ _) (congrArg List.ofFn (funext fun r => key r _ _ ?_)))
    exact Fin.append_left ..
  have hmap : L.map (fun a : HomForm (ConfigurationVector n K (k + m)) => a.comp seamJoin) =
      (tupleFactors θ y).map (·.comp (ContinuousLinearMap.fst ℝ (PowerVector n k)
        (ConfigurationVector n K m))) ++
      (R x (Fin.append y (configurationBoundaryPoint e' u))).map (·.comp seamJoin) := by
    simp only [L, List.map_append, tupleFactors, List.map_ofFn]
    refine congrArg₂ (· ++ ·) (congrArg List.ofFn (funext fun r => ?_)) rfl
    refine congrArg (Sigma.mk (q r)) (ContinuousAlternatingMap.ext fun w => ?_)
    refine congrArg (show EuclideanSpace ℝ (Fin n) [⋀^Fin (q r)]→L[ℝ] ℝ from θ r (y r))
      (funext fun i => ?_)
    show (seamJoin (w i)).2 (Fin.castAdd m r) = (w i).1 r
    rw [seamJoin_snd, Fin.append_left]
  have hdeg : degreeSum (tupleFactors θ y) + D = 0 * (n + 1) + k * n := by
    rw [← hq]
    refine congrArg (· + D) ?_
    rw [tupleFactors, List.ofFn_eq_map, _root_.BVBFV.degreeSum_map, ← List.ofFn_eq_map,
      List.sum_ofFn]
  rw [hL, ← _root_.BVBFV.wedgeValue_map_comp, hmap,
    ← _root_.BVBFV.wedgeValue_congr_cast _ (splitDimension n k K m).symm,
    wedgeValue_map_fst_append _ _ hdeg]
  rfl

/-- **The weighted coefficient of the product, split at the seam points.** -/
theorem configurationIntegrand_frontIntegrand (hq : (∑ r, q r) + D = 0 * (n + 1) + k * n)
    (v : PowerVector n k) (u : ConfigurationVector n K m) :
    configurationIntegrand oM oN (frontIntegrand R θ) c (Fin.append e e') (seamJoin (v, u)) =
      (frameConstant n k K m * (seamWeight oN e (fun r => (extChartAt (𝓡 n) (e r)).symm (v r)) *
        frontValue θ e v (fibreValue oM oN R D c e'
          (fun r => (extChartAt (𝓡 n) (e r)).symm (v r)) u)) : ℝ) := by
  have h := frontIntegrand_seamJoin (R := R) (θ := θ) (c := c) (e := e) (e' := e') hq v u
  show ((_ : ℝ) : ℂ) * frontIntegrand R θ (configurationBulkPoint c (seamJoin (v, u)))
    (configurationBoundaryPoint (Fin.append e e') (seamJoin (v, u)))
    (configurationFrame c (configurationBulkPoint c (seamJoin (v, u))) (Fin.append e e')
      (configurationBoundaryPoint (Fin.append e e') (seamJoin (v, u)))) = _
  rw [h, ← Complex.ofReal_mul]
  refine congrArg Complex.ofReal ?_
  rw [fibreValue, frontValue_smul]
  show (_ * configurationSign oM oN c (configurationBulkPoint c u) (Fin.append e e')
    (configurationBoundaryPoint (Fin.append e e') (seamJoin (v, u)))) * _ = _
  rw [configurationBoundaryPoint_seamJoin, configurationSign_append]
  simp only [configurationBoundaryPoint, seamJoin_apply, configurationBulkPoint, seamWeight,
    partitionWeight, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  ring

end QuantisationTheory.BVBFV
