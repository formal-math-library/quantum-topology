/-
Configurations split into the points on the seam and the other points.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.Contraction
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SeamKernelNull
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationChange

/-!
# Configurations split at the first boundary points

The coordinates of `K` bulk points and `k + m` boundary points are those of the first `k` boundary
points and those of the others.  The splitting preserves Lebesgue measure, respects the products of
charts, and changes the frame of coordinates by a constant.

## Main definitions

* `QuantisationTheory.BVBFV.seamJoin`: the coordinates from the two parts.

## Main results

* `QuantisationTheory.BVBFV.measurePreserving_seamJoin`
* `QuantisationTheory.BVBFV.exists_frame_seamJoin`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Function
open scoped Manifold ContDiff
open _root_.BVBFV (PowerVector ConfigurationVector seamBasis configurationBasis configurationFrame
  configurationSign chartTangent configurationBulkPoint configurationBoundaryPoint)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n k K m : ℕ}

/-- The coordinates of the first boundary points and of the other points, put together. -/
def seamJoin : PowerVector n k × ConfigurationVector n K m →L[ℝ] ConfigurationVector n K (k + m) :=
  ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).prod
    (ContinuousLinearMap.pi (Fin.addCases
      (fun r => (ContinuousLinearMap.proj r).comp (ContinuousLinearMap.fst ℝ _ _))
      fun b => (ContinuousLinearMap.proj b).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))

/-- The boundary points are those of both parts in their order. -/
theorem seamJoin_snd (z : PowerVector n k × ConfigurationVector n K m) :
    (seamJoin z).2 = Fin.append z.1 z.2.2 := by
  funext b
  induction b using Fin.addCases <;> simp [seamJoin]

/-- The joined coordinates. -/
theorem seamJoin_apply (v : PowerVector n k) (u : ConfigurationVector n K m) :
    seamJoin (v, u) = (u.1, Fin.append v u.2) :=
  Prod.ext rfl (seamJoin_snd (v, u))

variable (n k K m) in
/-- Putting the coordinates together, as a linear equivalence. -/
def seamJoinEquiv :
    (PowerVector n k × ConfigurationVector n K m) ≃ₗ[ℝ] ConfigurationVector n K (k + m) where
  toLinearMap := (seamJoin (n := n) (k := k) (K := K) (m := m)).toLinearMap
  invFun u := (fun r => u.2 (Fin.castAdd m r), (u.1, fun b => u.2 (Fin.natAdd k b)))
  left_inv z := by
    refine Prod.ext (funext fun r => ?_) (Prod.ext rfl (funext fun b => ?_))
    · show (seamJoin z).2 _ = _
      rw [seamJoin_snd, Fin.append_left]
    · show (seamJoin z).2 _ = _
      rw [seamJoin_snd, Fin.append_right]
  right_inv u := by
    refine Prod.ext rfl ?_
    show (seamJoin _).2 = _
    rw [seamJoin_snd]
    funext b
    induction b using Fin.addCases <;> simp

/-- **The splitting preserves Lebesgue measure.** -/
theorem measurePreserving_seamJoin :
    MeasurePreserving (seamJoin (n := n) (k := k) (K := K) (m := m))
      (volume.prod volume) volume := by
  set E := EuclideanSpace ℝ (Fin n)
  have hσ : ∀ p q : ℕ, SigmaFinite (volume : Measure (Fin p → EuclideanSpace ℝ (Fin q))) :=
    fun p q => by rw [volume_pi]; infer_instance
  have := hσ K (n + 1)
  have := hσ k n
  have := hσ m n
  have hpi : MeasurePreserving (fun z : (Fin k → E) × (Fin m → E) => Fin.append z.1 z.2)
      (volume.prod volume) volume := by
    have h := (volume_measurePreserving_piCongrLeft (fun _ : Fin (k + m) => E)
      finSumFinEquiv).comp (volume_measurePreserving_sumPiEquivProdPi_symm fun _ : Fin k ⊕ Fin m => E)
    refine (congrArg (fun f => MeasurePreserving f _ _) (funext fun z => funext fun b => ?_)).mp h
    induction b using Fin.addCases with
    | left r =>
      rw [← finSumFinEquiv_apply_left, Function.comp_apply, MeasurableEquiv.piCongrLeft_apply_apply,
        finSumFinEquiv_apply_left, Fin.append_left]
      rfl
    | right r =>
      rw [← finSumFinEquiv_apply_right, Function.comp_apply, MeasurableEquiv.piCongrLeft_apply_apply,
        finSumFinEquiv_apply_right, Fin.append_right]
      rfl
  have hswap : MeasurePreserving
      (fun z : PowerVector n k × ConfigurationVector n K m => (z.2.1, (z.1, z.2.2)))
      (volume.prod volume) (volume.prod (volume.prod volume)) := by
    have h1 := Measure.measurePreserving_swap
      (μ := (volume : Measure (PowerVector n k)))
      (ν := (volume : Measure (ConfigurationVector n K m)))
    have h2 := measurePreserving_prodAssoc
      (volume : Measure (Fin K → EuclideanSpace ℝ (Fin (n + 1)))) (volume : Measure (Fin m → E))
      (volume : Measure (PowerVector n k))
    have h3 := (MeasurePreserving.id (volume : Measure (Fin K → EuclideanSpace ℝ (Fin (n + 1))))).prod
      (Measure.measurePreserving_swap (μ := (volume : Measure (Fin m → E)))
        (ν := (volume : Measure (PowerVector n k))))
    exact (h3.comp h2).comp h1
  have h := ((MeasurePreserving.id
    (volume : Measure (Fin K → EuclideanSpace ℝ (Fin (n + 1))))).prod hpi).comp hswap
  refine (congrArg (fun f => MeasurePreserving f _ _) (funext fun z => ?_)).mp h
  exact (seamJoin_apply z.1 z.2).symm

/-- The splitting is a measurable embedding. -/
theorem measurableEmbedding_seamJoin :
    MeasurableEmbedding (seamJoin (n := n) (k := k) (K := K) (m := m)) :=
  ((seamJoinEquiv n k K m).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding :)

variable (n k K m) in
/-- The number of coordinates of the parts adds up. -/
theorem splitDimension :
    0 * (n + 1) + k * n + (K * (n + 1) + m * n) = K * (n + 1) + (k + m) * n := by
  ring

/-- **The frames differ by a constant**: a form of top degree on the standard vectors is a constant
multiple of its value on the standard vectors of the first points followed by those of the
others. -/
theorem exists_frame_seamJoin :
    ∃ d : ℝ, d ≠ 0 ∧ ∀ Ω : ConfigurationVector n K (k + m)
        [⋀^Fin (K * (n + 1) + (k + m) * n)]→ₗ[ℝ] ℝ,
      Ω (configurationBasis n K (k + m)) = d * Ω (⇑seamJoin ∘
        pairFrame (seamBasis n k) (configurationBasis n K m) ∘
          Fin.cast (splitDimension n k K m).symm) := by
  set b := (((seamBasis n k).prod (configurationBasis n K m)).reindex
    (finSumFinEquiv.trans (finCongr (splitDimension n k K m)))).map (seamJoinEquiv n k K m)
  have hb : ⇑b = ⇑seamJoin ∘ pairFrame (seamBasis n k) (configurationBasis n K m) ∘
      Fin.cast (splitDimension n k K m).symm := by
    funext a
    simp only [b, Basis.map_apply, Basis.reindex_apply, Function.comp_apply, Equiv.symm_trans_apply,
      finCongr_symm, finCongr_apply]
    refine congrArg seamJoin ?_
    generalize Fin.cast (splitDimension n k K m).symm a = i
    induction i using Fin.addCases <;> simp [pairFrame]
  refine ⟨b.det (configurationBasis n K (k + m)), (b.isUnit_det _).ne_zero, fun Ω => ?_⟩
  rw [← hb]
  conv_lhs => rw [AlternatingMap.eq_smul_basis_det b Ω]
  simp [mul_comm]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {c : Fin K → M} {e : Fin k → N} {e' : Fin m → N}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡 n) ∞ N] in
/-- The boundary points of joined coordinates. -/
theorem configurationBoundaryPoint_seamJoin (v : PowerVector n k)
    (u : ConfigurationVector n K m) :
    configurationBoundaryPoint (Fin.append e e') (seamJoin (v, u)) =
      Fin.append (fun r => (extChartAt (𝓡 n) (e r)).symm (v r))
        (configurationBoundaryPoint e' u) := by
  funext b
  simp only [configurationBoundaryPoint, seamJoin_apply]
  induction b using Fin.addCases <;> simp [configurationBoundaryPoint]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡 n) ∞ N] in
/-- The bulk points of joined coordinates. -/
theorem configurationBulkPoint_seamJoin (v : PowerVector n k) (u : ConfigurationVector n K m) :
    configurationBulkPoint c (seamJoin (v, u)) = configurationBulkPoint c u :=
  rfl

/-- The differential of the product of charts respects the splitting. -/
theorem chartTangent_seamJoin (v : PowerVector n k) (u : ConfigurationVector n K m)
    (z : PowerVector n k × ConfigurationVector n K m) :
    chartTangent c (Fin.append e e') (seamJoin (v, u)) (seamJoin z) =
      seamJoin (_root_.BVBFV.powerTangent e v z.1, chartTangent c e' u z.2) := by
  refine Prod.ext rfl (funext fun b => ?_)
  rw [seamJoin_snd]
  simp only [chartTangent, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply,
    seamJoin_snd, configurationBoundaryPoint]
  induction b using Fin.addCases with
  | left r => simp only [Fin.append_left]; rfl
  | right r => simp only [Fin.append_right]; rfl

/-- The sign of the frames respects the splitting. -/
theorem configurationSign_append (oM : Manifold.Orientation (𝓡∂ (n + 1)) M)
    (oN : Manifold.Orientation (𝓡 n) N) (x : Fin K → M) (y : Fin k → N) (y' : Fin m → N) :
    configurationSign oM oN c x (Fin.append e e') (Fin.append y y') =
      (∏ r, Manifold.frameSign (oN.toFun (y r)) fun a =>
        tangentCoordChange (𝓡 n) (e r) (y r) (y r)
          (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1)) *
        configurationSign oM oN c x e' y' := by
  have key : ∀ (q : ℕ) (a b : Fin q → N) (e₀ : Fin q → N), a = b →
      (∏ r, Manifold.frameSign (oN.toFun (a r)) fun i => tangentCoordChange (𝓡 n) (e₀ r) (a r) (a r)
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1)) =
      ∏ r, Manifold.frameSign (oN.toFun (b r)) fun i => tangentCoordChange (𝓡 n) (e₀ r) (b r) (b r)
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1) := by
    rintro q a b e₀ rfl
    rfl
  simp only [configurationSign, Fin.prod_univ_add]
  rw [key k (fun r => Fin.append y y' (Fin.castAdd m r)) y _ (funext fun r => Fin.append_left ..),
    key m (fun r => Fin.append y y' (Fin.natAdd k r)) y' _ (funext fun r => Fin.append_right ..)]
  simp only [Fin.append_left, Fin.append_right]
  ring

end QuantisationTheory.BVBFV
