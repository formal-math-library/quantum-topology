/-
The integral of a form on configurations over the last point.
-/
import Canon.Lemmas.Manifold.Integral.Partition
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.FibreIntegral
import Canon.Lemmas.QuantisationTheory.BVBFV.LogForms
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.OnePoint.Slot

/-!
# The integral over the last point

A form of degree `r + n` on configurations of `m + 1` points of a closed oriented `n`-manifold
gives at each configuration of the first `m` points a density on the manifold with values in
forms of degree `r`: the signed contraction with a frame of the last point, zero at the other
points.  Its integral is the fibre integral of the form along the first points.

## Main definitions

* `QuantisationTheory.BVBFV.appendLast`: vectors of the first points and of the last one.
* `QuantisationTheory.BVBFV.lastPointDensity`: the density.
* `QuantisationTheory.BVBFV.lastPointIntegral`: its integral.

## Main results

* `QuantisationTheory.BVBFV.abs_det_smul_lastPointDensity`: the density in a chart.
* `QuantisationTheory.BVBFV.fibreForm_eq_lastPointIntegral`: the two integrals agree.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Function Manifold
open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV
open _root_.BVBFV (HomForm wedgeForm wedgeForm_apply ConfigurationVector configurationFrame
  configurationBulkPoint configurationBoundaryPoint wedgeValue_congr_cast
  wedgeValue_singleton_apply)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n m r : ℕ}

/-- The vectors of the first points and of the last one. -/
def appendLast (m : ℕ) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    (Fin m → X) × X →L[ℝ] Fin (m + 1) → X :=
  ContinuousLinearMap.pi (Fin.lastCases (motive := fun _ => (Fin m → X) × X →L[ℝ] X)
    (ContinuousLinearMap.snd ℝ _ _)
    fun i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _))

theorem appendLast_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : (Fin m → X) × X) : appendLast m X p = Fin.snoc p.1 p.2 := by
  funext i
  induction i using Fin.lastCases <;> simp [appendLast]

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] (oN : Manifold.Orientation (𝓡 n) N)

open Classical in
/-- The density on the manifold of a form contracted with the frame of the last point. -/
def lastPointDensity
    (γ : (Fin (m + 1) → N) → (Fin (m + 1) → EuclideanSpace ℝ (Fin n)) [⋀^Fin (r + n)]→L[ℝ] ℝ)
    (y : Fin m → N) (x : N) : (Fin m → EuclideanSpace ℝ (Fin n)) [⋀^Fin r]→L[ℝ] ℝ :=
  if x ∈ range y then 0
  else Manifold.frameSign (oN.toFun x)
      (fun a => EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) (1 : ℝ)) •
    lastSlot ((γ (Fin.snoc y x)).compContinuousLinearMap
      (appendLast m (EuclideanSpace ℝ (Fin n))))

/-- The sign of the coordinate frame of the chart at `c`. -/
def chartSign (c x : N) : ℝ :=
  Manifold.frameSign (oN.toFun x) fun a => tangentCoordChange (𝓡 n) c x x
    (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) (1 : ℝ))

/-- The sign of a chart frame is locally constant. -/
theorem continuousOn_chartSign (c : N) :
    ContinuousOn (chartSign oN c) (extChartAt (𝓡 n) c).source := by
  refine (_root_.BVBFV.continuousOn_frameSign_tangentCoordChange (𝓡 n) oN c
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
      (finCongr finrank_euclideanSpace_fin.symm))).congr fun x _ => ?_
  refine congrArg (Manifold.frameSign _) (funext fun a => ?_)
  simp

/-- **The density in a chart.** After a change of chart followed by `L` its Jacobian times the
density is the contraction of the form with the image of the frame, up to signs. -/
theorem abs_det_smul_lastPointDensity
    (γ : (Fin (m + 1) → N) → (Fin (m + 1) → EuclideanSpace ℝ (Fin n)) [⋀^Fin (r + n)]→L[ℝ] ℝ)
    {y : Fin m → N} {c x : N} (hx : x ∈ (extChartAt (𝓡 n) c).source) (hy : x ∉ range y)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    |((show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
        tangentCoordChange (𝓡 n) c x x).comp L).det| • lastPointDensity oN γ y x =
      ((SignType.sign L.det : ℝ) * chartSign oN c x) •
        lastSlot (((γ (Fin.snoc y x)).compContinuousLinearMap
          (appendLast m (EuclideanSpace ℝ (Fin n)))).compContinuousLinearMap
            ((ContinuousLinearMap.id ℝ _).prodMap
              ((show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
                tangentCoordChange (𝓡 n) c x x).comp L))) := by
  set T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    tangentCoordChange (𝓡 n) c x x
  have hT : LinearMap.det (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ≠ 0 :=
    Manifold.det_tangentCoordChange_ne_zero (𝓡 n) hx
  set b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)
  have : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  have hsign : chartSign oN c x = (SignType.sign T.det : ℝ) * Manifold.frameSign (oN.toFun x)
      (fun a => EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) (1 : ℝ)) := by
    have h := Manifold.frameSign_comp_basis (V := TangentSpace (𝓡 n) x) (oN.toFun x)
      (show Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace (𝓡 n) x) from b)
      (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) hT
    have hb : ∀ a, b a = EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) (1 : ℝ) :=
      fun a => by simp [b]
    refine Eq.trans ?_ (h.trans (congrArg₂ (· * ·) rfl ?_))
    · exact congrArg (Manifold.frameSign _) (funext fun a => congrArg _ (hb a).symm)
    · exact congrArg (Manifold.frameSign _) (funext fun a => hb a)
  have hcomp : (T.comp L).det = T.det * L.det := LinearMap.det_comp _ _
  rw [lastPointDensity, if_neg hy, lastSlot_prodMap, hsign, hcomp, smul_smul, smul_smul, abs_mul]
  congr 1
  set σ := Manifold.frameSign (oN.toFun x)
    (fun a => EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) (1 : ℝ))
  linear_combination (-(|L.det| * σ)) * sign_mul_self T.det -
    (SignType.sign T.det : ℝ) * T.det * σ * sign_mul_self L.det

variable [T2Space N] [CompactSpace N]

/-- The integral of the density over the manifold. -/
def lastPointIntegral
    (γ : (Fin (m + 1) → N) → (Fin (m + 1) → EuclideanSpace ℝ (Fin n)) [⋀^Fin (r + n)]→L[ℝ] ℝ)
    (y : Fin m → N) : (Fin m → EuclideanSpace ℝ (Fin n)) [⋀^Fin r]→L[ℝ] ℝ :=
  ∑ᶠ c, chartIntegral (𝓡 n) volume (lastPointDensity oN γ y) c
    ((Manifold.chartPartition (𝓡 n) N).1 c)

/-- The list of the form alone, as forms on configurations. -/
def lastPointList
    (γ : (Fin (m + 1) → N) → (Fin (m + 1) → EuclideanSpace ℝ (Fin n)) [⋀^Fin (r + n)]→L[ℝ] ℝ) :
    (Fin 0 → Empty) → (Fin (m + 1) → N) → List (HomForm (ConfigurationVector n 0 (m + 1))) :=
  fun _ y => [⟨r + n, (γ y).compContinuousLinearMap (ContinuousLinearMap.snd ℝ _ _)⟩]

omit [T2Space N] [CompactSpace N] in
/-- The weighted contraction with one boundary point, in its chart. -/
theorem fibreValue_lastPointList
    (γ : (Fin (m + 1) → N) → (Fin (m + 1) → EuclideanSpace ℝ (Fin n)) [⋀^Fin (r + n)]→L[ℝ] ℝ)
    [T2Space N] [CompactSpace N] (y : Fin m → N) (c : N) (u : ConfigurationVector n 0 1)
    (hu : u.2 0 ∈ (extChartAt (𝓡 n) c).target)
    (hy : (extChartAt (𝓡 n) c).symm (u.2 0) ∉ range y) :
    fibreValue (k := m) (m := 1) (emptyOrientation n) oN (lastPointList γ) r Fin.elim0
        (fun _ => c) y u =
      ((Manifold.chartPartition (𝓡 n) N).1 c ((extChartAt (𝓡 n) c).symm (u.2 0)) *
        chartJac (𝓡 n) c ((extChartAt (𝓡 n) c).symm (u.2 0))) •
          lastPointDensity oN γ y ((extChartAt (𝓡 n) c).symm (u.2 0)) := by
  set x := (extChartAt (𝓡 n) c).symm (u.2 0) with hxdef
  have hx : x ∈ (extChartAt (𝓡 n) c).source := (extChartAt (𝓡 n) c).map_target hu
  set T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    tangentCoordChange (𝓡 n) c x x
  have hy' : Fin.append y (configurationBoundaryPoint (fun _ : Fin 1 => c) u) = Fin.snoc y x :=
    Fin.append_right_eq_snoc y _
  have hden := abs_det_smul_lastPointDensity oN γ hx hy (ContinuousLinearMap.id ℝ _)
  have hid : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).det = 1 := LinearMap.det_id
  rw [ContinuousLinearMap.comp_id, hid, sign_one, SignType.coe_one, one_mul] at hden
  rw [fibreValue, hy']
  conv_rhs => rw [mul_smul, show chartJac (𝓡 n) c x • lastPointDensity oN γ y x = _ from hden]
  have hslot : secondSlot (wedgeForm (r + (0 * (n + 1) + 1 * n))
      ((lastPointList γ (configurationBulkPoint (Fin.elim0 : Fin 0 → Empty) u) (Fin.snoc y x)).map
        (·.comp seamJoin))) (configurationFrame (Fin.elim0 : Fin 0 → Empty)
          (configurationBulkPoint Fin.elim0 u)
          (fun _ => c) (configurationBoundaryPoint (fun _ => c) u)) =
      lastSlot (((γ (Fin.snoc y x)).compContinuousLinearMap
        (appendLast m (EuclideanSpace ℝ (Fin n)))).compContinuousLinearMap
          ((ContinuousLinearMap.id ℝ _).prodMap T)) := by
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [secondSlot_apply, wedgeForm_apply, lastPointList, List.map_singleton,
      wedgeValue_congr_cast _ (show r + n = r + (0 * (n + 1) + 1 * n) by omega)]
    refine (wedgeValue_singleton_apply _ _).trans ?_
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, lastSlot_apply]
    refine congrArg (γ (Fin.snoc y x)) (funext fun a => ?_)
    simp only [comp_apply, ContinuousLinearMap.coe_snd', seamJoin_snd, appendLast_apply]
    induction a using Fin.addCases with
    | left i =>
      rw [show Fin.cast _ (Fin.castAdd n i) = Fin.castAdd (0 * (n + 1) + 1 * n) i from Fin.ext rfl]
      simp only [pairFrame, Fin.append_left, Fin.append_right_eq_snoc]
      exact congrArg (fun t => (Fin.snoc (v i) t : Fin (m + 1) → EuclideanSpace ℝ (Fin n)))
        (map_zero T).symm
    | right i =>
      rw [show Fin.cast (show r + n = r + (0 * (n + 1) + 1 * n) by omega) (Fin.natAdd r i) =
        Fin.natAdd r (Fin.cast (by omega) i) from Fin.ext rfl]
      simp only [pairFrame, Fin.append_right, lastFrame, configurationFrame]
      rw [show _root_.BVBFV.coordinateIndex n 0 1 (Fin.cast (by omega) i) = Sum.inr (0, i) from
        (Equiv.eq_symm_apply _).1 (Fin.ext (by simp [_root_.BVBFV.coordinateIndex]))]
      simp only [Fin.append_right_eq_snoc, Pi.single_eq_same]
      rfl
  rw [hslot, smul_smul]
  congr 1
  simp only [_root_.BVBFV.partitionWeight, _root_.BVBFV.configurationSign, Finset.univ_eq_empty,
    Finset.prod_empty, one_mul, Fin.prod_univ_one]
  rfl

/-- **The fibre integral along the first points is the integral over the last point.** -/
theorem fibreForm_eq_lastPointIntegral
    (γ : (Fin (m + 1) → N) → (Fin (m + 1) → EuclideanSpace ℝ (Fin n)) [⋀^Fin (r + n)]→L[ℝ] ℝ)
    {y : Fin m → N} (hy : Injective y) :
    fibreForm (k := m) (m := 1) (emptyOrientation n) oN (lastPointList γ) r y =
      lastPointIntegral oN γ y := by
  classical
  let e : N ≃ (Fin 0 → Empty) × (Fin 1 → N) :=
    ⟨fun c => (Fin.elim0, fun _ => c), fun p => p.2 0, fun _ => rfl,
      fun p => Prod.ext (funext fun v => v.elim0) (funext fun i => by rw [Subsingleton.elim i 0])⟩
  rw [fibreForm, ← finsum_comp_equiv e]
  refine finsum_congr fun c => ?_
  set S : Set (EuclideanSpace ℝ (Fin n)) :=
    {z | z ∈ (extChartAt (𝓡 n) c).target ∧ (extChartAt (𝓡 n) c).symm z ∉ range y}
  have hmem : ∀ u : ConfigurationVector n 0 1,
      u ∈ fibreTarget (e c).1 (e c).2 y ↔ u.2 0 ∈ S := by
    intro u
    simp only [fibreTarget, _root_.BVBFV.configurationTarget, S, e, mem_ofPred_eq,
      Equiv.coe_fn_mk, Fin.append_right_eq_snoc, Fin.snoc_injective_iff,
      configurationBoundaryPoint]
    exact ⟨fun h => ⟨h.1.2.1 0, h.2.2⟩, fun h => ⟨⟨fun v => v.elim0,
      fun v => by rw [Subsingleton.elim v 0]; exact h.1, injective_of_subsingleton _,
      injective_of_subsingleton _⟩, hy, h.2⟩⟩
  have hmp : MeasurePreserving (fun u : ConfigurationVector n 0 1 => u.2 0) volume volume := by
    have h1 := volume_preserving_funUnique (Fin 1) (EuclideanSpace ℝ (Fin n))
    have h2 : MeasurePreserving (Prod.snd : ConfigurationVector n 0 1 → _) volume volume := by
      have : IsProbabilityMeasure (volume : Measure (Fin 0 → EuclideanSpace ℝ (Fin (n + 1)))) :=
        ⟨by simp [volume_pi]⟩
      exact measurePreserving_snd
    exact h1.comp h2
  have hemb : MeasurableEmbedding (fun u : ConfigurationVector n 0 1 => u.2 0) := by
    let T : ConfigurationVector n 0 1 ≃ᵐ EuclideanSpace ℝ (Fin n) :=
      { toFun := fun u => u.2 0
        invFun := fun z => (0, fun _ => z)
        left_inv := fun u => Prod.ext (funext fun v => v.elim0)
          (funext fun i => by rw [Subsingleton.elim i 0])
        right_inv := fun _ => rfl
        measurable_toFun := by
          exact ((continuous_apply 0).comp continuous_snd).measurable
        measurable_invFun := by
          exact (continuous_const.prodMk (continuous_pi fun _ => continuous_id)).measurable }
    exact T.measurableEmbedding
  have hS : MeasurableSet S := by
    have h : IsOpen ((extChartAt (𝓡 n) c).target ∩ (extChartAt (𝓡 n) c).symm ⁻¹' (range y)ᶜ) :=
      (continuousOn_extChartAt_symm c).isOpen_inter_preimage (isOpen_extChartAt_target c)
        (finite_range y).isClosed.isOpen_compl
    exact h.measurableSet
  rw [show fibreTarget (e c).1 (e c).2 y = (fun u : ConfigurationVector n 0 1 => u.2 0) ⁻¹' S from
    Set.ext hmem]
  simp only [e, Equiv.coe_fn_mk]
  rw [setIntegral_congr_fun (hmp.measurable hS) fun u hu =>
      fibreValue_lastPointList oN γ y c u hu.1 hu.2,
    hmp.setIntegral_preimage_emb hemb (fun z =>
      ((Manifold.chartPartition (𝓡 n) N).1 c ((extChartAt (𝓡 n) c).symm z) *
        chartJac (𝓡 n) c ((extChartAt (𝓡 n) c).symm z)) •
          lastPointDensity oN γ y ((extChartAt (𝓡 n) c).symm z)) S, chartIntegral]
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (measurableSet_extChartAt_target (𝓡 n) c) (fun z hz => hz.1) fun z hz => ?_).symm
  rw [lastPointDensity, if_pos (not_not.1 fun h => hz.2 ⟨hz.1, h⟩), smul_zero]

end QuantisationTheory.BVBFV

end
