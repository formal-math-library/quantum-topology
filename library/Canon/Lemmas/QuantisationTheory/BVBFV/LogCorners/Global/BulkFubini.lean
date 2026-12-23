/-
The integral over configurations as an iterated integral over the bulk points.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Global.BulkCharts
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Global.PointFibre
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.FibreIntegral

/-!
# Fubini's theorem in the bulk points

The fibre integral of a product over configurations, all boundary points of which are seam points,
is almost everywhere the product with the bulk points integrated out one by one, if the densities
met on the way are integrable at distinct interior points.

## Main definitions

* `QuantisationTheory.BVBFV.bulkContraction`: a form filled with frames at all bulk points.
* `QuantisationTheory.BVBFV.bulkValue`: the weighted coefficient in a product of charts.
* `QuantisationTheory.BVBFV.HasIntegrableSlices`: the integrability of the densities.

## Main results

* `QuantisationTheory.BVBFV.sum_setIntegral_bulkValue`
* `QuantisationTheory.BVBFV.configurationIntegral_frontIntegrand_bulkFibre`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Function Filter
open _root_.BVBFV (PolarisedManifold HomForm wedgeValue wedgeForm PowerVector ConfigurationVector
  configurationIntegral IsConfigurationIntegrable configurationIntegrand configurationTarget
  configurationBulkPoint configurationBoundaryPoint configurationFrame configurationSign
  partitionWeight powerTangent frameContraction coordinateIndex)
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n K m D : ℕ} {Q : PolarisedManifold n}

variable (n m D) in
/-- A form on configurations filled with frames at all bulk points. -/
def bulkContraction : ∀ K, (Fin K → Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) →
    (ConfigurationVector n K m [⋀^Fin (bulkDegree n D K)]→L[ℝ] ℝ) →L[ℝ]
      PowerVector n m [⋀^Fin D]→L[ℝ] ℝ
  | 0, _ => ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.inr ℝ _ _)
  | K + 1, f => (bulkContraction K (f ∘ Fin.castSucc)).comp
      ((ContinuousAlternatingMap.compContinuousLinearMapCLM (oldPointsVelocity n K m)).comp
        (frameContraction (newPointVelocity n K m ∘ f (Fin.last K))))

/-- The vectors of frames at the bulk points, numbered point by point. -/
def bulkFrame (f : Fin K → Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) (j : Fin (K * (n + 1))) :
    ConfigurationVector n K m :=
  (Pi.single (finProdFinEquiv.symm j).1 (f (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2),
    0)

/-- Vectors of the boundary points followed by frames at the bulk points. -/
def bulkArgs (f : Fin K → Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)))
    (v : Fin D → PowerVector n m) (i : Fin (bulkDegree n D K)) : ConfigurationVector n K m :=
  if h : i.val < D then (0, v ⟨i.val, h⟩) else bulkFrame f ⟨i.val - D, by
    have := i.isLt
    have := bulkDegree_eq (n := n) D K
    omega⟩

/-- **The value of the filled form.** -/
theorem bulkContraction_apply : ∀ (K : ℕ) (f : Fin K → Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)))
    (a : ConfigurationVector n K m [⋀^Fin (bulkDegree n D K)]→L[ℝ] ℝ)
    (v : Fin D → PowerVector n m), bulkContraction n m D K f a v = a (bulkArgs f v)
  | 0, f, a, v => by
      refine congrArg a (funext fun i => ?_)
      have h : i.val < D := i.isLt
      rw [bulkArgs, dif_pos h]
      rfl
  | K + 1, f, a, v => by
      rw [bulkContraction, ContinuousLinearMap.comp_apply, bulkContraction_apply K]
      show a (Fin.append (fun i => oldPointsVelocity n K m (bulkArgs (f ∘ Fin.castSucc) v i))
        (newPointVelocity n K m ∘ f (Fin.last K))) = _
      refine congrArg a (funext fun i => ?_)
      have hdeg : bulkDegree n D K = D + K * (n + 1) := bulkDegree_eq D K
      rcases Nat.lt_or_ge i.val (bulkDegree n D K) with hi | hi
      · rw [show i = Fin.castAdd (n + 1) ⟨i.val, hi⟩ from Fin.ext rfl, Fin.append_left]
        by_cases h : i.val < D
        · simp only [bulkArgs, Fin.val_castAdd, dif_pos h]
          refine Prod.ext (funext fun w => ?_) rfl
          refine Fin.lastCases ?_ (fun w => ?_) w <;> simp [oldPointsVelocity]
        · simp only [bulkArgs, Fin.val_castAdd, dif_neg h]
          have hlt : i.val - D < K * (n + 1) := by omega
          set p := (finProdFinEquiv.symm (⟨i.val - D, hlt⟩ : Fin (K * (n + 1)))) with hp
          have hlt' : i.val - D < (K + 1) * (n + 1) := by rw [Nat.succ_mul]; omega
          have hq : finProdFinEquiv.symm (⟨i.val - D, hlt'⟩ : Fin ((K + 1) * (n + 1))) =
              (p.1.castSucc, p.2) :=
            Prod.ext (Fin.ext (by simp [hp])) (Fin.ext (by simp [hp]))
          simp only [bulkFrame, ← hp, hq]
          refine Prod.ext (funext fun w => ?_) (by simp [oldPointsVelocity])
          refine Fin.lastCases ?_ (fun w => ?_) w
          · simp [oldPointsVelocity]
          · simp [oldPointsVelocity, Pi.single_apply]
      · have hb : i.val - bulkDegree n D K < n + 1 := by
          have : i.val < bulkDegree n D K + (n + 1) := i.isLt
          omega
        obtain ⟨b, rfl⟩ : ∃ b, i = Fin.natAdd (bulkDegree n D K) b :=
          ⟨⟨_, hb⟩, Fin.ext (by simp; omega)⟩
        have h : ¬(Fin.natAdd (bulkDegree n D K) b).val < D := by simp; omega
        have hlt : K * (n + 1) + b.val < (K + 1) * (n + 1) := by
          rw [Nat.succ_mul]; omega
        have hv : (⟨(Fin.natAdd (bulkDegree n D K) b).val - D, by simp; rw [Nat.succ_mul]; omega⟩ :
            Fin ((K + 1) * (n + 1))) = ⟨K * (n + 1) + b.val, hlt⟩ := Fin.ext (by simp; omega)
        have hq : finProdFinEquiv.symm (⟨K * (n + 1) + b.val, hlt⟩ : Fin ((K + 1) * (n + 1))) =
            (Fin.last K, b) := by
          rw [Equiv.symm_apply_eq]
          exact Fin.ext (by simp [finProdFinEquiv]; ring)
        rw [Fin.append_right]
        simp only [bulkArgs, dif_neg h, bulkFrame, hv, hq]
        exact Prod.ext rfl rfl

/-- The weight and sign of a chart at a point. -/
def pointWeight (l p : Q.M) : ℝ :=
  (Manifold.chartPartition (𝓡∂ (n + 1)) Q.M).1 l p *
    Manifold.frameSign (Q.orientation.toFun p) fun a =>
      tangentCoordChange (𝓡∂ (n + 1)) l p p (standardFrame n a)

/-- The weight and sign of a product of charts at bulk points. -/
def bulkWeight (c : Fin K → Q.M) (u : Fin K → EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ∏ v, pointWeight (c v) (bulkChartPoints c u v)

/-- The coordinate frames of a product of charts at bulk points. -/
def chartFrames (c : Fin K → Q.M) (u : Fin K → EuclideanSpace ℝ (Fin (n + 1))) (v : Fin K)
    (a : Fin (n + 1)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  tangentCoordChange (𝓡∂ (n + 1)) (c v) (bulkChartPoints c u v) (bulkChartPoints c u v)
    (EuclideanSpace.single a 1)

/-- The weighted coefficient in the bulk points of a form on configurations. -/
def bulkValue (γ : (Fin K → Q.M) → (Fin m → Q.N) →
      ConfigurationVector n K m [⋀^Fin (bulkDegree n D K)]→L[ℝ] ℝ)
    (c : Fin K → Q.M) (y : Fin m → Q.N) (u : Fin K → EuclideanSpace ℝ (Fin (n + 1))) :
    PowerVector n m [⋀^Fin D]→L[ℝ] ℝ :=
  bulkWeight c u • bulkContraction n m D K (chartFrames c u) (γ (bulkChartPoints c u) y)

variable (γ : (Fin (K + 1) → Q.M) → (Fin m → Q.N) →
  ConfigurationVector n (K + 1) m [⋀^Fin (bulkDegree n D (K + 1))]→L[ℝ] ℝ)

/-- **The coefficient split at the last bulk point.** -/
theorem bulkValue_snoc (c : Fin K → Q.M) (l : Q.M) (y : Fin m → Q.N)
    (u : Fin K → EuclideanSpace ℝ (Fin (n + 1))) {w : EuclideanSpace ℝ (Fin (n + 1))}
    (hw : w ∈ (extChartAt (𝓡∂ (n + 1)) l).target) :
    bulkValue γ (Fin.snoc c l) y (Fin.snoc u w) =
      bulkWeight c u • bulkContraction n m D K (chartFrames c u)
        (((Manifold.chartPartition (𝓡∂ (n + 1)) Q.M).1 l ((extChartAt (𝓡∂ (n + 1)) l).symm w) *
          Manifold.chartJac (𝓡∂ (n + 1)) l ((extChartAt (𝓡∂ (n + 1)) l).symm w)) •
          pointDensity γ (bulkChartPoints c u) y ((extChartAt (𝓡∂ (n + 1)) l).symm w)) := by
  set p := (extChartAt (𝓡∂ (n + 1)) l).symm w
  have hpts := bulkChartPoints_snoc c l u w
  have hT : LinearMap.det (tangentCoordChange (𝓡∂ (n + 1)) l p p).toLinearMap ≠ 0 :=
    Manifold.det_tangentCoordChange_ne_zero' (𝓡∂ (n + 1))
      ((extChartAt (𝓡∂ (n + 1)) l).map_target hw) (mem_extChartAt_source p)
  have hd : ∀ g, bulkContraction n m D K g
      ((Manifold.chartJac (𝓡∂ (n + 1)) l p) • pointDensity γ (bulkChartPoints c u) y p) =
      Manifold.frameSign (Q.orientation.toFun p)
          (fun a => tangentCoordChange (𝓡∂ (n + 1)) l p p (standardFrame n a)) •
        bulkContraction n m D K g (pointContraction γ (bulkChartPoints c u) y p
          fun a => tangentCoordChange (𝓡∂ (n + 1)) l p p (EuclideanSpace.single a 1)) := fun g => by
    have h := frameSign_smul_pointContraction γ (bulkChartPoints c u) y p
      (tangentCoordChange (𝓡∂ (n + 1)) l p p).toLinearMap hT
    exact (congrArg (bulkContraction n m D K g) h.symm).trans (map_smul _ _ _)
  have hfr : chartFrames (Fin.snoc c l) (Fin.snoc u w) ∘ Fin.castSucc = chartFrames c u :=
    funext fun v => funext fun a => by simp [chartFrames, bulkChartPoints]
  have hlast : chartFrames (Fin.snoc c l) (Fin.snoc u w) (Fin.last K) =
      fun a => tangentCoordChange (𝓡∂ (n + 1)) l p p (EuclideanSpace.single a 1) :=
    funext fun a => by simp [chartFrames, bulkChartPoints, p]
  have hwt : bulkWeight (Fin.snoc c l) (Fin.snoc u w) = bulkWeight c u * pointWeight l p := by
    rw [bulkWeight, Fin.prod_univ_castSucc, bulkWeight, hpts]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, p]
  rw [bulkValue, hwt, bulkContraction, hfr, hlast, hpts, pointWeight]
  simp only [mul_smul, map_smul, hd]
  rfl

/-- The densities in the last bulk point are integrable at distinct interior points, also those
met on integrating the bulk points out. -/
def HasIntegrableSlices : ∀ K, ((Fin K → Q.M) → (Fin m → Q.N) →
    ConfigurationVector n K m [⋀^Fin (bulkDegree n D K)]→L[ℝ] ℝ) → (Fin m → Q.N) → Prop
  | 0, _, _ => True
  | K + 1, γ, y => (∀ x : Fin K → Q.M, Injective x → (∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)) →
        ∀ l : Q.M, IntegrableOn (fun w =>
          ((Manifold.chartPartition (𝓡∂ (n + 1)) Q.M).1 l ((extChartAt (𝓡∂ (n + 1)) l).symm w) *
            Manifold.chartJac (𝓡∂ (n + 1)) l ((extChartAt (𝓡∂ (n + 1)) l).symm w)) •
            pointDensity γ x y ((extChartAt (𝓡∂ (n + 1)) l).symm w))
          (extChartAt (𝓡∂ (n + 1)) l).target) ∧
      HasIntegrableSlices K (pointFibre γ) y

/-- The integral over the split coordinates, and integrability. -/
theorem bulkValue_split (γ : (Fin (K + 1) → Q.M) → (Fin m → Q.N) →
      ConfigurationVector n (K + 1) m [⋀^Fin (bulkDegree n D (K + 1))]→L[ℝ] ℝ)
    {y : Fin m → Q.N} (hs : HasIntegrableSlices (K + 1) γ y) (c : Fin K → Q.M) (l : Q.M)
    (hint : IntegrableOn (bulkValue γ (Fin.snoc c l) y) (bulkTarget (Fin.snoc c l))) :
    IntegrableOn (fun u => bulkWeight c u • bulkContraction n m D K (chartFrames c u)
        (Manifold.chartIntegral (𝓡∂ (n + 1)) volume (pointDensity γ (bulkChartPoints c u) y) l
          ((Manifold.chartPartition (𝓡∂ (n + 1)) Q.M).1 l))) (bulkTarget c) ∧
      ∫ u in bulkTarget (Fin.snoc c l), bulkValue γ (Fin.snoc c l) y u =
        ∫ u in bulkTarget c, bulkWeight c u • bulkContraction n m D K (chartFrames c u)
          (Manifold.chartIntegral (𝓡∂ (n + 1)) volume (pointDensity γ (bulkChartPoints c u) y) l
            ((Manifold.chartPartition (𝓡∂ (n + 1)) Q.M).1 l)) := by
  have := sigmaFinite_volume_tuple K (n + 1)
  set T := (extChartAt (𝓡∂ (n + 1)) l).target
  have hT : MeasurableSet T := Manifold.measurableSet_extChartAt_target _ l
  set h : (Fin K → EuclideanSpace ℝ (Fin (n + 1))) × EuclideanSpace ℝ (Fin (n + 1)) →
      PowerVector n m [⋀^Fin D]→L[ℝ] ℝ :=
    fun z => bulkValue γ (Fin.snoc c l) y (bulkSnoc K n z)
  have hh : Integrable h ((volume.restrict (bulkTarget c)).prod (volume.restrict T)) := by
    rw [Measure.prod_restrict, ← preimage_bulkTarget_snoc c l]
    exact (measurePreserving_bulkSnoc.integrableOn_comp_preimage
      (bulkSnoc K n).measurableEmbedding).2 hint
  have hae : (fun u => ∫ w in T, h (u, w)) =ᵐ[volume.restrict (bulkTarget c)] fun u =>
      bulkWeight c u • bulkContraction n m D K (chartFrames c u)
        (Manifold.chartIntegral (𝓡∂ (n + 1)) volume (pointDensity γ (bulkChartPoints c u) y) l
          ((Manifold.chartPartition (𝓡∂ (n + 1)) Q.M).1 l)) := by
    filter_upwards [ae_restrict_of_ae (ae_injective_interior c),
      ae_restrict_mem (measurableSet_bulkTarget c)] with u hu humem
    have hint' := hs.1 _ (hu humem).1 (hu humem).2 l
    rw [setIntegral_congr_fun hT fun w hw => (congrArg (bulkValue γ (Fin.snoc c l) y)
      (bulkSnoc_apply (u, w))).trans (bulkValue_snoc γ c l y u hw), integral_smul]
    congr 1
    exact (bulkContraction n m D K (chartFrames c u)).integral_comp_comm hint'
  refine ⟨hh.integral_prod_left.congr hae, ?_⟩
  rw [← integral_congr_ae hae, ← integral_prod _ hh, Measure.prod_restrict,
    ← preimage_bulkTarget_snoc c l]
  exact (measurePreserving_bulkSnoc.setIntegral_preimage_emb
    (bulkSnoc K n).measurableEmbedding _ _).symm

/-- **Fubini's theorem in the bulk points.** -/
theorem sum_setIntegral_bulkValue {S : Finset Q.M}
    (hS : ∀ l ∉ S, ∀ p, (Manifold.chartPartition (𝓡∂ (n + 1)) Q.M).1 l p = 0)
    (y : Fin m → Q.N) : ∀ (K : ℕ) (γ : (Fin K → Q.M) → (Fin m → Q.N) →
      ConfigurationVector n K m [⋀^Fin (bulkDegree n D K)]→L[ℝ] ℝ),
    HasIntegrableSlices K γ y →
    (∀ c ∈ Fintype.piFinset (fun _ : Fin K => S), IntegrableOn (bulkValue γ c y) (bulkTarget c)) →
      ∑ c ∈ Fintype.piFinset (fun _ : Fin K => S), ∫ u in bulkTarget c, bulkValue γ c y u =
        bulkFibre K γ y
  | 0, γ, _, _ => by
      rw [Fintype.piFinset_of_isEmpty, Finset.univ_unique, Finset.sum_singleton]
      have hT : ∀ c : Fin 0 → Q.M, bulkTarget c = univ := fun c =>
        eq_univ_of_forall fun u v => v.elim0
      have hv : ∀ c u, bulkValue γ c y u = bulkFibre 0 γ y := fun c u => by
        have hx : bulkChartPoints c u = Fin.elim0 := funext fun v => v.elim0
        rw [bulkValue, hx, bulkWeight, Finset.univ_eq_empty, Finset.prod_empty, one_smul]
        rfl
      simp only [hT, hv, Measure.restrict_univ, integral_const]
      simp [volume_pi, Measure.real]
  | K + 1, γ, hs, hint => by
      classical
      have hmem : ∀ c ∈ Fintype.piFinset (fun _ : Fin K => S), ∀ l ∈ S,
          Fin.snoc c l ∈ Fintype.piFinset (fun _ : Fin (K + 1) => S) := fun c hc l hl => by
        rw [Fintype.mem_piFinset]
        intro v
        refine Fin.lastCases ?_ (fun v => ?_) v
        · simpa using hl
        · simpa using Fintype.mem_piFinset.1 hc v
      set g : (Fin K → Q.M) → Q.M → (Fin K → EuclideanSpace ℝ (Fin (n + 1))) →
          PowerVector n m [⋀^Fin D]→L[ℝ] ℝ := fun c l u =>
        bulkWeight c u • bulkContraction n m D K (chartFrames c u)
          (Manifold.chartIntegral (𝓡∂ (n + 1)) volume (pointDensity γ (bulkChartPoints c u) y) l
            ((Manifold.chartPartition (𝓡∂ (n + 1)) Q.M).1 l))
      have hg : ∀ c, bulkValue (pointFibre γ) c y = fun u => ∑ l ∈ S, g c l u := fun c => by
        funext u
        simp only [bulkValue, pointFibre]
        rw [finsum_eq_sum_of_support_subset _ (s := S) fun l hl => ?_,
          map_sum, Finset.smul_sum]
        by_contra h
        exact hl (by simp [Manifold.chartIntegral, hS l h])
      have hsplit : ∀ c ∈ Fintype.piFinset (fun _ : Fin K => S), ∀ l ∈ S, _ := fun c hc l hl =>
        bulkValue_split γ hs c l (hint _ (hmem c hc l hl))
      rw [bulkFibre, ← sum_setIntegral_bulkValue hS y K (pointFibre γ) hs.2 fun c hc => by
        rw [hg]
        exact integrable_finsetSum S fun l hl => (hsplit c hc l hl).1]
      calc ∑ c ∈ Fintype.piFinset (fun _ : Fin (K + 1) => S),
            ∫ u in bulkTarget c, bulkValue γ c y u
          = ∑ p ∈ Fintype.piFinset (fun _ : Fin K => S) ×ˢ S,
              ∫ u in bulkTarget (Fin.snoc p.1 p.2), bulkValue γ (Fin.snoc p.1 p.2) y u := by
            refine Finset.sum_nbij' (fun c => (Fin.init c, c (Fin.last K)))
              (fun p => Fin.snoc p.1 p.2) (fun c hc => ?_) (fun p hp => ?_)
              (fun c _ => Fin.snoc_init_self c) (fun p _ => by simp) fun c _ => by
                rw [Fin.snoc_init_self]
            · exact Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun v =>
                Fintype.mem_piFinset.1 hc v.castSucc, Fintype.mem_piFinset.1 hc (Fin.last K)⟩
            · exact hmem _ (Finset.mem_product.1 hp).1 _ (Finset.mem_product.1 hp).2
        _ = ∑ c ∈ Fintype.piFinset (fun _ : Fin K => S), ∫ u in bulkTarget c,
              bulkValue (pointFibre γ) c y u := by
            rw [Finset.sum_product]
            refine Finset.sum_congr rfl fun c hc => ?_
            rw [hg, integral_finsetSum S fun l hl => (hsplit c hc l hl).1]
            exact Finset.sum_congr rfl fun l hl => (hsplit c hc l hl).2

variable {R : (Fin K → Q.M) → (Fin (m + 0) → Q.N) →
  List (HomForm (ConfigurationVector n K (m + 0)))}

/-- **The contraction along no other boundary points is the filling of all bulk points.** -/
theorem fibreValue_eq_bulkValue (c : Fin K → Q.M) (e' : Fin 0 → Q.N) (y : Fin m → Q.N)
    (u : ConfigurationVector n K 0) :
    fibreValue Q.orientation Q.boundaryOrientation R D c e' y u =
      bulkValue (m := m) (fun x z => wedgeForm (bulkDegree n D K) (R x z)) c y u.1 := by
  have hy : Fin.append y (configurationBoundaryPoint e' u) = y := funext fun i => by
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; rfl
    | right i => exact i.elim0
  have hw : partitionWeight (n := n) (c, e') (configurationBulkPoint c u)
      (configurationBoundaryPoint e' u) *
      configurationSign Q.orientation Q.boundaryOrientation c (configurationBulkPoint c u) e'
        (configurationBoundaryPoint e' u) = bulkWeight c u.1 := by
    simp only [partitionWeight, configurationSign, bulkWeight, pointWeight, Finset.univ_eq_empty,
      Finset.prod_empty, mul_one, Finset.prod_mul_distrib, standardFrame_apply]
    rfl
  rw [fibreValue, hw, bulkValue, hy]
  refine congrArg (bulkWeight c u.1 • ·) (ContinuousAlternatingMap.ext fun v => ?_)
  rw [secondSlot_apply, bulkContraction_apply, _root_.BVBFV.wedgeForm_apply,
    _root_.BVBFV.wedgeForm_apply, _root_.BVBFV.wedgeValue_map_comp]
  have hN : bulkDegree n D K = D + (K * (n + 1) + 0 * n) := by rw [bulkDegree_eq]; omega
  refine (_root_.BVBFV.wedgeValue_congr_cast _ hN _).trans ?_
  refine congrArg (wedgeValue _) (funext fun i => ?_)
  simp only [Function.comp_apply]
  by_cases h : i.val < D
  · have e1 : Fin.cast hN i = Fin.castAdd _ ⟨i.val, h⟩ := Fin.ext rfl
    simp only [bulkArgs, dif_pos h, e1, pairFrame, Fin.append_left]
    refine Prod.ext rfl (funext fun b => ?_)
    rw [seamJoin_snd]
    induction b using Fin.addCases with
    | left r =>
      rw [Fin.append_left]
      rfl
    | right r => exact r.elim0
  · have hi := (Fin.cast hN i).isLt
    have hlt : i.val - D < K * (n + 1) := by simp at hi; omega
    have hlt' : i.val - D < K * (n + 1) + 0 * n := by omega
    have e1 : Fin.cast hN i = Fin.natAdd D ⟨i.val - D, hlt'⟩ := Fin.ext (by simp; omega)
    simp only [bulkArgs, dif_neg h, e1, pairFrame, Fin.append_right]
    have hc : coordinateIndex n K 0 ⟨i.val - D, hlt'⟩ =
        Sum.inl (finProdFinEquiv.symm (⟨i.val - D, hlt⟩ : Fin (K * (n + 1)))) := by
      rw [coordinateIndex, Equiv.trans_apply, show (⟨i.val - D, hlt'⟩ : Fin (K * (n + 1) + 0 * n)) =
        Fin.castAdd (0 * n) ⟨i.val - D, hlt⟩ from Fin.ext rfl, finSumFinEquiv_symm_apply_castAdd]
      rfl
    simp only [configurationFrame, hc, bulkFrame]
    refine Prod.ext rfl (funext fun b => ?_)
    rw [seamJoin_snd]
    induction b using Fin.addCases with
    | left r => exact (Fin.append_left ..).trans rfl
    | right r => exact r.elim0

/-- The coordinates of configurations without other boundary points. -/
def bulkCoordinates (n K : ℕ) :
    (Fin K → EuclideanSpace ℝ (Fin (n + 1))) ≃ᵐ ConfigurationVector n K 0 where
  toFun u := (u, default)
  invFun := Prod.fst
  left_inv _ := rfl
  right_inv _ := Prod.ext rfl (Subsingleton.elim _ _)
  measurable_toFun := measurable_id.prodMk measurable_const
  measurable_invFun := measurable_fst

theorem measurePreserving_bulkCoordinates :
    MeasurePreserving (bulkCoordinates n K) volume volume := by
  have := sigmaFinite_volume_tuple K (n + 1)
  have hd : (volume : Measure (Fin 0 → EuclideanSpace ℝ (Fin n))) = Measure.dirac default := by
    rw [volume_pi, Measure.pi_of_empty]
    exact congrArg Measure.dirac (Subsingleton.elim _ _)
  refine ⟨(bulkCoordinates n K).measurable, ?_⟩
  rw [Measure.volume_eq_prod, hd, Measure.prod_dirac]
  rfl

/-- **The fibre integral is almost everywhere the bulk points integrated out.** -/
theorem ae_fibreForm_eq_bulkFibre (e : Fin m → Q.N)
    (hR : ∀ (q : Fin m → ℕ) (θ : ∀ r, (z : Q.N) → TangentSpace (𝓡 n) z [⋀^Fin (q r)]→L[ℝ] ℝ),
      (∀ r, Manifold.IsSmoothForm (𝓡 n) (θ r)) →
        IsConfigurationIntegrable Q.orientation Q.boundaryOrientation (frontIntegrand R θ))
    (hs : ∀ y : Fin m → Q.N, Injective y →
      HasIntegrableSlices K (fun x z => wedgeForm (bulkDegree n D K) (R x z)) y) :
    ∀ᵐ v : PowerVector n m, v ∈ powerTarget e →
      seamWeight Q.boundaryOrientation e (fun r => (extChartAt (𝓡 n) (e r)).symm (v r)) ≠ 0 →
      fibreForm Q.orientation Q.boundaryOrientation R D
          (fun r => (extChartAt (𝓡 n) (e r)).symm (v r)) =
        bulkFibre (m := m) K (fun x z => wedgeForm (bulkDegree n D K) (R x z))
          fun r => (extChartAt (𝓡 n) (e r)).symm (v r) := by
  classical
  have := sigmaFinite_volume_tuple m n
  have := sigmaFinite_volume_configuration (n := n) (K := K) (m := 0)
  set ρ := (Manifold.chartPartition (𝓡∂ (n + 1)) Q.M).1
  set S := ρ.locallyFinite.finite_nonempty_of_compact.toFinset
  have hS : ∀ l ∉ S, ∀ p, ρ l p = 0 := fun l hl p => by_contra fun h =>
    hl ((Set.Finite.mem_toFinset _).2 ⟨p, h⟩)
  have hS' : ∀ ce ∉ Fintype.piFinset (fun _ : Fin K => S) ×ˢ {(Fin.elim0 : Fin 0 → Q.N)},
      ∀ x z, partitionWeight (n := n) (M := Q.M) (N := Q.N) ce x z = 0 := by
    intro ce hce x z
    obtain ⟨v, hv⟩ : ∃ v, ce.1 v ∉ S := by
      by_contra h
      push Not at h
      exact hce (Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 h,
        Finset.mem_singleton.2 (funext fun b => b.elim0)⟩)
    simp only [partitionWeight]
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (hS _ hv _), zero_mul]
  filter_upwards [(eventually_all_finset (Fintype.piFinset fun _ : Fin K => S)).2 fun c _ =>
    ((integrableOn_fibreValue (c := c) (e := e) (e' := (Fin.elim0 : Fin 0 → Q.N)) (D := D)
      hR).integrable_indicator measurableSet_splitTarget).prod_right_ae] with v hv hmem hw
  set y : Fin m → Q.N := fun r => (extChartAt (𝓡 n) (e r)).symm (v r)
  rw [fibreForm_eq_sum hS', Finset.sum_product]
  simp only [Finset.sum_singleton]
  have hyi : Injective y := hmem.2
  have key : ∀ c ∈ Fintype.piFinset (fun _ : Fin K => S),
      IntegrableOn (bulkValue (fun x z => wedgeForm (bulkDegree n D K) (R x z)) c y)
          (bulkTarget c) ∧
        ∫ u in fibreTarget c (Fin.elim0 : Fin 0 → Q.N) y,
            fibreValue Q.orientation Q.boundaryOrientation R D c Fin.elim0 y u =
          ∫ u in bulkTarget c,
            bulkValue (fun x z => wedgeForm (bulkDegree n D K) (R x z)) c y u := by
    intro c hc
    set A := fibreTarget (n := n) c (Fin.elim0 : Fin 0 → Q.N) y
    have hslice : Prod.mk v ⁻¹'
        (seamJoin ⁻¹' configurationTarget c (Fin.append e (Fin.elim0 : Fin 0 → Q.N))) = A :=
      Set.ext fun u => (seamJoin_mem_configurationTarget v u).trans (and_iff_right hmem)
    have hA : MeasurableSet A :=
      hslice ▸ measurableSet_splitTarget.preimage measurable_prodMk_left
    have hI := hv c hc
    have hI' : IntegrableOn (fun u => (seamWeight Q.boundaryOrientation e y •
        fibreValue Q.orientation Q.boundaryOrientation R D c Fin.elim0 y u).compContinuousLinearMap
          (powerTangent e v)) A := by
      rw [← integrable_indicator_iff hA]
      refine hI.congr (Eventually.of_forall fun u => ?_)
      by_cases hu : u ∈ A
      · rw [indicator_of_mem hu]
        exact indicator_of_mem (show (v, u) ∈ seamJoin ⁻¹' configurationTarget c
          (Fin.append e (Fin.elim0 : Fin 0 → Q.N)) from hslice.ge hu) _
      · rw [indicator_of_notMem hu]
        exact indicator_of_notMem (show (v, u) ∉ seamJoin ⁻¹' configurationTarget c
          (Fin.append e (Fin.elim0 : Fin 0 → Q.N)) from fun h => hu (hslice.le h)) _
    obtain ⟨L, hL⟩ := exists_comp_powerTangent (D := D) _ hw hmem
    have hI2 : IntegrableOn (fun u =>
        bulkValue (fun x z => wedgeForm (bulkDegree n D K) (R x z)) c y u.1) A := by
      refine (L.integrable_comp hI').congr (Eventually.of_forall fun u => ?_)
      simp only [hL]
      exact fibreValue_eq_bulkValue c Fin.elim0 y u
    have hset : (bulkCoordinates n K ⁻¹' A :
        Set (Fin K → EuclideanSpace ℝ (Fin (n + 1)))) =ᵐ[volume] bulkTarget c := by
      filter_upwards [ae_injective_interior c] with u hu
      refine propext ⟨fun h w _ => h.1.1 w, fun h => ?_⟩
      refine ⟨⟨fun w => h w trivial, fun b => b.elim0, (hu h).1, fun b => b.elim0⟩, ?_⟩
      intro i j hij
      induction i using Fin.addCases with
      | left i =>
        induction j using Fin.addCases with
        | left j =>
          rw [Fin.append_left, Fin.append_left] at hij
          exact congrArg _ (hyi hij)
        | right j => exact j.elim0
      | right i => exact i.elim0
    have hpb := (measurePreserving_bulkCoordinates.integrableOn_comp_preimage
      (bulkCoordinates n K).measurableEmbedding).2 hI2
    refine ⟨hpb.congr_set_ae hset.symm, ?_⟩
    rw [setIntegral_congr_fun hA fun u _ => fibreValue_eq_bulkValue c Fin.elim0 y u,
      ← setIntegral_congr_set hset,
      ← measurePreserving_bulkCoordinates.setIntegral_preimage_emb
        (bulkCoordinates n K).measurableEmbedding]
    rfl
  rw [Finset.sum_congr rfl fun c hc => (key c hc).2]
  exact sum_setIntegral_bulkValue hS y K _ (hs y hyi) fun c hc => (key c hc).1

/-- **The integral over configurations with the bulk points integrated out one by one.** -/
theorem configurationIntegral_frontIntegrand_bulkFibre {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M'] [IsManifold (𝓡∂ (n + 1)) ∞ M'] [T2Space M']
    [CompactSpace M'] (oM' : Manifold.Orientation (𝓡∂ (n + 1)) M')
    {q : Fin m → ℕ} {θ : ∀ r, (z : Q.N) → TangentSpace (𝓡 n) z [⋀^Fin (q r)]→L[ℝ] ℝ}
    (hR : ∀ (q : Fin m → ℕ) (θ : ∀ r, (z : Q.N) → TangentSpace (𝓡 n) z [⋀^Fin (q r)]→L[ℝ] ℝ),
      (∀ r, Manifold.IsSmoothForm (𝓡 n) (θ r)) →
        IsConfigurationIntegrable Q.orientation Q.boundaryOrientation (frontIntegrand R θ))
    (hs : ∀ y : Fin m → Q.N, Injective y →
      HasIntegrableSlices K (fun x z => wedgeForm (bulkDegree n D K) (R x z)) y)
    (hθ : ∀ r, Manifold.IsSmoothForm (𝓡 n) (θ r))
    (hq : (∑ r, q r) + D = 0 * (n + 1) + m * n) :
    IsConfigurationIntegrable oM' Q.boundaryOrientation (tupleIntegrand θ
        (bulkFibre (m := m) K fun x z => wedgeForm (bulkDegree n D K) (R x z))) ∧
      configurationIntegral Q.orientation Q.boundaryOrientation (frontIntegrand R θ) =
        (frameConstant n m K 0 : ℂ) * configurationIntegral oM' Q.boundaryOrientation
          (tupleIntegrand θ
            (bulkFibre (m := m) K fun x z => wedgeForm (bulkDegree n D K) (R x z))) := by
  obtain ⟨hint, heq⟩ := configurationIntegral_frontIntegrand (oM := Q.orientation)
    (oN := Q.boundaryOrientation) (D := D) oM' hR hθ hq
  have hval : ∀ f, ∀ (c₀ : Fin 0 → M') e u, configurationIntegrand oM' Q.boundaryOrientation
      (tupleIntegrand θ (D := D) f) c₀ e u = ((seamWeight Q.boundaryOrientation e
        (fun r => (extChartAt (𝓡 n) (e r)).symm (u.2 r)) *
          frontValue θ e u.2 (f fun r => (extChartAt (𝓡 n) (e r)).symm (u.2 r)) : ℝ) : ℂ) :=
    fun f c₀ e u => by
      simp only [configurationIntegrand, tupleIntegrand, frontValue,
        _root_.BVBFV.snd_configurationFrame_eq, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
        seamWeight, configurationSign]
      push_cast
      ring
  have hae : ∀ (c₀ : Fin 0 → M') (e : Fin m → Q.N),
      configurationIntegrand oM' Q.boundaryOrientation (tupleIntegrand θ
        (fibreForm Q.orientation Q.boundaryOrientation R D)) c₀ e
      =ᵐ[volume.restrict (configurationTarget c₀ e)]
      configurationIntegrand oM' Q.boundaryOrientation (tupleIntegrand θ
        (bulkFibre (m := m) K fun x z => wedgeForm (bulkDegree n D K) (R x z))) c₀ e := by
    intro c₀ e
    have := sigmaFinite_volume_tuple m n
    have hsnd := (Measure.quasiMeasurePreserving_snd
      (μ := (volume : Measure (Fin 0 → EuclideanSpace ℝ (Fin (n + 1)))))
      (ν := (volume : Measure (PowerVector n m)))).ae
        (ae_fibreForm_eq_bulkFibre (D := D) e hR hs)
    filter_upwards [ae_restrict_of_ae hsnd, ae_restrict_mem _root_.BVBFV.measurableSet_target]
      with u hu humem
    have hmem : u.2 ∈ powerTarget e := (configurationTarget_eq_powerTarget c₀).le humem
    rw [hval, hval]
    rcases eq_or_ne (seamWeight Q.boundaryOrientation e
      (fun r => (extChartAt (𝓡 n) (e r)).symm (u.2 r))) 0 with h0 | h0
    · simp only [h0, zero_mul]
    · rw [hu hmem h0]
  have hform : ∀ l : List (HomForm (PowerVector n m)),
      ∃ Ω : ConfigurationVector n 0 m [⋀^Fin (0 * (n + 1) + m * n)]→ₗ[ℝ] ℂ,
        ∀ w, ((wedgeValue l (fun i => (w i).2) : ℝ) : ℂ) = Ω w := fun l =>
    ⟨Complex.ofRealCLM.toLinearMap.compAlternatingMap
      ((wedgeForm (0 * (n + 1) + m * n) l).toAlternatingMap.compLinearMap (LinearMap.snd ℝ _ _)),
      fun w => by
        rw [← _root_.BVBFV.wedgeForm_apply]
        rfl⟩
  have hbulk : IsConfigurationIntegrable oM' Q.boundaryOrientation (tupleIntegrand θ
      (bulkFibre (m := m) K fun x z => wedgeForm (bulkDegree n D K) (R x z))) :=
    ⟨fun _ _ _ _ _ => hform _, fun c₀ e => (hint.2 c₀ e).congr (hae c₀ e)⟩
  refine ⟨hbulk, heq.trans (congrArg _ ?_)⟩
  simp only [configurationIntegral, if_pos hint, if_pos hbulk]
  exact finsum_congr fun ce => integral_congr_ae (hae ce.1 ce.2)

end QuantisationTheory.BVBFV

end
