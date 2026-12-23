/-
The bulk points with coordinates in a product of charts.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.Straighten
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationChange
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.FibreIntegral

/-!
# Bulk points in products of charts

Almost all coordinates in a product of charts give distinct interior points.

## Main definitions

* `QuantisationTheory.BVBFV.bulkChartPoints`: the points with given coordinates.
* `QuantisationTheory.BVBFV.bulkTarget`: the coordinates of points.
* `QuantisationTheory.BVBFV.bulkSnoc`: the coordinates of one more point.

## Main results

* `QuantisationTheory.BVBFV.ae_injective_interior`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Function Filter
open _root_.BVBFV (PolarisedManifold ConfigurationVector configurationTarget)
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n K : ℕ} {Q : PolarisedManifold n}

/-- The bulk points with given coordinates in a product of charts. -/
def bulkChartPoints (c : Fin K → Q.M) (u : Fin K → EuclideanSpace ℝ (Fin (n + 1))) (v : Fin K) :
    Q.M :=
  (extChartAt (𝓡∂ (n + 1)) (c v)).symm (u v)

/-- The coordinates of the bulk points in a product of charts. -/
def bulkTarget (c : Fin K → Q.M) : Set (Fin K → EuclideanSpace ℝ (Fin (n + 1))) :=
  Set.univ.pi fun v => (extChartAt (𝓡∂ (n + 1)) (c v)).target

theorem measurableSet_bulkTarget (c : Fin K → Q.M) : MeasurableSet (bulkTarget c) :=
  MeasurableSet.univ_pi fun v => Manifold.measurableSet_extChartAt_target _ (c v)

theorem bulkChartPoints_snoc (c : Fin K → Q.M) (l : Q.M)
    (u : Fin K → EuclideanSpace ℝ (Fin (n + 1))) (w : EuclideanSpace ℝ (Fin (n + 1))) :
    bulkChartPoints (Fin.snoc c l) (Fin.snoc u w) =
      Fin.snoc (bulkChartPoints c u) ((extChartAt (𝓡∂ (n + 1)) l).symm w) := by
  funext v
  refine Fin.lastCases ?_ (fun v => ?_) v <;> simp [bulkChartPoints]

/-- The coordinates of the last point put after those of the others. -/
def bulkSnoc (K n : ℕ) :
    (Fin K → EuclideanSpace ℝ (Fin (n + 1))) × EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ
      (Fin (K + 1) → EuclideanSpace ℝ (Fin (n + 1))) :=
  MeasurableEquiv.prodComm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ => EuclideanSpace ℝ (Fin (n + 1))) (Fin.last K)).symm

theorem bulkSnoc_apply
    (z : (Fin K → EuclideanSpace ℝ (Fin (n + 1))) × EuclideanSpace ℝ (Fin (n + 1))) :
    bulkSnoc K n z = Fin.snoc z.1 z.2 :=
  Fin.insertNth_last' z.2 z.1

theorem measurePreserving_bulkSnoc :
    MeasurePreserving (bulkSnoc K n) (volume.prod volume) volume := by
  have := sigmaFinite_volume_tuple K (n + 1)
  exact (volume_preserving_piFinSuccAbove (fun _ => EuclideanSpace ℝ (Fin (n + 1)))
    (Fin.last K)).symm.comp Measure.measurePreserving_swap

/-- Split coordinates in a product of charts. -/
theorem preimage_bulkTarget_snoc (c : Fin K → Q.M) (l : Q.M) :
    bulkSnoc K n ⁻¹' bulkTarget (Fin.snoc c l) =
      bulkTarget c ×ˢ (extChartAt (𝓡∂ (n + 1)) l).target := by
  ext z
  simp only [mem_preimage, bulkSnoc_apply, bulkTarget, mem_univ_pi, mem_prod]
  constructor
  · exact fun h => ⟨fun v => by simpa using h v.castSucc, by simpa using h (Fin.last K)⟩
  · rintro ⟨h1, h2⟩ v
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simpa using h2
    · simpa using h1 v

/-- The coordinates of distinct points form a measurable set. -/
theorem measurableSet_bulkTarget_injective (c : Fin K → Q.M) :
    MeasurableSet {u | u ∈ bulkTarget c ∧ Injective (bulkChartPoints c u)} := by
  have h : MeasurableSet (configurationTarget (n := n) c (Fin.elim0 : Fin 0 → Q.N)) :=
    _root_.BVBFV.measurableSet_target
  have e : {u | u ∈ bulkTarget c ∧ Injective (bulkChartPoints c u)} =
      (fun u => ((u, 0) : ConfigurationVector n K 0)) ⁻¹'
        configurationTarget (n := n) c (Fin.elim0 : Fin 0 → Q.N) := Set.ext fun u =>
    ⟨fun hu => ⟨fun v => hu.1 v trivial, fun b => b.elim0, hu.2, fun b => b.elim0⟩,
      fun hu => ⟨fun v _ => hu.1 v, hu.2.2.1⟩⟩
  rw [e]
  exact h.preimage (measurable_id.prodMk measurable_const)

/-- **Almost all coordinates give distinct interior points.** -/
theorem ae_injective_interior (c : Fin K → Q.M) :
    ∀ᵐ u, u ∈ bulkTarget c →
      Injective (bulkChartPoints c u) ∧
        ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (bulkChartPoints c u v) := by
  have hne : ∀ᵐ w : EuclideanSpace ℝ (Fin (n + 1)), w 0 ≠ 0 := by
    rw [ae_iff]
    refine le_antisymm ((measure_mono fun w hw => ?_).trans_eq (Measure.addHaar_submodule volume
      (LinearMap.ker (EuclideanSpace.proj (0 : Fin (n + 1)) :
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).toLinearMap) fun h => ?_)) bot_le
    · simpa using hw
    · have := LinearMap.congr_fun (LinearMap.ker_eq_top.1 h) (EuclideanSpace.single 0 1)
      simp at this
  have hint : ∀ᵐ u : Fin K → EuclideanSpace ℝ (Fin (n + 1)), ∀ v, u v 0 ≠ 0 :=
    eventually_all.2 fun v => by
      rw [volume_pi]
      exact (Measure.quasiMeasurePreserving_eval
        (fun _ => (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))) v).ae hne
  have hinj : ∀ᵐ u, u ∈ bulkTarget c → Injective (bulkChartPoints c u) := by
    clear hint
    induction K with
    | zero => exact Eventually.of_forall fun u _ v => v.elim0
    | succ K ih =>
      have := sigmaFinite_volume_tuple K (n + 1)
      obtain ⟨⟨c, l⟩, rfl⟩ : ∃ p : (Fin K → Q.M) × Q.M, Fin.snoc p.1 p.2 = c :=
        ⟨(Fin.init c, c (Fin.last K)), Fin.snoc_init_self c⟩
      have hz : ∀ᵐ z ∂(volume.prod volume), bulkSnoc K n z ∈ bulkTarget (Fin.snoc c l) →
          Injective (bulkChartPoints (Fin.snoc c l) (bulkSnoc K n z)) := by
        have hm : MeasurableSet {z | bulkSnoc K n z ∈ bulkTarget (Fin.snoc c l) →
            Injective (bulkChartPoints (Fin.snoc c l) (bulkSnoc K n z))} := by
          have h := ((measurableSet_bulkTarget (Fin.snoc c l)).compl.union
            (measurableSet_bulkTarget_injective (Fin.snoc c l))).preimage (bulkSnoc K n).measurable
          convert h using 1
          ext z
          simp only [mem_ofPred_eq, mem_preimage, mem_union, mem_compl_iff]
          tauto
        rw [Measure.ae_prod_iff_ae_ae hm]
        filter_upwards [ih c] with u hu
        have hfin : ∀ᵐ w : EuclideanSpace ℝ (Fin (n + 1)), ∀ v,
            w ≠ extChartAt (𝓡∂ (n + 1)) l (bulkChartPoints c u v) :=
          eventually_all.2 fun v => by simp [ae_iff]
        filter_upwards [hfin] with w hw hmem
        have hmem' : (u, w) ∈ bulkTarget c ×ˢ (extChartAt (𝓡∂ (n + 1)) l).target :=
          preimage_bulkTarget_snoc c l ▸ hmem
        rw [bulkSnoc_apply, bulkChartPoints_snoc, Fin.snoc_injective_iff]
        refine ⟨hu hmem'.1, ?_⟩
        rintro ⟨v, hv⟩
        exact hw v (by rw [hv, (extChartAt (𝓡∂ (n + 1)) l).right_inv hmem'.2])
      have := (measurePreserving_bulkSnoc.symm (bulkSnoc K n)).quasiMeasurePreserving.ae hz
      simpa only [MeasurableEquiv.apply_symm_apply] using this
  filter_upwards [hinj, hint] with u h1 h2 hu
  refine ⟨h1 hu, fun v => (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2
    fun hb => h2 v ?_⟩
  have hv := hu v trivial
  have := (_root_.BVBFV.extChartAt_apply_zero_eq_zero_iff
    ((extChartAt (𝓡∂ (n + 1)) (c v)).map_target hv)).2 hb
  rwa [(extChartAt (𝓡∂ (n + 1)) (c v)).right_inv hv] at this

end QuantisationTheory.BVBFV

end
