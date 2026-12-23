/-
Fibre integrals of forms which do not meet some of the points in front.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.PieceForm
import Canon.FieldTheoryResults.BVBFV.StateSpace

/-!
# Points in front which the forms do not meet

If a list of forms does not meet some of the points in front, its fibre integral along the points
in front is the pull-back of its fibre integral along those it meets: the domains of integration
differ by configurations where one of the other points is a given one, a null set.

## Main definitions

* `QuantisationTheory.BVBFV.GluedRegular.selectForms`: the forms at chosen points.

## Main results

* `QuantisationTheory.BVBFV.GluedRegular.fibreForm_selectForms`

This file contains lemmas and auxiliary definitions only.
-/

open Function Set MeasureTheory Filter
open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV
open _root_.BVBFV (HomForm PowerVector ConfigurationVector configurationBoundaryPoint wedgeForm)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.GluedRegular

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n k m l D : ℕ}
  {B : Type} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin n)) B]

/-- The forms at chosen points of a configuration. -/
def selectForms (φ : Fin k → Fin l) (R : (Fin k → B) → List (HomForm (PowerVector n k))) :
    (Fin 0 → Empty) → (Fin l → B) → List (HomForm (ConfigurationVector n 0 l)) := fun _ y =>
  (R (y ∘ φ)).map (·.comp ((ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (φ i)).comp
    (ContinuousLinearMap.snd ℝ _ _)))

variable [IsManifold (𝓡 n) ∞ B] [T2Space B] [CompactSpace B]

/-- The fibre integrand does not depend on points in front which the forms do not meet. -/
theorem fibreValue_selectForms (oB : Manifold.Orientation (𝓡 n) B)
    (R : (Fin (k + m) → B) → List (HomForm (PowerVector n (k + m)))) (c : Fin 0 → Empty)
    (e' : Fin m → B) (y : Fin (k + l) → B) (u : ConfigurationVector n 0 m) :
    fibreValue (k := k + l) (m := m) (emptyOrientation n) oB
        (selectForms (l := k + l + m) (Fin.append (fun r => Fin.castAdd m (Fin.castAdd l r))
          fun a => Fin.natAdd (k + l) a) R) D c e' y u =
      (fibreValue (k := k) (m := m) (emptyOrientation n) oB (selectForms id R) D c e'
          (y ∘ Fin.castAdd l) u).compContinuousLinearMap
        (ContinuousLinearMap.pi fun r => ContinuousLinearMap.proj (Fin.castAdd l r)) := by
  set p : PowerVector n (k + l) →L[ℝ] PowerVector n k :=
    ContinuousLinearMap.pi fun r => ContinuousLinearMap.proj (Fin.castAdd l r)
  set φ : Fin (k + m) → Fin (k + l + m) :=
    Fin.append (fun r => Fin.castAdd m (Fin.castAdd l r)) fun a => Fin.natAdd (k + l) a
  set Q : PowerVector n (k + l) × ConfigurationVector n 0 m →L[ℝ]
      PowerVector n k × ConfigurationVector n 0 m :=
    p.prodMap (ContinuousLinearMap.id ℝ _)
  have hy : Fin.append y (configurationBoundaryPoint e' u) ∘ φ =
      Fin.append (y ∘ Fin.castAdd l) (configurationBoundaryPoint e' u) ∘ id := by
    funext b
    induction b using Fin.addCases <;> simp [φ]
  have hmap : ((ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (φ i)).comp
        (ContinuousLinearMap.snd ℝ _ _)).comp (seamJoin (n := n) (k := k + l) (K := 0) (m := m)) =
      (((ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (id i)).comp
        (ContinuousLinearMap.snd ℝ _ _)).comp
          (seamJoin (n := n) (k := k) (K := 0) (m := m))).comp Q := by
    refine ContinuousLinearMap.ext fun z => funext fun b => ?_
    show (seamJoin z).2 (φ b) = (seamJoin (Q z)).2 b
    rw [seamJoin_snd, seamJoin_snd]
    induction b using Fin.addCases <;> simp [φ, Q, p]
  set x := _root_.BVBFV.configurationBulkPoint c u
  have hlist : ((selectForms (l := k + l + m) φ R x (Fin.append y
        (configurationBoundaryPoint e' u))).map (·.comp seamJoin)) =
      ((selectForms id R x (Fin.append (y ∘ Fin.castAdd l)
        (configurationBoundaryPoint e' u))).map (·.comp seamJoin)).map (·.comp Q) := by
    simp only [selectForms, hy, List.map_map]
    refine List.map_congr_left fun a _ => ?_
    exact (congrArg (HomForm.comp a) hmap :)
  simp only [x] at hlist
  simp only [fibreValue]
  rw [hlist, wedgeForm_map_compContinuousLinearMap, secondSlot_compContinuousLinearMap]
  rfl

/-- **The fibre integral of forms which do not meet some of the points in front** is the pull-back
of theirs along the others. -/
theorem fibreForm_selectForms (hn : 1 ≤ n) (oB : Manifold.Orientation (𝓡 n) B)
    (R : (Fin (k + m) → B) → List (HomForm (PowerVector n (k + m)))) {y : Fin (k + l) → B}
    (hy : Injective y) :
    fibreForm (k := k + l) (m := m) (emptyOrientation n) oB
        (selectForms (l := k + l + m) (Fin.append (fun r => Fin.castAdd m (Fin.castAdd l r))
          fun a => Fin.natAdd (k + l) a) R) D y =
      (fibreForm (k := k) (m := m) (emptyOrientation n) oB (selectForms id R) D
          (y ∘ Fin.castAdd l)).compContinuousLinearMap
        (ContinuousLinearMap.pi fun r => ContinuousLinearMap.proj (Fin.castAdd l r)) := by
  classical
  set p : PowerVector n (k + l) →L[ℝ] PowerVector n k :=
    ContinuousLinearMap.pi fun r => ContinuousLinearMap.proj (Fin.castAdd l r)
  set L : (PowerVector n k [⋀^Fin D]→L[ℝ] ℝ) →L[ℝ] PowerVector n (k + l) [⋀^Fin D]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM p
  have := finiteDimensional_blockForms (n := n) (k := k) (D := D)
  let _ : CompleteSpace (PowerVector n k [⋀^Fin D]→L[ℝ] ℝ) := FiniteDimensional.complete ℝ _
  have hinj : Injective L := fun a b h => ContinuousAlternatingMap.ext fun v => by
    have h1 := DFunLike.congr_fun h fun i => Fin.append (v i) 0
    simpa [L, p, Function.comp_def] using h1
  obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith L.toLinearMap
    (LinearMap.ker_eq_bot.2 hinj)
  obtain ⟨SA, hSA, -⟩ := _root_.BVBFV.exists_finset_partitionWeight n 0 m Empty B
  rw [fibreForm_eq_sum hSA, fibreForm_eq_sum hSA]
  show _ = L _
  rw [map_sum]
  refine Finset.sum_congr rfl fun ce _ => ?_
  rw [← L.integral_comp_comm' hK]
  have hsets : fibreTarget ce.1 ce.2 y =ᵐ[(volume : Measure (ConfigurationVector n 0 m))]
      fibreTarget ce.1 ce.2 (y ∘ Fin.castAdd l) := by
    have hnull : ∀ (a : Fin m) (b : Fin (k + l)), (volume : Measure (ConfigurationVector n 0 m))
        {u | u.2 a = extChartAt (𝓡 n) (ce.2 a) (y b)} = 0 := fun a b => by
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      have := sigmaFinite_volume_tuple m n
      rw [show {u : ConfigurationVector n 0 m | u.2 a = extChartAt (𝓡 n) (ce.2 a) (y b)} =
        univ ×ˢ {x | x a = extChartAt (𝓡 n) (ce.2 a) (y b)} from Set.ext fun u => by simp,
        Measure.volume_eq_prod, Measure.prod_prod]
      exact mul_eq_zero_of_right _ (by rw [volume_pi, Measure.pi_hyperplane])
    refine eventuallyEq_set.2 ((measure_eq_zero_iff_ae_notMem.1 (measure_iUnion_null fun a =>
      measure_iUnion_null fun b => hnull a b)).mono fun u hu => ?_)
    simp only [mem_iUnion, mem_ofPred_eq, not_exists] at hu
    refine and_congr_right fun hu' => ?_
    rw [Fin.append_injective_iff, Fin.append_injective_iff]
    refine ⟨fun h => ⟨h.1.comp (Fin.castAdd_injective k l), h.2.1, fun r a => h.2.2 _ a⟩,
      fun h => ⟨hy, h.2.1, fun b a he => hu a b ?_⟩⟩
    rw [he, configurationBoundaryPoint, (extChartAt (𝓡 n) (ce.2 a)).right_inv (hu'.2.1 a)]
  rw [setIntegral_congr_set hsets]
  exact integral_congr_ae (Eventually.of_forall fun u =>
    fibreValue_selectForms oB R ce.1 ce.2 y u)

end QuantisationTheory.BVBFV.GluedRegular

end
