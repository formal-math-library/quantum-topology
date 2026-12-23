/-
Crossings integrated over seam points as integrals over tuples of seam points.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.CrossingForms
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.SeamFibreSmooth
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.FibreIntegral
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Crossings expanded over tuples of seam points

A product of forms and of forms integrated over a seam point each is multilinear in the latter, so
on given vectors it is a finite sum over tuples of charts of integrals over tuples of seam points
of the product of all forms.

## Main definitions

* `QuantisationTheory.BVBFV.wedgeMultilinear`: a product as a multilinear map of its last factors.

## Main results

* `QuantisationTheory.BVBFV.integral_wedgeMultilinear`: it commutes with integrals.
* `QuantisationTheory.BVBFV.wedgeValue_seamFibre_eq_sum`: **the expansion.**

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Function
open scoped Manifold ContDiff
open _root_.BVBFV (HomForm degreeSum wedgeValue wedgeForm PowerVector)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

section Multilinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k N : ℕ}

/-- The forms of one degree on a finite-dimensional space form one. -/
theorem finiteDimensional_forms [FiniteDimensional ℝ E] (q : ℕ) :
    FiniteDimensional ℝ (E [⋀^Fin q]→L[ℝ] ℝ) := by
  let φ : (E [⋀^Fin q]→L[ℝ] ℝ) →ₗ[ℝ] MultilinearMap ℝ (fun _ : Fin q => E) ℝ :=
    { toFun := fun a => a.toAlternatingMap.toMultilinearMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact FiniteDimensional.of_injective φ fun a b h =>
    ContinuousAlternatingMap.ext fun v => DFunLike.congr_fun h v

/-- The list of the values of an updated family is the updated list. -/
theorem ofFn_update_eq_take_append {α : Type*} (f : Fin k → α) (j : Fin k) (x : α) :
    List.ofFn (update f j x) =
      (List.ofFn f).take j ++ x :: (List.ofFn f).drop (j + 1) := by
  rw [show List.ofFn (update f j x) = (List.ofFn f).set j x from ?_,
    List.set_eq_take_append_cons_drop, if_pos (by simp)]
  refine List.ext_getElem (by simp) fun i h _ => ?_
  simp [List.getElem_set, update_apply, Fin.ext_iff, eq_comm]

/-- The product with forms `L` in front, as a multilinear map of the last factors. -/
def wedgeMultilinear (L : List (HomForm E)) (d : Fin k → ℕ) (w : Fin N → E) :
    MultilinearMap ℝ (fun j => E [⋀^Fin (d j)]→L[ℝ] ℝ) ℝ :=
  MultilinearMap.mk'
    (fun a => wedgeValue (L ++ List.ofFn fun j => (⟨d j, a j⟩ : HomForm E)) w)
    (fun a j x y => by
      simp only [apply_update (fun i b => (⟨d i, b⟩ : HomForm E)), ofFn_update_eq_take_append,
        ← List.append_assoc]
      exact _root_.BVBFV.wedgeValue_add _ _ _ _ _)
    (fun a j s x => by
      simp only [apply_update (fun i b => (⟨d i, b⟩ : HomForm E)), ofFn_update_eq_take_append,
        ← List.append_assoc]
      exact _root_.BVBFV.wedgeValue_smul _ _ _ _ _)

/-- The value of the multilinear map. -/
theorem wedgeMultilinear_apply (L : List (HomForm E)) (d : Fin k → ℕ) (w : Fin N → E)
    (a : ∀ j, E [⋀^Fin (d j)]→L[ℝ] ℝ) :
    wedgeMultilinear L d w a =
      wedgeValue (L ++ List.ofFn fun j => (⟨d j, a j⟩ : HomForm E)) w :=
  rfl

/-- **The product commutes with integrals**, one variable for each of its last factors. -/
theorem integral_wedgeMultilinear [FiniteDimensional ℝ E] {X : Fin k → Type*}
    {mX : ∀ j, MeasurableSpace (X j)} {μ : ∀ j, Measure (X j)} [∀ j, SigmaFinite (μ j)]
    (L : List (HomForm E)) (d : Fin k → ℕ) (w : Fin N → E)
    (f : ∀ j, X j → E [⋀^Fin (d j)]→L[ℝ] ℝ) (hf : ∀ j, Integrable (f j) (μ j)) :
    Integrable (fun v => wedgeMultilinear L d w fun j => f j (v j)) (Measure.pi μ) ∧
      ∫ v, wedgeMultilinear L d w (fun j => f j (v j)) ∂(Measure.pi μ) =
        wedgeMultilinear L d w fun j => ∫ x, f j x ∂(μ j) := by
  classical
  have := fun j => finiteDimensional_forms (E := E) (d j)
  set φ := wedgeMultilinear L d w
  let b := fun j => finBasis ℝ (E [⋀^Fin (d j)]→L[ℝ] ℝ)
  let coord := fun j i => LinearMap.toContinuousLinearMap ((b j).coord i)
  have hexp : ∀ a : ∀ j, E [⋀^Fin (d j)]→L[ℝ] ℝ,
      φ a = ∑ I : ∀ j, Fin (finrank ℝ (E [⋀^Fin (d j)]→L[ℝ] ℝ)),
        (∏ j, coord j (I j) (a j)) * φ fun j => b j (I j) := fun a => by
    calc φ a = φ fun j => ∑ i, coord j i (a j) • b j i :=
          congrArg φ (funext fun j => ((b j).sum_repr (a j)).symm)
      _ = _ := by
          rw [MultilinearMap.map_sum]
          exact Finset.sum_congr rfl fun I _ => φ.map_smul_univ _ _
  have hc : ∀ j i, Integrable (fun x => coord j i (f j x)) (μ j) := fun j i =>
    (coord j i).integrable_comp (hf j)
  simp only [hexp (fun j => f j (_ : X j))]
  have hprod : ∀ I : ∀ j, Fin (finrank ℝ (E [⋀^Fin (d j)]→L[ℝ] ℝ)),
      Integrable (fun v => (∏ j, coord j (I j) (f j (v j))) * φ fun j => b j (I j))
        (Measure.pi μ) := fun I =>
    (Integrable.fintype_prod_dep fun j => hc j (I j)).mul_const _
  refine ⟨integrable_finsetSum _ fun I _ => hprod I, ?_⟩
  rw [integral_finsetSum _ fun I _ => hprod I, hexp]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [integral_mul_const]
  exact congrArg (· * _) ((integral_fintype_prod_eq_prod fun j x => coord j (I j) (f j x)).trans
    (Finset.prod_congr rfl fun j _ => (coord j (I j)).integral_comp_comm (hf j)))

end Multilinear

variable {n k D : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin n)) S]
  [IsManifold (𝓡 n) ∞ S] [T2Space S] [CompactSpace S] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {oS : Manifold.Orientation (𝓡 n) S}

/-- The weighted product of the densities of several crossings at a tuple of coordinates. -/
theorem wedgeValue_seamDensity (L : List (HomForm E)) (d : Fin k → ℕ)
    (C : Fin k → S → List (HomForm (E × EuclideanSpace ℝ (Fin n))))
    (hC : ∀ j s, degreeSum (C j s) = d j + n) (hD : degreeSum L + ∑ j, d j = D)
    (w : Fin D → E) (e : Fin k → S) (v : PowerVector n k) :
    wedgeMultilinear L d w (fun j => seamDensity oS (d j) (C j) (e j) (v j)) =
      (univ.pi fun r => (extChartAt (𝓡 n) (e r)).target).indicator (fun v : PowerVector n k =>
        let s := fun r => (extChartAt (𝓡 n) (e r)).symm (v r)
        seamWeight oS e s * ((-1) ^ (n * ∑ j : Fin k, (j : ℕ) * d j) *
          wedgeValue (L.map (·.comp (ContinuousLinearMap.fst ℝ E (PowerVector n k))) ++
              crossingForms fun j => C j (s j))
            (pairFrame w (powerFrame fun r => seamPointFrame (e r) (s r))))) v := by
  by_cases hv : v ∈ univ.pi fun r => (extChartAt (𝓡 n) (e r)).target
  · rw [indicator_of_mem hv]
    set s := fun r => (extChartAt (𝓡 n) (e r)).symm (v r) with hs
    have hden : ∀ j, seamDensity oS (d j) (C j) (e j) (v j) = seamPointWeight oS (e j) (s j) •
        secondSlot (wedgeForm (d j + n) (C j (s j))) (seamPointFrame (e j) (s j)) := fun j => by
      rw [seamDensity, indicator_of_mem (hv j (mem_univ j))]
      simp only [seamReading, secondSlot_compContinuousLinearMap]
      rfl
    simp only [hden]
    rw [MultilinearMap.map_smul_univ, wedgeMultilinear_apply, smul_eq_mul,
      wedgeValue_crossingForms d L (fun j => C j (s j)) (fun j => hC j _) _ hD w, ← mul_assoc
        ((-1 : ℝ) ^ _) ((-1 : ℝ) ^ _), ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_mul]
    refine congrArg (· * _) ?_
    simp only [seamPointWeight, seamWeight, Finset.prod_mul_distrib]
    rfl
  · rw [indicator_of_notMem hv]
    obtain ⟨j, hj⟩ : ∃ j, v j ∉ (extChartAt (𝓡 n) (e j)).target := by
      simpa [Set.mem_pi] using hv
    exact MultilinearMap.map_coord_zero _ j (indicator_of_notMem hj _)

/-- **The product with crossings is a sum of integrals over tuples of seam points.** -/
theorem wedgeValue_seamFibre_eq_sum [FiniteDimensional ℝ E] (L : List (HomForm E))
    (d : Fin k → ℕ) (C : Fin k → S → List (HomForm (E × EuclideanSpace ℝ (Fin n))))
    (hC : ∀ j s, degreeSum (C j s) = d j + n) (hD : degreeSum L + ∑ j, d j = D)
    (hint : ∀ j c, Integrable (seamDensity oS (d j) (C j) c)) (w : Fin D → E) :
    wedgeValue (L ++ List.ofFn fun j => (⟨d j, seamFibre oS (d j) (C j)⟩ : HomForm E)) w =
      ∑ e ∈ Fintype.piFinset fun _ : Fin k => seamCharts (n := n) (S := S),
        ∫ v in univ.pi fun r => (extChartAt (𝓡 n) (e r)).target,
          let s := fun r => (extChartAt (𝓡 n) (e r)).symm (v r)
          seamWeight oS e s * ((-1) ^ (n * ∑ j : Fin k, (j : ℕ) * d j) *
            wedgeValue (L.map (·.comp (ContinuousLinearMap.fst ℝ E (PowerVector n k))) ++
                crossingForms fun j => C j (s j))
              (pairFrame w (powerFrame fun r => seamPointFrame (e r) (s r)))) := by
  classical
  rw [← wedgeMultilinear_apply]
  simp only [seamFibre_eq_sum]
  rw [MultilinearMap.map_sum_finset (wedgeMultilinear L d w)
    (fun j c => ∫ z, seamDensity oS (d j) (C j) c z) fun _ => seamCharts]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← (integral_wedgeMultilinear L d w _ fun j => hint j (e j)).2, ← volume_pi]
  simp only [wedgeValue_seamDensity L d C hC hD w e]
  exact integral_indicator (MeasurableSet.univ_pi fun r =>
    (isOpen_extChartAt_target (e r)).measurableSet)

end QuantisationTheory.BVBFV
