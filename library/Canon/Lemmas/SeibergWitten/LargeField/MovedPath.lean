/-
Translations of the time of solutions over an open set.
-/
import Canon.Lemmas.SeibergWitten.LargeField.SlabDerivative
import Canon.Lemmas.SeibergWitten.LargeField.SmallerSets

/-!
# Translations of solutions over an open set

The equations do not depend on the time. So a part of a solution over an open set can be moved to
the time zero, with its energy and its mass.

## Main results

* `SeibergWitten.LargeField.IsPathOn.comp_add_const`: translated solutions.
* `SeibergWitten.LargeField.mass_comp_add_const_le`: their masses.
* `SeibergWitten.LargeField.IsPathOn.sum_integral_le`: the energies in disjoint intervals.
-/

open scoped ContDiff Manifold
open Set Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ} {z : ℝ → MonopoleFloer.Field Y}
  {r D S S' a : ℝ} {U : Set Y}

/-- The energy of a translated path. -/
theorem integral_energy_comp_add_const (a s t : ℝ) :
    ∫ t in s..t, ∫ y in U, (‖imQ fun k => deriv (fun s => (z (s + a)).1 y k) t‖ ^ 2 +
      r * ‖deriv (fun s => (z (s + a)).2 y) t‖ ^ 2) ∂frameVolume e =
    ∫ t in (s + a)..(t + a), ∫ y in U, (‖imQ fun k => deriv (fun s => (z s).1 y k) t‖ ^ 2 +
      r * ‖deriv (fun s => (z s).2 y) t‖ ^ 2) ∂frameVolume e := by
  rw [← intervalIntegral.integral_comp_add_right]
  refine intervalIntegral.integral_congr fun t _ => integral_congr_ae (.of_forall fun y => ?_)
  have h1 : (fun k => deriv (fun s => (z (s + a)).1 y k) t) =
      fun k => deriv (fun s => (z s).1 y k) (t + a) :=
    funext fun k => deriv_comp_add_const (fun s => (z s).1 y k) a t
  have h2 := deriv_comp_add_const (fun s => (z s).2 y) a t
  simp only [h1, h2]

variable [CompactSpace Y]

/-- **The energies in disjoint intervals** are together not larger than the whole energy. -/
theorem IsPathOn.sum_integral_le (h : IsPathOn he u v b r D S U z) (hr : 0 ≤ r) (hS : 0 < S)
    {ι : Type*} {I : Finset ι} {s t : ι → ℝ} (hst : ∀ i ∈ I, -S ≤ s i ∧ s i ≤ t i ∧ t i ≤ S)
    (hd : (I : Set ι).PairwiseDisjoint fun i => Ioc (s i) (t i)) :
    ∑ i ∈ I, ∫ t in (s i)..(t i), ∫ y in U, (‖imQ fun k => deriv (fun s => (z s).1 y k) t‖ ^ 2 +
      r * ‖deriv (fun s => (z s).2 y) t‖ ^ 2) ∂frameVolume e ≤ D * r := by
  obtain rfl | ⟨y, hy⟩ := U.eq_empty_or_nonempty
  · simpa using h.energy_nonneg hr hS.le
  set f : ℝ → ℝ := fun t => ∫ y in U, (‖imQ fun k => deriv (fun s => (z s).1 y k) t‖ ^ 2 +
    r * ‖deriv (fun s => (z s).2 y) t‖ ^ 2) ∂frameVolume e
  have hf : Continuous f := continuous_setIntegral_frameVolume he U ⟨_, continuous_energyDensity
    (h.isPathAt 0 (by simpa) y hy).smooth⟩
  have hi (a b : ℝ) : IntegrableOn f (Ioc a b) := (hf.intervalIntegrable a b).1
  refine le_trans ?_ h.integral_le
  change _ ≤ ∫ t in (-S)..S, f t
  rw [intervalIntegral.integral_of_le (neg_le_self hS.le), Finset.sum_congr rfl fun i hi =>
    intervalIntegral.integral_of_le (hst i hi).2.1, ← integral_biUnion_finset I
      (fun _ _ => measurableSet_Ioc) hd fun i _ => hi _ _]
  exact setIntegral_mono_set (hi _ _) (ae_of_all _ fun t => integral_nonneg fun _ =>
    add_nonneg (sq_nonneg _) (mul_nonneg hr (sq_nonneg _))) (iUnion₂_subset fun i hi =>
      Ioc_subset_Ioc (hst i hi).1 (hst i hi).2.2).eventuallyLE

/-- **Translated solutions** over an open set. -/
theorem IsPathOn.comp_add_const (h : IsPathOn he u v b r D S U z) (hr : 0 ≤ r)
    (ha : |a| + S' ≤ S) (hS : 0 < S') : IsPathOn he u v b r D S' U fun t => z (t + a) where
  isPathAt t ht y hy := (h.isPathAt _ ((abs_add_le t a).trans_lt (by linarith)) y hy).comp_add_const
  norm_le t ht y hy := h.norm_le _ ((abs_add_le t a).trans_lt (by linarith)) y hy
  integral_le := by
    rw [integral_energy_comp_add_const]
    have h1 := abs_le.1 (show |a| ≤ S - S' by linarith)
    simpa using h.sum_integral_le hr (by linarith [abs_nonneg a]) (I := {()})
      (s := fun _ => -S' + a) (t := fun _ => S' + a)
      (fun _ _ => ⟨by linarith, by linarith, by linarith⟩) (by simp)

/-- **The mass** of a translated path. -/
theorem mass_comp_add_const_le (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hz : IsSmoothFamily z) (hr : 0 ≤ r)
    (ha : |a| + S' ≤ S) (hS : 0 ≤ S') :
    mass he u v r (fun t => z (t + a)) S' U ≤ mass he u v r z S U := by
  have h1 : Continuous fun p : ℝ × Y => r * |1 - ‖alphaPath he u v z p.1 p.2‖ ^ 2| :=
    continuous_const.mul (continuous_const.sub
      ((isSmoothFunctionFamily_alphaPath hdir hv hz).continuous.norm.pow 2)).abs
  have h2 := abs_le.1 (show |a| ≤ S - S' by linarith)
  refine (intervalIntegral.integral_comp_add_right (fun t => ∫ y in U,
    r * |1 - ‖alphaPath he u v z t y‖ ^ 2| ∂frameVolume e) a).trans_le ?_
  exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
    (ae_of_all _ fun t => integral_nonneg fun _ => mul_nonneg hr (abs_nonneg _))
      ((continuous_setIntegral_frameVolume he U ⟨_, h1⟩).intervalIntegrable _ _)

end SeibergWitten.LargeField
