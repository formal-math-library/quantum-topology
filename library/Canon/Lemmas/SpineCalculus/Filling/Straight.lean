/-
Maps that are straight along segments leaving a point.
-/
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.UnitInterval

/-!
# Straightness at a point

A map is straight at a point when short segments from the point go affinely onto segments. Linear
maps are straight, and straightness passes to sums, multiples, maxima and minima and to
composites with linear maps; so functions built from linear ones in this way are straight
everywhere.

## Main results

* `SpineCalculus.Filling.IsStraightAt`: the notion.
* `SpineCalculus.Filling.IsStraightAt.max`, `IsStraightAt.min`: maxima and minima.
-/

open Filter Set
open scoped Topology

namespace SpineCalculus.Filling

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]

/-- The map `g` carries short segments from `p` affinely onto segments. -/
def IsStraightAt (g : E → F) (p : E) : Prop :=
  ∀ᶠ u in 𝓝 (0 : E), ∀ t ∈ Icc (0 : ℝ) 1, g (p + t • u) = g p + t • (g (p + u) - g p)

/-- Constants are straight. -/
theorem isStraightAt_const (c : F) (p : E) : IsStraightAt (fun _ => c) p :=
  Eventually.of_forall fun u t _ => by simp

/-- Linear maps are straight. -/
theorem isStraightAt_linearMap (L : E →ₗ[ℝ] F) (p : E) : IsStraightAt L p :=
  Eventually.of_forall fun u t _ => by simp [map_add, map_smul]

namespace IsStraightAt

variable {g h : E → F} {p : E}

/-- Sums of straight maps are straight. -/
theorem add (hg : IsStraightAt g p) (hh : IsStraightAt h p) :
    IsStraightAt (fun x => g x + h x) p := by
  filter_upwards [hg, hh] with u hu hu' t ht
  simp only [hu t ht, hu' t ht, smul_sub, smul_add]
  abel

/-- Multiples of straight maps are straight. -/
theorem const_smul (c : ℝ) (hg : IsStraightAt g p) : IsStraightAt (fun x => c • g x) p := by
  filter_upwards [hg] with u hu t ht
  simp only [hu t ht, smul_sub, smul_add, smul_comm c t]

/-- A linear map after a straight map is straight. -/
theorem map (L : F →ₗ[ℝ] G) (hg : IsStraightAt g p) : IsStraightAt (fun x => L (g x)) p := by
  filter_upwards [hg] with u hu t ht
  simp only [hu t ht, map_add, map_smul, map_sub]

/-- Finite sums of straight maps are straight. -/
theorem finset_sum {κ : Type*} (s : Finset κ) {g : κ → E → F}
    (hg : ∀ i ∈ s, IsStraightAt (g i) p) : IsStraightAt (fun x => ∑ i ∈ s, g i x) p := by
  filter_upwards [(eventually_all_finset s).2 hg] with u hu t ht
  simp only [Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => by rw [hu i hi t ht]

/-- A straight map after a linear map is straight. -/
theorem comp_linearMap {E' : Type*} [AddCommGroup E'] [Module ℝ E'] [TopologicalSpace E']
    {g : E → F} {L : E' →L[ℝ] E} {q : E'} (hg : IsStraightAt g (L q)) :
    IsStraightAt (fun x => g (L x)) q := by
  have h : Tendsto L (𝓝 0) (𝓝 (0 : E)) := by simpa using L.continuous.tendsto 0
  filter_upwards [h.eventually hg] with u hu t ht
  simp only [map_add, map_smul, hu t ht]

end IsStraightAt

variable [ContinuousSMul ℝ E] [ContinuousAdd E] {g h : E → ℝ} {p : E}

/-- What holds near `p` holds along all short segments from `p`. -/
theorem eventually_forall_mem_Icc {P : E → Prop} (h : ∀ᶠ x in 𝓝 p, P x) :
    ∀ᶠ u in 𝓝 (0 : E), ∀ t ∈ Icc (0 : ℝ) 1, P (p + t • u) := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
  have hc : Continuous fun z : E × ℝ => p + z.2 • z.1 :=
    continuous_const.add (continuous_snd.smul continuous_fst)
  have := hc.tendsto ((0 : E), t)
  simp only [smul_zero, add_zero] at this
  exact this.eventually h

namespace IsStraightAt

/-- The maximum of two straight continuous functions is straight. -/
theorem max (hg : IsStraightAt g p) (hh : IsStraightAt h p) (hgc : ContinuousAt g p)
    (hhc : ContinuousAt h p) : IsStraightAt (fun x => max (g x) (h x)) p := by
  rcases lt_trichotomy (g p) (h p) with hlt | heq | hlt
  · filter_upwards [hh, eventually_forall_mem_Icc (hgc.eventually_lt hhc hlt)] with u hu hlt' t ht
    have h1 := hlt' t ht
    have h2 : g (p + u) < h (p + u) := by simpa using hlt' 1 ⟨zero_le_one, le_rfl⟩
    rw [max_eq_right h1.le, max_eq_right h2.le, max_eq_right hlt.le, hu t ht]
  · filter_upwards [hg, hh] with u hu hu' t ht
    simp only [hu t ht, hu' t ht, ← heq, max_self, max_add_add_left, ← max_sub_sub_right,
      smul_eq_mul, mul_max_of_nonneg _ _ ht.1]
  · filter_upwards [hg, eventually_forall_mem_Icc (hhc.eventually_lt hgc hlt)] with u hu hlt' t ht
    have h1 := hlt' t ht
    have h2 : h (p + u) < g (p + u) := by simpa using hlt' 1 ⟨zero_le_one, le_rfl⟩
    rw [max_eq_left h1.le, max_eq_left h2.le, max_eq_left hlt.le, hu t ht]

/-- The minimum of two straight continuous functions is straight. -/
theorem min (hg : IsStraightAt g p) (hh : IsStraightAt h p) (hgc : ContinuousAt g p)
    (hhc : ContinuousAt h p) : IsStraightAt (fun x => min (g x) (h x)) p := by
  have := ((hg.const_smul (-1)).max (hh.const_smul (-1)) (hgc.const_smul (-1 : ℝ))
    (hhc.const_smul (-1 : ℝ))).const_smul (-1)
  simpa [max_neg_neg] using this

end IsStraightAt

end SpineCalculus.Filling
