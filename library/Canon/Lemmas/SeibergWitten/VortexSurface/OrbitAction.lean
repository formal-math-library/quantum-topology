/-
The action of orbit sets that consist of the cores of tubes.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Action
import Canon.Lemmas.SeibergWitten.VortexLine.VortexModel
import Canon.Lemmas.SeibergWitten.VortexSurface.TubeFlow
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitAction.Basic

/-!
# The action of sets of cores

## Main result

* `SeibergWitten.VortexSurface.action_eq_sum_period`: the action of an orbit set that consists of
  the cores of disjoint linear tubes.
-/

open EmbeddedContact Manifold Manifold3 Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexSurface

open VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {ι : Type*} {T : ι → LinearTube e}

/-- Disjoint tubes have different cores. -/
theorem injective_orbit [IsManifold (𝓡 3) ∞ Y]
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius)) :
    Function.Injective fun i => (T i).orbit := fun i j (h : (T i).orbit = (T j).orbit) => by
  by_contra hij
  have h0 (i : ι) : ‖((0 : ℝ), (0 : ℂ)).2‖ < (T i).radius := by simpa using (T i).radius_pos
  have h1 : T i (0, 0) ∈ (T j).orbit := h ▸ ⟨(0, 0), rfl, rfl⟩
  obtain ⟨p, hp, h2⟩ := h1
  refine disjoint_left.1 (hd hij) ⟨_, h0 i, rfl⟩ ⟨p, ?_, h2⟩
  rw [mem_ofPred_eq, (hp : p.2 = 0), norm_zero]
  exact (T j).radius_pos

variable [IsManifold (𝓡 3) ∞ Y] [Fintype ι] {q : Set Y →₀ ℕ}

/-- A set of cores is the sum of its multiples. -/
theorem eq_sum_single
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hq : ∀ C ∈ q.support, ∃ i, C = (T i).orbit) :
    q = ∑ i, Finsupp.single (T i).orbit (q (T i).orbit) := by
  classical
  ext C
  rw [Finsupp.finsetSum_apply]
  by_cases hC : C ∈ q.support
  · obtain ⟨i, rfl⟩ := hq C hC
    rw [Finset.sum_eq_single i (fun j _ hj => Finsupp.single_eq_of_ne
      fun h => hj (injective_orbit hd h.symm)) (by simp), Finsupp.single_eq_same]
  · rw [Finsupp.notMem_support_iff] at hC
    rw [hC]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    rw [Finsupp.single_apply]
    split_ifs with h
    · rw [h, hC]
    · rfl

variable [T2Space Y] {o : Manifold.Orientation (𝓡 3) Y}
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} (hα : IsContactForm o α)
  (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
  (hT : ∀ i t, IsReebVector α (T i (t, 0)) (e 0 (T i (t, 0))))
include hα hd hT

/-- The action of a set of cores. -/
theorem action_eq_sum_period (hq : ∀ C ∈ q.support, ∃ i, C = (T i).orbit) :
    action α q = ∑ i, q (T i).orbit * (T i).period := by
  conv_lhs => rw [eq_sum_single hd hq]
  rw [action_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : range (fun t => T i (t, 0)) = (T i).orbit := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨(t, 0), rfl, rfl⟩
    · rintro ⟨⟨t, w⟩, hw, rfl⟩
      exact ⟨t, congrArg (fun w => T i (t, w)) hw.symm⟩
  rw [← h, action_single hα (LinearTube.isReebOrbit_of_forall (hT i))]

end SeibergWitten.VortexSurface
