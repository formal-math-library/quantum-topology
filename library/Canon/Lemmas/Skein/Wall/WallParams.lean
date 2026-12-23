/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.VerticalShift
import Canon.Lemmas.Skein.Wall.WallHeights
import Canon.Lemmas.Skein.Wall.WallGap

/-!
# The wall parameters of a germ of a tangle

The wall points of the cores of a germ of a tangle are listed once each by the wall parameters
(`Skein.KRel.wallParams`): pairs of a component and a parameter, in `[0, 1)` on the closed cores.
Distinct heights on the wall, for the germ and for its vertical shifts in a wall chart, are read
on this list.

## Main results

* `Skein.KRel.IsTangleGerm.exists_wallParams_sameParam`: every wall point is the point of a wall
  parameter.
* `Skein.KRel.eq_of_sameParam_of_mem_wallParams`: wall parameters with the same point are equal.
* `Skein.KRel.IsTangleGerm.hasDistinctWallHeights_vertShift_iff`: distinct heights on the wall
  after a vertical shift, as a condition on the pairs of wall parameters of the given germ.
* `Skein.KRel.IsWallChart.eq_of_fibreInv_core_eq`: different wall parameters over the domain of a
  wall chart have different points in the coordinates of the chart.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {W X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- Every wall point of the cores of a germ of a tangle is the same point of the tangle as a
wall parameter. -/
theorem IsTangleGerm.exists_wallParams_sameParam (hg : IsTangleGerm I X c a)
    {k : Fin n ⊕ Fin m} {s : ℝ} (hs : s ∈ coreDom (n := n) (m := m) k)
    (hw : (core c a k s).1 ∈ W) : ∃ p : wallParams W c a, SameParam k p.1.1 s p.1.2 := by
  rcases k with i | j
  · have hsame : SameParam (n := n) (m := m) (Sum.inl i) (Sum.inl i) s (Int.fract s) := by
      refine ⟨rfl, Or.inr ⟨rfl, -⌊s⌋, ?_⟩⟩
      rw [Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor]
    refine ⟨⟨(Sum.inl i, Int.fract s), ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩,
      fun _ => Int.fract_lt_one s, ?_⟩, hsame⟩
    rw [← hsame.core_eq hg]
    exact hw
  · exact ⟨⟨(Sum.inr j, s), hs, fun h => absurd h (by simp), hw⟩, SameParam.rfl⟩

omit [TopologicalSpace S] in
/-- Two wall parameters which are the same point of the tangle are equal. -/
theorem eq_of_sameParam_of_mem_wallParams {p p' : (Fin n ⊕ Fin m) × ℝ}
    (hp : p ∈ wallParams W c a) (hp' : p' ∈ wallParams W c a)
    (h : SameParam p.1 p'.1 p.2 p'.2) : p = p' := by
  obtain ⟨hk, h | ⟨hleft, z, hz⟩⟩ := h
  · exact Prod.ext hk h
  · refine Prod.ext hk ?_
    have h1 : p.2 < 1 := hp.2.1 hleft
    have h2 : p'.2 < 1 := hp'.2.1 (hk ▸ hleft)
    have h3 : (0 : ℝ) ≤ p.2 := hp.1.1
    have h4 : (0 : ℝ) ≤ p'.2 := hp'.1.1
    have hz1 : (z : ℝ) < 1 := by linarith
    have hz2 : (-1 : ℝ) < z := by linarith
    have hz0 : z = 0 := by
      have h5 : z < 1 := by exact_mod_cast hz1
      have h6 : -1 < z := by exact_mod_cast hz2
      omega
    rw [hz, hz0, Int.cast_zero, add_zero]

/-- **Distinct heights on the wall after a vertical shift**, read on the wall parameters of the
given germ: the shift does not change the wall points, and raises the point `x` by
`shiftAt ψ D x`. -/
theorem IsTangleGerm.hasDistinctWallHeights_vertShift_iff (hg : IsTangleGerm I X c a)
    (ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ) (D : EuclideanSpace ℝ (Fin 3) → ℝ) :
    HasDistinctWallHeights W (fun i q => vertShift ψ D (c i q))
        (fun j q => vertShift ψ D (a j q)) ↔
      ∀ p p' : wallParams W c a, p ≠ p' →
        connectedComponentIn W (core c a p.1.1 p.1.2).1 =
          connectedComponentIn W (core c a p'.1.1 p'.1.2).1 →
        (core c a p.1.1 p.1.2).2 + shiftAt ψ D (core c a p.1.1 p.1.2) ≠
          (core c a p'.1.1 p'.1.2).2 + shiftAt ψ D (core c a p'.1.1 p'.1.2) := by
  constructor
  · intro h p p' hne hR heq
    have hsame := h p.1.1 p'.1.1 p.1.2 (mem_coreDom_of_mem_wallParams p.2) p'.1.2
      (mem_coreDom_of_mem_wallParams p'.2) (by rw [core_vertShift_fst]; exact p.2.2.2)
      (by rw [core_vertShift_fst]; exact p'.2.2.2)
      (by rw [core_vertShift_fst, core_vertShift_fst]; exact hR)
      (by rw [core_vertShift_snd, core_vertShift_snd]; exact heq)
    exact hne (Subtype.ext (eq_of_sameParam_of_mem_wallParams p.2 p'.2 hsame))
  · intro h k k' s hs s' hs' hw hw' hcomp hheq
    rw [core_vertShift_fst] at hw hw'
    rw [core_vertShift_fst, core_vertShift_fst] at hcomp
    rw [core_vertShift_snd, core_vertShift_snd] at hheq
    obtain ⟨p, hp⟩ := hg.exists_wallParams_sameParam hs hw
    obtain ⟨p', hp'⟩ := hg.exists_wallParams_sameParam hs' hw'
    rw [hp.core_eq hg, hp'.core_eq hg] at hcomp hheq
    by_contra hns
    exact h p p' (fun hpp => hns (hp.trans (hpp ▸ hp'.symm))) hcomp hheq

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] {o : Manifold.Orientation I S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}

/-- Different wall parameters over the domain of a wall chart have different points in the
coordinates of the chart. -/
theorem IsWallChart.eq_of_fibreInv_core_eq (hψ : IsWallChart o W e ψ)
    (hg : IsTangleGerm I X c a) {p p' : (Fin n ⊕ Fin m) × ℝ} (hp : p ∈ wallParams W c a)
    (hp' : p' ∈ wallParams W c a) (hsrc : (core c a p.1 p.2).1 ∈ e.source)
    (hsrc' : (core c a p'.1 p'.2).1 ∈ e.source)
    (h : Fibred.fibreInv ψ (core c a p.1 p.2) = Fibred.fibreInv ψ (core c a p'.1 p'.2)) :
    p = p' := by
  have h1 : core c a p.1 p.2 = core c a p'.1 p'.2 := by
    rw [← hψ.isFibreChart.apply_fibreInv (hψ.mem_range_iff.2 hsrc), h,
      hψ.isFibreChart.apply_fibreInv (hψ.mem_range_iff.2 hsrc')]
  exact eq_of_sameParam_of_mem_wallParams hp hp'
    (hg.sameParam_of_core_eq (mem_coreDom_of_mem_wallParams hp)
      (mem_coreDom_of_mem_wallParams hp') h1)

end Skein.KRel
