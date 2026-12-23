import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.EdgePlace
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.SideTorus

/-!
# Periodic systems of walls

A system of walls about the centres of the grid is periodic when cells that differ by twice an
index carry the same wall. Then the chart, the levels and the places of the edges commute with the
translations by `{0} × 10ℤ²`.

## Main definitions

* `Canon.Smoothing.IsPeriodicWalls`
* `Canon.Smoothing.gridOutside`: space outside all inner cylinders.

## Main results

* `Canon.Smoothing.exists_periodicWalls`
* `Canon.Smoothing.IsPeriodicWalls.exists_eq_of_sideQuot_gridChart_edgePlace_eq`:
  after projection the bands of edges of different classes are disjoint.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Smoothing

attribute [-simp] Cone.planeProj_apply Cone.join_apply

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

theorem cellVec_add_two_mul (k m : Fin 2 → ℤ) :
    cellVec gridCentre (k + 2 * m) = cellVec gridCentre k + sideVec m := by
  rw [cellVec, cellVec, gridCentre_add_two_mul, planeProj_sideVec, sideVec, ← map_add]
  simp

theorem add_sideVec_sub_cellVec (x : E3) (k m : Fin 2 → ℤ) :
    x + sideVec m - cellVec gridCentre (k + 2 * m) = x - cellVec gridCentre k := by
  rw [cellVec_add_two_mul]; abel

theorem cellVec_eq_sub_two_mul (k m : Fin 2 → ℤ) :
    cellVec gridCentre k = cellVec gridCentre (k - 2 * m) + sideVec m := by
  rw [← cellVec_add_two_mul, sub_add_cancel]

theorem endTerm_add_sideVec (x : E3) (m : Fin 2 → ℤ) : endTerm (x + sideVec m) = endTerm x := by
  rw [endTerm, endTerm, PiLp.add_apply, sideVec_apply_zero, add_zero]

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N] {e : (Fin 2 → ℤ) → E3 → N}

/-- Cells that differ by twice an index carry the same wall. -/
def IsPeriodicWalls (W : ∀ k, CellWall (e k)) : Prop :=
  ∀ k m, (W (k + 2 * m)).width = (W k).width ∧ (W (k + 2 * m)).chart = (W k).chart ∧
    (W (k + 2 * m)).term = (W k).term

theorem exists_periodicWalls (he : ∀ k m, e (k + 2 * m) = e k)
    (h : ∀ k, Nonempty (CellWall (e k))) :
    ∃ W : ∀ k, CellWall (e k), IsPeriodicWalls W := by
  let W₁ : ∀ k, CellWall (e k) := fun k => (h k).some
  have hr : ∀ k : Fin 2 → ℤ, e (fun i => k i % 2) = e k := fun k => by
    conv_rhs => rw [show k = (fun i => k i % 2) + 2 * (fun i => k i / 2) from
      funext fun i => by simp [Int.emod_add_mul_ediv]]
    rw [he]
  refine ⟨fun k => hr k ▸ W₁ _, fun k m => ?_⟩
  have hcast : ∀ {f g : E3 → N} (h : f = g) (V : CellWall f),
      (h ▸ V : CellWall g).width = V.width ∧ (h ▸ V : CellWall g).chart = V.chart ∧
        (h ▸ V : CellWall g).term = V.term := by
    intro f g h V
    subst h
    exact ⟨rfl, rfl, rfl⟩
  have hmod : (fun i => (k + 2 * m) i % 2) = fun i => k i % 2 := funext fun i => by
    simp [Int.add_mul_emod_self_left]
  obtain ⟨a₁, a₂, a₃⟩ := hcast (hr (k + 2 * m)) (W₁ fun i => (k + 2 * m) i % 2)
  obtain ⟨b₁, b₂, b₃⟩ := hcast (hr k) (W₁ fun i => k i % 2)
  exact ⟨a₁.trans (by rw [hmod, b₁]), a₂.trans (by rw [hmod, b₂]), a₃.trans (by rw [hmod, b₃])⟩

/-- Space outside all inner cylinders of the cells. -/
def gridOutside : Set E3 :=
  {x | ∀ k, 1 < cylinderRadius (x - cellVec gridCentre k)}

theorem gridOutside_subset_holeFree : gridOutside ⊆ holeFree := fun x hx k _ => by
  simpa [cylinderRadius_sub_cellVec] using hx k

variable (W : ∀ k, CellWall (e k))

/-- The chart on an edge band lies outside the inner cylinders. -/
theorem gridChart_edgePlace_mem (k : Fin 2 → ℤ) (j : Fin 2) {x : E3}
    (hx : x ∈ edgeBand (W k).width (W (k + Pi.single j 1)).width) :
    gridChart gridCentre W (edgePlace k j x) ∈ gridOutside :=
  one_lt_cylinderRadius_gridChart gridCentre_pairwise W (edgePlace_mem_of_mem_edgeBand W k j hx).1
    (edgePlace_mem_of_mem_edgeBand W k j hx).2

theorem edgePlace_add_two_mul (k m : Fin 2 → ℤ) (j : Fin 2) (x : E3) :
    edgePlace (k + 2 * m) j x = edgePlace k j x + sideVec m := by
  rw [edgePlace, edgePlace, cellVec_add_two_mul, add_assoc]

variable {W}

theorem IsPeriodicWalls.width_single (hW : IsPeriodicWalls W) (k m : Fin 2 → ℤ) (j : Fin 2) :
    (W (k + 2 * m + Pi.single j 1)).width = (W (k + Pi.single j 1)).width := by
  rw [add_right_comm]
  exact (hW _ m).1

theorem cellwise_add_sideVec {α : Type*} {d : E3 → α} {f : (Fin 2 → ℤ) → E3 → α} (τ : α → α)
    {m : Fin 2 → ℤ} (hd : ∀ x, d (x + sideVec m) = τ (d x))
    (hf : ∀ k x, f (k + 2 * m) (x + sideVec m) = τ (f k x)) (x : E3) :
    cellwise gridCentre d f (x + sideVec m) = τ (cellwise gridCentre d f x) := by
  by_cases hx : ∃ k, cylinderRadius (x - cellVec gridCentre k) < 5 / 2
  · obtain ⟨k, hk⟩ := hx
    rw [cellwise_of_near gridCentre_pairwise hk, cellwise_of_near gridCentre_pairwise
      (i := k + 2 * m) (by rwa [add_sideVec_sub_cellVec]), hf]
  · push Not at hx
    rw [cellwise_of_far hx, cellwise_of_far fun k => ?_, hd]
    rw [cellVec_eq_sub_two_mul k m, add_sub_add_right_eq_sub]
    exact hx _

namespace IsPeriodicWalls

variable (hW : IsPeriodicWalls W)
include hW

theorem gridTerm_add_sideVec (x : E3) (m : Fin 2 → ℤ) :
    gridTerm gridCentre W (x + sideVec m) = gridTerm gridCentre W x :=
  cellwise_add_sideVec id (fun _ => rfl) (fun k y => by
    rw [add_sideVec_sub_cellVec, (hW k m).2.2, id]) x

theorem gridChart_add_sideVec (x : E3) (m : Fin 2 → ℤ) :
    gridChart gridCentre W (x + sideVec m) = gridChart gridCentre W x + sideVec m := by
  refine cellwise_add_sideVec (· + sideVec m) (fun _ => rfl) (fun k y => ?_) x
  rw [add_sideVec_sub_cellVec, (hW k m).1, (hW k m).2.1]
  split_ifs with h
  · rw [cellVec_add_two_mul, add_assoc]
  · rfl

/-- After projection the charted bands of edges meet only for edges of the same class, at the
same coordinates. -/
theorem exists_eq_of_sideQuot_gridChart_edgePlace_eq {k k' : Fin 2 → ℤ} {j j' : Fin 2} {x x' : E3}
    (hx : x ∈ edgeBand (W k).width (W (k + Pi.single j 1)).width)
    (hx' : x' ∈ edgeBand (W k').width (W (k' + Pi.single j' 1)).width)
    (h : sideQuot (gridChart gridCentre W (edgePlace k j x)) =
      sideQuot (gridChart gridCentre W (edgePlace k' j' x'))) :
    ∃ m, k' = k + 2 * m ∧ j' = j ∧ x' = x ∧
      gridChart gridCentre W (edgePlace k' j' x') =
        gridChart gridCentre W (edgePlace k j x) + sideVec m := by
  obtain ⟨m, hm⟩ := sideQuot_eq_iff.1 h
  have hle : ∀ i, (W i).width ≤ 1 / 2 := fun i => (W i).width_le.trans (by norm_num)
  rw [← hW.gridChart_add_sideVec, ← edgePlace_add_two_mul] at hm
  have hxm : x ∈ edgeBand (W (k + 2 * m)).width (W (k + 2 * m + Pi.single j 1)).width := by
    rwa [hW.width_single, (hW k m).1]
  have he := injOn_gridChart gridCentre_pairwise W
    (edgePlace_mem_of_mem_edgeBand W k' j' hx').1
    (edgePlace_mem_of_mem_edgeBand W _ j hxm).1 hm
  obtain ⟨hk, hj⟩ := eq_of_edgePlace_eq (W k').width_pos (hle _) (W _).width_pos (hle _)
    (W _).width_pos (hle _) (W _).width_pos (hle _) hx'.1 hxm.1 he
  subst hj hk
  exact ⟨m, rfl, rfl, edgePlace_injective _ _ he,
    by rw [he, edgePlace_add_two_mul, hW.gridChart_add_sideVec]⟩

end IsPeriodicWalls

end Canon.Smoothing

end
