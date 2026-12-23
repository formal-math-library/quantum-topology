/-
Segments across an affine level in a tetrahedron.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.Fibres
import Canon.Lemmas.NormalSurfaces.Crushing.LevelMove

/-!
# Segments across a level

The moved point of `NormalSurfaces.levelMove`, read in the tetrahedron.  As the value runs through
an interval the point runs straight, its vanishing coordinates stay, and it is known from the
proportions of the coordinates on either side; so two levels that split a point alike have the
same segment through it.

## Main results

* `NormalSurfaces.levelPoint`.
* `NormalSurfaces.IsLevelSplit.segPoint_levelPoint`: the segment is straight.
* `NormalSurfaces.IsLevelSplit.relabelPoint_levelPoint`: levels that split a point alike have the
  same segments, after relabelling.

This file contains lemmas and auxiliary definitions only.
-/

open Set NormalSurface TetrahedralGluing

noncomputable section

namespace NormalSurfaces

variable (G : Finset (Fin 4)) (w : Fin 4 → ℝ)

open Classical in
/-- The point with the value `c` on the segment through `y`, or `y` where there is none. -/
def levelPoint (c : ℝ) (y : stdSimplex ℝ (Fin 4)) : stdSimplex ℝ (Fin 4) :=
  if h : levelMove G w c y ∈ stdSimplex ℝ (Fin 4) then ⟨_, h⟩ else y

variable {G w} {h c c' : ℝ} {y z : stdSimplex ℝ (Fin 4)}

/-- A value strictly inside is taken off both sides. -/
theorem IsLevelSplit.masses_pos (hs : IsLevelSplit G w h)
    (hy : ∑ i, (y : Fin 4 → ℝ) i * w i ∈ Ioo 0 h) :
    0 < ∑ i ∈ G, (y : Fin 4 → ℝ) i ∧ 0 < ∑ i ∈ Gᶜ, (y : Fin 4 → ℝ) i :=
  hs.sides_pos (coord_nonneg y) (coord_sum y) hy

/-- The coordinates of the point. -/
theorem IsLevelSplit.coe_levelPoint (hs : IsLevelSplit G w h)
    (hy : ∑ i, (y : Fin 4 → ℝ) i * w i ∈ Ioo 0 h) (hc : c ∈ Ioo 0 h) :
    (levelPoint G w c y : Fin 4 → ℝ) = levelMove G w c y := by
  obtain ⟨hu, hv⟩ := hs.masses_pos hy
  have hm : levelMove G w c y ∈ stdSimplex ℝ (Fin 4) :=
    hs.levelMove_mem (coord_nonneg y) hu hv (Ioo_subset_Icc_self hc)
  simp only [levelPoint, dif_pos hm]
  rfl

/-- The value at the point. -/
theorem IsLevelSplit.sum_levelPoint (hs : IsLevelSplit G w h)
    (hy : ∑ i, (y : Fin 4 → ℝ) i * w i ∈ Ioo 0 h) (hc : c ∈ Ioo 0 h) :
    ∑ i, (levelPoint G w c y : Fin 4 → ℝ) i * w i = c := by
  rw [hs.coe_levelPoint hy hc]
  exact hs.sum_levelMove (coord_nonneg y) (hs.masses_pos hy).1 (hs.masses_pos hy).2

/-- A point is the point of its own value. -/
theorem IsLevelSplit.levelPoint_self (hs : IsLevelSplit G w h)
    (hy : ∑ i, (y : Fin 4 → ℝ) i * w i ∈ Ioo 0 h) :
    levelPoint G w (∑ i, (y : Fin 4 → ℝ) i * w i) y = y :=
  stdSimplex.ext ((hs.coe_levelPoint hy hy).trans
    (hs.levelMove_self (coord_nonneg y) (coord_sum y) (hs.masses_pos hy).1 (hs.masses_pos hy).2))

/-- All points of a segment have the same segment. -/
theorem IsLevelSplit.levelPoint_levelPoint (hs : IsLevelSplit G w h)
    (hy : ∑ i, (y : Fin 4 → ℝ) i * w i ∈ Ioo 0 h) (hc : c ∈ Ioo 0 h) (hc' : c' ∈ Ioo 0 h) :
    levelPoint G w c (levelPoint G w c' y) = levelPoint G w c y := by
  have hy' : ∑ i, (levelPoint G w c' y : Fin 4 → ℝ) i * w i ∈ Ioo 0 h := by
    rw [hs.sum_levelPoint hy hc']
    exact hc'
  refine stdSimplex.ext ?_
  rw [hs.coe_levelPoint hy' hc, hs.coe_levelPoint hy hc, hs.coe_levelPoint hy hc']
  exact hs.levelMove_levelMove (coord_nonneg y) (hs.masses_pos hy).1 (hs.masses_pos hy).2 hc'
    (Ioo_subset_Icc_self hc)

/-- A coordinate vanishes along a whole segment. -/
theorem IsLevelSplit.levelPoint_eq_zero_iff (hs : IsLevelSplit G w h)
    (hy : ∑ i, (y : Fin 4 → ℝ) i * w i ∈ Ioo 0 h) (hc : c ∈ Ioo 0 h) (i : Fin 4) :
    (levelPoint G w c y : Fin 4 → ℝ) i = 0 ↔ (y : Fin 4 → ℝ) i = 0 := by
  have key : ∀ {c : ℝ} {y : stdSimplex ℝ (Fin 4)},
      ∑ j, (y : Fin 4 → ℝ) j * w j ∈ Ioo 0 h → c ∈ Ioo 0 h → (y : Fin 4 → ℝ) i = 0 →
        (levelPoint G w c y : Fin 4 → ℝ) i = 0 := fun hy hc h0 => by
    rw [hs.coe_levelPoint hy hc, levelMove, h0, zero_mul]
  refine ⟨fun h0 => ?_, key hy hc⟩
  have := key (y := levelPoint G w c y) (c := ∑ j, (y : Fin 4 → ℝ) j * w j)
    (by rwa [hs.sum_levelPoint hy hc]) hy h0
  rwa [hs.levelPoint_levelPoint hy hy hc, hs.levelPoint_self hy] at this

/-- On one side the proportions do not change. -/
theorem IsLevelSplit.levelPoint_mul_comm (hs : IsLevelSplit G w h)
    (hy : ∑ i, (y : Fin 4 → ℝ) i * w i ∈ Ioo 0 h) (hc : c ∈ Ioo 0 h) {i j : Fin 4}
    (hij : i ∈ G ↔ j ∈ G) :
    (levelPoint G w c y : Fin 4 → ℝ) i * (y : Fin 4 → ℝ) j =
      (levelPoint G w c y : Fin 4 → ℝ) j * (y : Fin 4 → ℝ) i := by
  rw [hs.coe_levelPoint hy hc]
  simp only [levelMove, hij]
  ring

/-- **The segment is unique**: only the moved point has the value and the proportions of `y` on
either side. -/
theorem IsLevelSplit.eq_levelPoint (hs : IsLevelSplit G w h)
    (hy : ∑ i, (y : Fin 4 → ℝ) i * w i ∈ Ioo 0 h) (hc : c ∈ Ioo 0 h)
    (hprop : ∀ i j, (i ∈ G ↔ j ∈ G) →
      (z : Fin 4 → ℝ) i * (y : Fin 4 → ℝ) j = (z : Fin 4 → ℝ) j * (y : Fin 4 → ℝ) i)
    (hz : ∑ i, (z : Fin 4 → ℝ) i * w i = c) : z = levelPoint G w c y := by
  obtain ⟨hu, hv⟩ := hs.masses_pos hy
  refine stdSimplex.ext ?_
  rw [hs.coe_levelPoint hy hc]
  refine hs.eq_levelMove (coord_nonneg y) hu hv
    (α := (∑ j ∈ G, (z : Fin 4 → ℝ) j) / ∑ j ∈ G, (y : Fin 4 → ℝ) j)
    (β := (∑ j ∈ Gᶜ, (z : Fin 4 → ℝ) j) / ∑ j ∈ Gᶜ, (y : Fin 4 → ℝ) j)
    (fun i => ?_) (coord_sum z) hz
  split_ifs with hi
  · rw [mul_div_assoc', eq_div_iff hu.ne', Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => by rw [hprop i j (iff_of_true hi hj), mul_comm]
  · rw [mul_div_assoc', eq_div_iff hv.ne', Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => by
      rw [hprop i j (iff_of_false hi (Finset.mem_compl.1 hj)), mul_comm]

/-- The segment is straight, its value growing linearly. -/
theorem IsLevelSplit.segPoint_levelPoint (hs : IsLevelSplit G w h)
    (hy : ∑ i, (y : Fin 4 → ℝ) i * w i ∈ Ioo 0 h) (hc : c ∈ Ioo 0 h) (hc' : c' ∈ Ioo 0 h)
    (s : unitInterval) :
    segPoint (levelPoint G w c y) (levelPoint G w c' y) s =
      levelPoint G w ((1 - (s : ℝ)) * c + s * c') y := by
  refine hs.eq_levelPoint hy ?_ (fun i j hij => ?_) ?_
  · exact (convex_Ioo (0 : ℝ) h) hc hc' (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel 1 _)
  · simp only [segPoint_apply]
    linear_combination (1 - (s : ℝ)) * hs.levelPoint_mul_comm hy hc hij +
      (s : ℝ) * hs.levelPoint_mul_comm hy hc' hij
  · calc ∑ i, (segPoint (levelPoint G w c y) (levelPoint G w c' y) s : Fin 4 → ℝ) i * w i
        = (1 - (s : ℝ)) * ∑ i, (levelPoint G w c y : Fin 4 → ℝ) i * w i +
            (s : ℝ) * ∑ i, (levelPoint G w c' y : Fin 4 → ℝ) i * w i := by
          simp only [segPoint_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [hs.sum_levelPoint hy hc, hs.sum_levelPoint hy hc']

/-- Different values give different points. -/
theorem IsLevelSplit.levelPoint_ne (hs : IsLevelSplit G w h)
    (hy : ∑ i, (y : Fin 4 → ℝ) i * w i ∈ Ioo 0 h) (hc : c ∈ Ioo 0 h) (hc' : c' ∈ Ioo 0 h)
    (hne : c ≠ c') : levelPoint G w c y ≠ levelPoint G w c' y := fun e =>
  hne (by rw [← hs.sum_levelPoint hy hc, e, hs.sum_levelPoint hy hc'])

/-- **Levels that split a point alike have the same segments**, after relabelling. -/
theorem IsLevelSplit.relabelPoint_levelPoint {G' : Finset (Fin 4)} {w' : Fin 4 → ℝ} {h' : ℝ}
    (π : Equiv.Perm (Fin 4)) (hs : IsLevelSplit G w h)
    (hy : ∑ i, (y : Fin 4 → ℝ) i * w i ∈ Ioo 0 h) (hc : c ∈ Ioo 0 h)
    (hs' : IsLevelSplit G' w' h')
    (hy' : ∑ i, (relabelPoint π y : Fin 4 → ℝ) i * w' i ∈ Ioo 0 h') (hc' : c' ∈ Ioo 0 h')
    (hside : ∀ i j, (y : Fin 4 → ℝ) (π i) ≠ 0 → (y : Fin 4 → ℝ) (π j) ≠ 0 →
      (i ∈ G' ↔ j ∈ G') → (π i ∈ G ↔ π j ∈ G))
    (hlev : ∑ i, (relabelPoint π (levelPoint G w c y) : Fin 4 → ℝ) i * w' i = c') :
    relabelPoint π (levelPoint G w c y) = levelPoint G' w' c' (relabelPoint π y) := by
  refine hs'.eq_levelPoint hy' hc' (fun i j hij => ?_) hlev
  simp only [relabelPoint_apply]
  by_cases hi : (y : Fin 4 → ℝ) (π i) = 0
  · rw [hi, (hs.levelPoint_eq_zero_iff hy hc _).2 hi, zero_mul, mul_zero]
  by_cases hj : (y : Fin 4 → ℝ) (π j) = 0
  · rw [hj, (hs.levelPoint_eq_zero_iff hy hc _).2 hj, zero_mul, mul_zero]
  exact hs.levelPoint_mul_comm hy hc (hside i j hi hj hij)

/-- The point depends continuously on the point that is moved. -/
theorem IsLevelSplit.continuousOn_levelPoint (hs : IsLevelSplit G w h) (hc : c ∈ Ioo 0 h) :
    ContinuousOn (levelPoint G w c) {y | ∑ i, (y : Fin 4 → ℝ) i * w i ∈ Ioo 0 h} := by
  rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
  refine ContinuousOn.congr ?_ fun y hy => hs.coe_levelPoint hy hc
  refine continuousOn_levelMove.comp
    (continuous_const.prodMk continuous_subtype_val).continuousOn fun y hy => ?_
  exact (hs.moveDet_pos (coord_nonneg y) (hs.masses_pos hy).1 (hs.masses_pos hy).2).ne'

end NormalSurfaces
