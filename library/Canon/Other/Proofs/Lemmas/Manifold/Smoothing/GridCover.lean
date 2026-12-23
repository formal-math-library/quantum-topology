import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.GridPeriod

/-!
# The walls, the ends and the rectangles cover the frontiers of the pieces

Near the walls, the ends and the rims of the rectangles over the lines of the grid the round level
is small and the chart of the walls is defined; the remaining points of these rectangles lie in
thin slabs of the edges. The chart moves points a bounded distance and keeps the slab between the
ends.

## Main definitions

* `Canon.Smoothing.edgeSlab`: a thin slab of an edge, inside the rounded rectangles.

## Main results

* `Canon.Smoothing.frontier_gridPiece_subset_cover`
* `Canon.Smoothing.norm_gridChart_sub_le`, `Canon.Smoothing.abs_le_four_of_gridLevel_pos`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Smoothing

attribute [-simp] Cone.planeProj_apply Cone.join_apply

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The slab of width `d / 2` about the middle slice, where the level is positive. -/
def edgeSlab (a b d : ℝ) : Set E3 :=
  {x | 0 < x 1 ∧ x 1 < 5 ∧ |x 2| < d / 4 ∧ 0 < edgeLevel a b x}

theorem edgeSlab_subset_edgeDomain {a b d : ℝ} (hd : d ≤ 1) : edgeSlab a b d ⊆ edgeDomain a b :=
  fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.1.trans_le (by linarith), by linarith [hx.2.2.2]⟩

theorem isOpen_edgeSlab {a b d : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 2) (hb : 0 < b) (hb' : b ≤ 1 / 2) :
    IsOpen (edgeSlab a b d) := by
  have h1 := (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).continuous
  have h2 := (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).continuous
  exact (isOpen_lt continuous_const h1).inter ((isOpen_lt h1 continuous_const).inter
    ((isOpen_lt h2.abs continuous_const).inter
      (isOpen_lt continuous_const (contDiff_edgeLevel ha ha' hb hb').continuous)))

/-- A point of a slab is not far from the middle of the slice. -/
theorem norm_le_of_mem_edgeSlab {a b d : ℝ} (hd : d ≤ 1) {x : E3} (hx : x ∈ edgeSlab a b d) :
    ‖x‖ ≤ 11 := by
  obtain ⟨h1, h5, h2, hlev⟩ := hx
  have h0 : |x 0| < 5 := by
    by_contra h
    have := wallTerm_nonneg a ‖Cone.planeProj x - 0‖
    have := wallTerm_nonneg b ‖Cone.planeProj x - farCentre‖
    simp only [edgeLevel, wallTermAbout, endTerm] at hlev
    rw [ramp_of_two_le (by linarith)] at hlev
    linarith
  have hsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  nlinarith [norm_nonneg x, sq_abs (x 0), sq_abs (x 2), abs_nonneg (x 0), abs_nonneg (x 2)]

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N] {e : (Fin 2 → ℤ) → E3 → N}
  (W : ∀ k, CellWall (e k))

theorem roundLevel_nonpos_of_four_le {x : E3} (h : 4 ≤ |x 0|) :
    roundLevel gridCentre W x ≤ 0 := by
  have := monotone_ramp (show (1 : ℝ) ≤ |x 0| - 3 by linarith)
  rw [ramp_one] at this
  rw [roundLevel, endTerm]
  linarith [roundTerm_nonneg gridCentre_pairwise W x]

/-- Where the level is positive the height is less than four. -/
theorem abs_le_four_of_gridLevel_pos {y : E3} (h : 0 < gridLevel gridCentre W y) : |y 0| ≤ 4 := by
  by_contra h4
  rw [not_le] at h4
  have := monotone_ramp (show (1 : ℝ) ≤ |y 0| - 3 by linarith)
  rw [ramp_one] at this
  rw [gridLevel, gridTerm_eq_roundTerm_end gridCentre_pairwise W (by linarith), endTerm] at h
  linarith [roundTerm_nonneg gridCentre_pairwise W y]

/-- The chart keeps the height below four. -/
theorem abs_gridChart_le_four {x : E3} (hx : x ∈ gridDomain gridCentre W) (h : |x 0| ≤ 4) :
    |gridChart gridCentre W x 0| ≤ 4 := by
  rcases le_or_gt (11 / 5) |x 0| with ht | ht
  · rwa [gridChart_end gridCentre_pairwise W ht]
  rcases hx with hx | ⟨i, hi⟩
  · linarith
  by_contra hbig
  rw [gridChart_band gridCentre_pairwise W hi, PiLp.add_apply, cellVec_zero, add_zero] at hbig
  have := (W i).chart_eq_self_of_image_end hi (by linarith)
  rw [this, PiLp.sub_apply, cellVec_zero, sub_zero] at hbig
  exact hbig h

/-- The chart moves points a bounded distance. -/
theorem norm_gridChart_sub_le {x : E3} (hx : x ∈ gridDomain gridCentre W) :
    ‖gridChart gridCentre W x - x‖ ≤ 9 := by
  rcases le_or_gt (11 / 5) |x 0| with ht | ht
  · rw [gridChart_end gridCentre_pairwise W ht, sub_self, norm_zero]; norm_num
  rcases hx with hx | ⟨i, hi⟩
  · linarith
  rw [gridChart_band gridCentre_pairwise W hi]
  set y := x - cellVec gridCentre i with hy
  have hy0 : |y 0| < 11 / 5 := by rwa [hy, PiLp.sub_apply, cellVec_zero, sub_zero]
  have h0 : |(W i).chart y 0| < 11 / 5 := by
    by_contra hbig
    rw [(W i).chart_eq_self_of_image_end hi (not_lt.1 hbig)] at hbig
    exact hbig hy0
  rw [show (W i).chart y + cellVec gridCentre i - x = (W i).chart y - y by rw [hy]; abel]
  have h1 := cylinderRadius_eq _ ▸ ((W i).mapsTo_chart hi).2
  have h2 := cylinderRadius_eq _ ▸ (lt_two_of_mem_band W hi).2
  have hnorm : ∀ v : E3, ‖v‖ ≤ |v 0| + ‖Cone.planeProj v‖ := fun v => by
    have hsq : ‖v‖ ^ 2 = |v 0| ^ 2 + ‖Cone.planeProj v‖ ^ 2 := by
      simp [Cone.planeProj_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
      ring
    nlinarith [norm_nonneg v, norm_nonneg (Cone.planeProj v), abs_nonneg (v 0)]
  linarith [norm_sub_le ((W i).chart y) y, hnorm y, hnorm ((W i).chart y)]

/-- The frontiers of the pieces lie where the chart is defined and the level is small, or in the
slabs of the edges. -/
theorem frontier_gridPiece_subset_cover {μ : ℝ} (hμ : 0 < μ) (hμ' : μ ≤ 1)
    {d : (Fin 2 → ℤ) → Fin 2 → ℝ} (hd : ∀ k j, 0 < d k j)
    (i : (Fin 2 → ℤ) ⊕ (Fin 2 → ℤ)) :
    frontier (gridPiece i) ⊆ gridDomain gridCentre W ∩ {x | roundLevel gridCentre W x < μ} ∪
      ⋃ k, ⋃ j, edgePlace k j '' edgeSlab (W k).width (W (k + Pi.single j 1)).width (d k j) := by
  intro x hx
  rcases frontier_gridPiece_subset i hx with (h4 | ⟨-, k, hk⟩) | ⟨-, ⟨j, n, hj⟩, hout⟩
  · exact .inl ⟨.inl (by rw [h4]; norm_num),
      (roundLevel_nonpos_of_four_le W h4.ge).trans_lt hμ⟩
  · rw [← cylinderRadius_sub_cellVec] at hk
    refine .inl ⟨.inr ⟨k, roundWall_subset_wallBand (W k).width_pos hk⟩, ?_⟩
    show roundLevel gridCentre W x < μ
    rw [roundLevel, roundTerm_of_near gridCentre_pairwise W (i := k) (by linarith), hk, wallTerm,
      sub_self, zero_div, sub_zero, ramp_one, endTerm]
    linarith [ramp_nonneg (|x 0| - 3)]
  by_cases hμx : roundLevel gridCentre W x < μ
  · refine .inl ⟨?_, hμx⟩
    rcases lt_or_ge (11 / 5) |x 0| with ht | ht
    · exact .inl ht
    rw [roundLevel, endTerm, ramp_of_nonpos (by linarith)] at hμx
    refine .inr (exists_band_of_roundTerm gridCentre_pairwise W ⟨by linarith, ?_⟩)
    by_cases hnear : ∃ l, cylinderRadius (x - cellVec gridCentre l) < 5 / 2
    · obtain ⟨l, hl⟩ := hnear
      rw [roundTerm_of_near gridCentre_pairwise W hl, wallTerm]
      refine (monotone_ramp (show _ ≤ (1 : ℝ) from sub_le_self _
        (div_nonneg ?_ (W l).width_pos.le))).trans_lt (by rw [ramp_one]; norm_num)
      rw [cylinderRadius_sub_cellVec]
      linarith [hout l]
    · push Not at hnear
      rw [roundTerm, cellwise_of_far hnear]
      norm_num
  · refine .inr ?_
    rw [not_lt] at hμx
    set i' := j.rev
    set c0 : Fin 2 → ℝ := ![-3 / 2, 0] with hc0
    set m := ⌊(Cone.planeProj x i' - c0 i') / 5⌋
    let k : Fin 2 → ℤ := fun l => if l = i' then m else n
    have hki : k i' = m := if_pos rfl
    have hkj : k j = n := if_neg (fin_two_rev_ne j).symm
    let p : E3 := !₂[x 0, Cone.planeProj x i' - gridCentre k i', 0]
    have hp : edgePlace k i' p = x := by
      obtain ⟨h1, h2⟩ := planeProj_edgePlace k i' p
      have hplane : Cone.planeProj (edgePlace k i' p) = Cone.planeProj x := by
        ext l
        rcases eq_or_eq_rev l i' with rfl | r
        · rw [h1]; simp [p]
        · rw [r, h2]
          rw [show i'.rev = j from Fin.rev_rev j, gridCentre_apply, hkj, hj]
          simp [p, hc0]
      rw [← Cone.join_planeProj (edgePlace k i' p), ← Cone.join_planeProj x, hplane,
        edgePlace_apply_zero]
      simp [p]
    have hfl := Int.floor_le ((Cone.planeProj x i' - c0 i') / 5)
    have hlt := Int.lt_floor_add_one ((Cone.planeProj x i' - c0 i') / 5)
    rw [le_div_iff₀ (by norm_num)] at hfl
    rw [div_lt_iff₀ (by norm_num)] at hlt
    have hp1 : p 1 = Cone.planeProj x i' - (c0 i' + 5 * m) := by
      simp [p, gridCentre_apply, hki, hc0]
    have h5 : p 1 < 5 := by rw [hp1]; linarith
    have h0 : 0 ≤ p 1 := by rw [hp1]; linarith
    have hpos : 0 < p 1 := by
      refine h0.lt_of_ne fun h => ?_
      have hsq := sq_cylinderRadius_edgePlace k k i' p
      rw [hp, ← h, show p 2 = 0 by simp [p]] at hsq
      simp only [sub_self, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero, sq_eq_zero_iff] at hsq
      rw [cylinderRadius_sub_cellVec] at hsq
      linarith [hout k]
    refine mem_iUnion₂.2 ⟨k, i', p, ⟨hpos, h5, ?_, ?_⟩, hp⟩
    · rw [show p 2 = 0 by simp [p], abs_zero]
      linarith [hd k i']
    · rw [← roundLevel_edgePlace W k i' hpos h5 (by simp [p]), hp]
      linarith

end Canon.Smoothing

end
