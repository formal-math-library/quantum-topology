/-
The strips along the sides of the central regions.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.SideLine

/-!
# The strips along the sides

A rim label names a side of a central region: the side along an edge of a region without squares
or along the near edge of a prism, and the side along a rectangle of a prism.  Near it the
margin `NormalSurfaces.sideMargin` is small, and through each point goes the straight segment on
which the margin and the proportions inside the two moving groups of corners are constant; it
runs from the level `η` above the disc at the one end to that at the other.

## Main results

* `NormalSurfaces.IsFlatCoordinates.exists_eq_segPoint` and its companions: the segments.
* `NormalSurfaces.IsFlatCoordinates.side_rimAcross`: they agree on glued faces.
* `NormalSurfaces.IsFlatCoordinates.eq_of_mem_sideRegion`: different sides are disjoint.
-/

open Set Equiv NormalSurface TetrahedralGluing

noncomputable section

namespace NormalSurfaces

variable {τ : Type} {x : τ × Fin 10 → ℕ} {q : τ → Option (Fin 3)}
  {g : TetrahedralGluing τ} {L : RimLabel τ} {η ε : ℝ}

variable {y : stdSimplex ℝ (Fin 4)}

/-- The times of the two ends are inside and in order. -/
theorem IsFlatCoordinates.sideTime_mem (hx : IsFlatCoordinates g x)
    (hc : IsSquareChoice x q) (hm : IsMargin x η ε) (hy : y ∈ sideRegion x q η ε L) :
    0 < sideTime x q η L y ∧ sideTime x q η L y < 1 - sideTime x q η (rimOther L) y ∧
      1 - sideTime x q η (rimOther L) y < 1 := by
  have key : ∀ {L : RimLabel τ}, y ∈ sideRegion x q η ε L → 0 < sideTime x q η L y ∧
      sideTime x q η L y < 1 ∧
      sideSlack x q L (sideLine q L (y : Fin 4 → ℝ) (sideTime x q η L y)) = η := by
    intro L hy
    have h0 := hx.sideSlack_sidePure_lt hc hm hy
    have h1 := hx.lt_sideSlack_sidePure hc hm hy
    refine ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith), ?_⟩
    rw [sideLine, sideSlack_lineMap, sideTime]
    field_simp [(sub_pos.2 (h0.trans h1)).ne']
    ring
  obtain ⟨hp, -, he⟩ := key hy
  have hy' : y ∈ sideRegion x q η ε (rimOther L) := by rwa [sideRegion_rimOther]
  obtain ⟨hp', hlt', he'⟩ := key hy'
  obtain ⟨ha, hb⟩ := hx.sum_sideGroup_pos hc hm hy
  refine ⟨hp, ?_, by linarith⟩
  by_contra! hle
  -- between the two times the slacks would add up to less than one
  set θ := 1 - sideTime x q η (rimOther L) y
  have h2 : sideSlack x q L (sideLine q L (y : Fin 4 → ℝ) θ) ≤ η := by
    rcases hle.eq_or_lt with h | h
    · rw [h, he]
    · exact (not_le.1 fun hc' => h.not_ge ((hx.le_sideSlack_sideLine_iff hc hm hy).1 hc')).le
  rw [sideLine_rimOther] at he'
  have h : 0 ≤ θ := by simp only [θ]; linarith
  have h3 := hx.one_le_sideSlack_add (q := q) (L := L)
    ⟨_, sideLine_mem_stdSimplex (θ := θ) ha hb y.2 h (by simp only [θ]; linarith)⟩
  change 1 ≤ sideSlack x q L (sideLine q L y θ) + sideSlack x q (rimOther L) (sideLine q L y θ)
    at h3
  linarith [hm.eta_lt]

/-- **The part of a line in the strip lies between the times of its ends.** -/
theorem IsFlatCoordinates.sideLine_mem_sideRegion_iff (hx : IsFlatCoordinates g x)
    (hc : IsSquareChoice x q) (hm : IsMargin x η ε) (hy : y ∈ sideRegion x q η ε L)
    {z : stdSimplex ℝ (Fin 4)} {θ : ℝ} (hz : (z : Fin 4 → ℝ) = sideLine q L y θ) :
    z ∈ sideRegion x q η ε L ↔
      θ ∈ Icc (sideTime x q η L y) (1 - sideTime x q η (rimOther L) y) := by
  have hy' : y ∈ sideRegion x q η ε (rimOther L) := by rwa [sideRegion_rimOther]
  rw [Set.mem_Icc, sideRegion, Set.mem_ofPred_eq, hz, sideMargin_sideLine θ,
    hx.le_sideSlack_sideLine_iff hc hm hy, ← sub_sub_cancel 1 θ, ← sideLine_rimOther,
    hx.le_sideSlack_sideLine_iff hc hm hy', sub_sub_cancel]
  exact ⟨fun h => ⟨h.2.1, by linarith [h.2.2]⟩, fun h => ⟨hy.1, h.1, by linarith [h.2]⟩⟩

/-- The end of a segment is the point of that name. -/
theorem IsFlatCoordinates.coe_sidePoint (hx : IsFlatCoordinates g x)
    (hc : IsSquareChoice x q) (hm : IsMargin x η ε) (hy : y ∈ sideRegion x q η ε L) :
    (sidePoint x q η L y : Fin 4 → ℝ) = sideLine q L y (sideTime x q η L y) := by
  obtain ⟨ha, hb⟩ := hx.sum_sideGroup_pos hc hm hy
  obtain ⟨h0, h1, h2⟩ := hx.sideTime_mem hc hm hy
  rw [sidePoint, dif_pos (show sideEnd x q η L y ∈ stdSimplex ℝ (Fin 4) from
    sideLine_mem_stdSimplex ha hb y.2 h0.le (by linarith))]
  rfl

/-- The other end as a point of the same line. -/
theorem IsFlatCoordinates.coe_sidePoint_rimOther (hx : IsFlatCoordinates g x)
    (hc : IsSquareChoice x q) (hm : IsMargin x η ε) (hy : y ∈ sideRegion x q η ε L) :
    (sidePoint x q η (rimOther L) y : Fin 4 → ℝ) =
      sideLine q L y (1 - sideTime x q η (rimOther L) y) := by
  rw [hx.coe_sidePoint hc hm (by rwa [sideRegion_rimOther]), sideLine_rimOther]

/-- **The points of the segment through a point.** -/
theorem IsFlatCoordinates.coe_segPoint_sidePoint (hx : IsFlatCoordinates g x)
    (hc : IsSquareChoice x q) (hm : IsMargin x η ε) (hy : y ∈ sideRegion x q η ε L)
    (s : unitInterval) :
    ∃ θ ∈ Icc (sideTime x q η L y) (1 - sideTime x q η (rimOther L) y),
      (segPoint (sidePoint x q η L y) (sidePoint x q η (rimOther L) y) s : Fin 4 → ℝ) =
        sideLine q L y θ := by
  obtain ⟨h0, h1, h2⟩ := hx.sideTime_mem hc hm hy
  refine ⟨(1 - s) * sideTime x q η L y + s * (1 - sideTime x q η (rimOther L) y),
    ⟨by nlinarith [s.2.1, s.2.2], by nlinarith [s.2.1, s.2.2]⟩, funext fun i => ?_⟩
  rw [segPoint_apply, hx.coe_sidePoint hc hm hy, hx.coe_sidePoint_rimOther hc hm hy]
  simp only [sideLine, AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The segment stays in the strip. -/
theorem IsFlatCoordinates.segPoint_mem_sideRegion (hx : IsFlatCoordinates g x)
    (hc : IsSquareChoice x q) (hm : IsMargin x η ε) (hy : y ∈ sideRegion x q η ε L)
    (s : unitInterval) :
    segPoint (sidePoint x q η L y) (sidePoint x q η (rimOther L) y) s ∈
      sideRegion x q η ε L := by
  obtain ⟨θ, hθ, h⟩ := hx.coe_segPoint_sidePoint hc hm hy s
  exact (hx.sideLine_mem_sideRegion_iff hc hm hy h).2 hθ

/-- The ends are apart. -/
theorem IsFlatCoordinates.sidePoint_ne (hx : IsFlatCoordinates g x)
    (hc : IsSquareChoice x q) (hm : IsMargin x η ε) (hy : y ∈ sideRegion x q η ε L) :
    sidePoint x q η L y ≠ sidePoint x q η (rimOther L) y := by
  intro h
  obtain ⟨ha, hb⟩ := hx.sum_sideGroup_pos hc hm hy
  have h' := congrArg (fun z : stdSimplex ℝ (Fin 4) => ∑ i ∈ sideGroup q (rimOther L),
    (z : Fin 4 → ℝ) i) h
  simp only [hx.coe_sidePoint hc hm hy, hx.coe_sidePoint_rimOther hc hm hy,
    (sum_sideLine ha hb _).2] at h'
  exact (hx.sideTime_mem hc hm hy).2.1.ne (mul_right_cancel₀ (add_pos ha hb).ne' h')

/-- Every point lies on its segment. -/
theorem IsFlatCoordinates.exists_eq_segPoint (hx : IsFlatCoordinates g x)
    (hc : IsSquareChoice x q) (hm : IsMargin x η ε) (hy : y ∈ sideRegion x q η ε L) :
    ∃ s, y = segPoint (sidePoint x q η L y) (sidePoint x q η (rimOther L) y) s := by
  obtain ⟨ha, hb⟩ := hx.sum_sideGroup_pos hc hm hy
  obtain ⟨h0, h1, h2⟩ := hx.sideTime_mem hc hm hy
  have hθ := (hx.sideLine_mem_sideRegion_iff hc hm hy (sideLine_self ha hb).symm).1 hy
  have hl := sideLine_self (q := q) (L := L) (y := (y : Fin 4 → ℝ)) ha hb
  generalize (∑ j ∈ sideGroup q (rimOther L), (y : Fin 4 → ℝ) j) / (∑ j ∈ sideGroup q L,
    (y : Fin 4 → ℝ) j + ∑ j ∈ sideGroup q (rimOther L), (y : Fin 4 → ℝ) j) = θ at hθ hl
  refine ⟨⟨(θ - sideTime x q η L y) / (1 - sideTime x q η (rimOther L) y - sideTime x q η L y),
    div_nonneg (sub_nonneg.2 hθ.1) (by linarith), (div_le_one (by linarith)).2
      (by linarith [hθ.2])⟩, stdSimplex.ext ?_⟩
  funext i
  rw [segPoint_apply, hx.coe_sidePoint hc hm hy, hx.coe_sidePoint_rimOther hc hm hy]
  conv_lhs => rw [← hl]
  simp only [sideLine, AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [(sub_pos.2 h1).ne']
  ring

/-- All points of a segment have one pair of ends. -/
theorem IsFlatCoordinates.sidePoint_segPoint (hx : IsFlatCoordinates g x)
    (hc : IsSquareChoice x q) (hm : IsMargin x η ε) (hy : y ∈ sideRegion x q η ε L)
    (s : unitInterval) :
    sidePoint x q η L (segPoint (sidePoint x q η L y) (sidePoint x q η (rimOther L) y) s) =
        sidePoint x q η L y ∧
      sidePoint x q η (rimOther L)
          (segPoint (sidePoint x q η L y) (sidePoint x q η (rimOther L) y) s) =
        sidePoint x q η (rimOther L) y := by
  obtain ⟨ha, hb⟩ := hx.sum_sideGroup_pos hc hm hy
  obtain ⟨h0, h1, h2⟩ := hx.sideTime_mem hc hm hy
  obtain ⟨θ, hθ, e⟩ := hx.coe_segPoint_sidePoint hc hm hy s
  have hp := sidePure_sideLine ha hb (θ := θ) (by linarith [hθ.2])
  have hp' := sidePure_sideLine (L := rimOther L) hb (by rwa [rimOther_rimOther]) (θ := 1 - θ)
    (by linarith [hθ.1])
  rw [sideLine_rimOther, sub_sub_cancel] at hp'
  have hy' := hx.segPoint_mem_sideRegion hc hm hy s
  constructor <;> refine stdSimplex.ext ?_
  · rw [hx.coe_sidePoint hc hm hy', hx.coe_sidePoint hc hm hy]
    simp only [sideTime, sideLine, e] at hp hp' ⊢
    rw [hp, hp']
  · rw [hx.coe_sidePoint_rimOther hc hm hy', hx.coe_sidePoint_rimOther hc hm hy]
    simp only [sideTime, rimOther_rimOther, sideLine, e] at hp hp' ⊢
    rw [hp, hp']

/-- A segment and its points have the same vanishing coordinates. -/
theorem IsFlatCoordinates.segPoint_sidePoint_eq_zero_iff (hx : IsFlatCoordinates g x)
    (hc : IsSquareChoice x q) (hm : IsMargin x η ε) (hy : y ∈ sideRegion x q η ε L)
    (s : unitInterval) (i : Fin 4) :
    (segPoint (sidePoint x q η L y) (sidePoint x q η (rimOther L) y) s : Fin 4 → ℝ) i = 0 ↔
      (y : Fin 4 → ℝ) i = 0 := by
  obtain ⟨ha, hb⟩ := hx.sum_sideGroup_pos hc hm hy
  obtain ⟨h0, h1, h2⟩ := hx.sideTime_mem hc hm hy
  obtain ⟨θ, hθ, e⟩ := hx.coe_segPoint_sidePoint hc hm hy s
  rw [e, sideLine_eq_zero_iff ha hb (by linarith [hθ.1]) (by linarith [hθ.2])]

/-- Margins are continuous. -/
theorem continuous_sideMargin : Continuous (sideMargin q L) := by
  rcases sideGroup_cases q L with ⟨-, -, h⟩ | ⟨k, -, -, -, -, h⟩ | ⟨k, -, -, -, -, h⟩ <;>
    rw [funext h] <;> fun_prop

/-- Slacks are continuous. -/
theorem continuous_sideSlack (x : τ × Fin 10 → ℕ) : Continuous (sideSlack x q L) := by
  unfold sideSlack
  rcases q L.1 with _ | k <;> dsimp only [Option.elim]
  · unfold cornerLevel; fun_prop
  · split_ifs <;> simp only [squareLevel, cornerLevel] <;> fun_prop

/-- A strip is closed. -/
theorem isClosed_sideRegion : IsClosed (sideRegion x q η ε L) :=
  ((isClosed_le (continuous_sideMargin.comp continuous_subtype_val) continuous_const).inter
    ((isClosed_le continuous_const ((continuous_sideSlack x).comp continuous_subtype_val)).inter
      (isClosed_le continuous_const ((continuous_sideSlack x).comp continuous_subtype_val))))

/-- The ends depend continuously on the point. -/
theorem IsFlatCoordinates.continuousOn_sidePoint (hx : IsFlatCoordinates g x)
    (hc : IsSquareChoice x q) (hm : IsMargin x η ε) :
    ContinuousOn (sidePoint x q η L) (sideRegion x q η ε L) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_induced_rng]
  set R := sideRegion x q η ε L
  have hsum : ∀ M : RimLabel τ,
      Continuous fun y : R => ∑ i ∈ sideGroup q M, ((y : stdSimplex ℝ (Fin 4)) : Fin 4 → ℝ) i :=
    fun M => continuous_finsetSum _ fun i _ =>
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)
  have hpure : ∀ M : RimLabel τ, (M = L ∨ M = rimOther L) →
      Continuous fun y : R => sidePure q M ((y : stdSimplex ℝ (Fin 4)) : Fin 4 → ℝ) := by
    intro M hM
    have hpos : ∀ y : R, (∑ i ∈ sideGroup q M, ((y : stdSimplex ℝ (Fin 4)) : Fin 4 → ℝ) i) ≠ 0 := by
      intro y
      rcases hM with rfl | rfl
      exacts [(hx.sum_sideGroup_pos hc hm y.2).1.ne', (hx.sum_sideGroup_pos hc hm y.2).2.ne']
    refine continuous_pi fun i => ?_
    have hi : Continuous fun y : R => ((y : stdSimplex ℝ (Fin 4)) : Fin 4 → ℝ) i :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)
    by_cases h : i ∈ sideGroup q M
    · simp only [sidePure, if_pos h]
      exact (((hsum _).add (hsum _)).div (hsum _) hpos).mul hi
    · by_cases h' : i ∈ sideGroup q (rimOther M)
      · simp only [sidePure, if_neg h, if_pos h']; exact continuous_const
      · simp only [sidePure, if_neg h, if_neg h']; exact hi
  have p0 := hpure L (.inl rfl)
  have p1 := hpure (rimOther L) (.inr rfl)
  have hT : Continuous fun y : R => sideTime x q η L ((y : stdSimplex ℝ (Fin 4)) : Fin 4 → ℝ) := by
    refine (continuous_const.sub ((continuous_sideSlack x).comp p0)).div
      (((continuous_sideSlack x).comp p1).sub ((continuous_sideSlack x).comp p0)) fun y => ?_
    have := hx.sideSlack_sidePure_lt hc hm y.2
    have := hx.lt_sideSlack_sidePure hc hm y.2
    linarith
  have : Continuous fun y : R =>
      sideLine q L ((y : stdSimplex ℝ (Fin 4)) : Fin 4 → ℝ) (sideTime x q η L y.1) := by
    simp only [sideLine, AffineMap.lineMap_apply_module]
    fun_prop
  exact this.congr fun y => (hx.coe_sidePoint hc hm y.2).symm

variable (x) in
/-- Along a central region margin, group and slack stay. -/
theorem sideData_rimAlong (M : RimLabel τ) :
    sideGroup q (rimAlong q M) = sideGroup q M ∧
      (∀ y, sideMargin q (rimAlong q M) y = sideMargin q M y) ∧
      ∀ y, sideSlack x q (rimAlong q M) y = sideSlack x q M y := by
  obtain ⟨t, e⟩ := M
  rcases hk : q t with _ | k
  · simp [sideGroup, sideMargin, sideSlack, rimAlong, hk, swap_apply_of_ne_of_ne, add_comm]
  have hcomb : ∀ (k : Fin 3) (e : Perm (Fin 4)),
      let f := swap (e 0) (squareMate k (e 0)) * e
      (f 1 = squareMate k (f 0) ↔ e 1 = squareMate k (e 0)) ∧
      (f 2 = squareMate k (f 0) ↔ e 2 = squareMate k (e 0)) ∧
      (e 2 = squareMate k (e 0) → f 0 = e 2 ∧ f 2 = e 0) ∧
      (e 2 ≠ squareMate k (e 0) → f 2 = e 2) ∧
      (e 1 = squareMate k (e 0) → f 0 = e 1 ∧ f 1 = e 0) ∧
      (e 1 ≠ squareMate k (e 0) → f 1 = e 1) := by decide
  obtain ⟨h1, h2, h2a, h2b, h1a, h1b⟩ := hcomb k e
  simp only [sideGroup, sideMargin, sideSlack, rimAlong, hk, Option.elim]
  by_cases c1 : e 1 = squareMate k (e 0)
  · obtain ⟨i, j⟩ := h1a c1
    have c2 : e 2 ≠ squareMate k (e 0) := c1 ▸ e.injective.ne (by decide)
    refine ⟨?_, fun y => ?_, fun y => ?_⟩
    · rw [if_pos (h1.2 c1), if_pos c1, i, j, Finset.pair_comm]
    · rw [if_neg (mt h2.1 c2), if_neg c2, h2b c2]
    · rw [if_pos (h1.2 c1), if_pos c1, h2b c2]
  · refine ⟨?_, fun y => ?_, fun y => ?_⟩
    · rw [if_neg (mt h1.1 c1), if_neg c1, h1b c1]
    · by_cases c2 : e 2 = squareMate k (e 0)
      · rw [if_pos (h2.2 c2), if_pos c2, (h2a c2).1, (h2a c2).2, add_comm]
      · rw [if_neg (mt h2.1 c2), if_neg c2, h2b c2]
    · rw [if_neg (mt h1.1 c1), if_neg c1, h1b c1]

variable (x η ε) in
/-- Along a central region the next label names the same side and the same end. -/
theorem side_rimAlong (L : RimLabel τ) :
    sideRegion x q η ε (rimAlong q L) = sideRegion x q η ε L ∧
      sidePoint x q η (rimAlong q L) = sidePoint x q η L := by
  have key := sideData_rimAlong (q := q) x
  obtain ⟨k1, k2, k3⟩ := key L
  obtain ⟨k1', -, k3'⟩ := key (rimOther L)
  rw [← rimOther_rimAlong] at k1' k3'
  refine ⟨by simp only [sideRegion, k2, k3, k3'], funext fun y => ?_⟩
  have hp : ∀ z, sidePure q (rimAlong q L) z = sidePure q L z ∧
      sidePure q (rimOther (rimAlong q L)) z = sidePure q (rimOther L) z := fun z =>
    ⟨funext fun i => by rw [sidePure, sidePure, k1, k1'],
      funext fun i => by rw [sidePure, sidePure, rimOther_rimOther, rimOther_rimOther, k1, k1']⟩
  have he : sideEnd x q η (rimAlong q L) y = sideEnd x q η L y := by
    simp only [sideEnd, sideLine, sideTime, (hp _).1, (hp _).2, k3]
  unfold sidePoint
  split_ifs with h h' h'
  · exact stdSimplex.ext he
  · exact absurd (he ▸ h) h'
  · exact absurd (he.symm ▸ h') h
  · rfl

/-- **On the face of a label margin, slack and limit point are read in the face.** -/
theorem IsFlatCoordinates.side_face (hx : IsFlatCoordinates g x) (hc : IsSquareChoice x q)
    {y : Fin 4 → ℝ} (h0 : y (L.2 0) = 0) (hsum : ∑ i, y i = 1) :
    sideMargin q L y = y (L.2 2) ∧
      sideSlack x q L y =
        cornerLevel x L.1 (L.2 1) y - arcSum x (L.1, L.2 0) (L.2 1) ∧
      (y (L.2 1) ≠ 0 → ∀ i, sidePure q L y i =
        if i = L.2 1 then y (L.2 1) + y (L.2 3) else if i = L.2 3 then 0 else y i) := by
  obtain ⟨t, e⟩ := L
  dsimp only at h0 ⊢
  have hne : ∀ i j : Fin 4, i ≠ j → e i ≠ e j := fun i j => e.injective.ne
  have harc : ∀ l : Option (Fin 3), q t = l →
      (arcSum x (t, e 0) (e 1) : ℝ) = triangles x t (e 1) +
        l.elim 0 fun k => if e 1 = squareMate k (e 0) then (squares x t k : ℝ) else 0 := by
    intro l hl
    rw [hx.arcSum_eq (hne 0 1 (by decide))]
    rcases l with _ | k
    · have hz := hc t
      rw [hl] at hz
      simp [Option.elim] at hz ⊢
      simp [hz]
    · rw [Finset.sum_eq_single k (fun m _ hm => by simp [hc.squares_eq_zero hx hl m hm]) (by simp)]
      simp [Option.elim, eq_comm (a := e 1)]
  refine ⟨?_, ?_, ?_⟩
  · rcases sideGroup_cases q ((t, e) : RimLabel τ) with
        ⟨-, -, h⟩ | ⟨k, -, -, -, -, h⟩ | ⟨k, -, -, -, -, h⟩ <;> dsimp only at h <;> rw [h]
    rw [h0, zero_add]
  · rw [harc _ rfl]
    rcases hk : q t with _ | k
    · simp [sideSlack, hk]
    simp only [sideSlack, hk, Option.elim]
    by_cases h1 : e 1 = squareMate k (e 0)
    · rw [if_pos h1, if_pos h1, hx.squareLevel_face (hc.squares_eq_zero hx hk) h0 hsum, ← h1]
      have h2 : IsNearSide k (e 2) ↔ ¬IsNearSide k (e 0) :=
        isNearSide_other (L := ((t, e) : RimLabel τ)) h1 (.inl rfl)
      by_cases hn : IsNearSide k (e 0)
      · rw [if_neg (fun h => h2.1 h hn), if_pos hn]; ring
      · rw [if_pos (h2.2 hn), if_neg hn]; ring
    · rw [if_neg h1, if_neg h1, add_zero]
  · intro h1 i
    rcases sideGroup_cases q ((t, e) : RimLabel τ) with
        ⟨g1, g3, -⟩ | ⟨k, -, -, g1, g3, -⟩ | ⟨k, -, -, g1, g3, -⟩ <;> dsimp only at g1 g3
    all_goals
      rw [sidePure, g1, g3]
      by_cases i1 : i = e 1
      · subst i1
        simp [hne, h0]
        field_simp
      by_cases i3 : i = e 3
      · subst i3; simp [hne]
      by_cases i0 : i = e 0
      · subst i0; simp [hne, h0]
      simp [i1, i3, i0]

/-- **On glued faces the strips and their segments agree.** -/
theorem IsFlatCoordinates.side_rimAcross (hx : IsFlatCoordinates g x) (hc : IsSquareChoice x q)
    (hm : IsMargin x η ε) {y : stdSimplex ℝ (Fin 4)} (hy : y ∈ sideRegion x q η ε L)
    (h0 : (y : Fin 4 → ℝ) (L.2 0) = 0) :
    relabelPoint (g.vertexMap (L.1, L.2 0))⁻¹ y ∈ sideRegion x q η ε (rimAcross g L) ∧
      sidePoint x q η (rimAcross g L) (relabelPoint (g.vertexMap (L.1, L.2 0))⁻¹ y) =
        relabelPoint (g.vertexMap (L.1, L.2 0))⁻¹ (sidePoint x q η L y) := by
  set σ := g.vertexMap (L.1, L.2 0)
  have hap : ∀ (z : Fin 4 → ℝ) (M : RimLabel τ) (j : Fin 4),
      (M = L ∨ M = rimOther L) → (z ∘ σ.symm) ((rimAcross g M).2 j) = z (M.2 j) := by
    intro z M j hM
    have : M.1 = L.1 ∧ M.2 0 = L.2 0 := by
      rcases hM with rfl | rfl
      exacts [⟨rfl, rfl⟩, ⟨(rimOther_apply L).1, (rimOther_apply L).2.1⟩]
    simp [rimAcross, σ, this.1, this.2]
  have hdata : ∀ (z : Fin 4 → ℝ) (M : RimLabel τ), (M = L ∨ M = rimOther L) → z (L.2 0) = 0 →
      ∑ i, z i = 1 → sideMargin q (rimAcross g M) (z ∘ σ.symm) = sideMargin q M z ∧
        sideSlack x q (rimAcross g M) (z ∘ σ.symm) = sideSlack x q M z ∧
        (z (M.2 1) ≠ 0 →
          sidePure q (rimAcross g M) (z ∘ σ.symm) = sidePure q M z ∘ σ.symm) := by
    intro z M hM hz hs
    have hM0 : M.1 = L.1 ∧ M.2 0 = L.2 0 := by
      rcases hM with rfl | rfl
      exacts [⟨rfl, rfl⟩, ⟨(rimOther_apply L).1, (rimOther_apply L).2.1⟩]
    obtain ⟨m1, m2, m3⟩ := hx.side_face hc (L := M) (hM0.2 ▸ hz) hs
    obtain ⟨n1, n2, n3⟩ := hx.side_face hc (L := rimAcross g M) (y := z ∘ σ.symm)
      (by rw [hap z M 0 hM, hM0.2, hz]) (by rw [← hs]; exact Equiv.sum_comp σ.symm z)
    refine ⟨by rw [n1, m1, hap z M 2 hM], ?_, fun h => funext fun i => ?_⟩
    · rw [n2, m2, hx.matching (M.1, M.2 0) (M.2 1)]
      have hlev := hx.cornerLevel_glued (t := M.1) (a := M.2 0) (b := M.2 1)
        (M.2.injective.ne (by decide)) (hM0.2 ▸ hz) (y' := z ∘ σ.symm)
        (fun c => by simp [σ, hM0.1, hM0.2])
      simp only [rimAcross, hM0.1, hM0.2, Perm.mul_apply] at hlev ⊢
      rw [hlev]
      congr 3
      exact Prod.ext rfl (g.vertexMap_self _)
    · rw [n3 (by rwa [hap z M 1 hM]), hap z M 1 hM, hap z M 3 hM, Function.comp_apply,
        Function.comp_apply, m3 h]
      have : ∀ j, i = (rimAcross g M).2 j ↔ σ.symm i = M.2 j := fun j => by
        simp [rimAcross, σ, hM0.1, hM0.2, Equiv.symm_apply_eq]
      simp [this]
  have hM : ∀ M, (M = L ∨ M = rimOther L) → M.1 = L.1 ∧ M.2 0 = L.2 0 := by
    rintro M (rfl | rfl)
    exacts [⟨rfl, rfl⟩, ⟨(rimOther_apply L).1, (rimOther_apply L).2.1⟩]
  have hcoe : ∀ z : stdSimplex ℝ (Fin 4),
      (relabelPoint σ⁻¹ z : Fin 4 → ℝ) = (z : Fin 4 → ℝ) ∘ σ.symm := fun z => by
    funext i; simp
  obtain ⟨a1, a2, -⟩ := hdata y L (.inl rfl) h0 (coord_sum y)
  obtain ⟨-, b2, -⟩ := hdata y (rimOther L) (.inr rfl) h0 (coord_sum y)
  have hmem : relabelPoint σ⁻¹ y ∈ sideRegion x q η ε (rimAcross g L) := by
    rw [sideRegion, Set.mem_ofPred_eq, hcoe, a1, a2, rimOther_rimAcross, b2]
    exact hy
  refine ⟨hmem, stdSimplex.ext ?_⟩
  rw [hx.coe_sidePoint hc hm hmem, hcoe, hcoe, hx.coe_sidePoint hc hm hy]
  obtain ⟨ha, hb⟩ := hx.sum_sideGroup_pos hc hm hy
  have h1 : ∀ M, (M = L ∨ M = rimOther L) → (y : Fin 4 → ℝ) (M.2 1) ≠ 0 := by
    intro M hM'
    have hMy : y ∈ sideRegion x q η ε M := by
      rcases hM' with rfl | rfl
      exacts [hy, by rwa [sideRegion_rimOther]]
    intro h
    have hlt := (hx.sum_sideGroup_pos hc hm hMy).1
    have hz : (y : Fin 4 → ℝ) (M.2 0) = 0 := (hM M hM').2 ▸ h0
    rcases sideGroup_cases q M with ⟨g1, -, -⟩ | ⟨k, -, -, g1, -, -⟩ | ⟨k, -, -, g1, -, -⟩ <;>
      rw [g1] at hlt <;> simp [h, hz] at hlt
  have p0 := (hdata y L (.inl rfl) h0 (coord_sum y)).2.2 (h1 L (.inl rfl))
  have p1 := (hdata y (rimOther L) (.inr rfl) h0 (coord_sum y)).2.2 (h1 _ (.inr rfl))
  have hpure : ∀ θ : ℝ, (θ = 0 ∨ θ = 1) →
      sideSlack x q (rimAcross g L) (sideLine q L (y : Fin 4 → ℝ) θ ∘ σ.symm) =
        sideSlack x q L (sideLine q L y θ) := by
    intro θ hθ
    have hmem' := sideLine_mem_stdSimplex (q := q) (L := L) (θ := θ) ha hb y.2
      (by rcases hθ with rfl | rfl <;> norm_num) (by rcases hθ with rfl | rfl <;> norm_num)
    refine (hdata _ L (.inl rfl) ?_ hmem'.2).2.1
    by_cases hg : L.2 0 ∈ sideGroup q L
    · rw [sideLine_apply_self θ hg, h0, mul_zero]
    · by_cases hg' : L.2 0 ∈ sideGroup q (rimOther L)
      · rw [sideLine_apply_other θ hg', h0, mul_zero]
      · rw [sideLine_apply_rest θ hg hg', h0]
  have e0 := hpure 0 (.inl rfl)
  have e1 := hpure 1 (.inr rfl)
  simp only [sideLine, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at e0 e1
  simp only [sideLine, sideTime, rimOther_rimAcross, p0, p1, e0, e1]
  funext i
  simp [AffineMap.lineMap_apply_module]

/-- The coordinates of a margin are small. -/
theorem le_of_sideMargin_le {y : stdSimplex ℝ (Fin 4)} (h : sideMargin q L (y : Fin 4 → ℝ) ≤ ε) :
    (y : Fin 4 → ℝ) (L.2 2) ≤ ε ∧
      (sideGroup q L = {L.2 1} → sideGroup q (rimOther L) = {L.2 3} →
        (y : Fin 4 → ℝ) (L.2 0) ≤ ε) := by
  have := coord_nonneg y (L.2 0)
  have := coord_nonneg y (L.2 2)
  rcases sideGroup_cases q L with
      ⟨g1, g3, e⟩ | ⟨k, -, -, g1, g3, e⟩ | ⟨k, -, -, g1, g3, e⟩ <;> rw [e] at h
  · exact ⟨by linarith, fun _ _ => by linarith⟩
  · refine ⟨h, fun g1' _ => absurd (g1.symm.trans g1') fun hh => ?_⟩
    simpa [L.2.injective.eq_iff] using congrArg (L.2 0 ∈ ·) hh
  · refine ⟨h, fun _ g3' => absurd (g3.symm.trans g3') fun hh => ?_⟩
    simpa [L.2.injective.eq_iff] using congrArg (L.2 0 ∈ ·) hh

/-- Two slabs at squares seen from the two sides would add up to less than one. -/
private theorem isNearSide_iff_of_slabs (hc : IsSquareChoice x q) (hm : IsMargin x η ε)
    {y : stdSimplex ℝ (Fin 4)} {t' : τ} {k : Fin 3} (hk : q t' = some k) :
    ∀ M M' : RimLabel τ, M.1 = t' → M'.1 = t' → y ∈ sideRegion x q η ε M →
      y ∈ sideRegion x q η ε M' → M.2 1 = squareMate k (M.2 0) → M'.2 1 = squareMate k (M'.2 0) →
        (IsNearSide k (M.2 2) ↔ IsNearSide k (M'.2 2)) := by
  intro M M' hM hM' hMy hMy' h h'
  by_contra hn
  have u := hMy.2.1
  have u' := hMy'.2.1
  rw [sideSlack_of_square (hM.symm ▸ hk) h, hM] at u
  rw [sideSlack_of_square (hM'.symm ▸ hk) h', hM'] at u'
  have hQ : (1 : ℝ) ≤ squares x t' k := by
    have := hc t'
    rw [hk] at this
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have := hm.eta_pos
  by_cases c : IsNearSide k (M.2 2) <;> by_cases c' : IsNearSide k (M'.2 2)
  · exact hn (iff_of_true c c')
  · rw [if_pos c] at u; rw [if_neg c'] at u'; linarith
  · rw [if_neg c] at u; rw [if_pos c'] at u'; linarith
  · exact hn (iff_of_false c c')

/-- **The strips of different sides of a tetrahedron are disjoint.** -/
theorem IsFlatCoordinates.eq_of_mem_sideRegion (hx : IsFlatCoordinates g x)
    (hc : IsSquareChoice x q) (hm : IsMargin x η ε) {y : stdSimplex ℝ (Fin 4)} {L' : RimLabel τ}
    (ht : L'.1 = L.1) (hy : y ∈ sideRegion x q η ε L) (hy' : y ∈ sideRegion x q η ε L') :
    L' = L ∨ L' = rimAlong q L ∨ L' = rimOther L ∨ L' = rimAlong q (rimOther L) := by
  -- the coordinates that are small, the single groups, which are large
  have key : ∀ M, y ∈ sideRegion x q η ε M →
      (sideGroup q M = {M.2 1} → ε < (y : Fin 4 → ℝ) (M.2 1)) := fun M hM hg => by
    simpa [hg] using hx.lt_sum_sideGroup hc hm hM
  have hyo : y ∈ sideRegion x q η ε (rimOther L) := by rwa [sideRegion_rimOther]
  have hyo' : y ∈ sideRegion x q η ε (rimOther L') := by rwa [sideRegion_rimOther]
  obtain ⟨s2, s0⟩ := le_of_sideMargin_le hy.1
  obtain ⟨s2', s0'⟩ := le_of_sideMargin_le hy'.1
  have b1 := key L hy
  have b3 := key _ hyo
  have b1' := key L' hy'
  have b3' := key _ hyo'
  rw [(rimOther_apply L).2.2.1] at b3
  rw [(rimOther_apply L').2.2.1] at b3'
  obtain ⟨t, e⟩ := L
  obtain ⟨t', e'⟩ := L'
  obtain rfl : t' = t := ht
  dsimp only at *
  have ne_of : ∀ {i j : Fin 4}, (y : Fin 4 → ℝ) i ≤ ε → ε < (y : Fin 4 → ℝ) j → i ≠ j :=
    fun hi hj h => (h ▸ hi).not_gt hj
  rcases hk : q t' with _ | k
  · have g : ∀ M : RimLabel τ, M.1 = t' → sideGroup q M = {M.2 1} := fun M hM => by
      simp [sideGroup, hM, hk]
    have comb : ∀ e e' : Perm (Fin 4), e' 0 ≠ e 1 → e' 0 ≠ e 3 → e' 2 ≠ e 1 → e' 2 ≠ e 3 →
        e' = e ∨ e' = e * swap 0 2 ∨ e' = e * swap 1 3 ∨ e' = e * swap 1 3 * swap 0 2 := by decide
    have a1 := b1 (g _ rfl)
    have a3 := b3 (by simpa [rimOther, swap_apply_of_ne_of_ne] using g (rimOther (t', e)) rfl)
    have a0' := s0' (g _ rfl)
      (by simpa [rimOther, swap_apply_of_ne_of_ne] using g (rimOther (t', e')) rfl)
    simp only [rimAlong, rimOther, hk, Option.elim, Prod.mk.injEq, true_and]
    exact comb e e' (ne_of a0' a1) (ne_of a0' a3) (ne_of s2' a1) (ne_of s2' a3)
  have gcase : ∀ M : RimLabel τ, M.1 = t' →
      (M.2 1 ≠ squareMate k (M.2 0) → sideGroup q M = {M.2 1}) := fun M hM h => by
    simp [sideGroup, hM, hk, h]
  have a1 : e 1 ≠ squareMate k (e 0) → ε < (y : Fin 4 → ℝ) (e 1) :=
    fun h => b1 (gcase (t', e) rfl h)
  have a3 : e 3 ≠ squareMate k (e 0) → ε < (y : Fin 4 → ℝ) (e 3) := fun h => b3 (by
    simpa [rimOther, swap_apply_of_ne_of_ne] using
      gcase (rimOther (t', e)) rfl (by simpa [rimOther, swap_apply_of_ne_of_ne] using h))
  have a0 : e 2 = squareMate k (e 0) → (y : Fin 4 → ℝ) (e 0) ≤ ε := fun h => by
    refine s0 (gcase (t', e) rfl (h ▸ e.injective.ne (by decide))) ?_
    simpa [rimOther, swap_apply_of_ne_of_ne] using gcase (rimOther (t', e)) rfl
      (by simpa [rimOther, swap_apply_of_ne_of_ne] using
        h ▸ e.injective.ne (show (3 : Fin 4) ≠ 2 by decide))
  have a1' : e' 1 ≠ squareMate k (e' 0) → ε < (y : Fin 4 → ℝ) (e' 1) :=
    fun h => b1' (gcase (t', e') rfl h)
  have a3' : e' 3 ≠ squareMate k (e' 0) → ε < (y : Fin 4 → ℝ) (e' 3) := fun h => b3' (by
    simpa [rimOther, swap_apply_of_ne_of_ne] using
      gcase (rimOther (t', e')) rfl (by simpa [rimOther, swap_apply_of_ne_of_ne] using h))
  have a0' : e' 2 = squareMate k (e' 0) → (y : Fin 4 → ℝ) (e' 0) ≤ ε := fun h => by
    refine s0' (gcase (t', e') rfl (h ▸ e'.injective.ne (by decide))) ?_
    simpa [rimOther, swap_apply_of_ne_of_ne] using gcase (rimOther (t', e')) rfl
      (by simpa [rimOther, swap_apply_of_ne_of_ne] using
        h ▸ e'.injective.ne (show (3 : Fin 4) ≠ 2 by decide))
  simp only [rimAlong, rimOther, hk, Option.elim, Prod.mk.injEq, true_and]
  have slabs := isNearSide_iff_of_slabs (x := x) (η := η) (ε := ε) (y := y) hc hm hk
  -- normal forms: the square end first
  have comb : ∀ (k : Fin 3) (e e' : Perm (Fin 4)),
      (e 1 ≠ squareMate k (e 0) → e' 2 ≠ e 1) → (e 3 ≠ squareMate k (e 0) → e' 2 ≠ e 3) →
      (e' 2 = squareMate k (e' 0) → e 1 ≠ squareMate k (e 0) → e' 0 ≠ e 1) →
      (e' 2 = squareMate k (e' 0) → e 3 ≠ squareMate k (e 0) → e' 0 ≠ e 3) →
      (e' 1 ≠ squareMate k (e' 0) → e 2 ≠ e' 1) → (e' 3 ≠ squareMate k (e' 0) → e 2 ≠ e' 3) →
      (e 2 = squareMate k (e 0) → e' 1 ≠ squareMate k (e' 0) → e 0 ≠ e' 1) →
      (e 2 = squareMate k (e 0) → e' 3 ≠ squareMate k (e' 0) → e 0 ≠ e' 3) →
      ((e 1 = squareMate k (e 0) ∨ e 3 = squareMate k (e 0)) →
        (e' 1 = squareMate k (e' 0) ∨ e' 3 = squareMate k (e' 0)) →
          (IsNearSide k (e 2) ↔ IsNearSide k (e' 2))) →
      e' = e ∨ e' = swap (e 0) (squareMate k (e 0)) * e ∨ e' = e * swap 1 3 ∨
        e' = swap (e 0) (squareMate k (e 0)) * (e * swap 1 3) := by
    set_option synthInstance.maxSize 4096 in decide +kernel
  refine (fun hcomb => ?_) (comb k e e' (fun h => ne_of s2' (a1 h)) (fun h => ne_of s2' (a3 h))
    (fun h h' => ne_of (a0' h) (a1 h')) (fun h h' => ne_of (a0' h) (a3 h'))
    (fun h => ne_of s2 (a1' h)) (fun h => ne_of s2 (a3' h))
    (fun h h' => ne_of (a0 h) (a1' h')) (fun h h' => ne_of (a0 h) (a3' h')) ?_)
  · exact hcomb
  have o : (swap 1 3 : Perm (Fin 4)) 0 = 0 := by decide
  rintro (h | h) (h' | h')
  · exact slabs (t', e) (t', e') rfl rfl hy hy' h h'
  · simpa [rimOther, swap_apply_of_ne_of_ne] using
      slabs (t', e) (rimOther (t', e')) rfl rfl hy hyo' h (by simpa [rimOther, o] using h')
  · simpa [rimOther, swap_apply_of_ne_of_ne] using
      slabs (rimOther (t', e)) (t', e') rfl rfl hyo hy' (by simpa [rimOther, o] using h) h'
  · simpa [rimOther, swap_apply_of_ne_of_ne] using
      slabs (rimOther (t', e)) (rimOther (t', e')) rfl rfl hyo hyo'
        (by simpa [rimOther, o] using h) (by simpa [rimOther, o] using h')

end NormalSurfaces
