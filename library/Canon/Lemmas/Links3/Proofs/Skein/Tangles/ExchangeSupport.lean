import Canon.Lemmas.Links3.Proofs.Skein.Tangles.ExchangeSlot

/-!
# The lines of an exchange of states in a slot

Tangles with the framed points of a slanted plane over the lines of an exchange of states fill a
slot at the boundary edge with two strands, or with a turnback.

## Main results

* `Published3.Links.Tangles.IsExchangeSlot.exists_strandLines`,
  `Published3.Links.Tangles.IsExchangeSlot.exists_capLine`: the lines in the slot.
* `Published3.Links.Tangles.support_eq_of_lines`: the framed points of the tangles.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Links.Tangles

open Canon.Skein (vertPoint FramedPoint planeCoords IsPositiveHalfPlaneChart planeCoords_zero
  planeCoords_one)
open Canon.Skein.Splitting (Slot)
open Canon.Skein.Bigon (coordSet mem_coordSet_arcs StripCurve graphCurve uCurve)
open Published2.Links.StatedTangle (turnPos capTurn strandArcs turnArc strandPos)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Canon.ManifoldOrientation (𝓡∂ 2) F}
  {ψ : EuclideanHalfSpace 2 → F} {f : ℝ → ℝ} {h : F × ℝ → ℝ} {W : Slot o} {A B : ℝ → ℝ}

/-- The coordinates of a point of the half-plane give it back. -/
theorem planeCoords_val (y : EuclideanHalfSpace 2) : planeCoords (y.1 0) (y.1 1) = y := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  exacts [planeCoords_zero y.2, planeCoords_one y.2]

namespace IsExchangeSlot

variable (hW : IsExchangeSlot ψ W A B)
include hW

/-- The first coordinates are not negative. -/
theorem nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ A x :=
  hW.map_zero.symm.trans_le (hW.strictMono.monotone hx)

/-- The slot reaches beyond the turning point of the cap. -/
theorem two_lt : 2 < A 1 := by
  refine lt_of_eq_of_lt ?_ (hW.strictMono (show (5 / 8 : ℝ) < 1 by norm_num))
  rw [hW.map_of_mem _ (by norm_num)]
  norm_num

/-- The framed points of the slot in the slanted plane. -/
theorem frame_eq {x y : ℝ} (hx : 0 ≤ x) (hy : |y| ≤ 1 / 4) :
    W.frame (x, y, 1 / 2 - 1 / 4 * y) = slantFrame ψ (planeCoords (A x) (4 * y)) := by
  rw [slantFrame, planeCoords_one (hW.nonneg hx), ← hW.map_of_abs_le y hy, ← hW.surf_eq x y hx,
    hW.map_of_abs_le y hy, Slot.frame, Slot.height, hW.center_eq, hW.size_eq]
  congr 1
  · ring
  · norm_num

/-- The points over which the slanted plane lies in the slot. -/
theorem exists_frame_eq {y : EuclideanHalfSpace 2} (h0 : y.1 0 < A 1) (h1 : |y.1 1| ≤ 1) :
    ∃ x ∈ Ico (0 : ℝ) 1, A x = y.1 0 ∧
      W.frame (x, y.1 1 / 4, 1 / 2 - 1 / 4 * (y.1 1 / 4)) = slantFrame ψ y := by
  obtain ⟨x, hx, e⟩ := intermediate_value_Icc zero_le_one hW.continuous.continuousOn
    (show y.1 0 ∈ Icc (A 0) (A 1) from ⟨hW.map_zero.trans_le y.2, h0.le⟩)
  refine ⟨x, ⟨hx.1, hW.strictMono.lt_iff_lt.1 (e.trans_lt h0)⟩, e, ?_⟩
  rw [hW.frame_eq hx.1 (by rw [abs_div, abs_of_pos (four_pos (α := ℝ))]; linarith), e,
    mul_div_cancel₀ _ (four_ne_zero (α := ℝ)), planeCoords_val]

/-- The part of the slanted plane in the slot. -/
theorem proj_mem_inner_iff (hψ : Injective ψ) {y : EuclideanHalfSpace 2} (h1 : |y.1 1| ≤ 1) :
    (slantFrame ψ y).proj ∈ W.inner ↔ y.1 0 < A 1 := by
  have key : ∀ {y : EuclideanHalfSpace 2}, y.1 0 < A 1 → |y.1 1| ≤ 1 →
      (slantFrame ψ y).proj ∈ W.inner := fun {y} h0 h1 => by
    obtain ⟨x, hx, -, e⟩ := hW.exists_frame_eq h0 h1
    have := _root_.abs_le.1 h1
    exact e ▸ ⟨_, ⟨hx, by constructor <;> linarith⟩, rfl⟩
  refine ⟨fun hm => ?_, fun h0 => key h0 h1⟩
  obtain ⟨q, ⟨hq, -⟩, e⟩ := hm
  have e1 : W.surf q.1 q.2.1 = ψ y := congrArg Prod.fst e
  rw [hW.surf_eq _ _ hq.1] at e1
  rw [← hψ e1, planeCoords_zero (hW.nonneg hq.1)]
  exact hW.strictMono hq.2

/-- The slot lies in the moved half-ball. -/
theorem inner_subset (hh : IsExchangeShift ψ f h) (hf : Continuous f) :
    W.inner ⊆ heightMove h '' exchangeZone ψ f := by
  rintro _ ⟨⟨x, y, z⟩, ⟨hx, hz⟩, rfl⟩
  have hx0 := hW.nonneg hx.1
  have hw : W.height z = 1 / 2 + 1 / 2 * (z - 1 / 2) := by
    rw [Slot.height, hW.center_eq, hW.size_eq]
  have hc : Continuous fun t => h (ψ (planeCoords (A x) (B y)), f t) :=
    hh.contMDiff.continuous.comp (continuous_const.prodMk hf)
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc (show (-(1 / 4) : ℝ) ≤ 5 / 4 by norm_num)
    hc.continuousOn (show W.height z ∈ Icc _ _ from
      ⟨(hh.apply_low _ _ le_rfl).trans (by linarith [hz.1]),
        le_trans (by linarith [hz.2]) (hh.apply_high _ _ le_rfl)⟩)
  refine ⟨_, ⟨(planeCoords (A x) (B y), t), ⟨⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩,
    by constructor <;> linarith [ht.1, ht.2]⟩, ?_⟩, rfl⟩, Prod.ext (hW.surf_eq x y hx.1).symm e⟩
  · rw [planeCoords_zero hx0, abs_of_nonneg hx0]
    linarith [hW.le x]
  · rw [planeCoords_one hx0]
    exact hW.abs_le y
  · exact (planeCoords_zero hx0).trans_le (hW.le x)

/-- The strands of a boundary triple lie over the lines of the standard strands. -/
theorem exists_strandLines {q : ℝ × ℝ × ℝ}
    (hq : q ∈ coordSet (fun i : Fin 0 => i.elim0) (strandArcs (1 / 4))) :
    ∃ y ∈ strandLines, slantFrame ψ y = W.frame q := by
  obtain ⟨i, t, ht, rfl⟩ := mem_coordSet_arcs.1 hq
  have h1 := Published2.Links.StatedTangle.abs_strandPos i
  refine ⟨_, ⟨?_, ?_⟩, (hW.frame_eq ht.1 h1.le).symm⟩
  · exact (planeCoords_zero (hW.nonneg ht.1)).trans_le (hW.le t)
  · rw [planeCoords_one (hW.nonneg ht.1), mul_pow, ← sq_abs (strandPos i), h1]
    norm_num

/-- The framed points over the standard strands lie on the strands of a boundary triple. -/
theorem slantFrame_mem_strandArcs {y : EuclideanHalfSpace 2} (hy : y ∈ strandLines)
    (h0 : y.1 0 < A 1) :
    slantFrame ψ y ∈ W.frame '' coordSet (fun i : Fin 0 => i.elim0) (strandArcs (1 / 4)) := by
  obtain ⟨x, hx, -, e⟩ := hW.exists_frame_eq h0 (lines_le (.inl hy)).2
  refine ⟨_, mem_coordSet_arcs.2 ?_, e⟩
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (hy.2.trans (one_pow 2).symm) with h1 | h1
  · refine ⟨1, x, Ico_subset_Icc_self hx, ?_⟩
    rw [h1]
    norm_num [StripCurve.coord, strandArcs, graphCurve, strandPos]
  · refine ⟨0, x, Ico_subset_Icc_self hx, ?_⟩
    rw [h1]
    norm_num [StripCurve.coord, strandArcs, graphCurve, strandPos]

/-- The equation of the cap in the coordinates of the slot. -/
theorem smoothTransition_eq {x : ℝ} (hx : 1 / 2 ≤ x) :
    Real.smoothTransition (2 - A x) = Real.smoothTransition (5 / 2 - 4 * x) := by
  rcases le_or_gt x (5 / 8) with h1 | h1
  · rw [hW.map_of_mem x ⟨hx, h1⟩]
    ring_nf
  · have h2 := hW.strictMono h1
    rw [hW.map_of_mem _ (by norm_num)] at h2
    rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith)]

/-- The turnback of a boundary triple lies over the line of the standard cap. -/
theorem exists_capLine {q : ℝ × ℝ × ℝ}
    (hq : q ∈ coordSet (fun i : Fin 0 => i.elim0) (turnArc (1 / 4) capTurn)) :
    ∃ y ∈ capLine, slantFrame ψ y = W.frame q := by
  obtain ⟨i, t, ht, rfl⟩ := mem_coordSet_arcs.1 hq
  set s := 2 * t - 1
  have h0 := Published2.Links.StatedTangle.half_le_turnPos s
  have h1 := capTurn_sq s
  have h2 := Real.smoothTransition.nonneg (5 / 2 - 4 * turnPos s)
  have h3 : |capTurn s| ≤ 1 / 4 := abs_le_of_sq_le_sq (by nlinarith) (by norm_num)
  have hs : 0 ≤ turnPos s := one_half_pos.le.trans h0
  refine ⟨_, ⟨?_, ?_⟩, (hW.frame_eq hs h3).symm⟩
  · exact (planeCoords_zero (hW.nonneg hs)).trans_le (hW.le _)
  · rw [planeCoords_one (hW.nonneg hs), planeCoords_zero (hW.nonneg hs), hW.smoothTransition_eq h0]
    exact h1

/-- The framed points over the standard cap lie on the turnback of a boundary triple. -/
theorem slantFrame_mem_turnArc {y : EuclideanHalfSpace 2} (hy : y ∈ capLine)
    (h0 : y.1 0 < A 1) :
    slantFrame ψ y ∈ W.frame '' coordSet (fun i : Fin 0 => i.elim0) (turnArc (1 / 4) capTurn) := by
  obtain ⟨x, hx, hxy, e⟩ := hW.exists_frame_eq h0 (lines_le (.inr hy)).2
  refine ⟨_, mem_coordSet_arcs.2 ?_, e⟩
  have h2 := hy.2
  have hx2 : 1 / 2 ≤ x := by
    by_contra! h1
    have h3 := hW.strictMono h1
    rw [hxy, hW.map_of_mem _ (by norm_num)] at h3
    have := Real.half_lt_smoothTransition (show 1 / 2 < 2 - y.1 0 by linarith)
    nlinarith [sq_nonneg (y.1 1)]
  rw [← hxy, hW.smoothTransition_eq hx2] at h2
  obtain ⟨s, hs, h3, h4⟩ := exists_capTurn (x := x) (y := y.1 1 / 4) ⟨hx2, hx.2.le⟩
    (by rw [mul_div_cancel₀ _ (four_ne_zero (α := ℝ))]; exact h2)
  refine ⟨0, (s + 1) / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
  have h5 : 2 * ((s + 1) / 2) - 1 = s := by ring
  simp only [StripCurve.coord, turnArc, uCurve, h5, h3, h4]

end IsExchangeSlot

/-- **The framed points of tangles over lines.**  Two sets of framed points consist in the moved
half-ball of the framed points of the slanted plane over two lines, which agree far from the
boundary, and are equal outside it.  Then one of them consists of the part of the other one outside
the slot and of the points of the slot over its line. -/
theorem support_eq_of_lines (hψ : Injective ψ) (hW : IsExchangeSlot ψ W A B)
    (hh : IsExchangeShift ψ f h) (hf : Continuous f) {S S' : Set (FramedPoint F)}
    {Y Y' : Set (EuclideanHalfSpace 2)} {C : Set (ℝ × ℝ × ℝ)}
    (hS : ∀ z, z.proj ∈ heightMove h '' exchangeZone ψ f → (z ∈ S ↔ ∃ y ∈ Y, slantFrame ψ y = z))
    (hS' : ∀ z, z.proj ∈ heightMove h '' exchangeZone ψ f →
      (z ∈ S' ↔ ∃ y ∈ Y', slantFrame ψ y = z))
    (hout : ∀ z, z.proj ∉ heightMove h '' exchangeZone ψ f → (z ∈ S ↔ z ∈ S'))
    (hY : ∀ y ∈ Y, y.1 0 ≤ 5 / 2 ∧ |y.1 1| ≤ 1) (hY' : ∀ y ∈ Y', |y.1 1| ≤ 1)
    (hYY : ∀ y : EuclideanHalfSpace 2, 2 ≤ y.1 0 → (y ∈ Y ↔ y ∈ Y'))
    (h1 : ∀ q ∈ C, ∃ y ∈ Y, slantFrame ψ y = W.frame q)
    (h2 : ∀ y ∈ Y, y.1 0 < A 1 → slantFrame ψ y ∈ W.frame '' C) :
    S = {z ∈ S' | z.proj ∉ W.inner} ∪ W.frame '' C := by
  have hin := hW.inner_subset hh hf
  have key : ∀ z, z.proj ∉ W.inner → (z ∈ S ↔ z ∈ S') := fun z hz => by
    by_cases hK : z.proj ∈ heightMove h '' exchangeZone ψ f
    · rw [hS z hK, hS' z hK]
      refine exists_congr fun y => and_congr_left fun e => ?_
      subst e
      constructor
      · intro hy
        rw [hW.proj_mem_inner_iff hψ (hY y hy).2, not_lt] at hz
        exact (hYY y (hW.two_lt.le.trans hz)).1 hy
      · intro hy
        rw [hW.proj_mem_inner_iff hψ (hY' y hy), not_lt] at hz
        exact (hYY y (hW.two_lt.le.trans hz)).2 hy
    · exact hout z hK
  ext z
  constructor
  · intro hz
    by_cases hi : z.proj ∈ W.inner
    · obtain ⟨y, hy, rfl⟩ := (hS z (hin hi)).1 hz
      exact .inr (h2 y hy ((hW.proj_mem_inner_iff hψ (hY y hy).2).1 hi))
    · exact .inl ⟨(key z hi).1 hz, hi⟩
  · rintro (⟨hz, hi⟩ | ⟨q, hq, rfl⟩)
    · exact (key z hi).2 hz
    · obtain ⟨y, hy, e⟩ := h1 q hq
      rw [← e]
      exact (hS _ (hh.proj_slantFrame_mem (hY y hy).1 (hY y hy).2)).2 ⟨y, hy, rfl⟩

end Published3.Links.Tangles
