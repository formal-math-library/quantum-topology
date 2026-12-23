import Canon.Other.Proofs.Knot.SeifertSurface
import Canon.Other.Proofs.Lemmas.Knot.SeifertAlgorithm.Boundary
import Canon.Other.Proofs.Lemmas.Knot.SeifertAlgorithm.Decomposition
import Canon.Other.Proofs.Lemmas.Knot.Seifert.SurfaceIsotopy

/-!
# Seifert's algorithm

The domes and bands over a projection with a connected diagram form a Seifert surface of the link
at the heights of the edges of the bands. An isotopy carries it to a Seifert surface of every link
with this diagram.

## Main results

* `Canon.LinkDiagram.ProjectionFrame.seifertSurface`
* `Canon.LinkDiagram.nonempty_seifertSurface`
-/

noncomputable section

open scoped ContDiff Topology RealInnerProductSpace
open Set Function

namespace Canon.LinkDiagram.ProjectionFrame

open SeifertBand (ground spacePoint bend edgeHeight)

variable {D : LinkDiagram} {L : Link} (F : ProjectionFrame D L)

lemma mem_image_of_bottomHeight_eq_zero {i : Fin L.numComponents} {t : ℝ}
    (h : F.bottomHeight i t = 0) : spacePoint (L.shadow i t) 0 ∈ F.bottomLink.image :=
  mem_iUnion.2 ⟨i, t, by rw [← h]; rfl⟩

/-- A point of a circle at height zero is on the link or in the middle of a corner. -/
lemma mem_image_or_corner (k : F.SeifertCircle) {x : ℝ × ℝ} (hx : x ∈ range (F.loop k)) :
    spacePoint x 0 ∈ F.bottomLink.image ∨
      ∃ c b q, |q| < 1 ∧ x = F.arc (c, b) q := by
  have harc : ∀ c b q, |q| ≤ 2 → spacePoint (F.arc (c, b) q) 0 ∈ F.bottomLink.image ∨
      ∃ c' b' q', |q'| < 1 ∧ F.arc (c, b) q = F.arc (c', b') q' := by
    intro c b q hq
    rcases lt_or_ge |q| 1 with h | h
    · exact Or.inr ⟨c, b, q, h, rfl⟩
    refine Or.inl ?_
    have hz : ∀ b', F.bottomHeight (F.strand (c, b')).1
        ((F.strand (c, b')).2 + F.size * q) = 0 := fun b' => by
      rw [F.bottomHeight_near (c, b') (by linarith),
        SeifertBand.edgeHeight_eq_zero _ ((one_le_sq_iff_one_le_abs q).2 h)]
    rcases le_abs.1 h with h | h
    · rw [F.arc_of_one_le (c, b) h]
      exact F.mem_image_of_bottomHeight_eq_zero (hz b)
    · rw [F.arc_of_le_neg_one (c, b) (by linarith)]
      exact F.mem_image_of_bottomHeight_eq_zero (hz !b)
  rcases F.mem_range_loop k hx with ⟨v, -, u, hu, rfl⟩ | ⟨⟨i, hi⟩, -, t, rfl⟩
  · rcases lt_or_ge u (1 / 4) with h1 | h1
    · rw [F.piece_of_lt v h1]
      exact harc v.1 v.2 _ (abs_le.2 ⟨by linarith [hu.1], by linarith⟩)
    rcases lt_or_ge u (3 / 4) with h2 | h2
    · rw [F.piece_of_mem v ⟨h1, h2⟩, edgeShadow]
      refine Or.inl (F.mem_image_of_bottomHeight_eq_zero (F.bottomHeight_eq_zero
        fun ⟨c, b⟩ q k he hq heq => ?_))
      refine F.shadow_ne_chart v (F.travel_mem_Icc v ⟨h1, h2.le⟩) c
        (edge_mem_openSquare b (by linarith : |q| < 3)) (show |q| < 2 by linarith) ?_
      rw [heq, L.shadow_add_int, F.chart_branch, he]
    · rw [F.piece_of_ge v h2]
      exact harc _ _ _ (abs_le.2 ⟨by linarith, by linarith [hu.2]⟩)
  · exact Or.inl (F.mem_image_of_bottomHeight_eq_zero
      (F.bottomHeight_eq_zero fun x q k he _ _ => hi x he))

/-- Off the link the surface is cut out by one regular equation. -/
lemma exists_chart_seifertCarrier {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ F.seifertCarrier)
    (hL : y ∉ F.bottomLink.image) :
    ∃ U : Set (EuclideanSpace ℝ (Fin 3)), IsOpen U ∧ y ∈ U ∧
      ∃ f : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiffOn ℝ ∞ f U ∧
        F.seifertCarrier ∩ U = {x ∈ U | f x = 0} ∧
        0 < fderiv ℝ f y (F.seifertNormal y) ∧
          ∀ v, ⟪F.seifertNormal y, v⟫ = 0 → fderiv ℝ f y v = 0 := by
  rcases F.mem_seifertCarrier.1 hy with ⟨c, hc⟩ | ⟨k, hk⟩
  · rcases (F.band_height_nonpos hc).lt_or_eq with hz | hz
    · have hwin := F.band_subset_windowSpace c hc
      obtain ⟨hw, he⟩ := F.bandPoint_bandCoord hwin
      obtain ⟨h0, h1⟩ := (F.mem_seifertCarrier_iff_of_neg hwin hz).1 hy
      rcases h1.lt_or_eq with h1 | h1
      · exact F.exists_chart_of_neg hc hz h1
      refine absurd ?_ hL
      obtain ⟨b, hb⟩ : ∃ b, F.bandSlope c y = branchSign b := by
        rcases abs_eq (zero_le_one (α := ℝ)) |>.1 h1 with h | h
        · exact ⟨true, h⟩
        · exact ⟨false, h⟩
      generalize hv : F.bandCoord c y = v at hw he
      obtain ⟨p, q, z⟩ := v
      have hz' : z < 0 := by rw [show z = y 2 from congrArg (·.2.2) hv.symm]; exact hz
      have hq : q = branchSign b * p := by
        have := SeifertBand.eq_slope_mul (z := (F.bandCoord c y).2.2) hz
          (F.bandEqn_eq_zero_iff.1 h0)
        rw [show SeifertBand.slope _ _ _ = branchSign b from hb, hv] at this
        exact this
      have hp : p = branchSign b * q := by
        rw [hq]; cases b <;> simp [branchSign]
      have hslope : SeifertBand.slope p q z = branchSign b := by rw [← hb, bandSlope, hv]
      have hs := branchSign_cases b
      have hbz := SeifertBand.bend_pos hz'
      have hbend : bend z = SeifertBand.gap q / (1 + branchSign b / 2) := by
        rw [SeifertBand.slope, div_eq_iff hbz.ne', hp, mul_pow] at hslope
        rw [eq_div_iff (by rcases hs with h | h <;> rw [h] <;> norm_num)]
        rcases hs with h | h <;> rw [h] at hslope ⊢ <;> linarith
      have hq1 : |q| < 1 := by
        rw [← sq_lt_one_iff_abs_lt_one]
        by_contra! hle
        rw [SeifertBand.gap_eq_zero hle, zero_div] at hbend
        exact hbz.ne' hbend
      have hzb : z = edgeHeight (branchSign b) q := by
        rw [← SeifertBand.bend_edgeHeight hs] at hbend
        have he := SeifertBand.edgeHeight_neg hs ((sq_lt_one_iff_abs_lt_one q).2 hq1)
        exact le_antisymm ((SeifertBand.bend_le_bend he).1 hbend.ge)
          ((SeifertBand.bend_le_bend hz').1 hbend.le)
      refine mem_iUnion.2 ⟨(F.strand (c, b)).1, (F.strand (c, b)).2 + F.size * q + ((0 : ℤ) : ℝ),
        ?_⟩
      rw [F.curve_window c b (by linarith) 0, ← hp, ← hzb]
      exact he
    · obtain ⟨hw, he⟩ := F.bandPoint_bandCoord (F.band_subset_windowSpace c hc)
      obtain ⟨hp, hq⟩ := corner_of_mem_piece
        ((F.mem_band_iff (F.band_subset_windowSpace c hc)).1 hc) hz
      obtain ⟨b, hb⟩ := exists_branchSign_mul hp
      have hye : y = spacePoint (F.arc (c, b) (F.bandCoord c y).2.1) 0 := by
        conv_lhs => rw [← he]
        rw [bandPoint, arc, ← hb]
        exact congrArg (spacePoint _) hz
      rcases hq.lt_or_eq with hq | hq
      · rw [hye]
        exact F.exists_chart_of_corner c b hq
      · refine absurd ?_ hL
        obtain ⟨s, hs, -⟩ := F.exists_loop_eq_arc c b (q := (F.bandCoord c y).2.1) (by linarith)
        rcases F.mem_image_or_corner _ ⟨s, hs⟩ with h | ⟨c', b', q', hq', h⟩
        · rw [hye]; exact h
        · obtain ⟨-, rfl⟩ := F.arc_injective (by linarith) (by linarith) h
          linarith
  · rcases hk.1.lt_or_eq with hz | hz
    · exact F.exists_chart_of_pos hk hz
    · have hx := ((F.mem_dome_iff_of_le (hz ▸ zero_le_one.trans (F.one_le_capStart k))).1 hk).2
      have hye : y = spacePoint (ground y) 0 := SeifertBand.eq_spacePoint rfl hz.symm
      rcases F.mem_image_or_corner k hx with h | ⟨c, b, q, hq, h⟩
      · exact absurd (hye ▸ h) hL
      · rw [hye, h]
        exact F.exists_chart_of_corner c b hq

/-- The Seifert surface of Seifert's algorithm, over the link at the heights of the edges. -/
def seifertSurface (hconn : D.toUnorientedDiagram.IsConnected) :
    SeifertSurface F.bottomLink where
  carrier := F.seifertCarrier
  normal := F.seifertNormal
  numComponents_pos := F.numComponents_pos hconn
  isCompact := F.isCompact_seifertCarrier
  isConnected := F.isConnected_seifertCarrier hconn
  image_subset := F.image_bottomLink_subset
  continuousOn_normal := F.continuousOn_seifertNormal
  norm_normal _ := F.norm_seifertNormal
  exists_chart _ := F.exists_chart_seifertCarrier
  exists_boundary_chart := F.hasBoundaryChart

end Canon.LinkDiagram.ProjectionFrame

namespace Canon.LinkDiagram

/-- A link with a connected diagram has a Seifert surface. -/
theorem nonempty_seifertSurface {D : LinkDiagram} {L : Link} (hD : D.Represents L)
    (hconn : D.toUnorientedDiagram.IsConnected) : Nonempty (SeifertSurface L) := by
  obtain ⟨L', hL, hp⟩ := hD
  obtain ⟨F⟩ := hp.nonempty_frame
  obtain ⟨e, ψ, h, hc⟩ := (hL.trans F.isIsotopic_bottomLink).symm
  exact ⟨(F.seifertSurface hconn).map e ψ h hc⟩

end Canon.LinkDiagram
