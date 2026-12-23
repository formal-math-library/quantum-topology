/-
Coordinates on the strips along the sides.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.Side
import Canon.Lemmas.Topology.TetrahedralGluing.Interiors

/-!
# Squares of segments

For every positive margin the segments in a strip are parametrised by the proportion in which the
corner of the face shares with the corner of the next face along the side.  With the time on the
segment this makes squares, which are glued along their edges as the rim labels say.

## Main definitions and results

* `NormalSurfaces.sideFraction`, `NormalSurfaces.sideSquare`.
* `NormalSurfaces.IsFlatCoordinates.sideSquare_spec`: a square consists of points of its strip.
* `NormalSurfaces.IsFlatCoordinates.exists_eq_sideSquare`: the squares fill the strip.
* `NormalSurfaces.IsFlatCoordinates.sideSquare_rimAlong`, and its companions: the gluings.

This file contains lemmas and auxiliary definitions only.
-/

open Set Equiv NormalSurface TetrahedralGluing

noncomputable section

namespace NormalSurfaces

variable {τ : Type} (x : τ × Fin 10 → ℕ) (q : τ → Option (Fin 3))

/-- The share of the corner of the face of a label against the corner of the next face. -/
def sideFraction (L : RimLabel τ) (y : Fin 4 → ℝ) : ℝ :=
  y (L.2 0) / (y (L.2 0) + y ((rimAlong q L).2 0))

/-- A point of given share and margin halfway between the two groups. -/
def sideSeed (L : RimLabel τ) (f m : ℝ) (i : Fin 4) : ℝ :=
  let c := if (rimAlong q L).2 0 = L.2 2 then m else (1 - m) / 2
  if i = L.2 0 then c * f else if i = (rimAlong q L).2 0 then c * (1 - f)
  else if i = L.2 2 then m else (1 - m) / 2

open Classical in
/-- The point at the time `(u + 1) / 2` on the segment of given share and margin; outside the
ranges of these numbers it is not used. -/
def sideSquare (η : ℝ) (L : RimLabel τ) (f u m : ℝ) : stdSimplex ℝ (Fin 4) :=
  if h : sideEnd x q η L (sideSeed q L f m) ∈ stdSimplex ℝ (Fin 4) then
    segPoint (sidePoint x q η L ⟨_, h⟩) (sidePoint x q η (rimOther L) ⟨_, h⟩)
      (projIcc 0 1 zero_le_one ((u + 1) / 2))
  else stdSimplex.vertex 0

variable {x q} {L : RimLabel τ}

/-- The corner of the next face, in the three kinds of sides. -/
theorem rimAlong_face_cases (L : RimLabel τ) :
    ((rimAlong q L).2 0 = L.2 2 ∧ sideGroup q L = {L.2 1} ∧ sideGroup q (rimOther L) = {L.2 3} ∧
      ∀ y, sideMargin q L y = y (L.2 0) + y (L.2 2)) ∨
    ((rimAlong q L).2 0 = L.2 1 ∧ sideGroup q L = {L.2 1, L.2 0} ∧
      sideGroup q (rimOther L) = {L.2 3} ∧ ∀ y, sideMargin q L y = y (L.2 2)) ∨
    ((rimAlong q L).2 0 = L.2 3 ∧ sideGroup q L = {L.2 1} ∧
      sideGroup q (rimOther L) = {L.2 3, L.2 0} ∧ ∀ y, sideMargin q L y = y (L.2 2)) := by
  have hne : ∀ i j : Fin 4, i ≠ j → L.2 i ≠ L.2 j := fun i j => L.2.injective.ne
  obtain ⟨h, h0, h1, -, -⟩ := rimOther_apply L
  rcases hq : q L.1 with _ | k
  · exact .inl ⟨by simp [rimAlong, hq], by simp [sideGroup, hq], by simp [sideGroup, h, hq, h1],
      fun y => by simp [sideMargin, hq]⟩
  have e : (rimAlong q L).2 0 = squareMate k (L.2 0) := by simp [rimAlong, hq]
  rw [e]
  obtain ⟨i, hi⟩ := L.2.surjective (squareMate k (L.2 0))
  fin_cases i
  · exact absurd hi.symm (squareMate_ne k _)
  · exact .inr <| .inl ⟨hi.symm, by simp [sideGroup, hq, ← hi],
      by simp [sideGroup, h, hq, h0, h1, ← hi], fun y => by simp [sideMargin, hq, ← hi]⟩
  · exact .inl ⟨hi.symm, by simp [sideGroup, hq, ← hi],
      by simp [sideGroup, h, hq, h0, h1, ← hi], fun y => by simp [sideMargin, hq, ← hi]⟩
  · exact .inr <| .inr ⟨hi.symm, by simp [sideGroup, hq, ← hi],
      by simp [sideGroup, h, hq, h0, h1, ← hi], fun y => by simp [sideMargin, hq, ← hi]⟩

/-- A seed lies in the tetrahedron, with its share and margin and with both groups there. -/
theorem sideSeed_spec {f m : ℝ} (hf : f ∈ Icc (0 : ℝ) 1) (hm0 : 0 < m) (hm1 : m < 1) :
    sideSeed q L f m ∈ stdSimplex ℝ (Fin 4) ∧ sideMargin q L (sideSeed q L f m) = m ∧
      sideFraction q L (sideSeed q L f m) = f ∧
      0 < ∑ i ∈ sideGroup q L, sideSeed q L f m i ∧
      0 < ∑ i ∈ sideGroup q (rimOther L), sideSeed q L f m i := by
  have hne : ∀ i j : Fin 4, i ≠ j → L.2 i ≠ L.2 j := fun i j => L.2.injective.ne
  have h1 := sub_nonneg.2 hf.2
  have hsum := fun F : Fin 4 → ℝ => sum_eq_label L.2 F
  rcases rimAlong_face_cases (q := q) L with
    ⟨ej, g1, g3, hmar⟩ | ⟨ej, g1, g3, hmar⟩ | ⟨ej, g1, g3, hmar⟩ <;>
  · refine ⟨⟨fun i => ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · have := hf.1; have : 0 ≤ (1 - m) / 2 := by linarith
      simp only [sideSeed]
      split_ifs <;> positivity
    · rw [hsum]; simp [sideSeed, ej, hne]; ring
    · rw [hmar]; simp [sideSeed, ej, hne]; try ring
    · simp only [sideFraction, sideSeed, ej]; simp [hne]
      rw [div_eq_iff] <;> [ring; (intro h; nlinarith)]
    · rw [g1]; simp [sideSeed, ej, hne]; nlinarith
    · rw [g3]; simp [sideSeed, ej, hne]; nlinarith

variable {g : TetrahedralGluing τ} {η ε : ℝ}

/-- The share is constant on a line. -/
theorem sideFraction_sideLine {y : Fin 4 → ℝ} (ha : 0 < ∑ j ∈ sideGroup q L, y j)
    (hb : 0 < ∑ j ∈ sideGroup q (rimOther L), y j) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    sideFraction q L (sideLine q L y θ) = sideFraction q L y := by
  have hne : ∀ i j : Fin 4, i ≠ j → L.2 i ≠ L.2 j := fun i j => L.2.injective.ne
  have hT := add_pos ha hb
  rcases rimAlong_face_cases (q := q) L with ⟨ej, g1, g3, -⟩ | ⟨ej, g1, g3, -⟩ | ⟨ej, g1, g3, -⟩ <;>
    simp only [sideFraction, ej]
  · rw [sideLine_apply_rest θ (by simp [g1, hne]) (by simp [g3, hne]),
      sideLine_apply_rest θ (by simp [g1, hne]) (by simp [g3, hne])]
  · rw [sideLine_apply_self θ (by simp [g1]), sideLine_apply_self θ (by simp [g1]), ← mul_add,
      mul_div_mul_left]
    exact (mul_pos (sub_pos.2 h1) (div_pos hT ha)).ne'
  · rw [sideLine_apply_other θ (by simp [g3]), sideLine_apply_other θ (by simp [g3]), ← mul_add,
      mul_div_mul_left]
    exact (mul_pos h0 (div_pos hT hb)).ne'

/-- Margin and share determine the limit points. -/
theorem sidePure_eq_of_data {y : Fin 4 → ℝ} (hy : y ∈ stdSimplex ℝ (Fin 4))
    (hm0 : 0 < sideMargin q L y) (ha : 0 < ∑ j ∈ sideGroup q L, y j) (i : Fin 4) :
    sidePure q L y i =
      if (rimAlong q L).2 0 = L.2 2 then
        if i = L.2 1 then 1 - sideMargin q L y
        else if i = L.2 0 then sideMargin q L y * sideFraction q L y
        else if i = L.2 2 then sideMargin q L y * (1 - sideFraction q L y) else 0
      else if (rimAlong q L).2 0 = L.2 1 then
        if i = L.2 0 then (1 - sideMargin q L y) * sideFraction q L y
        else if i = L.2 1 then (1 - sideMargin q L y) * (1 - sideFraction q L y)
        else if i = L.2 2 then sideMargin q L y else 0
      else if i = L.2 1 then 1 - sideMargin q L y
      else if i = L.2 2 then sideMargin q L y else 0 := by
  have hne : ∀ i j : Fin 4, i ≠ j → L.2 i ≠ L.2 j := fun i j => L.2.injective.ne
  have hsum := (sum_eq_label L.2 y).symm.trans hy.2
  obtain ⟨k, rfl⟩ := L.2.surjective i
  rcases rimAlong_face_cases (q := q) L with
      ⟨ej, g1, g3, hmar⟩ | ⟨ej, g1, g3, hmar⟩ | ⟨ej, g1, g3, hmar⟩ <;>
    simp only [sideFraction, ej, hmar, g1, g3, sidePure] at hm0 ha ⊢ <;>
    simp [hne] at ha ⊢
  · fin_cases k <;> simp <;> field_simp <;> linarith
  · rw [add_comm (y (L.2 1))] at ha
    fin_cases k <;> simp
    all_goals rw [add_comm (y (L.2 1))]
    all_goals field_simp
    all_goals rw [show 1 - y (L.2 2) = y (L.2 0) + y (L.2 1) + y (L.2 3) by linarith]
    all_goals ring
  · fin_cases k <;> simp
    all_goals field_simp
    all_goals linarith

/-- **Margin and share determine the ends.** -/
theorem IsFlatCoordinates.sidePoint_eq_of_data (hx : IsFlatCoordinates g x)
    (hc : IsSquareChoice x q) (hm : IsMargin x η ε) {y z : stdSimplex ℝ (Fin 4)}
    (hy : y ∈ sideRegion x q η ε L) (hz : z ∈ sideRegion x q η ε L)
    (h0 : 0 < sideMargin q L (y : Fin 4 → ℝ))
    (hmar : sideMargin q L (z : Fin 4 → ℝ) = sideMargin q L (y : Fin 4 → ℝ))
    (hfr : sideFraction q L (z : Fin 4 → ℝ) = sideFraction q L (y : Fin 4 → ℝ)) :
    sidePoint x q η L z = sidePoint x q η L y ∧
      sidePoint x q η (rimOther L) z = sidePoint x q η (rimOther L) y := by
  obtain ⟨ha, hb⟩ := hx.sum_sideGroup_pos hc hm hy
  obtain ⟨ha', hb'⟩ := hx.sum_sideGroup_pos hc hm hz
  have hj : (rimAlong q (rimOther L)).2 0 = (rimAlong q L).2 0 := by
    rw [← rimOther_rimAlong, (rimOther_apply _).2.1]
  have hfr' : ∀ w : Fin 4 → ℝ, sideFraction q (rimOther L) w = sideFraction q L w := fun w => by
    simp only [sideFraction, hj, (rimOther_apply L).2.1]
  have p : sidePure q L (z : Fin 4 → ℝ) = sidePure q L (y : Fin 4 → ℝ) := funext fun i => by
    rw [sidePure_eq_of_data (y := (z : Fin 4 → ℝ)) z.2 (hmar ▸ h0) ha',
      sidePure_eq_of_data (y := (y : Fin 4 → ℝ)) y.2 h0 ha, hmar, hfr]
  have p' : sidePure q (rimOther L) (z : Fin 4 → ℝ) = sidePure q (rimOther L) (y : Fin 4 → ℝ) :=
    funext fun i => by
      rw [sidePure_eq_of_data (y := (z : Fin 4 → ℝ)) z.2
          (by rw [sideMargin_rimOther, hmar]; exact h0) hb',
        sidePure_eq_of_data (y := (y : Fin 4 → ℝ)) y.2 (by rwa [sideMargin_rimOther]) hb,
        sideMargin_rimOther, sideMargin_rimOther, hmar, hfr',
        hfr', hfr]
  constructor <;> refine stdSimplex.ext ?_
  · rw [hx.coe_sidePoint hc hm hz, hx.coe_sidePoint hc hm hy]
    simp only [sideLine, sideTime, p, p']
  · rw [hx.coe_sidePoint_rimOther hc hm hz, hx.coe_sidePoint_rimOther hc hm hy]
    simp only [sideLine, sideTime, rimOther_rimOther, p, p']

/-- The share at the other end. -/
theorem sideFraction_rimOther (L : RimLabel τ) (w : Fin 4 → ℝ) :
    sideFraction q (rimOther L) w = sideFraction q L w := by
  simp only [sideFraction, ← rimOther_rimAlong, (rimOther_apply _).2.1]

/-- **Every share and margin occur in a strip.** -/
theorem IsFlatCoordinates.exists_mem_sideRegion (hx : IsFlatCoordinates g x)
    (hc : IsSquareChoice x q) (hm : IsMargin x η ε) (L : RimLabel τ) {f m : ℝ}
    (hf : f ∈ Icc (0 : ℝ) 1) (hm0 : 0 < m) (hmε : m ≤ ε) :
    ∃ h : sideEnd x q η L (sideSeed q L f m) ∈ stdSimplex ℝ (Fin 4),
      ⟨_, h⟩ ∈ sideRegion x q η ε L ∧ sideMargin q L (sideEnd x q η L (sideSeed q L f m)) = m ∧
        sideFraction q L (sideEnd x q η L (sideSeed q L f m)) = f ∧
        sideSlack x q L (sidePure q L (sideSeed q L f m)) <
          sideSlack x q L (sidePure q (rimOther L) (sideSeed q L f m)) := by
  obtain ⟨a, b, hab⟩ : ∃ a b : Fin 4, a ≠ b := ⟨0, 1, by decide⟩
  have hε1 : ε < 1 / 4 := by
    have := hm.eps_lt L.1 a b
    have : (0 : ℝ) ≤ edgeGaps x L.1 a b := Nat.cast_nonneg _
    nlinarith [hm.eps_pos, hm.eta_lt]
  obtain ⟨hs, hsm, hsf, ha, hb⟩ := sideSeed_spec (q := q) (L := L) hf hm0 (by linarith)
  set z := sideSeed q L f m
  -- the slacks at the two limit points
  have key : ∀ M θ, sideMargin q M z ≤ ε → θ ∈ Icc (0 : ℝ) 1 →
      0 < ∑ j ∈ sideGroup q M, z j → 0 < ∑ j ∈ sideGroup q (rimOther M), z j →
      (θ = 0 → sideSlack x q M (sideLine q M z θ) < η) ∧
        1 ≤ sideSlack x q M (sideLine q M z θ) +
          sideSlack x q (rimOther M) (sideLine q M z θ) := fun M θ hle hθ h h' => by
    refine ⟨?_, hx.one_le_sideSlack_add ⟨_, sideLine_mem_stdSimplex h h' hs hθ.1 hθ.2⟩⟩
    rintro rfl
    refine hx.sideSlack_lt hc hm (sideLine_mem_stdSimplex h h' hs hθ.1 hθ.2)
      ((sideMargin_sideLine 0).trans_le hle) ?_
    rw [(sum_sideLine h h' 0).2, zero_mul]
    exact hm.eps_pos.le
  have hM : sideMargin q L z ≤ ε := hsm.trans_le hmε
  have k0 := key L 0 hM ⟨le_rfl, zero_le_one⟩ ha hb
  have k0' := key (rimOther L) 0 (by rw [sideMargin_rimOther]; exact hM) ⟨le_rfl, zero_le_one⟩ hb
    (by rwa [rimOther_rimOther])
  have h1 := key L 1 hM ⟨zero_le_one, le_rfl⟩ ha hb
  have e1 : sideLine q (rimOther L) z 0 = sideLine q L z 1 := by rw [sideLine_rimOther, sub_zero]
  have s0 := k0.1 rfl
  have s1 : η < sideSlack x q L (sideLine q L z 1) := by
    have := k0'.1 rfl
    rw [e1] at this
    linarith [h1.2, hm.eta_lt]
  simp only [sideLine, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at s0 s1
  have hT0 : 0 < sideTime x q η L z := div_pos (by linarith) (by linarith)
  have hT1 : sideTime x q η L z < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hmem : sideEnd x q η L z ∈ stdSimplex ℝ (Fin 4) :=
    sideLine_mem_stdSimplex ha hb hs hT0.le hT1.le
  have hs' : sideSlack x q L (sideEnd x q η L z) = η := by
    rw [sideEnd, sideLine, sideSlack_lineMap, sideTime]
    field_simp [(sub_pos.2 (s0.trans s1)).ne']
    ring
  have hmar : sideMargin q L (sideEnd x q η L z) = m := (sideMargin_sideLine _).trans hsm
  refine ⟨hmem, ⟨hmar.trans_le hmε, hs'.ge, ?_⟩, hmar, ?_, s0.trans s1⟩
  · have := (key L _ hM ⟨hT0.le, hT1.le⟩ ha hb).2
    simp only [sideEnd] at hs' ⊢
    show η ≤ sideSlack x q (rimOther L) (sideLine q L z (sideTime x q η L z))
    linarith [hm.eta_lt]
  · rw [sideEnd, sideFraction_sideLine ha hb hT0 hT1, hsf]

/-- Margins of the squares. -/
def squareRange (ε : ℝ) : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ Icc (-1) 1 ×ˢ Ioc 0 ε

/-- A time from `-1` to `1` as one of the unit interval. -/
theorem coe_projIcc_half {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    (projIcc (0 : ℝ) 1 zero_le_one ((u + 1) / 2) : ℝ) = (u + 1) / 2 := by
  rw [projIcc_of_mem _ ⟨by linarith [hu.1], by linarith [hu.2]⟩]

variable (hx : IsFlatCoordinates g x) (hc : IsSquareChoice x q) (hm : IsMargin x η ε)
include hx hc hm

/-- **A point of a square has its share, margin and time.** -/
theorem IsFlatCoordinates.sideSquare_spec (L : RimLabel τ) {f u m : ℝ}
    (hp : (f, u, m) ∈ squareRange ε) :
    sideSquare x q η L f u m ∈ sideRegion x q η ε L ∧
      sideMargin q L (sideSquare x q η L f u m : Fin 4 → ℝ) = m ∧
      sideFraction q L (sideSquare x q η L f u m : Fin 4 → ℝ) = f ∧
      sideSquare x q η L f u m =
        segPoint (sidePoint x q η L (sideSquare x q η L f u m))
          (sidePoint x q η (rimOther L) (sideSquare x q η L f u m))
          (projIcc 0 1 zero_le_one ((u + 1) / 2)) := by
  obtain ⟨hmem, hR, hmar, hfr, -⟩ := hx.exists_mem_sideRegion hc hm L hp.1 hp.2.2.1 hp.2.2.2
  rw [sideSquare, dif_pos hmem]
  set w : stdSimplex ℝ (Fin 4) := ⟨_, hmem⟩
  set s := projIcc (0 : ℝ) 1 zero_le_one ((u + 1) / 2)
  obtain ⟨θ, hθ, e⟩ := hx.coe_segPoint_sidePoint hc hm hR s
  obtain ⟨ha, hb⟩ := hx.sum_sideGroup_pos hc hm hR
  obtain ⟨h0, h1, h2⟩ := hx.sideTime_mem hc hm hR
  obtain ⟨p1, p2⟩ := hx.sidePoint_segPoint hc hm hR s
  refine ⟨hx.segPoint_mem_sideRegion hc hm hR s, ?_, ?_, by rw [p1, p2]⟩
  · rw [e, sideMargin_sideLine θ]; exact hmar
  · rw [e, sideFraction_sideLine ha hb (by linarith [hθ.1]) (by linarith [hθ.2])]; exact hfr

/-- **Share, margin and time determine a point of a strip.** -/
theorem IsFlatCoordinates.eq_sideSquare {y : stdSimplex ℝ (Fin 4)} {f u m : ℝ}
    (hy : y ∈ sideRegion x q η ε L) (hp : (f, u, m) ∈ squareRange ε)
    (hmar : sideMargin q L (y : Fin 4 → ℝ) = m) (hfr : sideFraction q L (y : Fin 4 → ℝ) = f)
    (hu : y = segPoint (sidePoint x q η L y) (sidePoint x q η (rimOther L) y)
      (projIcc 0 1 zero_le_one ((u + 1) / 2))) :
    y = sideSquare x q η L f u m := by
  obtain ⟨h1, h2, h3, h4⟩ := hx.sideSquare_spec hc hm L hp
  obtain ⟨e, e'⟩ := hx.sidePoint_eq_of_data hc hm h1 hy (by rw [h2]; exact hp.2.2.1)
    (hmar.trans h2.symm) (hfr.trans h3.symm)
  rw [hu, e, e', ← h4]

/-- **The squares fill a strip.** -/
theorem IsFlatCoordinates.exists_eq_sideSquare {y : stdSimplex ℝ (Fin 4)}
    (hy : y ∈ sideRegion x q η ε L) (h0 : 0 < sideMargin q L (y : Fin 4 → ℝ)) :
    ∃ u ∈ Icc (-1 : ℝ) 1,
      y = sideSquare x q η L (sideFraction q L (y : Fin 4 → ℝ)) u
        (sideMargin q L (y : Fin 4 → ℝ)) := by
  obtain ⟨s, hs⟩ := hx.exists_eq_segPoint hc hm hy
  have hu : (2 * (s : ℝ) - 1) ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
  have hf : sideFraction q L (y : Fin 4 → ℝ) ∈ Icc (0 : ℝ) 1 := by
    have h1 := coord_nonneg y (L.2 0)
    have h2 := coord_nonneg y ((rimAlong q L).2 0)
    exact ⟨div_nonneg h1 (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩
  refine ⟨_, hu, hx.eq_sideSquare hc hm hy ⟨hf, hu, h0, hy.1⟩ rfl rfl ?_⟩
  rw [show projIcc (0 : ℝ) 1 zero_le_one ((2 * (s : ℝ) - 1 + 1) / 2) = s from Subtype.ext (by
    rw [coe_projIcc_half hu]; ring)]
  exact hs

/-- The numbers of a point of a square are unique. -/
theorem IsFlatCoordinates.sideSquare_inj {f u m f' u' m' : ℝ} (hp : (f, u, m) ∈ squareRange ε)
    (hp' : (f', u', m') ∈ squareRange ε)
    (h : sideSquare x q η L f u m = sideSquare x q η L f' u' m') : f = f' ∧ u = u' ∧ m = m' := by
  obtain ⟨h1, h2, h3, h4⟩ := hx.sideSquare_spec hc hm L hp
  obtain ⟨-, h2', h3', h4'⟩ := hx.sideSquare_spec hc hm L hp'
  rw [h] at h1 h2 h3 h4
  have hs := segPoint_injective (hx.sidePoint_ne hc hm h1) (h4.symm.trans h4')
  have := congrArg Subtype.val hs
  rw [coe_projIcc_half hp.2.1, coe_projIcc_half hp'.2.1] at this
  exact ⟨h3.symm.trans h3', by linarith, h2.symm.trans h2'⟩

/-- **The square of the next face is the same, its share reversed.** -/
theorem IsFlatCoordinates.sideSquare_rimAlong {f u m : ℝ} (hp : (f, u, m) ∈ squareRange ε) :
    sideSquare x q η (rimAlong q L) (1 - f) u m = sideSquare x q η L f u m := by
  obtain ⟨h1, h2, h3, h4⟩ := hx.sideSquare_spec hc hm L hp
  obtain ⟨hR, hP⟩ := side_rimAlong (q := q) x η ε L
  obtain ⟨hR', hP'⟩ := side_rimAlong (q := q) x η ε (rimOther L)
  rw [← rimOther_rimAlong] at hR' hP'
  refine (hx.eq_sideSquare hc hm (hR.symm ▸ h1) ⟨⟨sub_nonneg.2 hp.1.2, by linarith [hp.1.1]⟩,
    hp.2⟩ ?_ ?_ ?_).symm
  · rw [(sideData_rimAlong x L).2.1, h2]
  · have hden : (sideSquare x q η L f u m : Fin 4 → ℝ) (L.2 0) +
        (sideSquare x q η L f u m : Fin 4 → ℝ) ((rimAlong q L).2 0) ≠ 0 := by
      obtain ⟨ha, hb⟩ := hx.sum_sideGroup_pos hc hm h1
      have hne : ∀ i j : Fin 4, i ≠ j → L.2 i ≠ L.2 j := fun i j => L.2.injective.ne
      rcases rimAlong_face_cases (q := q) L with
        ⟨ej, g1, g3, e⟩ | ⟨ej, g1, g3, e⟩ | ⟨ej, g1, g3, e⟩ <;> rw [ej]
      · rw [← e, h2]; exact hp.2.2.1.ne'
      · rw [g1, Finset.sum_pair (hne 1 0 (by decide))] at ha; linarith
      · rw [g3, Finset.sum_pair (hne 3 0 (by decide))] at hb; linarith
    simp only [sideFraction, rimAlong_rimAlong] at h3 ⊢
    set A := (sideSquare x q η L f u m : Fin 4 → ℝ) (L.2 0)
    set B := (sideSquare x q η L f u m : Fin 4 → ℝ) ((rimAlong q L).2 0)
    rw [← h3, eq_sub_iff_add_eq, add_comm B A, ← add_div, add_comm B A, div_self hden]
  · rw [hP, hP']; exact h4

/-- The square of the other end is the same, its time reversed. -/
theorem IsFlatCoordinates.sideSquare_rimOther {f u m : ℝ} (hp : (f, u, m) ∈ squareRange ε) :
    sideSquare x q η (rimOther L) f (-u) m = sideSquare x q η L f u m := by
  obtain ⟨h1, h2, h3, h4⟩ := hx.sideSquare_spec hc hm L hp
  refine (hx.eq_sideSquare hc hm (u := -u) (by rwa [sideRegion_rimOther])
    ⟨hp.1, ⟨neg_le_neg hp.2.1.2, neg_le.1 hp.2.1.1⟩, hp.2.2⟩
    (by rw [sideMargin_rimOther, h2]) (by rw [sideFraction_rimOther, h3]) ?_).symm
  rw [rimOther_rimOther, ← segPoint_symm]
  refine h4.trans ?_
  congr 1
  apply Subtype.ext
  rw [unitInterval.coe_symm_eq, coe_projIcc_half hp.2.1,
    coe_projIcc_half ⟨neg_le_neg hp.2.1.2, neg_le.1 hp.2.1.1⟩]
  ring

/-- **Over a face the squares go on.** -/
theorem IsFlatCoordinates.sideSquare_rimAcross {u m : ℝ} (hp : (0, u, m) ∈ squareRange ε) :
    sideSquare x q η (rimAcross g L) 0 u m =
      relabelPoint (g.vertexMap (L.1, L.2 0))⁻¹ (sideSquare x q η L 0 u m) := by
  obtain ⟨h1, h2, h3, h4⟩ := hx.sideSquare_spec hc hm L hp
  set y := sideSquare x q η L 0 u m
  have hy0 : (y : Fin 4 → ℝ) (L.2 0) = 0 := by
    rcases div_eq_zero_iff.1 h3 with h | h
    · exact h
    · linarith [coord_nonneg y (L.2 0), coord_nonneg y ((rimAlong q L).2 0)]
  obtain ⟨a1, a2⟩ := hx.side_rimAcross hc hm h1 hy0
  obtain ⟨-, b2⟩ := hx.side_rimAcross hc hm (L := rimOther L) (by rwa [sideRegion_rimOther])
    (by rwa [(rimOther_apply L).2.1])
  rw [← rimOther_rimAcross, (rimOther_apply L).1, (rimOther_apply L).2.1] at b2
  have hz : (relabelPoint (g.vertexMap (L.1, L.2 0))⁻¹ y : Fin 4 → ℝ)
      ((rimAcross g L).2 0) = 0 := by
    simpa [rimAcross] using hy0
  refine (hx.eq_sideSquare hc hm a1 hp ?_ ?_ ?_).symm
  · rw [(hx.side_face hc hz (coord_sum _)).1, ← h2, (hx.side_face hc hy0 (coord_sum _)).1]
    simp [rimAcross]
  · simp [sideFraction, hz]
  · rw [a2, b2, ← relabelPoint_segPoint, ← h4]

/-- The vanishing coordinates of a square lie at its two edges. -/
theorem IsFlatCoordinates.sideSquare_eq_zero {f u m : ℝ} (hp : (f, u, m) ∈ squareRange ε)
    {c : Fin 4} (h0 : (sideSquare x q η L f u m : Fin 4 → ℝ) c = 0) :
    (c = L.2 0 ∧ f = 0) ∨ (c = (rimAlong q L).2 0 ∧ f = 1) := by
  obtain ⟨h1, h2, h3, -⟩ := hx.sideSquare_spec hc hm L hp
  obtain ⟨ha, hb⟩ := hx.sum_sideGroup_pos hc hm h1
  set y := (sideSquare x q η L f u m : Fin 4 → ℝ)
  have hm0 : 0 < m := hp.2.2.1
  have hne : ∀ i j : Fin 4, i ≠ j → L.2 i ≠ L.2 j := fun i j => L.2.injective.ne
  obtain ⟨k, rfl⟩ := L.2.surjective c
  simp only [sideFraction] at h3
  rcases rimAlong_face_cases (q := q) L with
    ⟨ej, g1, g3, e⟩ | ⟨ej, g1, g3, e⟩ | ⟨ej, g1, g3, e⟩ <;>
    simp only [ej, g1, g3, e] at h2 h3 ha hb ⊢ <;> simp [hne] at ha hb
  · fin_cases k <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] at h0 ⊢
    · exact .inl ⟨trivial, by rw [← h3, h0, zero_div]⟩
    · exact absurd h0 ha.ne'
    · refine .inr ⟨trivial, ?_⟩
      rw [← h3, h0, add_zero, div_self]
      rw [h0] at h2; linarith
    · exact absurd h0 hb.ne'
  · fin_cases k <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] at h0 ⊢
    · exact .inl ⟨trivial, by rw [← h3, h0, zero_div]⟩
    · refine .inr ⟨trivial, ?_⟩
      rw [← h3, h0, add_zero, div_self]
      rw [h0] at ha; linarith
    · exact absurd h0 (h2 ▸ hm0).ne'
    · exact absurd h0 hb.ne'
  · fin_cases k <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] at h0 ⊢
    · exact .inl ⟨trivial, by rw [← h3, h0, zero_div]⟩
    · exact absurd h0 ha.ne'
    · exact absurd h0 (h2 ▸ hm0).ne'
    · refine .inr ⟨trivial, ?_⟩
      rw [← h3, h0, add_zero, div_self]
      rw [h0] at hb; linarith

/-- **The readings of a point of a square are points of squares.** -/
theorem IsFlatCoordinates.sideSquare_reading {f u m : ℝ} (hp : (f, u, m) ∈ squareRange ε)
    (hf : f < 1) {p' : Σ _ : τ, stdSimplex ℝ (Fin 4)}
    (h : Quot.mk g.Glued ⟨L.1, sideSquare x q η L f u m⟩ = Quot.mk g.Glued p') :
    ∃ M, (M = L ∨ f = 0 ∧ M = rimAcross g L) ∧ p' = ⟨M.1, sideSquare x q η M f u m⟩ := by
  set p : Σ _ : τ, stdSimplex ℝ (Fin 4) := ⟨L.1, sideSquare x q η L f u m⟩
  by_cases hf0 : f = 0
  · subst hf0
    have hz : ∀ c, (p.2 : Fin 4 → ℝ) c = 0 → c = L.2 0 := fun c hc' =>
      (hx.sideSquare_eq_zero hc hm hp hc').elim (·.1) fun h => absurd h.2 (by norm_num)
    set m₀ : Σ _ : τ, stdSimplex ℝ (Fin 4) :=
      ⟨(rimAcross g L).1, sideSquare x q η (rimAcross g L) 0 u m⟩
    have hm₀ : m₀ =
        ⟨(g.partner (p.1, L.2 0)).1, relabelPoint (g.vertexMap (p.1, L.2 0))⁻¹ p.2⟩ := by
      simp only [m₀, p, hx.sideSquare_rimAcross hc hm hp]
      rfl
    have hz₀ : ∀ c, (m₀.2 : Fin 4 → ℝ) c = 0 → c = (rimAcross g L).2 0 := fun c hc' =>
      (hx.sideSquare_eq_zero hc hm hp hc').elim (·.1) fun h => absurd h.2 (by norm_num)
    have hmem : p' ∈ ({p, m₀} : Set _) := by
      refine mem_of_mk_eq (fun r hr s hrs => ?_) (Or.inl rfl) h
      rcases hr with rfl | rfl
      · exact Or.inr ((eq_of_glued_of_unique hz hrs).trans hm₀.symm)
      · refine Or.inl ((eq_of_glued_of_unique hz₀ hrs).trans ?_)
        have hp0 : ∀ r : RimLabel τ,
            relabelPoint (g.vertexMap (r.1, r.2 0))⁻¹ (sideSquare x q η r 0 u m) =
              sideSquare x q η (rimAcross g r) 0 u m := fun r =>
          (hx.sideSquare_rimAcross hc hm (L := r) hp).symm
        simp only [m₀, p]
        rw [hp0]
        exact congrArg (fun r : RimLabel τ =>
          (⟨r.1, sideSquare x q η r 0 u m⟩ : Σ _ : τ, stdSimplex ℝ (Fin 4)))
          (rimAcross_rimAcross g L)
    exact hmem.elim (fun he => ⟨L, .inl rfl, he⟩) fun he => ⟨_, .inr ⟨rfl, rfl⟩, he⟩
  · have he : p = p' := eq_of_mk_eq_of_interior (fun c hc' =>
      (hx.sideSquare_eq_zero hc hm hp hc').elim (fun h => hf0 h.2) fun h => hf.ne h.2) h
    exact ⟨L, .inl rfl, he.symm⟩

/-- **What the squares have in common.** -/
theorem IsFlatCoordinates.sideSquare_mk_eq {L' : RimLabel τ} {f u m f' u' m' : ℝ}
    (hp : (f, u, m) ∈ squareRange ε) (hp' : (f', u', m') ∈ squareRange ε) (hf : f < 1)
    (h : Quot.mk g.Glued ⟨L.1, sideSquare x q η L f u m⟩ =
      Quot.mk g.Glued ⟨L'.1, sideSquare x q η L' f' u' m'⟩) :
    ∃ M, (M = L ∨ f = 0 ∧ M = rimAcross g L) ∧ m' = m ∧
      ((L' = M ∧ f' = f ∧ u' = u) ∨ (L' = rimAlong q M ∧ f' = 1 - f ∧ u' = u) ∨
        (L' = rimOther M ∧ f' = f ∧ u' = -u) ∨
        (L' = rimAlong q (rimOther M) ∧ f' = 1 - f ∧ u' = -u)) := by
  have main : ∀ M : RimLabel τ, L'.1 = M.1 →
      sideSquare x q η L' f' u' m' = sideSquare x q η M f u m →
      m' = m ∧ ((L' = M ∧ f' = f ∧ u' = u) ∨ (L' = rimAlong q M ∧ f' = 1 - f ∧ u' = u) ∨
        (L' = rimOther M ∧ f' = f ∧ u' = -u) ∨
        (L' = rimAlong q (rimOther M) ∧ f' = 1 - f ∧ u' = -u)) := by
    intro M ht heq
    have hu : (-u) ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg hp.2.1.2, neg_le.1 hp.2.1.1⟩
    have hf1 : 1 - f ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 hp.1.2, by linarith [hp.1.1]⟩
    have r1 := (hx.sideSquare_spec hc hm M hp).1
    have r2 := (hx.sideSquare_spec hc hm L' hp').1
    rw [heq] at r2
    rcases hx.eq_of_mem_sideRegion hc hm ht r1 r2 with rfl | rfl | rfl | rfl
    · obtain ⟨a, b, c⟩ := hx.sideSquare_inj hc hm hp' hp heq
      exact ⟨c, .inl ⟨rfl, a, b⟩⟩
    · rw [← hx.sideSquare_rimAlong hc hm (L := M) hp] at heq
      obtain ⟨a, b, c⟩ := hx.sideSquare_inj hc hm (f' := 1 - f) hp' ⟨hf1, hp.2⟩ heq
      exact ⟨c, .inr (.inl ⟨rfl, a, b⟩)⟩
    · rw [← hx.sideSquare_rimOther hc hm (L := M) hp] at heq
      obtain ⟨a, b, c⟩ := hx.sideSquare_inj hc hm (u' := -u) hp' ⟨hp.1, hu, hp.2.2⟩ heq
      exact ⟨c, .inr (.inr (.inl ⟨rfl, a, b⟩))⟩
    · rw [← hx.sideSquare_rimOther hc hm (L := M) hp,
        ← hx.sideSquare_rimAlong hc hm (L := rimOther M) (u := -u) ⟨hp.1, hu, hp.2.2⟩] at heq
      obtain ⟨a, b, c⟩ := hx.sideSquare_inj hc hm (f' := 1 - f) (u' := -u) hp' ⟨hf1, hu, hp.2.2⟩ heq
      exact ⟨c, .inr (.inr (.inr ⟨rfl, a, b⟩))⟩
  obtain ⟨M, hM, he⟩ := hx.sideSquare_reading hc hm hp hf h
  obtain ⟨e1, e2⟩ := Sigma.mk.inj_iff.1 he
  exact ⟨M, hM, main M e1 (eq_of_heq e2)⟩

omit hx hc hm in
/-- A seed depends continuously on its numbers. -/
theorem continuous_sideSeed (L : RimLabel τ) :
    Continuous fun p : ℝ × ℝ => sideSeed q L p.1 p.2 := by
  refine continuous_pi fun i => ?_
  simp only [sideSeed]
  split_ifs <;> fun_prop

/-- **A square depends continuously on its numbers.** -/
theorem IsFlatCoordinates.continuousOn_sideSquare (L : RimLabel τ) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => sideSquare x q η L p.1 p.2.1 p.2.2) (squareRange ε) := by
  rw [continuousOn_iff_continuous_domRestrict]
  set S := squareRange ε
  have hmem := fun p : S => hx.exists_mem_sideRegion hc hm L p.2.1 p.2.2.2.1 p.2.2.2.2
  let w : S → sideRegion x q η ε L := fun p => ⟨⟨_, (hmem p).fst⟩, (hmem p).snd.1⟩
  have hseed : Continuous fun p : S => sideSeed q L (p : ℝ × ℝ × ℝ).1 (p : ℝ × ℝ × ℝ).2.2 :=
    (continuous_sideSeed L).comp ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
  have hpos : ∀ p : S, ∀ M : RimLabel τ, (M = L ∨ M = rimOther L) →
      (∑ i ∈ sideGroup q M, sideSeed q L (p : ℝ × ℝ × ℝ).1 (p : ℝ × ℝ × ℝ).2.2 i) ≠ 0 := by
    intro p M hM
    obtain ⟨a, b, hab⟩ : ∃ a b : Fin 4, a ≠ b := ⟨0, 1, by decide⟩
    have : (p : ℝ × ℝ × ℝ).2.2 < 1 := by
      have := hm.eps_lt L.1 a b
      have : (0 : ℝ) ≤ edgeGaps x L.1 a b := Nat.cast_nonneg _
      nlinarith [hm.eps_pos, hm.eta_lt, p.2.2.2.2]
    obtain ⟨-, -, -, ha, hb⟩ := sideSeed_spec (q := q) (L := L) p.2.1 p.2.2.2.1 this
    rcases hM with rfl | rfl
    exacts [ha.ne', hb.ne']
  have hpure : ∀ M, (M = L ∨ M = rimOther L) → Continuous fun p : S =>
      sidePure q M (sideSeed q L (p : ℝ × ℝ × ℝ).1 (p : ℝ × ℝ × ℝ).2.2) := by
    intro M hM
    refine continuous_pi fun i => ?_
    by_cases hi : i ∈ sideGroup q M
    · simp only [sidePure, if_pos hi]
      exact ((((continuous_finsetSum _ fun j _ => (continuous_apply j).comp hseed)).add
        (continuous_finsetSum _ fun j _ => (continuous_apply j).comp hseed)).div
        (continuous_finsetSum _ fun j _ => (continuous_apply j).comp hseed)
        fun p => hpos p M hM).mul ((continuous_apply i).comp hseed)
    · by_cases hi' : i ∈ sideGroup q (rimOther M)
      · simp only [sidePure, if_neg hi, if_pos hi']; exact continuous_const
      · simp only [sidePure, if_neg hi, if_neg hi']; exact (continuous_apply i).comp hseed
  have hw : Continuous w := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have p0 := hpure L (.inl rfl)
    have p1 := hpure _ (.inr rfl)
    have hT : Continuous fun p : S =>
        sideTime x q η L (sideSeed q L (p : ℝ × ℝ × ℝ).1 (p : ℝ × ℝ × ℝ).2.2) := by
      refine (continuous_const.sub ((continuous_sideSlack x).comp p0)).div
        (((continuous_sideSlack x).comp p1).sub ((continuous_sideSlack x).comp p0)) fun p => ?_
      exact (sub_pos.2 (hmem p).snd.2.2.2).ne'
    simp only [sideEnd, sideLine, AffineMap.lineMap_apply_module]
    fun_prop
  have hcp : Continuous fun p : S =>
      projIcc (0 : ℝ) 1 zero_le_one (((p : ℝ × ℝ × ℝ).2.1 + 1) / 2) :=
    continuous_projIcc.comp (by fun_prop)
  have hend : ∀ M, sideRegion x q η ε M = sideRegion x q η ε L →
      Continuous fun p : S => sidePoint x q η M (w p).1 := fun M hM =>
    (hx.continuousOn_sidePoint hc hm).comp_continuous (continuous_subtype_val.comp hw)
      fun p => hM.symm ▸ (w p).2
  refine (continuous_segPoint.comp (((hend L rfl).prodMk
    (hend (rimOther L) (sideRegion_rimOther x q η ε L))).prodMk hcp)).congr fun p => ?_
  show _ = sideSquare x q η L _ _ _
  rw [sideSquare, dif_pos (hmem p).fst]
  rfl

end NormalSurfaces
