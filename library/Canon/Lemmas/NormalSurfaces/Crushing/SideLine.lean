/-
The segments across the strips along the sides of the central regions.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.Cells
import Canon.Lemmas.NormalSurfaces.Crushing.Fibres
import Canon.Lemmas.NormalSurfaces.Crushing.Rim
import Canon.Lemmas.Topology.TetrahedralGluing.Iso

/-!
# The segments across the strips along the sides

A rim label names a side of a central region.  Near it the margin `NormalSurfaces.sideMargin` is
small, and through each point goes the straight segment on which the margin and the proportions
inside the two moving groups of corners are constant.

## Main definitions and results

* `NormalSurfaces.sideMargin`, `NormalSurfaces.sideGroup`, `NormalSurfaces.sideSlack`.
* `NormalSurfaces.sideRegion`, `NormalSurfaces.sideLine`, `NormalSurfaces.sidePoint`.
* `NormalSurfaces.sideLine_mem_stdSimplex`: the segments stay in the tetrahedron.

This file contains lemmas and auxiliary definitions only.
-/

open Set Equiv NormalSurface TetrahedralGluing

noncomputable section

namespace NormalSurfaces

variable {τ : Type} (x : τ × Fin 10 → ℕ) (q : τ → Option (Fin 3))

/-- The choice of the square types of flat coordinates. -/
def IsSquareChoice : Prop :=
  ∀ t, (q t).elim (∀ k, squares x t k = 0) fun k => squares x t k ≠ 0

/-- The distance of a point from the side named by a label. -/
def sideMargin (L : RimLabel τ) (y : Fin 4 → ℝ) : ℝ :=
  (q L.1).elim (y (L.2 0) + y (L.2 2)) fun k =>
    if L.2 2 = squareMate k (L.2 0) then y (L.2 0) + y (L.2 2) else y (L.2 2)

/-- The corners that move together at the end of a side named by a label. -/
def sideGroup (L : RimLabel τ) : Finset (Fin 4) :=
  (q L.1).elim {L.2 1} fun k =>
    if L.2 1 = squareMate k (L.2 0) then {L.2 1, L.2 0} else {L.2 1}

/-- How far a point is beyond the outermost disc at the end named by a label. -/
def sideSlack (L : RimLabel τ) (y : Fin 4 → ℝ) : ℝ :=
  (q L.1).elim (cornerLevel x L.1 (L.2 1) y - triangles x L.1 (L.2 1)) fun k =>
    if L.2 1 = squareMate k (L.2 0) then
      if IsNearSide k (L.2 2) then 1 - squareLevel x L.1 k y
      else squareLevel x L.1 k y - squares x L.1 k
    else cornerLevel x L.1 (L.2 1) y - triangles x L.1 (L.2 1)

/-- The points within the distance `ε` of a side and between the levels `η` at its ends. -/
def sideRegion (η ε : ℝ) (L : RimLabel τ) : Set (stdSimplex ℝ (Fin 4)) :=
  {y | sideMargin q L (y : Fin 4 → ℝ) ≤ ε ∧ η ≤ sideSlack x q L (y : Fin 4 → ℝ) ∧
    η ≤ sideSlack x q (rimOther L) (y : Fin 4 → ℝ)}

/-- The point to which a point tends on its segment towards the end named by a label: the group
there takes up the whole of the two groups. -/
def sidePure (L : RimLabel τ) (y : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  if i ∈ sideGroup q L then
    (∑ j ∈ sideGroup q L, y j + ∑ j ∈ sideGroup q (rimOther L), y j) /
      (∑ j ∈ sideGroup q L, y j) * y i
  else if i ∈ sideGroup q (rimOther L) then 0 else y i

/-- The point at the time `θ` on the whole line of a point. -/
def sideLine (L : RimLabel τ) (y : Fin 4 → ℝ) (θ : ℝ) : Fin 4 → ℝ :=
  AffineMap.lineMap (sidePure q L y) (sidePure q (rimOther L) y) θ

/-- The time at which the line through `y` reaches the level `η` at the end named by `L`. -/
def sideTime (η : ℝ) (L : RimLabel τ) (y : Fin 4 → ℝ) : ℝ :=
  (η - sideSlack x q L (sidePure q L y)) /
    (sideSlack x q L (sidePure q (rimOther L) y) - sideSlack x q L (sidePure q L y))

/-- The point at which the segment through `y` meets the level `η` at the end named by `L`. -/
def sideEnd (η : ℝ) (L : RimLabel τ) (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  sideLine q L y (sideTime x q η L y)

open Classical in
/-- The end of the segment as a point of the tetrahedron; off the strip it is not used. -/
def sidePoint (η : ℝ) (L : RimLabel τ) (y : stdSimplex ℝ (Fin 4)) : stdSimplex ℝ (Fin 4) :=
  if h : sideEnd x q η L y ∈ stdSimplex ℝ (Fin 4) then ⟨_, h⟩ else y

/-- The other end of a label, read corner by corner. -/
theorem rimOther_apply (L : RimLabel τ) :
    (rimOther L).1 = L.1 ∧ (rimOther L).2 0 = L.2 0 ∧ (rimOther L).2 1 = L.2 3 ∧
      (rimOther L).2 2 = L.2 2 ∧ (rimOther L).2 3 = L.2 1 := by
  simp [rimOther, swap_apply_of_ne_of_ne]

/-- Both ends of a side have one distance. -/
theorem sideMargin_rimOther (L : RimLabel τ) (y : Fin 4 → ℝ) :
    sideMargin q (rimOther L) y = sideMargin q L y := by
  obtain ⟨h, h0, -, h2, -⟩ := rimOther_apply L
  simp [sideMargin, h, h0, h2]

/-- A side and its two groups are the same from both ends. -/
theorem sideRegion_rimOther (η ε : ℝ) (L : RimLabel τ) :
    sideRegion x q η ε (rimOther L) = sideRegion x q η ε L := by
  ext y
  simp [sideRegion, sideMargin_rimOther, rimOther_rimOther, and_comm (a := η ≤ sideSlack x q L _)]

/-- The three kinds of sides. -/
theorem sideGroup_cases (L : RimLabel τ) :
    (sideGroup q L = {L.2 1} ∧ sideGroup q (rimOther L) = {L.2 3} ∧
      ∀ y, sideMargin q L y = y (L.2 0) + y (L.2 2)) ∨
    (∃ k, q L.1 = some k ∧ L.2 1 = squareMate k (L.2 0) ∧ sideGroup q L = {L.2 1, L.2 0} ∧
      sideGroup q (rimOther L) = {L.2 3} ∧ ∀ y, sideMargin q L y = y (L.2 2)) ∨
    (∃ k, q L.1 = some k ∧ L.2 3 = squareMate k (L.2 0) ∧ sideGroup q L = {L.2 1} ∧
      sideGroup q (rimOther L) = {L.2 3, L.2 0} ∧ ∀ y, sideMargin q L y = y (L.2 2)) := by
  obtain ⟨h, h0, h1, -, -⟩ := rimOther_apply L
  rcases hq : q L.1 with _ | k
  · exact .inl ⟨by simp [sideGroup, hq], by simp [sideGroup, h, hq, h1],
      fun y => by simp [sideMargin, hq]⟩
  obtain ⟨i, hi⟩ := L.2.surjective (squareMate k (L.2 0))
  have hne : ∀ i j : Fin 4, i ≠ j → L.2 i ≠ L.2 j := fun i j => L.2.injective.ne
  fin_cases i
  · exact absurd hi.symm (squareMate_ne k _)
  · exact .inr <| .inl ⟨k, rfl, hi, by simp [sideGroup, hq, ← hi],
      by simp [sideGroup, h, hq, h0, h1, ← hi],
      fun y => by simp [sideMargin, hq, ← hi]⟩
  · exact .inl ⟨by simp [sideGroup, hq, ← hi],
      by simp [sideGroup, h, hq, h0, h1, ← hi],
      fun y => by simp [sideMargin, hq, ← hi]⟩
  · exact .inr <| .inr ⟨k, rfl, hi, by simp [sideGroup, hq, ← hi],
      by simp [sideGroup, h, hq, h0, h1, ← hi],
      fun y => by simp [sideMargin, hq, ← hi]⟩

/-- The two groups have no corner in common. -/
theorem disjoint_sideGroup (L : RimLabel τ) :
    Disjoint (sideGroup q L) (sideGroup q (rimOther L)) := by
  have hne : ∀ i j : Fin 4, i ≠ j → L.2 i ≠ L.2 j := fun i j => L.2.injective.ne
  rcases sideGroup_cases q L with ⟨h, h', -⟩ | ⟨k, -, -, h, h', -⟩ | ⟨k, -, -, h, h', -⟩ <;>
    simp [h, h']

/-- Levels are affine. -/
theorem cornerLevel_lineMap (t : τ) (a : Fin 4) (u v : Fin 4 → ℝ) (θ : ℝ) :
    cornerLevel x t a (AffineMap.lineMap u v θ) =
      (1 - θ) * cornerLevel x t a u + θ * cornerLevel x t a v := by
  simp only [cornerLevel, AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- Square levels are affine. -/
theorem squareLevel_lineMap (t : τ) (k : Fin 3) (u v : Fin 4 → ℝ) (θ : ℝ) :
    squareLevel x t k (AffineMap.lineMap u v θ) =
      (1 - θ) * squareLevel x t k u + θ * squareLevel x t k v := by
  simp only [squareLevel, AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- Slacks are affine. -/
theorem sideSlack_lineMap (L : RimLabel τ) (u v : Fin 4 → ℝ) (θ : ℝ) :
    sideSlack x q L (AffineMap.lineMap u v θ) =
      (1 - θ) * sideSlack x q L u + θ * sideSlack x q L v := by
  rcases hq : q L.1 with _ | k <;>
    simp only [sideSlack, hq, Option.elim, cornerLevel_lineMap, squareLevel_lineMap]
  · ring
  · split_ifs <;> ring

variable {x q}

/-- The other types have no squares. -/
theorem IsSquareChoice.squares_eq_zero {g : TetrahedralGluing τ} (hc : IsSquareChoice x q)
    (hx : IsFlatCoordinates g x) {t : τ} {k : Fin 3} (hk : q t = some k) :
    ∀ l, l ≠ k → squares x t l = 0 := fun l hl => by
  have := hc t
  rw [hk] at this
  exact hx.squares_eq_zero this hl

variable {g : TetrahedralGluing τ} {L : RimLabel τ}

/-- The slack at an end with a triangle. -/
theorem sideSlack_of_corner (h : sideGroup q L = {L.2 1}) (y : Fin 4 → ℝ) :
    sideSlack x q L y = cornerLevel x L.1 (L.2 1) y - triangles x L.1 (L.2 1) := by
  rcases hq : q L.1 with _ | k
  · simp [sideSlack, hq]
  · simp only [sideSlack, hq, Option.elim]
    rw [if_neg]
    intro e
    simp only [sideGroup, hq, Option.elim, if_pos e] at h
    have := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self (L.2 0))
    exact absurd (Finset.mem_singleton.1 this) (L.2.injective.ne (by decide))

/-- The slack at an end with a square. -/
theorem sideSlack_of_square {k : Fin 3} (hk : q L.1 = some k)
    (hb : L.2 1 = squareMate k (L.2 0)) (y : Fin 4 → ℝ) :
    sideSlack x q L y = if IsNearSide k (L.2 2) then 1 - squareLevel x L.1 k y
      else squareLevel x L.1 k y - squares x L.1 k := by
  simp [sideSlack, hk, hb]

/-- Of four corners two pair off, and the two others lie on the other side. -/
theorem isNearSide_other {k : Fin 3} (hb : L.2 1 = squareMate k (L.2 0)) {i : Fin 4}
    (hi : i = 2 ∨ i = 3) : IsNearSide k (L.2 i) ↔ ¬IsNearSide k (L.2 0) := by
  refine (by decide : ∀ (k : Fin 3) (a c : Fin 4), c ≠ a → c ≠ squareMate k a →
    (IsNearSide k c ↔ ¬IsNearSide k a)) k _ _ (L.2.injective.ne ?_) (hb ▸ L.2.injective.ne ?_) <;>
    rcases hi with rfl | rfl <;> decide

/-- **The two slacks add up to at least one.** -/
theorem IsFlatCoordinates.one_le_sideSlack_add (hx : IsFlatCoordinates g x)
    (y : stdSimplex ℝ (Fin 4)) :
    1 ≤ sideSlack x q L (y : Fin 4 → ℝ) + sideSlack x q (rimOther L) (y : Fin 4 → ℝ) := by
  obtain ⟨h, h0, h1, h2, h3⟩ := rimOther_apply L
  have hb : L.2 1 ≠ L.2 3 := L.2.injective.ne (by decide)
  rcases sideGroup_cases q L with ⟨e, e', -⟩ | ⟨k, hk, hm, -, e', -⟩ | ⟨k, hk, hm, e, -, -⟩
  · rw [sideSlack_of_corner e, sideSlack_of_corner (h1.symm ▸ e'), h, h1]
    have := hx.cornerLevel_add_cornerLevel_ge (t := L.1) hb y
    linarith
  · rw [sideSlack_of_square hk hm, sideSlack_of_corner (h1.symm ▸ e'), h, h1]
    have hiff : IsNearSide k (L.2 2) ↔ IsNearSide k (L.2 3) :=
      (isNearSide_other hm (.inl rfl)).trans (isNearSide_other hm (.inr rfl)).symm
    by_cases hn : IsNearSide k (L.2 2)
    · rw [if_pos hn]
      linarith [hx.squareLevel_le (t := L.1) (hiff.1 hn) y]
    · rw [if_neg hn]
      linarith [hx.le_squareLevel (t := L.1) (mt hiff.2 hn) y]
  · have hm' : (rimOther L).2 1 = squareMate k ((rimOther L).2 0) := by rw [h1, h0, hm]
    rw [sideSlack_of_square (h.symm ▸ hk) hm', sideSlack_of_corner e, h, h2]
    have hiff : IsNearSide k (L.2 2) ↔ IsNearSide k (L.2 1) := by
      have e2 := isNearSide_other (L := rimOther L) hm' (i := 2) (.inl rfl)
      have e3 := isNearSide_other (L := rimOther L) hm' (i := 3) (.inr rfl)
      rw [h2] at e2; rw [h3] at e3
      exact e2.trans e3.symm
    by_cases hn : IsNearSide k (L.2 2)
    · rw [if_pos hn]
      linarith [hx.squareLevel_le (t := L.1) (hiff.1 hn) y]
    · rw [if_neg hn]
      linarith [hx.le_squareLevel (t := L.1) (mt hiff.2 hn) y]

/-- A sum over the corners in the order of a label. -/
theorem sum_eq_label (e : Perm (Fin 4)) (F : Fin 4 → ℝ) :
    ∑ i, F i = F (e 0) + F (e 1) + F (e 2) + F (e 3) := by
  rw [← Equiv.sum_comp e F, Fin.sum_univ_four]

/-- **A slack is small where the group at the other end is small.** -/
theorem IsFlatCoordinates.sideSlack_lt (hx : IsFlatCoordinates g x) (hc : IsSquareChoice x q)
    {η ε : ℝ} (hm : IsMargin x η ε) {z : Fin 4 → ℝ} (hz : z ∈ stdSimplex ℝ (Fin 4))
    (hy : sideMargin q L z ≤ ε) (ho : ∑ i ∈ sideGroup q (rimOther L), z i ≤ ε) :
    sideSlack x q L z < η := by
  obtain ⟨t, e⟩ := L
  have hne : ∀ i j : Fin 4, i ≠ j → e i ≠ e j := fun i j => e.injective.ne
  have hb : ∀ a b, ε * edgeGaps x t a b < η / 4 := fun a b => by
    nlinarith [hm.eps_lt t a b, hm.eps_pos]
  have hg : ∀ a b, (0 : ℝ) ≤ edgeGaps x t a b := fun a b => Nat.cast_nonneg _
  have n0 := hz.1 (e 0)
  have n1 := hz.1 (e 1)
  have n2 := hz.1 (e 2)
  have n3 := hz.1 (e 3)
  have hsum : z (e 0) + z (e 1) + z (e 2) + z (e 3) = 1 := (sum_eq_label e z).symm.trans hz.2
  rcases sideGroup_cases q ((t, e) : RimLabel τ) with
    ⟨g1, g3, hmar⟩ | ⟨k, hk, hmate, g1, g3, hmar⟩ | ⟨k, hk, -, g1, g3, hmar⟩ <;>
    dsimp only at g1 g3 hmar <;> rw [hmar] at hy
  · rw [g3, Finset.sum_singleton] at ho
    rw [sideSlack_of_corner g1, cornerLevel, sum_eq_label e]
    simp only [edgeGaps_self, Nat.cast_zero, mul_zero, add_zero]
    have := hb (e 1) (e 0); have := hb (e 1) (e 2); have := hb (e 1) (e 3)
    have : (0 : ℝ) ≤ triangles x t (e 1) := Nat.cast_nonneg _
    nlinarith [hg (e 1) (e 0), hg (e 1) (e 2), hg (e 1) (e 3), hm.eta_pos]
  · rw [g3, Finset.sum_singleton] at ho
    rw [sideSlack_of_square hk hmate]
    dsimp only at hmate hk ⊢
    have hn1 : IsNearSide k (e 1) ↔ IsNearSide k (e 0) := by rw [hmate, isNearSide_squareMate]
    have hn2 : IsNearSide k (e 2) ↔ ¬IsNearSide k (e 0) :=
      isNearSide_other (L := ((t, e) : RimLabel τ)) hmate (.inl rfl)
    have hn3 : IsNearSide k (e 3) ↔ ¬IsNearSide k (e 0) :=
      isNearSide_other (L := ((t, e) : RimLabel τ)) hmate (.inr rfl)
    have hgap : ∀ i : Fin 4, (IsNearSide k (e i) ↔ ¬IsNearSide k (e 0)) → e 0 ≠ e i →
        (edgeGaps x t (e 0) (e i) : ℝ) =
          triangles x t (e 0) + triangles x t (e i) + 1 + squares x t k := fun i hi h => by
      rw [hx.edgeGaps_eq h, Finset.sum_eq_single k
        (fun l _ hl => by simp [hc.squares_eq_zero hx hk l hl]) (by simp), if_neg (by tauto)]
      push_cast
      ring
    have h2 := hb (e 0) (e 2)
    have h3 := hb (e 0) (e 3)
    rw [hgap 2 hn2 (hne 0 2 (by decide))] at h2
    rw [hgap 3 hn3 (hne 0 3 (by decide))] at h3
    have ht : ∀ i, (0 : ℝ) ≤ triangles x t i := fun i => Nat.cast_nonneg _
    have := ht (e 0); have := ht (e 1); have := ht (e 2); have := ht (e 3)
    have : (0 : ℝ) ≤ squares x t k := Nat.cast_nonneg _
    rw [squareLevel, sum_eq_label e]
    by_cases hn : IsNearSide k (e 0)
    · rw [if_neg (fun h => hn2.1 h hn), if_pos hn, if_pos (hn1.2 hn),
        if_neg (fun h => hn2.1 h hn), if_neg (fun h => hn3.1 h hn)]
      nlinarith [hm.eta_pos]
    · rw [if_pos (hn2.2 hn), if_neg hn, if_neg (mt hn1.1 hn), if_pos (hn2.2 hn),
        if_pos (hn3.2 hn)]
      nlinarith [hm.eta_pos]
  · rw [g3, Finset.sum_pair (hne 3 0 (by decide))] at ho
    rw [sideSlack_of_corner g1, cornerLevel, sum_eq_label e]
    simp only [edgeGaps_self, Nat.cast_zero, mul_zero, add_zero]
    have := hb (e 1) (e 0); have := hb (e 1) (e 2); have := hb (e 1) (e 3)
    have : (0 : ℝ) ≤ triangles x t (e 1) := Nat.cast_nonneg _
    nlinarith [hg (e 1) (e 0), hg (e 1) (e 2), hg (e 1) (e 3), hm.eta_pos]

variable {η ε : ℝ}

/-- In a strip both groups are more than the distance. -/
theorem IsFlatCoordinates.lt_sum_sideGroup (hx : IsFlatCoordinates g x)
    (hc : IsSquareChoice x q) (hm : IsMargin x η ε) {y : stdSimplex ℝ (Fin 4)}
    (hy : y ∈ sideRegion x q η ε L) : ε < ∑ i ∈ sideGroup q L, (y : Fin 4 → ℝ) i := by
  by_contra! h
  have := hx.sideSlack_lt hc hm (L := rimOther L) y.2 (by rw [sideMargin_rimOther]; exact hy.1)
    (by rwa [rimOther_rimOther])
  exact this.not_ge hy.2.2

/-- The limit point: the other group vanishes. -/
theorem sidePure_apply_other (y : Fin 4 → ℝ) {i : Fin 4} (hi : i ∈ sideGroup q (rimOther L)) :
    sidePure q L y i = 0 := by
  rw [sidePure, if_neg fun h => Finset.disjoint_left.1 (disjoint_sideGroup q L) h hi, if_pos hi]

/-- The limit point: the own group is scaled. -/
theorem sidePure_apply_self (y : Fin 4 → ℝ) {i : Fin 4} (hi : i ∈ sideGroup q L) :
    sidePure q L y i = (∑ j ∈ sideGroup q L, y j + ∑ j ∈ sideGroup q (rimOther L), y j) /
      (∑ j ∈ sideGroup q L, y j) * y i := if_pos hi

/-- The limit point: the other coordinates stay. -/
theorem sidePure_apply_rest (y : Fin 4 → ℝ) {i : Fin 4} (h : i ∉ sideGroup q L)
    (h' : i ∉ sideGroup q (rimOther L)) : sidePure q L y i = y i := by
  rw [sidePure, if_neg h, if_neg h']

/-- Backwards the line is that of the other end. -/
theorem sideLine_rimOther (y : Fin 4 → ℝ) (θ : ℝ) :
    sideLine q (rimOther L) y θ = sideLine q L y (1 - θ) := by
  rw [sideLine, sideLine, rimOther_rimOther, AffineMap.lineMap_apply_one_sub]

section Line

variable {y : Fin 4 → ℝ} (θ : ℝ)

/-- The line of a side on the first group of corners. -/
theorem sideLine_apply_self {i : Fin 4} (hi : i ∈ sideGroup q L) :
    sideLine q L y θ i = (1 - θ) * ((∑ j ∈ sideGroup q L, y j +
      ∑ j ∈ sideGroup q (rimOther L), y j) / (∑ j ∈ sideGroup q L, y j)) * y i := by
  rw [sideLine, AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    sidePure_apply_self y hi, sidePure_apply_other y (by rwa [rimOther_rimOther]), smul_zero,
    add_zero, smul_eq_mul, mul_assoc]

/-- The line of a side on the other group of corners. -/
theorem sideLine_apply_other {i : Fin 4} (hi : i ∈ sideGroup q (rimOther L)) :
    sideLine q L y θ i = θ * ((∑ j ∈ sideGroup q L, y j +
      ∑ j ∈ sideGroup q (rimOther L), y j) / (∑ j ∈ sideGroup q (rimOther L), y j)) * y i := by
  rw [show sideLine q L y θ = sideLine q (rimOther L) y (1 - θ) by
      rw [sideLine_rimOther, sub_sub_cancel], sideLine_apply_self _ hi, sub_sub_cancel,
    rimOther_rimOther, add_comm (∑ j ∈ sideGroup q L, y j)]

/-- The line of a side fixes the other coordinates. -/
theorem sideLine_apply_rest {i : Fin 4} (h : i ∉ sideGroup q L)
    (h' : i ∉ sideGroup q (rimOther L)) : sideLine q L y θ i = y i := by
  rw [sideLine, AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    sidePure_apply_rest y h h', sidePure_apply_rest y h' (by rwa [rimOther_rimOther]),
    ← add_smul, sub_add_cancel, one_smul]

/-- The margin is constant on a line. -/
theorem sideMargin_sideLine : sideMargin q L (sideLine q L y θ) = sideMargin q L y := by
  have hne : ∀ i j : Fin 4, i ≠ j → L.2 i ≠ L.2 j := fun i j => L.2.injective.ne
  rcases sideGroup_cases q L with
      ⟨h, h', e⟩ | ⟨k, -, -, h, h', e⟩ | ⟨k, -, -, h, h', e⟩ <;>
    rw [e, e, sideLine_apply_rest θ (by simp [h]) (by simp [h'])]
  rw [sideLine_apply_rest θ (by simp [h]) (by simp [h'])]

variable {θ} (ha : 0 < ∑ j ∈ sideGroup q L, y j) (hb : 0 < ∑ j ∈ sideGroup q (rimOther L), y j)
include ha hb

/-- The coordinates that vanish are the same on a line. -/
theorem sideLine_eq_zero_iff (h0 : 0 < θ) (h1 : θ < 1) (i : Fin 4) :
    sideLine q L y θ i = 0 ↔ y i = 0 := by
  have hab : 0 < ∑ j ∈ sideGroup q L, y j + ∑ j ∈ sideGroup q (rimOther L), y j := add_pos ha hb
  by_cases hi : i ∈ sideGroup q L
  · rw [sideLine_apply_self θ hi, mul_eq_zero, or_iff_right]
    exact (mul_pos (sub_pos.2 h1) (div_pos hab ha)).ne'
  · by_cases hi' : i ∈ sideGroup q (rimOther L)
    · rw [sideLine_apply_other θ hi', mul_eq_zero, or_iff_right]
      exact (mul_pos h0 (div_pos hab hb)).ne'
    · rw [sideLine_apply_rest θ hi hi']

/-- The sums of the groups along a line. -/
theorem sum_sideLine (θ : ℝ) :
    ∑ j ∈ sideGroup q L, sideLine q L y θ j = (1 - θ) *
        (∑ j ∈ sideGroup q L, y j + ∑ j ∈ sideGroup q (rimOther L), y j) ∧
      ∑ j ∈ sideGroup q (rimOther L), sideLine q L y θ j = θ *
        (∑ j ∈ sideGroup q L, y j + ∑ j ∈ sideGroup q (rimOther L), y j) := by
  constructor
  · rw [Finset.sum_congr rfl fun j hj => sideLine_apply_self θ hj, ← Finset.mul_sum, mul_assoc,
      div_mul_cancel₀ _ ha.ne']
  · rw [Finset.sum_congr rfl fun j hj => sideLine_apply_other θ hj, ← Finset.mul_sum, mul_assoc,
      div_mul_cancel₀ _ hb.ne']

/-- Every point of a line has the same limit points. -/
theorem sidePure_sideLine (h1 : θ < 1) :
    sidePure q L (sideLine q L y θ) = sidePure q L y := by
  obtain ⟨s1, s2⟩ := sum_sideLine ha hb θ
  funext i
  by_cases hi : i ∈ sideGroup q L
  · rw [sidePure_apply_self _ hi, sidePure_apply_self _ hi, sideLine_apply_self θ hi, s1, s2]
    have : (1 - θ) ≠ 0 := (sub_pos.2 h1).ne'
    have := (add_pos ha hb).ne'
    field_simp
    ring
  · by_cases hi' : i ∈ sideGroup q (rimOther L)
    · rw [sidePure_apply_other _ hi', sidePure_apply_other _ hi']
    · rw [sidePure_apply_rest _ hi hi', sidePure_apply_rest _ hi hi', sideLine_apply_rest θ hi hi']

/-- A point lies on its line. -/
theorem sideLine_self :
    sideLine q L y ((∑ j ∈ sideGroup q (rimOther L), y j) /
      (∑ j ∈ sideGroup q L, y j + ∑ j ∈ sideGroup q (rimOther L), y j)) = y := by
  have := (add_pos ha hb).ne'
  funext i
  by_cases hi : i ∈ sideGroup q L
  · rw [sideLine_apply_self _ hi]
    field_simp [ha.ne']
    ring
  · by_cases hi' : i ∈ sideGroup q (rimOther L)
    · rw [sideLine_apply_other _ hi']
      field_simp [hb.ne']
    · rw [sideLine_apply_rest _ hi hi']

/-- The line stays in the simplex. -/
theorem sideLine_mem_stdSimplex (hy : y ∈ stdSimplex ℝ (Fin 4)) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    sideLine q L y θ ∈ stdSimplex ℝ (Fin 4) := by
  classical
  have hab := add_pos ha hb
  refine ⟨fun i => ?_, ?_⟩
  · by_cases hi : i ∈ sideGroup q L
    · rw [sideLine_apply_self θ hi]
      exact mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (div_pos hab ha).le) (hy.1 i)
    · by_cases hi' : i ∈ sideGroup q (rimOther L)
      · rw [sideLine_apply_other θ hi']
        exact mul_nonneg (mul_nonneg h0 (div_pos hab hb).le) (hy.1 i)
      · rw [sideLine_apply_rest θ hi hi']
        exact hy.1 i
  · set G := sideGroup q L ∪ sideGroup q (rimOther L)
    obtain ⟨s1, s2⟩ := sum_sideLine ha hb θ
    rw [← hy.2, ← Finset.sum_add_sum_compl G, ← Finset.sum_add_sum_compl G (fun i => y i),
      Finset.sum_union (disjoint_sideGroup q L), Finset.sum_union (disjoint_sideGroup q L), s1, s2,
      Finset.sum_congr rfl fun j hj => sideLine_apply_rest θ ?_ ?_]
    · ring
    all_goals simp only [G, Finset.mem_compl, Finset.mem_union, not_or] at hj
    exacts [hj.1, hj.2]

end Line

variable {y : stdSimplex ℝ (Fin 4)}

/-- In a strip both groups are there. -/
theorem IsFlatCoordinates.sum_sideGroup_pos (hx : IsFlatCoordinates g x)
    (hc : IsSquareChoice x q) (hm : IsMargin x η ε) (hy : y ∈ sideRegion x q η ε L) :
    0 < ∑ i ∈ sideGroup q L, (y : Fin 4 → ℝ) i ∧
      0 < ∑ i ∈ sideGroup q (rimOther L), (y : Fin 4 → ℝ) i :=
  ⟨hm.eps_pos.trans (hx.lt_sum_sideGroup hc hm hy),
    hm.eps_pos.trans (hx.lt_sum_sideGroup hc hm (by rwa [sideRegion_rimOther]))⟩

/-- The limit point is below the level `η` at its end. -/
theorem IsFlatCoordinates.sideSlack_sidePure_lt (hx : IsFlatCoordinates g x)
    (hc : IsSquareChoice x q) (hm : IsMargin x η ε) (hy : y ∈ sideRegion x q η ε L) :
    sideSlack x q L (sidePure q L (y : Fin 4 → ℝ)) < η := by
  obtain ⟨ha, hb⟩ := hx.sum_sideGroup_pos hc hm hy
  have h0 : sidePure q L (y : Fin 4 → ℝ) = sideLine q L y 0 := by
    simp [sideLine]
  rw [h0]
  refine hx.sideSlack_lt hc hm (sideLine_mem_stdSimplex ha hb y.2 le_rfl zero_le_one)
    ((sideMargin_sideLine 0).trans_le hy.1) ?_
  rw [(sum_sideLine ha hb 0).2, zero_mul]
  exact hm.eps_pos.le

/-- The limit point is above the level `η` at the other end. -/
theorem IsFlatCoordinates.lt_sideSlack_sidePure (hx : IsFlatCoordinates g x)
    (hc : IsSquareChoice x q) (hm : IsMargin x η ε) (hy : y ∈ sideRegion x q η ε L) :
    η < sideSlack x q L (sidePure q (rimOther L) (y : Fin 4 → ℝ)) := by
  obtain ⟨ha, hb⟩ := hx.sum_sideGroup_pos hc hm hy
  have h1 : sidePure q (rimOther L) (y : Fin 4 → ℝ) = sideLine q L y 1 := by
    simp [sideLine]
  have := hx.one_le_sideSlack_add (q := q) (L := L)
    ⟨_, sideLine_mem_stdSimplex ha hb y.2 zero_le_one le_rfl⟩
  have h2 := hx.sideSlack_sidePure_lt (L := rimOther L) hc hm (by rwa [sideRegion_rimOther])
  rw [h1] at h2 ⊢
  change 1 ≤ sideSlack x q L (sideLine q L y 1) + sideSlack x q (rimOther L) (sideLine q L y 1)
    at this
  linarith [hm.eta_lt]

/-- Along a line the slack passes the level `η` at its time, and only there. -/
theorem IsFlatCoordinates.le_sideSlack_sideLine_iff (hx : IsFlatCoordinates g x)
    (hc : IsSquareChoice x q) (hm : IsMargin x η ε) (hy : y ∈ sideRegion x q η ε L) {θ : ℝ} :
    η ≤ sideSlack x q L (sideLine q L (y : Fin 4 → ℝ) θ) ↔ sideTime x q η L y ≤ θ := by
  have h0 := hx.sideSlack_sidePure_lt hc hm hy
  have h1 := hx.lt_sideSlack_sidePure hc hm hy
  rw [sideLine, sideSlack_lineMap, sideTime, div_le_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

end NormalSurfaces
