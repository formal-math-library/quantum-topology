/-
The fibres along the sides of the central regions, joined to those between parallel discs.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.CombinedFibres
import Canon.Lemmas.NormalSurfaces.Crushing.Side

/-!
# All fibres of the parallel part

The strips along the sides of the central regions are segment cells.  A side along a rectangle of
a prism reaches the face that contains it in the room between the outermost triangle and the first
square; every other trace of a strip on a face is glued to the strip across.

## Main definitions and results

* `NormalSurfaces.sideCells`: the strips as segment cells.
* `NormalSurfaces.IsFlatCoordinates.isCentralCells_sideCells`: their traces.
* `NormalSurfaces.flatFibres`: the family of all fibres of the parallel part.

This file contains lemmas and auxiliary definitions only.
-/

open Set Equiv NormalSurface TetrahedralGluing

noncomputable section

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {x : τ × Fin 10 → ℕ} {q : τ → Option (Fin 3)}
  {η ε : ℝ} {L : RimLabel τ} {y : stdSimplex ℝ (Fin 4)}

/-- Turning a side round commutes with gluing and with walking along the region. -/
theorem sidePoint_rimOther_rimAlong (L : RimLabel τ) :
    sidePoint x q η (rimOther (rimAlong q L)) = sidePoint x q η (rimOther L) := by
  rw [rimOther_rimAlong q L, (side_rimAlong x η 0 (rimOther L)).2]

/-- A side is along an edge or, from one of its ends, along a rectangle. -/
theorem side_cases (L : RimLabel τ) :
    (sideGroup q L = {L.2 1} ∧ sideGroup q (rimOther L) = {L.2 3} ∧
      (∀ y, sideMargin q L y = y (L.2 0) + y (L.2 2)) ∧
      ∀ k, q L.1 = some k → L.2 2 = squareMate k (L.2 0)) ∨
    (∃ k, q L.1 = some k ∧ L.2 1 = squareMate k (L.2 0)) ∨
    (∃ k, q L.1 = some k ∧ L.2 3 = squareMate k (L.2 0)) := by
  rcases sideGroup_cases q L with ⟨h, h', e⟩ | ⟨k, hk, hm, -⟩ | ⟨k, hk, hm, -⟩
  · by_cases hs : ∀ k, q L.1 = some k → L.2 2 = squareMate k (L.2 0)
    · exact .inl ⟨h, h', e, hs⟩
    push Not at hs
    obtain ⟨k, hk, hne⟩ := hs
    obtain ⟨i, hi⟩ := L.2.surjective (squareMate k (L.2 0))
    fin_cases i
    · exact absurd hi.symm (squareMate_ne k _)
    · exact .inr <| .inl ⟨k, hk, hi⟩
    · exact absurd hi hne
    · exact .inr <| .inr ⟨k, hk, hi⟩
  · exact .inr <| .inl ⟨k, hk, hm⟩
  · exact .inr <| .inr ⟨k, hk, hm⟩

/-- The groups and the margin of a side along a rectangle. -/
theorem slab_data {k : Fin 3} (hk : q L.1 = some k) (h1 : L.2 1 = squareMate k (L.2 0)) :
    sideGroup q L = {L.2 1, L.2 0} ∧ sideGroup q (rimOther L) = {L.2 3} ∧
      ∀ y, sideMargin q L y = y (L.2 2) := by
  obtain ⟨h, h0, h1', -, -⟩ := rimOther_apply L
  exact ⟨by simp [sideGroup, hk, ← h1], by simp [sideGroup, h, hk, h0, h1', ← h1],
    fun y => by simp [sideMargin, hk, ← h1]⟩

/-- Across a rectangle the paired corners are the other two. -/
theorem squareMate_slab {k : Fin 3} (h1 : L.2 1 = squareMate k (L.2 0)) :
    squareMate k (L.2 2) = L.2 3 :=
  (by decide : ∀ (k : Fin 3) (e : Perm (Fin 4)), e 1 = squareMate k (e 0) →
    squareMate k (e 2) = e 3) k L.2 h1

namespace IsFlatCoordinates

/-- The level of a corner whose coordinate is small is large. -/
theorem le_cornerLevel_of_le (hx : IsFlatCoordinates g x) (hm : IsMargin x η ε) {t : τ} {a : Fin 4}
    (hy : (y : Fin 4 → ℝ) a ≤ ε) : (triangles x t a : ℝ) + η ≤ cornerLevel x t a y := by
  obtain ⟨b, hb⟩ := (by decide : ∀ a : Fin 4, ∃ b, a ≠ b) a
  have hG : ((triangles x t a + 1 : ℕ) : ℝ) ≤ edgeGaps x t a b :=
    Nat.cast_le.2 (by rw [hx.edgeGaps_eq hb]; omega)
  push_cast at hG
  have hsum : (triangles x t a : ℝ) + 1 ≤
      cornerLevel x t a y + (y : Fin 4 → ℝ) a * ((triangles x t a : ℝ) + 1) := by
    rw [cornerLevel, show (y : Fin 4 → ℝ) a * ((triangles x t a : ℝ) + 1) =
        ∑ c, if c = a then (y : Fin 4 → ℝ) c * ((triangles x t a : ℝ) + 1) else 0 by simp,
      ← Finset.sum_add_distrib]
    calc (triangles x t a : ℝ) + 1 = ∑ c, (y : Fin 4 → ℝ) c * ((triangles x t a : ℝ) + 1) := by
          rw [← Finset.sum_mul, coord_sum, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun c _ => by
          rcases eq_or_ne c a with rfl | hc
          · simp [edgeGaps_self]
          · rw [if_neg hc, add_zero]
            refine mul_le_mul_of_nonneg_left ?_ (coord_nonneg y c)
            exact_mod_cast (show triangles x t a + 1 ≤ edgeGaps x t a c by
              rw [hx.edgeGaps_eq hc.symm]; omega)
  have := mul_le_mul hy hG (by positivity) hm.eps_pos.le
  nlinarith [hm.eps_lt t a b, hm.eta_lt, hm.eta_pos, hm.eps_pos]

/-- The strip along a rectangle of a prism lies among the central points. -/
theorem central_of_slab (hx : IsFlatCoordinates g x) (hm : IsMargin x η ε)
    (hy : y ∈ sideRegion x q η ε L) {k : Fin 3} (hk : q L.1 = some k)
    (h1 : L.2 1 = squareMate k (L.2 0)) :
    (∀ a, (triangles x L.1 a : ℝ) + η ≤ cornerLevel x L.1 a y) ∧
      (squareLevel x L.1 k y ≤ 1 - η ∨ (squares x L.1 k : ℝ) + η ≤ squareLevel x L.1 k y) := by
  obtain ⟨-, g3, hmar⟩ := slab_data hk h1
  obtain ⟨hd, -, h1', -, -⟩ := rimOther_apply L
  have ho := hy.2.2
  rw [sideSlack_of_corner (h1'.symm ▸ g3), hd, h1'] at ho
  have hs := hy.2.1
  rw [sideSlack_of_square hk h1] at hs
  have hε : (y : Fin 4 → ℝ) (L.2 2) ≤ ε := (hmar _).symm.trans_le hy.1
  have hn := isNearSide_other h1 (i := 2) (.inl rfl)
  have hn1 : IsNearSide k (L.2 1) ↔ IsNearSide k (L.2 0) := by rw [h1, isNearSide_squareMate]
  refine ⟨fun a => ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := L.2.surjective a
    have hfar : ∀ i : Fin 4, (IsNearSide k (L.2 i) ↔ IsNearSide k (L.2 0)) →
        (triangles x L.1 (L.2 i) : ℝ) + η ≤ cornerLevel x L.1 (L.2 i) y := fun i hi => by
      by_cases c : IsNearSide k (L.2 2)
      · rw [if_pos c] at hs
        linarith [hx.le_squareLevel (t := L.1) (k := k) (b := L.2 i)
          (fun h => hn.1 c (hi.1 h)) y]
      · rw [if_neg c] at hs
        linarith [hx.squareLevel_le (t := L.1) (k := k) (b := L.2 i)
          (hi.2 (not_not.1 (mt hn.2 c))) y]
    fin_cases i
    · exact hfar 0 Iff.rfl
    · exact hfar 1 hn1
    · exact hx.le_cornerLevel_of_le hm hε
    · show (triangles x L.1 (L.2 3) : ℝ) + η ≤ cornerLevel x L.1 (L.2 3) y
      linarith
  · by_cases c : IsNearSide k (L.2 2)
    · rw [if_pos c] at hs
      exact .inl (by linarith)
    · rw [if_neg c] at hs
      exact .inr (by linarith)

/-- **The strips lie among the central points.** -/
theorem central_of_mem_sideRegion (hx : IsFlatCoordinates g x) (hc : IsSquareChoice x q)
    (hm : IsMargin x η ε) (hy : y ∈ sideRegion x q η ε L) :
    IsCentralPoint x η L.1 y := by
  have hsome : ∀ l, squares x L.1 l ≠ 0 → q L.1 = some l := fun l hl => by
    rcases hk : q L.1 with _ | k
    · have := hc L.1
      rw [hk] at this
      exact absurd (this l) hl
    · refine congrArg some ?_
      by_contra hne
      exact hl (hc.squares_eq_zero hx hk l (Ne.symm hne))
  have slab : ∀ {L : RimLabel τ}, y ∈ sideRegion x q η ε L → ∀ k, q L.1 = some k →
      L.2 1 = squareMate k (L.2 0) →
      (∀ a, (triangles x L.1 a : ℝ) + η ≤ cornerLevel x L.1 a y) ∧
        (squareLevel x L.1 k y ≤ 1 - η ∨ (squares x L.1 k : ℝ) + η ≤ squareLevel x L.1 k y) :=
    fun hy _ hk h1 => hx.central_of_slab hm hy hk h1
  obtain ⟨hd, hd0, hd1, -, -⟩ := rimOther_apply L
  rcases side_cases (q := q) L with ⟨g1, g3, hmar, hmate⟩ | ⟨k, hk, h1⟩ | ⟨k, hk, h3⟩
  · have hs := hy.2.1
    rw [sideSlack_of_corner g1] at hs
    have ho := hy.2.2
    rw [sideSlack_of_corner (hd1.symm ▸ g3), hd, hd1] at ho
    have hm2 := hy.1
    rw [hmar] at hm2
    have hp := coord_nonneg y
    refine ⟨fun a => ?_, fun l hl => ?_⟩
    · obtain ⟨i, rfl⟩ := L.2.surjective a
      fin_cases i
      · exact hx.le_cornerLevel_of_le hm
          (show (y : Fin 4 → ℝ) (L.2 0) ≤ ε by linarith [hp (L.2 2)])
      · show (triangles x L.1 (L.2 1) : ℝ) + η ≤ cornerLevel x L.1 (L.2 1) y
        linarith
      · exact hx.le_cornerLevel_of_le hm
          (show (y : Fin 4 → ℝ) (L.2 2) ≤ ε by linarith [hp (L.2 0)])
      · show (triangles x L.1 (L.2 3) : ℝ) + η ≤ cornerLevel x L.1 (L.2 3) y
        linarith
    · have hk := hsome l hl
      obtain ⟨t, e⟩ := L
      dsimp only at hs ho hm2 hmate hk hp hl ⊢
      have h2 := hmate l hk
      have hne : ∀ i j : Fin 4, i ≠ j → e i ≠ e j := fun i j => e.injective.ne
      obtain ⟨n2, n1, n3⟩ := (by decide : ∀ (k : Fin 3) (e : Perm (Fin 4)),
        e 2 = squareMate k (e 0) → (IsNearSide k (e 2) ↔ IsNearSide k (e 0)) ∧
          (IsNearSide k (e 1) ↔ ¬IsNearSide k (e 0)) ∧
          (IsNearSide k (e 3) ↔ ¬IsNearSide k (e 0))) l e h2
      have hgap : ∀ i j : Fin 4, i ≠ j → (IsNearSide l (e i) ↔ ¬IsNearSide l (e j)) →
          ε * ((triangles x t (e i) : ℝ) + squares x t l + 1) < η / 4 := fun i j hij hn => by
        have h : ((triangles x t (e i) + squares x t l + 1 : ℕ) : ℝ) ≤
            edgeGaps x t (e i) (e j) := by
          rw [hx.edgeGaps_eq (hne i j hij), Finset.sum_eq_single l
            (fun m _ hm => by simp [hc.squares_eq_zero hx hk m hm]) (by simp), if_neg (by tauto)]
          exact Nat.cast_le.2 (by omega)
        push_cast at h
        nlinarith [hm.eps_lt t (e i) (e j), hm.eps_pos]
      have b0 := hgap 0 1 (by decide) (by rw [n1, not_not])
      have b2 := hgap 2 1 (by decide) (by rw [n1, not_not, n2])
      have ht : ∀ i, (0 : ℝ) ≤ triangles x t i := fun i => Nat.cast_nonneg _
      have hQ : (0 : ℝ) ≤ squares x t l := Nat.cast_nonneg _
      have hsum : (y : Fin 4 → ℝ) (e 0) + (y : Fin 4 → ℝ) (e 1) + (y : Fin 4 → ℝ) (e 2) +
          (y : Fin 4 → ℝ) (e 3) = 1 := (sum_eq_label e _).symm.trans (coord_sum y)
      have p0 := mul_le_mul_of_nonneg_right
        (show (y : Fin 4 → ℝ) (e 0) ≤ ε by linarith [hp (e 2)]) (ht (e 0))
      have p2 := mul_le_mul_of_nonneg_right
        (show (y : Fin 4 → ℝ) (e 2) ≤ ε by linarith [hp (e 0)]) (ht (e 2))
      have p02 := mul_le_mul_of_nonneg_right hm2 (show (0 : ℝ) ≤ squares x t l + 1 by linarith)
      have q1 := mul_nonneg (hp (e 1)) (ht (e 1))
      have q3 := mul_nonneg (hp (e 3)) (ht (e 3))
      have r0 := mul_nonneg hm.eps_pos.le (ht (e 0))
      have r2 := mul_nonneg hm.eps_pos.le (ht (e 2))
      have rQ := mul_nonneg hm.eps_pos.le hQ
      have := hm.eta_lt
      have := hm.eta_pos
      have := hm.eps_pos
      rw [squareLevel, sum_eq_label e]
      by_cases c : IsNearSide l (e 0)
      · rw [if_pos c, if_pos (n2.2 c), if_neg (fun h => n1.1 h c), if_neg (fun h => n3.1 h c)]
        refine .inr ?_
        have hs1 := congrArg (· * ((squares x t l : ℝ) + 1)) hsum
        simp only [one_mul] at hs1
        linarith
      · rw [if_neg c, if_neg (mt n2.1 c), if_pos (n1.2 c), if_pos (n3.2 c)]
        exact .inl (by nlinarith)
  · refine ⟨(slab hy k hk h1).1, fun l hl => ?_⟩
    obtain rfl : k = l := Option.some.inj (hk.symm.trans (hsome l hl))
    exact (slab hy k hk h1).2
  · have h := slab (L := rimOther L) (by rwa [sideRegion_rimOther]) k (hd.symm ▸ hk)
      (by rw [hd1, hd0, h3])
    rw [hd] at h
    refine ⟨h.1, fun l hl => ?_⟩
    obtain rfl : k = l := Option.some.inj (hk.symm.trans (hsome l hl))
    exact h.2

/-- At the end of a segment the slack is `η`. -/
theorem sideSlack_sidePoint (hx : IsFlatCoordinates g x) (hc : IsSquareChoice x q)
    (hm : IsMargin x η ε) (hy : y ∈ sideRegion x q η ε L) :
    sideSlack x q L (sidePoint x q η L y : Fin 4 → ℝ) = η := by
  have h0 := hx.sideSlack_sidePure_lt hc hm hy
  have h1 := hx.lt_sideSlack_sidePure hc hm hy
  rw [hx.coe_sidePoint hc hm hy, sideLine, sideSlack_lineMap, sideTime]
  field_simp [(sub_pos.2 (h0.trans h1)).ne']
  ring

/-- The two slacks of a rectangle side on the face that contains it. -/
theorem sideSlack_slab_face (hx : IsFlatCoordinates g x) (hc : IsSquareChoice x q) {k : Fin 3}
    (hk : q L.1 = some k) (h1 : L.2 1 = squareMate k (L.2 0)) {z : stdSimplex ℝ (Fin 4)}
    (hz : (z : Fin 4 → ℝ) (L.2 2) = 0) :
    sideSlack x q L (z : Fin 4 → ℝ) =
        triangles x L.1 (L.2 3) + 1 - cornerLevel x L.1 (L.2 3) z ∧
      sideSlack x q (rimOther L) (z : Fin 4 → ℝ) =
        cornerLevel x L.1 (L.2 3) z - triangles x L.1 (L.2 3) := by
  obtain ⟨-, g3, -⟩ := slab_data hk h1
  obtain ⟨hd, -, hd1, -, -⟩ := rimOther_apply L
  refine ⟨?_, by rw [sideSlack_of_corner (hd1.symm ▸ g3), hd, hd1]⟩
  rw [sideSlack_of_square hk h1,
    hx.squareLevel_face (hc.squares_eq_zero hx hk) hz (coord_sum z), squareMate_slab h1]
  split_ifs <;> ring

/-- **A rectangle side reaches the face that contains it in the room between the outermost
triangle and the first square**, with the same segments. -/
theorem strip_of_slab (hx : IsFlatCoordinates g x) (hc : IsSquareChoice x q)
    (hm : IsMargin x η ε) {k : Fin 3} (hk : q L.1 = some k)
    (h1 : L.2 1 = squareMate k (L.2 0)) (hy : y ∈ sideRegion x q η ε L)
    (h2 : (y : Fin 4 → ℝ) (L.2 2) = 0) {i : ℕ} (hi : i + 1 = triangles x L.1 (L.2 3)) :
    i + 2 ≤ arcSum x (L.1, L.2 2) (L.2 3) ∧ y ∈ stripSet x η L.1 (L.2 2) (L.2 3) i ∧
      sidePoint x q η L y = stripEnd x L.1 (L.2 2) (L.2 3) (i + 2 - η) y ∧
      sidePoint x q η (rimOther L) y = stripEnd x L.1 (L.2 2) (L.2 3) (i + 1 + η) y := by
  obtain ⟨g1, g3, -⟩ := slab_data hk h1
  have hQ : 1 ≤ squares x L.1 k := by
    have := hc L.1
    rw [hk] at this
    exact Nat.one_le_iff_ne_zero.2 this
  have harc : arcSum x (L.1, L.2 2) (L.2 3) = triangles x L.1 (L.2 3) + squares x L.1 k := by
    have := hx.arcSum_squareMate (t := L.1) k (L.2 2)
    rwa [squareMate_slab h1] at this
  have hb : L.2 3 ≠ L.2 2 := L.2.injective.ne (by decide)
  have hyo : y ∈ sideRegion x q η ε (rimOther L) := by rwa [sideRegion_rimOther]
  obtain ⟨s0, s1⟩ := hx.sideSlack_slab_face hc hk h1 h2
  have ht : ((i : ℝ) + 1) = triangles x L.1 (L.2 3) := by exact_mod_cast hi
  have ha : ((i + 2 : ℕ) : ℝ) ≤ arcSum x (L.1, L.2 2) (L.2 3) := Nat.cast_le.2 (by omega)
  push_cast at ha
  have hlo := hy.2.1
  have hhi := hy.2.2
  rw [s0] at hlo
  rw [s1] at hhi
  have hη := hm.eta_pos
  have hη' := hm.eta_lt
  refine ⟨by omega, ⟨h2, by linarith, by linarith⟩, ?_⟩
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hyl : ∑ c, (y : Fin 4 → ℝ) c * faceWeight x L.1 (L.2 2) (L.2 3) c ∈
      Ioo 0 ((arcSum x (L.1, L.2 2) (L.2 3) : ℝ) + 1) := by
    rw [sum_faceWeight h2]
    constructor <;> linarith
  obtain ⟨hA, hB⟩ := hx.sum_sideGroup_pos hc hm hy
  have hrest : L.2 2 ∉ sideGroup q L ∧ L.2 2 ∉ sideGroup q (rimOther L) := by
    constructor <;> simp [g1, g3]
  have key : ∀ (θ r : ℝ) (z : stdSimplex ℝ (Fin 4)),
      (z : Fin 4 → ℝ) = sideLine q L y θ → cornerLevel x L.1 (L.2 3) z = r →
      r ∈ Ioo 0 ((arcSum x (L.1, L.2 2) (L.2 3) : ℝ) + 1) →
      z = stripEnd x L.1 (L.2 2) (L.2 3) r y := by
    intro θ r z hz hzl hr
    have hz2 : (z : Fin 4 → ℝ) (L.2 2) = 0 := by
      rw [hz, sideLine_apply_rest θ hrest.1 hrest.2, h2]
    refine (isLevelSplit_face hb).eq_levelPoint hyl hr (fun a c hac => ?_)
      (by rw [sum_faceWeight hz2, hzl])
    by_cases hae : a = c
    · rw [hae]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hac
    obtain ⟨a, rfl⟩ := L.2.surjective a
    obtain ⟨c, rfl⟩ := L.2.surjective c
    simp only [L.2.injective.eq_iff] at hac hae
    rcases (by decide : ∀ a c : Fin 4, a ≠ c → ((a = 2 ∨ a = 3) ↔ (c = 2 ∨ c = 3)) →
      (a = 2 ∧ c = 3) ∨ (a = 3 ∧ c = 2) ∨ (a = 0 ∧ c = 1) ∨ (a = 1 ∧ c = 0)) a c hae hac with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hz2, h2, zero_mul, mul_zero]
    · rw [hz2, h2, mul_zero, zero_mul]
    all_goals
      rw [hz, sideLine_apply_self θ (by simp [g1]), sideLine_apply_self θ (by simp [g1])]
      ring
  have hz0 : ∀ (θ : ℝ) (z : stdSimplex ℝ (Fin 4)), (z : Fin 4 → ℝ) = sideLine q L y θ →
      (z : Fin 4 → ℝ) (L.2 2) = 0 := fun θ z hz => by
    rw [hz, sideLine_apply_rest θ hrest.1 hrest.2, h2]
  constructor
  · have hz := hx.coe_sidePoint hc hm hy
    have hs := hx.sideSlack_sidePoint hc hm hy
    rw [(hx.sideSlack_slab_face hc hk h1 (hz0 _ _ hz)).1] at hs
    exact key _ _ _ hz (by linarith) ⟨by linarith, by linarith⟩
  · have hz := hx.coe_sidePoint_rimOther hc hm hy
    have hs := hx.sideSlack_sidePoint hc hm hyo
    rw [(hx.sideSlack_slab_face hc hk h1 (hz0 _ _ hz)).2] at hs
    exact key _ _ _ hz (by linarith) ⟨by linarith, by linarith⟩

end IsFlatCoordinates

variable (hx : IsFlatCoordinates g x) (hc : IsSquareChoice x q) (hm : IsMargin x η ε)

/-- The strips along the sides of the central regions as segment cells. -/
def sideCells : SegmentCells τ (RimLabel τ) where
  tet L := L.1
  carrier L := sideRegion x q η ε L
  bottom L := sidePoint x q η L
  top L := sidePoint x q η (rimOther L)
  isClosed_carrier _ := isClosed_sideRegion
  continuousOn_bottom _ := hx.continuousOn_sidePoint hc hm
  continuousOn_top L := by
    simpa [sideRegion_rimOther] using hx.continuousOn_sidePoint (L := rimOther L) hc hm
  ne _ _ hy := hx.sidePoint_ne hc hm hy
  mem_segment _ _ hy := hx.exists_eq_segPoint hc hm hy
  segPoint_mem _ _ hy := hx.segPoint_mem_sideRegion hc hm hy
  bottom_segPoint _ _ hy s := (hx.sidePoint_segPoint hc hm hy s).1
  top_segPoint _ _ hy s := (hx.sidePoint_segPoint hc hm hy s).2
  support _ _ hy s c := hx.segPoint_sidePoint_eq_zero_iff hc hm hy s c
  same L L' ht y hy hy' := by
    rcases hx.eq_of_mem_sideRegion hc hm ht.symm hy hy' with rfl | rfl | rfl | rfl
    · exact .inl ⟨rfl, rfl⟩
    · exact .inl ⟨by rw [(side_rimAlong x η ε L).2], by rw [sidePoint_rimOther_rimAlong]⟩
    · exact .inr ⟨rfl, by rw [rimOther_rimOther]⟩
    · exact .inr ⟨by rw [(side_rimAlong x η ε (rimOther L)).2],
        by rw [sidePoint_rimOther_rimAlong, rimOther_rimOther]⟩

include hx hc hm in
/-- A side on a face is glued to the side across. -/
theorem exists_rimAcross_sideCell {L M : RimLabel τ} {f : Fin 4} {y : stdSimplex ℝ (Fin 4)}
    (hy : y ∈ sideRegion x q η ε L) (hf : (y : Fin 4 → ℝ) f = 0) (hM : M.1 = L.1)
    (hR : sideRegion x q η ε M = sideRegion x q η ε L)
    (hp : sidePoint x q η M = sidePoint x q η L)
    (hp' : sidePoint x q η (rimOther M) = sidePoint x q η (rimOther L)) (h0 : M.2 0 = f) :
    ∃ K : RimLabel τ, K.1 = (g.partner (L.1, f)).1 ∧
      relabelPoint (g.vertexMap (L.1, f))⁻¹ y ∈ sideRegion x q η ε K ∧
      ((sidePoint x q η K (relabelPoint (g.vertexMap (L.1, f))⁻¹ y) =
          relabelPoint (g.vertexMap (L.1, f))⁻¹ (sidePoint x q η L y) ∧
        sidePoint x q η (rimOther K) (relabelPoint (g.vertexMap (L.1, f))⁻¹ y) =
          relabelPoint (g.vertexMap (L.1, f))⁻¹ (sidePoint x q η (rimOther L) y)) ∨
      (sidePoint x q η K (relabelPoint (g.vertexMap (L.1, f))⁻¹ y) =
          relabelPoint (g.vertexMap (L.1, f))⁻¹ (sidePoint x q η (rimOther L) y) ∧
        sidePoint x q η (rimOther K) (relabelPoint (g.vertexMap (L.1, f))⁻¹ y) =
          relabelPoint (g.vertexMap (L.1, f))⁻¹ (sidePoint x q η L y)))
 := by
  subst h0
  have hyM : y ∈ sideRegion x q η ε M := hR ▸ hy
  obtain ⟨a1, a2⟩ := hx.side_rimAcross hc hm hyM hf
  obtain ⟨-, b2⟩ := hx.side_rimAcross (L := rimOther M) hc hm
    (by rwa [sideRegion_rimOther]) (by rwa [(rimOther_apply M).2.1])
  rw [(rimOther_apply M).1, (rimOther_apply M).2.1, ← rimOther_rimAcross g M] at b2
  refine ⟨rimAcross g M, ?_, ?_, .inl ⟨?_, ?_⟩⟩ <;> rw [← hM]
  · rfl
  · exact a1
  · rw [a2, hp]
  · rw [b2, hp']

/-- **The strips are central cells.** -/
theorem IsFlatCoordinates.isCentralCells_sideCells (htri : ∀ t a, 1 ≤ triangles x t a) :
    IsCentralCells g x η (sideCells hx hc hm) where
  central _ _ hy := hx.central_of_mem_sideRegion hc hm hy
  face L y hy f hf := by
    have hrim : ∀ M : RimLabel τ, M.1 = L.1 → sideRegion x q η ε M = sideRegion x q η ε L →
        sidePoint x q η M = sidePoint x q η L →
        sidePoint x q η (rimOther M) = sidePoint x q η (rimOther L) → M.2 0 = f →
          ∃ K : RimLabel τ, K.1 = (g.partner (L.1, f)).1 ∧
            relabelPoint (g.vertexMap (L.1, f))⁻¹ y ∈ sideRegion x q η ε K ∧
            ((sidePoint x q η K (relabelPoint (g.vertexMap (L.1, f))⁻¹ y) =
                relabelPoint (g.vertexMap (L.1, f))⁻¹ (sidePoint x q η L y) ∧
              sidePoint x q η (rimOther K) (relabelPoint (g.vertexMap (L.1, f))⁻¹ y) =
                relabelPoint (g.vertexMap (L.1, f))⁻¹ (sidePoint x q η (rimOther L) y)) ∨
            (sidePoint x q η K (relabelPoint (g.vertexMap (L.1, f))⁻¹ y) =
                relabelPoint (g.vertexMap (L.1, f))⁻¹ (sidePoint x q η (rimOther L) y) ∧
              sidePoint x q η (rimOther K) (relabelPoint (g.vertexMap (L.1, f))⁻¹ y) =
                relabelPoint (g.vertexMap (L.1, f))⁻¹ (sidePoint x q η L y))) :=
      fun _ hM hR hp hp' h0 =>
      exists_rimAcross_sideCell hx hc hm hy hf hM hR hp hp' h0
    have hslab : ∀ M : RimLabel τ, M.1 = L.1 → y ∈ sideRegion x q η ε M → ∀ k,
        q M.1 = some k → M.2 1 = squareMate k (M.2 0) → M.2 2 = f →
          ∃ b i, b ≠ f ∧ i + 1 = triangles x L.1 b ∧ i + 2 ≤ arcSum x (L.1, f) b ∧
            y ∈ stripSet x η L.1 f b i ∧
            sidePoint x q η M y = stripEnd x L.1 f b (i + 2 - η) y ∧
            sidePoint x q η (rimOther M) y = stripEnd x L.1 f b (i + 1 + η) y := by
      intro M hM hyM k hk h1 h2
      subst h2
      have h := htri M.1 (M.2 3)
      rw [← hM]
      exact ⟨M.2 3, triangles x M.1 (M.2 3) - 1, M.2.injective.ne (by decide),
        Nat.sub_add_cancel h, hx.strip_of_slab hc hm hk h1 hyM hf (Nat.sub_add_cancel h)⟩
    have hbig : ∀ M : RimLabel τ, y ∈ sideRegion x q η ε M → sideGroup q M = {M.2 1} →
        f ≠ M.2 1 := by
      rintro M hM hg rfl
      have := hx.lt_sum_sideGroup hc hm hM
      rw [hg, Finset.sum_singleton, hf] at this
      exact absurd this (not_lt.2 hm.eps_pos.le)
    have hyo : y ∈ sideRegion x q η ε (rimOther L) := by rwa [sideRegion_rimOther]
    obtain ⟨hd, hd0, hd1, hd2, hd3⟩ := rimOther_apply L
    have halong : rimAlong q L = (L.1, (q L.1).elim (L.2 * swap 0 2) fun k =>
        swap (L.2 0) (squareMate k (L.2 0)) * L.2) := rfl
    have hR := side_rimAlong (q := q) x η ε L
    obtain ⟨j, rfl⟩ := L.2.surjective f
    rcases side_cases (q := q) L with ⟨g1, g3, -, hmate⟩ | ⟨k, hk, h1⟩ | ⟨k, hk, h3⟩
    · have hf02 : j = 0 ∨ j = 2 := by
        fin_cases j
        · exact .inl rfl
        · exact absurd rfl (hbig L hy g1)
        · exact .inr rfl
        · exact absurd hd1.symm (hbig _ hyo (by rw [hd1]; exact g3))
      rcases hf02 with rfl | rfl
      · exact .inr (hrim L rfl rfl rfl rfl rfl)
      · refine .inr (hrim (rimAlong q L) rfl hR.1 hR.2 (sidePoint_rimOther_rimAlong L) ?_)
        rcases hq : q L.1 with _ | k
        · rw [halong, hq]
          simp
        · rw [halong, hq]
          simp [hmate k hq]
    · obtain ⟨-, g3, -⟩ := slab_data hk h1
      fin_cases j
      · exact .inr (hrim L rfl rfl rfl rfl rfl)
      · refine .inr (hrim (rimAlong q L) rfl hR.1 hR.2 (sidePoint_rimOther_rimAlong L) ?_)
        rw [halong, hk]
        simp [h1]
      · obtain ⟨b, i, hb, hi, ha, hs, e1, e2⟩ := hslab L rfl hy k hk h1 rfl
        exact .inl ⟨b, i, hb, hi, ha, hs, .inr ⟨e1, e2⟩⟩
      · exact absurd hd1.symm (hbig _ hyo (by rw [hd1]; exact g3))
    · have h1 : (rimOther L).2 1 = squareMate k ((rimOther L).2 0) := by rw [hd1, hd0, h3]
      obtain ⟨-, g1, -⟩ := slab_data (L := rimOther L) (hd.symm ▸ hk) h1
      rw [rimOther_rimOther, hd3] at g1
      fin_cases j
      · exact .inr (hrim L rfl rfl rfl rfl rfl)
      · exact absurd rfl (hbig L hy g1)
      · obtain ⟨b, i, hb, hi, ha, hs, e1, e2⟩ := hslab _ hd hyo k (hd.symm ▸ hk) h1 hd2
        rw [rimOther_rimOther] at e2
        exact .inl ⟨b, i, hb, hi, ha, hs, .inl ⟨e2, e1⟩⟩
      · refine .inr (hrim (rimAlong q L) rfl hR.1 hR.2 (sidePoint_rimOther_rimAlong L) ?_)
        rw [halong, hk]
        simp [h3]
  strip t f b i hb hi ha y hy := by
    obtain ⟨hf, hlo, hhi⟩ := hy
    obtain ⟨k, hkb⟩ : ∃ k, squareMate k f = b :=
      (by decide : ∀ f b : Fin 4, b ≠ f → ∃ k, squareMate k f = b) f b hb
    have harc := hx.arcSum_squareMate (t := t) k f
    rw [hkb] at harc
    have hQ : squares x t k ≠ 0 := by omega
    have hk : q t = some k := by
      rcases hq : q t with _ | l
      · have := hc t
        rw [hq] at this
        exact absurd (this k) hQ
      · refine congrArg some ?_
        by_contra hne
        exact hQ (hc.squares_eq_zero hx hq k (Ne.symm hne))
    obtain ⟨e, he2, he3, he1⟩ := (by decide : ∀ (k : Fin 3) (f : Fin 4), ∃ e : Perm (Fin 4),
      e 2 = f ∧ e 3 = squareMate k f ∧ e 1 = squareMate k (e 0)) k f
    rw [hkb] at he3
    subst he2 he3
    obtain ⟨-, -, hmar⟩ := slab_data (L := ((t, e) : RimLabel τ)) hk he1
    obtain ⟨s0, s1⟩ := hx.sideSlack_slab_face (L := ((t, e) : RimLabel τ)) hc hk he1 hf
    dsimp only at hmar s0 s1
    have ht : ((i : ℝ) + 1) = triangles x t (e 3) := by exact_mod_cast hi
    have hy' : y ∈ sideRegion x q η ε ((t, e) : RimLabel τ) :=
      ⟨by rw [hmar, hf]; exact hm.eps_pos.le, by rw [s0]; linarith, by rw [s1]; linarith⟩
    obtain ⟨-, -, e1, e2⟩ := hx.strip_of_slab hc hm hk he1 hy' hf hi
    exact ⟨(t, e), rfl, hy', .inr ⟨e1, e2⟩⟩

/-- **The fibres of the parallel part.** -/
def flatFibres (htri : ∀ t a, 1 ≤ triangles x t a) :
    FibreFamily g (ParallelCell x ⊕ RimLabel τ) :=
  parallelFibres hx hm.eta_pos hm.eta_lt (sideCells hx hc hm)
    (hx.isCentralCells_sideCells hc hm htri)

end NormalSurfaces
