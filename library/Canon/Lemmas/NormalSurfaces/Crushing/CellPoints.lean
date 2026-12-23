/-
Where the cells of the parallel part and the central cells lie against the slabs.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.SideFibres

/-!
# The cells against the slabs

A point in a room, in a strip or in a central cell is outside the open slabs about all discs, and
a point of a room or of a strip is on the edge of a slab exactly when it is an end of its segment.
Conversely, a central point lies in a central cell or in a strip, and where it lies in both it has
the margin `ε` at least.

## Main results

* `NormalSurfaces.IsFlatCoordinates.mem_flatBand_abs_iff_of_mem_parallelSet`,
  `NormalSurfaces.IsFlatCoordinates.mem_flatBand_abs_iff_of_mem_sideRegion`: the ends.
* `NormalSurfaces.IsFlatCoordinates.isCentralPoint_of_mem_centralCells`: the central cells.
* `NormalSurfaces.IsSquareChoice.mem_centralCells_or_exists_side`: the cover.
* `NormalSurfaces.IsSquareChoice.le_sideMargin_of_mem_centralCells`: the overlap.

This file contains lemmas and auxiliary definitions only.
-/

open Set Equiv NormalSurface TetrahedralGluing

noncomputable section

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {x : τ × Fin 10 → ℕ} {q : τ → Option (Fin 3)}
  {η ε : ℝ} {t : τ} {L : RimLabel τ} {P : ParallelCell x} {y : stdSimplex ℝ (Fin 4)}

/-- The squares of the chosen type occur and no others. -/
theorem IsSquareChoice.eq_some (hc : IsSquareChoice x q) (hx : IsFlatCoordinates g x) {l : Fin 3}
    (hl : squares x t l ≠ 0) : q t = some l := by
  rcases hk : q t with _ | k
  · have := hc t
    rw [hk] at this
    exact absurd (this l) hl
  · refine congrArg some ?_
    by_contra hne
    exact hl (hc.squares_eq_zero hx hk l (Ne.symm hne))

/-- The chosen type of square occurs. -/
theorem IsSquareChoice.ne_zero (hc : IsSquareChoice x q) {k : Fin 3} (hk : q t = some k) :
    squares x t k ≠ 0 := by
  have := hc t
  rwa [hk] at this

namespace IsFlatCoordinates

/-- A disc near a point of a room is of the type of the room. -/
theorem eq_of_mem_parallelSet_of_near (hx : IsFlatCoordinates g x) (hη : 0 < η) (hη' : η < 1 / 2)
    (hy : y ∈ parallelSet η P) {k : Fin 7} {j : ℕ} (hj : j < x (P.1, k.castLE (by norm_num)))
    (hr : |discLevel x P.1 k y - (j + 1)| ≤ η) : k = P.2.1 := by
  obtain ⟨hy1, hy2⟩ := mem_parallelSet.1 hy
  have h2 : (((P.2.2 : ℕ) + 2 : ℕ) : ℝ) ≤ x (P.1, P.2.1.castLE (by norm_num)) :=
    Nat.cast_le.2 (by omega)
  have h1 : ((j + 1 : ℕ) : ℝ) ≤ x (P.1, k.castLE (by norm_num)) := Nat.cast_le.2 hj
  push_cast at h1 h2
  have := abs_le.1 hr
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have : (0 : ℝ) ≤ ((P.2.2 : ℕ) : ℝ) := Nat.cast_nonneg _
  exact hx.eq_of_discLevel (t := P.1) (y := y) (by linarith) (by linarith) (by linarith)
    (by linarith)

/-- A room is off the open slabs. -/
theorem notMem_flatBand_of_mem_parallelSet (hx : IsFlatCoordinates g x) (hη : 0 < η)
    (hη' : η < 1 / 2) (hy : y ∈ parallelSet η P) : y ∉ flatBand x P.1 {r | |r| < η} := by
  rintro ⟨k, j, hj, hr⟩
  obtain rfl := hx.eq_of_mem_parallelSet_of_near hη hη' hy hj (le_of_lt hr)
  obtain ⟨hy1, hy2⟩ := mem_parallelSet.1 hy
  have := abs_lt.1 (show |_| < η from hr)
  rcases le_or_gt j (P.2.2 : ℕ) with h | h
  · have : (j : ℝ) ≤ ((P.2.2 : ℕ) : ℝ) := Nat.cast_le.2 h
    linarith
  · have := (Nat.cast_le (α := ℝ)).2 (Nat.succ_le_of_lt h)
    push_cast at this
    linarith

/-- A room is beyond the level `1 + η` from all corners. -/
theorem le_cornerLevel_of_mem_parallelSet (hx : IsFlatCoordinates g x)
    (hy : y ∈ parallelSet η P) (a : Fin 4) : 1 + η ≤ cornerLevel x P.1 a y := by
  obtain ⟨t, ⟨k, hk7⟩, i, hi⟩ := P
  dsimp only at hi ⊢
  have h1 := hy.1
  have h2 := hy.2
  simp only at h1 h2
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have ha : (0 : ℝ) ≤ triangles x t a := Nat.cast_nonneg _
  by_cases hk : k < 4
  · obtain ⟨b, rfl⟩ : ∃ b : Fin 4, b.val = k := ⟨⟨k, hk⟩, rfl⟩
    simp only [discLevel, dif_pos hk, Fin.eta] at h1 h2
    rcases eq_or_ne b a with rfl | hne
    · linarith
    have hi' : i < triangles x t b - 1 := hi
    have : ((i + 2 : ℕ) : ℝ) ≤ triangles x t b := Nat.cast_le.2 (by omega)
    push_cast at this
    linarith [hx.cornerLevel_add_cornerLevel_ge (t := t) hne y]
  · obtain ⟨l, rfl⟩ : ∃ l : Fin 3, l.val + 4 = k := ⟨⟨k - 4, by omega⟩, by simp; omega⟩
    simp only [discLevel, dif_neg hk, Nat.add_sub_cancel, Fin.eta] at h1 h2
    have hi' : i < squares x t l - 1 := hi
    have : ((i + 2 : ℕ) : ℝ) ≤ squares x t l := Nat.cast_le.2 (by omega)
    push_cast at this
    by_cases hn : IsNearSide l a
    · linarith [hx.squareLevel_le (t := t) hn y]
    · linarith [hx.le_squareLevel (t := t) hn y]

/-- The first end is where the level is that of the first slab. -/
theorem parallelBottom_eq_iff (hx : IsFlatCoordinates g x) (hη : 0 < η) (hη' : η < 1 / 2)
    (hy : y ∈ parallelSet η P) :
    y = parallelBottom η P y ↔ discLevel x P.1 P.2.1 y = (P.2.2 : ℕ) + 1 + η := by
  have hG := hx.isLevelSplit P.1 P.2.1
  have hs := levelRange_of_mem_parallelSet hη hy
  rw [parallelBottom, discMove_eq_levelPoint]
  refine ⟨fun e => ?_, fun e => ?_⟩
  · conv_lhs => rw [e]
    rw [discLevel_eq_sum,
      hG.sum_levelPoint hs (levelRange_of_mem_Icc hη P ⟨le_rfl, by linarith⟩)]
  · conv_lhs => rw [← hG.levelPoint_self hs]
    rw [← discLevel_eq_sum, e]

/-- The second end is where the level is that of the second slab. -/
theorem parallelTop_eq_iff (hx : IsFlatCoordinates g x) (hη : 0 < η) (hη' : η < 1 / 2)
    (hy : y ∈ parallelSet η P) :
    y = parallelTop η P y ↔ discLevel x P.1 P.2.1 y = (P.2.2 : ℕ) + 2 - η := by
  have hG := hx.isLevelSplit P.1 P.2.1
  have hs := levelRange_of_mem_parallelSet hη hy
  rw [parallelTop, discMove_eq_levelPoint]
  refine ⟨fun e => ?_, fun e => ?_⟩
  · conv_lhs => rw [e]
    rw [discLevel_eq_sum,
      hG.sum_levelPoint hs (levelRange_of_mem_Icc hη P ⟨by linarith, le_rfl⟩)]
  · conv_lhs => rw [← hG.levelPoint_self hs]
    rw [← discLevel_eq_sum, e]

/-- **A point of a room is on the edge of a slab exactly when it is an end.** -/
theorem mem_flatBand_abs_iff_of_mem_parallelSet (hx : IsFlatCoordinates g x) (hη : 0 < η)
    (hη' : η < 1 / 2) (hy : y ∈ parallelSet η P) :
    y ∈ flatBand x P.1 {r | |r| = η} ↔ y = parallelBottom η P y ∨ y = parallelTop η P y := by
  rw [hx.parallelBottom_eq_iff hη hη' hy, hx.parallelTop_eq_iff hη hη' hy]
  obtain ⟨hy1, hy2⟩ := mem_parallelSet.1 hy
  constructor
  · rintro ⟨k, j, hj, hr⟩
    obtain rfl := hx.eq_of_mem_parallelSet_of_near hη hη' hy hj (le_of_eq hr)
    rcases (abs_eq hη.le).1 (show |_| = η from hr) with h | h
    · rcases lt_trichotomy j (P.2.2 : ℕ) with hlt | heq | hgt
      · have := (Nat.cast_le (α := ℝ)).2 (Nat.succ_le_of_lt hlt)
        push_cast at this
        linarith
      · rw [heq] at h
        exact .inl (by linarith)
      · have := (Nat.cast_le (α := ℝ)).2 (Nat.succ_le_of_lt hgt)
        push_cast at this
        linarith
    · rcases lt_trichotomy j ((P.2.2 : ℕ) + 1) with hlt | heq | hgt
      · have := (Nat.cast_le (α := ℝ)).2 (Nat.le_of_lt_succ hlt)
        linarith
      · rw [heq] at h
        push_cast at h
        exact .inr (by linarith)
      · have := (Nat.cast_le (α := ℝ)).2 (Nat.succ_le_of_lt hgt)
        push_cast at this
        linarith
  · rintro (h | h)
    · exact ⟨P.2.1, (P.2.2 : ℕ), by omega, show |_| = η by
        rw [h, add_sub_cancel_left, abs_of_pos hη]⟩
    · refine ⟨P.2.1, (P.2.2 : ℕ) + 1, by omega, show |_| = η from ?_⟩
      rw [h]
      push_cast
      rw [show ((P.2.2 : ℕ) : ℝ) + 2 - η - ((P.2.2 : ℕ) + 1 + 1) = -η by ring, abs_neg,
        abs_of_pos hη]

end IsFlatCoordinates

/-- A central point is off the open slabs. -/
theorem IsCentralPoint.notMem_flatBand (hy : IsCentralPoint x η t y) :
    y ∉ flatBand x t {r | |r| < η} := by
  rintro ⟨⟨k, hk7⟩, j, hj, hr⟩
  have hr' := abs_lt.1 (show |_| < η from hr)
  by_cases hk : k < 4
  · simp only [discLevel, dif_pos hk] at hr'
    have : (j : ℝ) + 1 ≤ triangles x t ⟨k, hk⟩ := by exact_mod_cast Nat.succ_le_of_lt hj
    linarith [hy.1 ⟨k, hk⟩]
  · obtain ⟨l, rfl⟩ : ∃ l : Fin 3, l.val + 4 = k := ⟨⟨k - 4, by omega⟩, by simp; omega⟩
    simp only [discLevel, dif_neg hk, Nat.add_sub_cancel, Fin.eta] at hr'
    have hjl : (j : ℝ) + 1 ≤ squares x t l := by exact_mod_cast Nat.succ_le_of_lt hj
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    rcases hy.2 l (Nat.ne_zero_of_lt hj) with h | h <;> linarith

/-- The levels at which a central point is on the edge of a slab. -/
theorem IsCentralPoint.mem_flatBand_abs_iff (hη : 0 < η) (htri : ∀ a, 1 ≤ triangles x t a)
    (hy : IsCentralPoint x η t y) :
    y ∈ flatBand x t {r | |r| = η} ↔ (∃ a, cornerLevel x t a y = triangles x t a + η) ∨
      ∃ l, squares x t l ≠ 0 ∧
        (squareLevel x t l y = 1 - η ∨ squareLevel x t l y = squares x t l + η) := by
  constructor
  · rintro ⟨⟨k, hk7⟩, j, hj, hr⟩
    by_cases hk : k < 4
    · simp only [discLevel, dif_pos hk, mem_ofPred_eq] at hr
      have : (j : ℝ) + 1 ≤ triangles x t ⟨k, hk⟩ := by exact_mod_cast Nat.succ_le_of_lt hj
      refine .inl ⟨⟨k, hk⟩, ?_⟩
      rcases (abs_eq hη.le).1 hr with h | h <;> linarith [hy.1 ⟨k, hk⟩]
    · obtain ⟨l, rfl⟩ : ∃ l : Fin 3, l.val + 4 = k := ⟨⟨k - 4, by omega⟩, by simp; omega⟩
      simp only [discLevel, dif_neg hk, Nat.add_sub_cancel, Fin.eta, mem_ofPred_eq] at hr
      have hjl : (j : ℝ) + 1 ≤ squares x t l := by exact_mod_cast Nat.succ_le_of_lt hj
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      refine .inr ⟨l, Nat.ne_zero_of_lt hj, ?_⟩
      rcases hy.2 l (Nat.ne_zero_of_lt hj) with h' | h' <;>
        rcases (abs_eq hη.le).1 hr with h | h
      · linarith
      · exact .inl (by linarith)
      · exact .inr (by linarith)
      · linarith
  · rintro (⟨a, ha⟩ | ⟨l, hl, hq⟩)
    · refine ⟨⟨a.val, by omega⟩, triangles x t a - 1, ?_, ?_⟩
      · show triangles x t a - 1 < triangles x t a
        have := htri a
        omega
      · simp only [discLevel, a.isLt, dif_pos, Fin.eta, mem_ofPred_eq]
        rw [ha, Nat.cast_sub (htri a)]
        push_cast
        rw [show (triangles x t a : ℝ) + η - ((triangles x t a : ℝ) - 1 + 1) = η by ring,
          abs_of_pos hη]
    · rcases hq with hq | hq
      · refine ⟨⟨l.val + 4, by omega⟩, 0, ?_, ?_⟩
        · show 0 < squares x t l
          omega
        · simp only [discLevel, show ¬l.val + 4 < 4 by omega, dif_neg, not_false_iff,
            Nat.add_sub_cancel, Fin.eta, mem_ofPred_eq, hq, Nat.cast_zero]
          rw [show (1 : ℝ) - η - (0 + 1) = -η by ring, abs_neg, abs_of_pos hη]
      · refine ⟨⟨l.val + 4, by omega⟩, squares x t l - 1, ?_, ?_⟩
        · show squares x t l - 1 < squares x t l
          omega
        · simp only [discLevel, show ¬l.val + 4 < 4 by omega, dif_neg, not_false_iff,
            Nat.add_sub_cancel, Fin.eta, mem_ofPred_eq, hq]
          rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hl)]
          push_cast
          rw [show (squares x t l : ℝ) + η - ((squares x t l : ℝ) - 1 + 1) = η by ring,
            abs_of_pos hη]

namespace IsFlatCoordinates

/-- An end of a segment in a strip is where its slack is `η`. -/
theorem sidePoint_eq_iff (hx : IsFlatCoordinates g x) (hc : IsSquareChoice x q)
    (hm : IsMargin x η ε) (hy : y ∈ sideRegion x q η ε L) :
    y = sidePoint x q η L y ↔ sideSlack x q L (y : Fin 4 → ℝ) = η := by
  refine ⟨fun e => (congrArg (fun z : stdSimplex ℝ (Fin 4) => sideSlack x q L z) e).trans
    (hx.sideSlack_sidePoint hc hm hy), fun e => ?_⟩
  obtain ⟨s, hs⟩ := hx.exists_eq_segPoint hc hm hy
  have hyo : y ∈ sideRegion x q η ε (rimOther L) := by rwa [sideRegion_rimOther]
  have h0 := hx.sideSlack_sidePoint hc hm hy
  have h1 := hx.sideSlack_sidePoint hc hm hyo
  have h2 := hx.one_le_sideSlack_add (q := q) (L := L) (sidePoint x q η (rimOther L) y)
  have he : (segPoint (sidePoint x q η L y) (sidePoint x q η (rimOther L) y) s : Fin 4 → ℝ) =
      AffineMap.lineMap (sidePoint x q η L y : Fin 4 → ℝ)
        (sidePoint x q η (rimOther L) y : Fin 4 → ℝ) (s : ℝ) := funext fun i => by
    simp [AffineMap.lineMap_apply_module]
  have h3 : (s : ℝ) * (sideSlack x q L (sidePoint x q η (rimOther L) y : Fin 4 → ℝ) - η) = 0 := by
    have h := congrArg (fun z : stdSimplex ℝ (Fin 4) => sideSlack x q L (z : Fin 4 → ℝ)) hs
    simp only [he, sideSlack_lineMap, h0, e] at h
    linarith
  have hs0 : s = 0 := Subtype.ext ((mul_eq_zero.1 h3).resolve_right fun h => by
    linarith [hm.eta_lt])
  rwa [hs0, segPoint_zero] at hs

/-- **A point of a strip is on the edge of a slab exactly when it is an end.** -/
theorem mem_flatBand_abs_iff_of_mem_sideRegion (hx : IsFlatCoordinates g x)
    (hc : IsSquareChoice x q) (hm : IsMargin x η ε) (htri : ∀ t a, 1 ≤ triangles x t a)
    (hy : y ∈ sideRegion x q η ε L) :
    y ∈ flatBand x L.1 {r | |r| = η} ↔
      y = sidePoint x q η L y ∨ y = sidePoint x q η (rimOther L) y := by
  have hyo : y ∈ sideRegion x q η ε (rimOther L) := by rwa [sideRegion_rimOther]
  rw [hx.sidePoint_eq_iff hc hm hy, hx.sidePoint_eq_iff hc hm hyo,
    (hx.central_of_mem_sideRegion hc hm hy).mem_flatBand_abs_iff hm.eta_pos (htri _)]
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have s1 := hy.2.1.lt_of_ne (Ne.symm hn.1)
    have s2 := hy.2.2.lt_of_ne (Ne.symm hn.2)
    obtain ⟨η', hlt, hη', hle1, hle2⟩ : ∃ η', η < η' ∧ η' < 1 / 2 ∧
        η' ≤ sideSlack x q L (y : Fin 4 → ℝ) ∧
        η' ≤ sideSlack x q (rimOther L) (y : Fin 4 → ℝ) :=
      ⟨min ((η + 1 / 2) / 2) (min (sideSlack x q L (y : Fin 4 → ℝ))
          (sideSlack x q (rimOther L) (y : Fin 4 → ℝ))),
        lt_min (by linarith [hm.eta_lt]) (lt_min s1 s2),
        (min_le_left _ _).trans_lt (by linarith [hm.eta_lt]),
        (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
    have hm' : IsMargin x η' ε :=
      ⟨hm.eta_pos.trans hlt, hη', hm.eps_pos, fun t a b => (hm.eps_lt t a b).trans hlt⟩
    obtain ⟨c1, c2⟩ := hx.central_of_mem_sideRegion hc hm' (y := y) (L := L) ⟨hy.1, hle1, hle2⟩
    rcases h with ⟨a, ha⟩ | ⟨l, hl, hq⟩
    · linarith [c1 a]
    · have hQ : (1 : ℝ) ≤ squares x L.1 l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hl
      rcases c2 l hl with h | h <;> rcases hq with hq | hq <;> linarith [hm.eta_pos]
  · have key : ∀ L : RimLabel τ, sideSlack x q L (y : Fin 4 → ℝ) = η →
        (∃ a, cornerLevel x L.1 a y = triangles x L.1 a + η) ∨ ∃ l, squares x L.1 l ≠ 0 ∧
          (squareLevel x L.1 l y = 1 - η ∨ squareLevel x L.1 l y = squares x L.1 l + η) := by
      intro L h
      rcases hk : q L.1 with _ | k
      · simp only [sideSlack, hk, Option.elim] at h
        exact .inl ⟨L.2 1, by linarith⟩
      · simp only [sideSlack, hk, Option.elim] at h
        split_ifs at h
        · exact .inr ⟨k, hc.ne_zero hk, .inl (by linarith)⟩
        · exact .inr ⟨k, hc.ne_zero hk, .inr (by linarith)⟩
        · exact .inl ⟨L.2 1, by linarith⟩
    rintro (h | h)
    · exact key L h
    · simpa [(rimOther_apply L).1] using key (rimOther L) h

/-- **The central cells are central.** -/
theorem isCentralPoint_of_mem_centralCells (hx : IsFlatCoordinates g x)
    (hc : IsSquareChoice x q) (hy : y ∈ centralCells x η ε t q) :
    IsCentralPoint x η t y := by
  rcases hk : q t with _ | k
  · simp only [centralCells, hk, Option.elim] at hy
    refine ⟨fun a => ?_, fun l hl => ?_⟩
    · have h := hy (.inr (.inl a))
      simp only [coreForm] at h
      linarith
    · rw [hc.eq_some hx hl] at hk
      simp at hk
  simp only [centralCells, hk, Option.elim, mem_iUnion] at hy
  obtain ⟨c, hy⟩ := hy
  have hs := hy (.inr (.inl (squareMate k c)))
  simp only [prismForm, squareMate_ne, if_true, if_false] at hs
  have hne : squares x t k ≠ 0 := hc.ne_zero hk
  refine ⟨fun a => ?_, fun l hl => ?_⟩
  · by_cases ha : a = c ∨ a = squareMate k c
    · have hn : IsNearSide k a ↔ IsNearSide k c := by
        rcases ha with rfl | rfl
        exacts [Iff.rfl, isNearSide_squareMate k c]
      by_cases h : IsNearSide k c
      · rw [if_pos h] at hs
        have h' : (0 : ℝ) ≤ squares x t k := Nat.cast_nonneg _
        linarith [hx.squareLevel_le (t := t) (hn.2 h) y]
      · rw [if_neg h] at hs
        have h' : (0 : ℝ) ≤ squares x t k := Nat.cast_nonneg _
        linarith [hx.le_squareLevel (t := t) (mt hn.1 h) y]
    · push Not at ha
      have h := hy (.inr (.inl a))
      simp only [prismForm, ha.1, ha.2, if_false] at h
      linarith
  · obtain rfl : k = l := Option.some.inj (hk.symm.trans (hc.eq_some hx hl))
    by_cases h : IsNearSide k c
    · rw [if_pos h] at hs
      exact .inr (by linarith)
    · rw [if_neg h] at hs
      exact .inl (by linarith)

/-- **A central point is in a central cell or in a strip.** -/
theorem _root_.NormalSurfaces.IsSquareChoice.mem_centralCells_or_exists_side
    (hc : IsSquareChoice x q)
    (hy : IsCentralPoint x η t y) :
    y ∈ centralCells x η ε t q ∨ ∃ L : RimLabel τ, L.1 = t ∧ y ∈ sideRegion x q η ε L ∧
      sideMargin q L (y : Fin 4 → ℝ) < ε := by
  rcases hk : q t with _ | k
  · simp only [centralCells, hk, Option.elim]
    by_cases h : ∀ P : {P : Finset (Fin 4) // P.card = 2}, ε ≤ ∑ i ∈ P.1, (y : Fin 4 → ℝ) i
    · refine .inl fun i => ?_
      rcases i with a | a | P <;> simp only [coreForm]
      · exact coord_nonneg y a
      · linarith [hy.1 a]
      · linarith [h P]
    push Not at h
    obtain ⟨⟨P, hP⟩, hlt⟩ := h
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 hP
    rw [Finset.sum_pair huv] at hlt
    obtain ⟨e, rfl, rfl⟩ := (by decide : ∀ u v : Fin 4, u ≠ v →
      ∃ e : Perm (Fin 4), e 0 = u ∧ e 2 = v) u v huv
    refine .inr ⟨(t, e), rfl, ⟨?_, ?_, ?_⟩, by simpa [sideMargin, hk] using hlt⟩
    · simp only [sideMargin, hk, Option.elim]
      exact hlt.le
    · simp only [sideSlack, hk, Option.elim]
      linarith [hy.1 (e 1)]
    · obtain ⟨hd, hd0, hd1, hd2, -⟩ := rimOther_apply ((t, e) : RimLabel τ)
      simp only [sideSlack, hd, hd0, hd1, hd2, hk, Option.elim]
      linarith [hy.1 (e 3)]
  simp only [centralCells, hk, Option.elim, mem_iUnion]
  have hlev := hy.2 k (hc.ne_zero hk)
  obtain ⟨c, hsq⟩ : ∃ c, 0 ≤ if IsNearSide k c then squareLevel x t k y - squares x t k - η
      else 1 - η - squareLevel x t k y := by
    rcases hlev with h | h
    · obtain ⟨c, hc'⟩ := (by decide : ∀ k, ∃ c, ¬IsNearSide k c) k
      exact ⟨c, by rw [if_neg hc']; linarith⟩
    · obtain ⟨c, hc'⟩ := (by decide : ∀ k, ∃ c, IsNearSide k c) k
      exact ⟨c, by rw [if_pos hc']; linarith⟩
  by_cases hcol : (y : Fin 4 → ℝ) c + (y : Fin 4 → ℝ) (squareMate k c) < ε
  · obtain ⟨e, rfl, he⟩ := (by decide : ∀ (k : Fin 3) (c : Fin 4),
      ∃ e : Perm (Fin 4), e 0 = c ∧ e 2 = squareMate k c) k c
    refine .inr ⟨(t, e), rfl, ⟨?_, ?_, ?_⟩, by simpa [sideMargin, hk, ← he] using hcol⟩
    · simp only [sideMargin, hk, Option.elim, ← he, if_true]
      rw [← he] at hcol
      exact hcol.le
    all_goals
      obtain ⟨hd, hd0, hd1, hd2, -⟩ := rimOther_apply ((t, e) : RimLabel τ)
      simp only [sideSlack, hd, hd0, hd1, hd2, hk, Option.elim]
    · rw [if_neg (he ▸ e.injective.ne (by decide))]
      linarith [hy.1 (e 1)]
    · rw [if_neg (he ▸ e.injective.ne (by decide))]
      linarith [hy.1 (e 3)]
  by_cases hslab : ∃ b, b ≠ c ∧ b ≠ squareMate k c ∧ (y : Fin 4 → ℝ) b < ε
  · obtain ⟨b, hb, hb', hlt⟩ := hslab
    obtain ⟨e, rfl, he1, rfl, hn⟩ := (by decide : ∀ (k : Fin 3) (c b : Fin 4), b ≠ c →
      b ≠ squareMate k c → ∃ e : Perm (Fin 4), e 0 = c ∧ e 1 = squareMate k c ∧ e 2 = b ∧
        (IsNearSide k b ↔ ¬IsNearSide k c)) k c b hb hb'
    refine .inr ⟨(t, e), rfl, ⟨?_, ?_, ?_⟩, by simpa [sideMargin, hk, ← he1] using hlt⟩
    · simp only [sideMargin, hk, Option.elim, ← he1]
      rw [if_neg (e.injective.ne (by decide))]
      exact hlt.le
    all_goals
      obtain ⟨hd, hd0, hd1, hd2, -⟩ := rimOther_apply ((t, e) : RimLabel τ)
      simp only [sideSlack, hd, hd0, hd1, hd2, hk, Option.elim]
    · rw [if_pos he1]
      by_cases h : IsNearSide k (e 0)
      · rw [if_pos h] at hsq
        rw [if_neg (mt hn.1 (not_not.2 h))]
        linarith
      · rw [if_neg h] at hsq
        rw [if_pos (hn.2 h)]
        linarith
    · rw [if_neg (he1 ▸ e.injective.ne (by decide))]
      linarith [hy.1 (e 3)]
  push Not at hcol hslab
  refine .inl ⟨c, fun i => ?_⟩
  rcases i with e | a | a <;> simp only [prismForm]
  · cases e <;> simp
  · by_cases h1 : a = c
    · rw [if_pos h1]
      norm_num
    rw [if_neg h1]
    by_cases h2 : a = squareMate k c
    · rw [if_pos h2]
      exact hsq
    · rw [if_neg h2]
      linarith [hy.1 a]
  · by_cases h1 : a = c
    · rw [if_pos h1]
      norm_num
    rw [if_neg h1]
    by_cases h2 : a = squareMate k c
    · rw [if_pos h2]
      linarith
    · rw [if_neg h2]
      linarith [hslab a h1 h2]

/-- **Where a strip meets a central cell its margin is at least `ε`.** -/
theorem _root_.NormalSurfaces.IsSquareChoice.le_sideMargin_of_mem_centralCells
    (hc : IsSquareChoice x q) (hη : 0 < η)
    {ε' : ℝ} (hy : y ∈ sideRegion x q η ε' L) (hy' : y ∈ centralCells x η ε L.1 q) :
    ε ≤ sideMargin q L (y : Fin 4 → ℝ) := by
  rcases hk : q L.1 with _ | k
  · simp only [centralCells, hk, Option.elim] at hy'
    have h := hy' (.inr (.inr ⟨{L.2 0, L.2 2}, Finset.card_pair (L.2.injective.ne (by decide))⟩))
    simp only [coreForm, Finset.sum_pair (L.2.injective.ne (show (0 : Fin 4) ≠ 2 by decide))] at h
    simp only [sideMargin, hk, Option.elim]
    linarith
  simp only [centralCells, hk, Option.elim, mem_iUnion] at hy'
  obtain ⟨c, hy'⟩ := hy'
  obtain ⟨t, e⟩ := L
  dsimp only at hk hy'
  have hedge : ∀ b, b ≠ c → b ≠ squareMate k c → ε ≤ (y : Fin 4 → ℝ) b := fun b h h' => by
    have := hy' (.inr (.inr b))
    simp only [prismForm, h, h', if_false] at this
    linarith
  have hmate := hy' (.inr (.inr (squareMate k c)))
  simp only [prismForm, squareMate_ne, if_false, if_true] at hmate
  simp only [sideMargin, hk, Option.elim]
  by_cases h2 : e 2 = squareMate k (e 0)
  · rw [if_pos h2]
    rcases (by decide : ∀ (k : Fin 3) (c : Fin 4) (e : Perm (Fin 4)), e 2 = squareMate k (e 0) →
        (e 0 = c ∧ e 2 = squareMate k c) ∨ (e 2 = c ∧ e 0 = squareMate k c) ∨
          (e 0 ≠ c ∧ e 0 ≠ squareMate k c)) k c e h2 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · rw [a, b]
      linarith
    · rw [a, b]
      linarith
    · linarith [hedge _ a b, coord_nonneg y (e 2)]
  · rw [if_neg h2]
    by_cases hb : e 2 ≠ c ∧ e 2 ≠ squareMate k c
    · exact hedge _ hb.1 hb.2
    rw [not_and_or, not_not, not_not] at hb
    have hn : (IsNearSide k c ↔ IsNearSide k (e 2)) := by
      rcases hb with h | h <;> rw [h]
      exact (isNearSide_squareMate k c).symm
    have hsq := hy' (.inr (.inl (squareMate k c)))
    simp only [prismForm, squareMate_ne, if_false, if_true] at hsq
    have hQ : (1 : ℝ) ≤ squares x t k := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (hc.ne_zero hk)
    have slab : ∀ M : RimLabel τ, M.1 = t → M.2 2 = e 2 → y ∈ sideRegion x q η ε' M →
        M.2 1 = squareMate k (M.2 0) → False := by
      intro M hM hM2 hMy hM1
      have hs := hMy.2.1
      rw [sideSlack_of_square (hM.symm ▸ hk) hM1, hM, hM2] at hs
      by_cases h : IsNearSide k c
      · rw [if_pos h] at hsq
        rw [if_pos (hn.1 h)] at hs
        linarith
      · rw [if_neg h] at hsq
        rw [if_neg (mt hn.2 h)] at hs
        linarith
    rcases (by decide : ∀ (k : Fin 3) (e : Perm (Fin 4)), e 2 ≠ squareMate k (e 0) →
        e 1 = squareMate k (e 0) ∨ e 3 = squareMate k (e 0)) k e h2 with h | h
    · exact (slab (t, e) rfl rfl hy h).elim
    · exact (slab (rimOther (t, e)) rfl (rimOther_apply (t, e)).2.2.2.1
        (by rwa [sideRegion_rimOther]) (by simp [rimOther, swap_apply_of_ne_of_ne, h])).elim

end IsFlatCoordinates

end NormalSurfaces
