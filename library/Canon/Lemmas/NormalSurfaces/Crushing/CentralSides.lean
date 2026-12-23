/-
The sides of the central cells against the slabs and the strips.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.OuterCells

/-!
# The sides of the central cells

A point of a central cell is on the edge of a slab exactly when the form of one of the sides at the
corners vanishes there, and its margin to a strip is `ε` exactly when the form of one of the sides
along the edges vanishes.  So the horizontal part and the strips of the central region are read in
the forms of the cells.

## Main results

* `NormalSurfaces.IsFlatCoordinates.mk_mem_outerBoundary_iff_of_core`,
  `NormalSurfaces.IsFlatCoordinates.mk_mem_outerBoundary_iff_of_prism`: the horizontal sides.
* `NormalSurfaces.exists_sideMargin_eq_iff_of_core`,
  `NormalSurfaces.exists_sideMargin_eq_iff_of_prism`: the strips.

This file contains lemmas and auxiliary definitions only.
-/

open Set Equiv NormalSurface TetrahedralGluing

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {x : τ × Fin 10 → ℕ} {q : τ → Option (Fin 3)}
  {η ε : ℝ} {t : τ} {k : Fin 3} {c : Fin 4} {y : stdSimplex ℝ (Fin 4)}

/-- One reading decides whether a point is on the edge of a slab. -/
theorem IsFlatCoordinates.mk_mem_flatSlab_abs_iff (hx : IsFlatCoordinates g x)
    (hη' : η < 1 / 2) :
    toSpace g t y ∈ flatSlab g x {r | |r| = η} ↔ y ∈ flatBand x t {r | |r| = η} := by
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨t, y, h, rfl⟩⟩
  obtain ⟨S, hS⟩ := hx.exists_flatBand (R := {r | |r| = η})
    (fun r hr => show |-r| = η by rwa [abs_neg])
    fun r hr => (show |r| = η from hr).trans_lt hη'
  simp only [flatSlab, mem_iUnion, mem_image] at h
  obtain ⟨u, y', hb, he⟩ := h
  have h' : toSpace g u y' ∈ S := (hS u).superset hb
  rw [show toSpace g u y' = toSpace g t y from he] at h'
  exact (hS t).subset h'

/-- **A core is on the edge of a slab where the form of a side at a corner vanishes.** -/
theorem IsFlatCoordinates.mem_flatBand_abs_iff_of_core (hx : IsFlatCoordinates g x)
    (hc : IsSquareChoice x q) (hη : 0 < η) (htri : ∀ a, 1 ≤ triangles x t a) (hq : q t = none)
    (hy : y ∈ centralCore x η ε t) :
    y ∈ flatBand x t {r | |r| = η} ↔
      ∃ a, coreForm x η ε t (.inr (.inl a)) (y : Fin 4 → ℝ) = 0 := by
  have hC : y ∈ centralCells x η ε t q := by
    simp only [centralCells, hq, Option.elim]
    exact hy
  rw [(hx.isCentralPoint_of_mem_centralCells hc hC).mem_flatBand_abs_iff hη htri]
  constructor
  · rintro (⟨a, ha⟩ | ⟨l, hl, -⟩)
    · exact ⟨a, by simp only [coreForm]; linarith⟩
    · rw [hc.eq_some hx hl] at hq
      simp at hq
  · rintro ⟨a, ha⟩
    simp only [coreForm] at ha
    exact .inl ⟨a, by linarith⟩

/-- **A prism is on the edge of a slab where the form of a side at a corner vanishes.** -/
theorem IsFlatCoordinates.mem_flatBand_abs_iff_of_prism (hx : IsFlatCoordinates g x)
    (hc : IsSquareChoice x q) (hη : 0 < η) (htri : ∀ a, 1 ≤ triangles x t a) (hq : q t = some k)
    (hy : y ∈ centralPrism x η ε t k c) :
    y ∈ flatBand x t {r | |r| = η} ↔
      ∃ b, prismForm x η ε t k c (.inr (.inl b)) (y : Fin 4 → ℝ) = 0 := by
  have hC : y ∈ centralCells x η ε t q := by
    simp only [centralCells, hq, Option.elim, mem_iUnion]
    exact ⟨c, hy⟩
  rw [(hx.isCentralPoint_of_mem_centralCells hc hC).mem_flatBand_abs_iff hη htri]
  have hs := hy (.inr (.inl (squareMate k c)))
  simp only [prismForm, squareMate_ne, if_true, if_false] at hs
  have hQ : (1 : ℝ) ≤ squares x t k := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (hc.ne_zero hq)
  constructor
  · rintro (⟨a, ha⟩ | ⟨l, hl, hl'⟩)
    · have hac : a ≠ c ∧ a ≠ squareMate k c := by
        rw [← not_or]
        intro h
        have hn : IsNearSide k a ↔ IsNearSide k c := by
          rcases h with rfl | rfl
          exacts [Iff.rfl, isNearSide_squareMate k c]
        by_cases hnc : IsNearSide k c
        · rw [if_pos hnc] at hs
          linarith [hx.squareLevel_le (t := t) (hn.2 hnc) y]
        · rw [if_neg hnc] at hs
          linarith [hx.le_squareLevel (t := t) (mt hn.1 hnc) y]
      exact ⟨a, by simp only [prismForm, hac.1, hac.2, if_false]; linarith⟩
    · obtain rfl : k = l := Option.some.inj (hq.symm.trans (hc.eq_some hx hl))
      refine ⟨squareMate k c, ?_⟩
      simp only [prismForm, squareMate_ne, if_true, if_false]
      by_cases hnc : IsNearSide k c
      · rw [if_pos hnc] at hs ⊢
        rcases hl' with h | h <;> linarith
      · rw [if_neg hnc] at hs ⊢
        rcases hl' with h | h <;> linarith
  · rintro ⟨b, hb⟩
    simp only [prismForm] at hb
    by_cases h1 : b = c
    · rw [if_pos h1] at hb
      exact absurd hb one_ne_zero
    rw [if_neg h1] at hb
    by_cases h2 : b = squareMate k c
    · rw [if_pos h2] at hb
      refine .inr ⟨k, hc.ne_zero hq, ?_⟩
      by_cases hnc : IsNearSide k c
      · rw [if_pos hnc] at hb
        exact .inr (by linarith)
      · rw [if_neg hnc] at hb
        exact .inl (by linarith)
    · rw [if_neg h2] at hb
      exact .inl ⟨b, by linarith⟩

/-- The strips of margin `ε` at a core are its sides along the edges. -/
theorem exists_sideMargin_eq_iff_of_core (hq : q t = none) (hy : y ∈ centralCore x η ε t) :
    (∃ L : RimLabel τ, L.1 = t ∧ y ∈ sideRegion x q η ε L ∧
      sideMargin q L (y : Fin 4 → ℝ) = ε) ↔
      ∃ P, coreForm x η ε t (.inr (.inr P)) (y : Fin 4 → ℝ) = 0 := by
  constructor
  · rintro ⟨⟨t', e⟩, ht, -, he⟩
    obtain rfl : t' = t := ht
    have h02 := e.injective.ne (show (0 : Fin 4) ≠ 2 by decide)
    refine ⟨⟨{e 0, e 2}, Finset.card_pair h02⟩, ?_⟩
    simp only [sideMargin, hq, Option.elim] at he
    simp only [coreForm, Finset.sum_pair h02]
    linarith
  · rintro ⟨⟨P, hP⟩, hform⟩
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 hP
    simp only [coreForm, Finset.sum_pair huv] at hform
    obtain ⟨e, rfl, rfl⟩ := (by decide : ∀ u v : Fin 4, u ≠ v →
      ∃ e : Perm (Fin 4), e 0 = u ∧ e 2 = v) u v huv
    have hcor : ∀ a, η ≤ cornerLevel x t a y - triangles x t a := fun a => by
      have h := hy (.inr (.inl a))
      simp only [coreForm] at h
      linarith
    refine ⟨(t, e), rfl, ⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [sideMargin, hq, Option.elim]
      linarith
    · simp only [sideSlack, hq, Option.elim]
      exact hcor _
    · obtain ⟨hd, -, -, -, -⟩ := rimOther_apply ((t, e) : RimLabel τ)
      simp only [sideSlack, hd, hq, Option.elim]
      exact hcor _
    · simp only [sideMargin, hq, Option.elim]
      linarith

/-- The strips of margin `ε` at a prism are its sides along the edges. -/
theorem exists_sideMargin_eq_iff_of_prism (hη : 0 < η) (hε : 0 < ε) (hQ : squares x t k ≠ 0)
    (hq : q t = some k) (hy : y ∈ centralPrism x η ε t k c) :
    (∃ L : RimLabel τ, L.1 = t ∧ y ∈ sideRegion x q η ε L ∧
      sideMargin q L (y : Fin 4 → ℝ) = ε) ↔
      ∃ b, prismForm x η ε t k c (.inr (.inr b)) (y : Fin 4 → ℝ) = 0 := by
  have hQ' : (1 : ℝ) ≤ squares x t k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hQ
  have hedge : ∀ b, b ≠ c → b ≠ squareMate k c → ε ≤ (y : Fin 4 → ℝ) b := fun b h h' => by
    have := hy (.inr (.inr b))
    simp only [prismForm, h, h', if_false] at this
    linarith
  have hcor : ∀ b, b ≠ c → b ≠ squareMate k c →
      η ≤ cornerLevel x t b y - triangles x t b := fun b h h' => by
    have := hy (.inr (.inl b))
    simp only [prismForm, h, h', if_false] at this
    linarith
  have hsq := hy (.inr (.inl (squareMate k c)))
  simp only [prismForm, squareMate_ne, if_false, if_true] at hsq
  constructor
  · rintro ⟨⟨t', e⟩, ht, hL, he⟩
    obtain rfl : t' = t := ht
    simp only [sideMargin, hq, Option.elim] at he
    by_cases h2 : e 2 = squareMate k (e 0)
    · rw [if_pos h2] at he
      refine ⟨squareMate k c, ?_⟩
      simp only [prismForm, squareMate_ne, if_false, if_true]
      rcases (by decide : ∀ (k : Fin 3) (c : Fin 4) (e : Perm (Fin 4)),
          e 2 = squareMate k (e 0) → (e 0 = c ∧ e 2 = squareMate k c) ∨
            (e 2 = c ∧ e 0 = squareMate k c) ∨ (e 0 ≠ c ∧ e 0 ≠ squareMate k c ∧
              e 2 ≠ c ∧ e 2 ≠ squareMate k c)) k c e h2 with
        ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b, a', b'⟩
      · rw [← b, ← a]
        linarith
      · rw [← b, ← a]
        linarith
      · linarith [hedge _ a b, hedge _ a' b']
    · rw [if_neg h2] at he
      by_cases hb : e 2 ≠ c ∧ e 2 ≠ squareMate k c
      · refine ⟨e 2, ?_⟩
        simp only [prismForm, hb.1, hb.2, if_false]
        linarith
      rw [not_and_or, not_not, not_not] at hb
      have hn : IsNearSide k c ↔ IsNearSide k (e 2) := by
        rcases hb with h | h <;> rw [h]
        exact (isNearSide_squareMate k c).symm
      have slab : ∀ M : RimLabel τ, M.1 = t' → M.2 2 = e 2 → y ∈ sideRegion x q η ε M →
          M.2 1 = squareMate k (M.2 0) → False := by
        intro M hM hM2 hMy hM1
        have hs := hMy.2.1
        rw [sideSlack_of_square (hM.symm ▸ hq) hM1, hM, hM2] at hs
        by_cases h : IsNearSide k c
        · rw [if_pos h] at hsq
          rw [if_pos (hn.1 h)] at hs
          linarith
        · rw [if_neg h] at hsq
          rw [if_neg (mt hn.2 h)] at hs
          linarith
      rcases (by decide : ∀ (k : Fin 3) (e : Perm (Fin 4)), e 2 ≠ squareMate k (e 0) →
          e 1 = squareMate k (e 0) ∨ e 3 = squareMate k (e 0)) k e h2 with h | h
      · exact (slab (t', e) rfl rfl hL h).elim
      · exact (slab (rimOther (t', e)) rfl (rimOther_apply (t', e)).2.2.2.1
          (by rwa [sideRegion_rimOther])
          (by simp [rimOther, swap_apply_of_ne_of_ne, h])).elim
  · rintro ⟨b, hb⟩
    simp only [prismForm] at hb
    by_cases h1 : b = c
    · rw [if_pos h1] at hb
      exact absurd hb one_ne_zero
    rw [if_neg h1] at hb
    by_cases h2 : b = squareMate k c
    · rw [if_pos h2] at hb
      obtain ⟨e, rfl, he2, h10, h30⟩ := (by decide : ∀ (k : Fin 3) (c : Fin 4),
        ∃ e : Perm (Fin 4), e 0 = c ∧ e 2 = squareMate k c ∧ e 1 ≠ squareMate k c ∧
          e 3 ≠ squareMate k c) k c
      have hm : sideMargin q ((t, e) : RimLabel τ) (y : Fin 4 → ℝ) = ε := by
        simp only [sideMargin, hq, Option.elim, if_pos he2]
        rw [he2]
        linarith
      refine ⟨(t, e), rfl, ⟨hm.le, ?_, ?_⟩, hm⟩
      all_goals
        obtain ⟨hd, hd0, hd1, hd2, -⟩ := rimOther_apply ((t, e) : RimLabel τ)
        simp only [sideSlack, hd, hd0, hd1, hd2, hq, Option.elim]
      · rw [if_neg h10]
        exact hcor _ (e.injective.ne (by decide)) h10
      · rw [if_neg h30]
        exact hcor _ (e.injective.ne (by decide)) h30
    · rw [if_neg h2] at hb
      obtain ⟨e, rfl, he1, rfl, h30, hn⟩ := (by decide : ∀ (k : Fin 3) (c b : Fin 4), b ≠ c →
        b ≠ squareMate k c → ∃ e : Perm (Fin 4), e 0 = c ∧ e 1 = squareMate k c ∧ e 2 = b ∧
          e 3 ≠ squareMate k c ∧ (IsNearSide k b ↔ ¬IsNearSide k c)) k c b h1 h2
      have hm : sideMargin q ((t, e) : RimLabel τ) (y : Fin 4 → ℝ) = ε := by
        simp only [sideMargin, hq, Option.elim, if_neg h2]
        linarith
      refine ⟨(t, e), rfl, ⟨hm.le, ?_, ?_⟩, hm⟩
      all_goals
        obtain ⟨hd, hd0, hd1, hd2, -⟩ := rimOther_apply ((t, e) : RimLabel τ)
        simp only [sideSlack, hd, hd0, hd1, hd2, hq, Option.elim]
      · rw [if_pos he1]
        by_cases h : IsNearSide k (e 0)
        · rw [if_pos h] at hsq
          rw [if_neg (mt hn.1 (not_not.2 h))]
          linarith
        · rw [if_neg h] at hsq
          rw [if_pos (hn.2 h)]
          linarith
      · rw [if_neg h30]
        exact hcor _ (e.injective.ne (by decide)) h30

section Links

variable (hx : IsFlatCoordinates g x) (hc : IsSquareChoice (withLinks x) q) (hη : 0 < η)
  (hη' : η < 1 / 2)

include hx hc hη hη'

/-- A central cell is in the outer set, and on its boundary exactly where it is on the edge of a
slab. -/
theorem IsFlatCoordinates.mk_mem_outerBoundary_iff_of_central
    (hy : y ∈ centralCells (withLinks x) η ε t q) :
    toSpace g t y ∈ outerBoundary g x η ↔ y ∈ flatBand (withLinks x) t {r | |r| = η} := by
  rw [← hx.addLinks.mk_mem_flatSlab_abs_iff (t := t) (y := y) hη']
  exact and_iff_right (hx.centralRegion_subset_outerSet hc hη hη'
    (mem_iUnion.2 ⟨t, y, hy, rfl⟩))

/-- **The horizontal sides of a core.** -/
theorem IsFlatCoordinates.mk_mem_outerBoundary_iff_of_core (hq : q t = none)
    (hy : y ∈ centralCore (withLinks x) η ε t) :
    toSpace g t y ∈ outerBoundary g x η ↔
      ∃ a, coreForm (withLinks x) η ε t (.inr (.inl a)) (y : Fin 4 → ℝ) = 0 := by
  rw [hx.mk_mem_outerBoundary_iff_of_central (ε := ε) hc hη hη' (by
    simp only [centralCells, hq, Option.elim]
    exact hy)]
  exact hx.addLinks.mem_flatBand_abs_iff_of_core hc hη (one_le_triangles_withLinks t) hq hy

/-- **The horizontal sides of a prism.** -/
theorem IsFlatCoordinates.mk_mem_outerBoundary_iff_of_prism (hq : q t = some k)
    (hy : y ∈ centralPrism (withLinks x) η ε t k c) :
    toSpace g t y ∈ outerBoundary g x η ↔
      ∃ b, prismForm (withLinks x) η ε t k c (.inr (.inl b)) (y : Fin 4 → ℝ) = 0 := by
  rw [hx.mk_mem_outerBoundary_iff_of_central (ε := ε) hc hη hη' (by
    simp only [centralCells, hq, Option.elim, mem_iUnion]
    exact ⟨c, hy⟩)]
  exact hx.addLinks.mem_flatBand_abs_iff_of_prism hc hη (one_le_triangles_withLinks t) hq hy

end Links

end NormalSurfaces
