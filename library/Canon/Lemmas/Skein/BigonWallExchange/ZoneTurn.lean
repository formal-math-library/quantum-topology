/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.Turn
import Canon.Lemmas.Skein.BigonWallExchange.Transversal
import Canon.Lemmas.Skein.BigonWallExchange.Ends
import Canon.Lemmas.Skein.BigonWallArc.Legs
import Canon.Lemmas.Skein.BigonRules.CollarAgree

/-!
# The collar of the second germ of an exchange in normal form, in the zone of the picture

For a pair of germs in the normal form of an exchange at a wall of the strip
(`Skein.Bigon.IsWallExchangeForm`), the framed set in the box of the collar of a small width of
the second germ is, in the zone of the picture of the box (`Skein.Bigon.exchangeBoxZone`),
exactly the turn between its feet, with vectors towards the viewer.

The end zones of the arcs of the collar are legs over the ends of the second germ, which are
ends of the first germ: at the other wall they lie on the other side of the levels, and at the
wall of the picture off the zone, by the gap.  The middle zones and the closed components are
the squeeze of the cores of the second germ, which are in the zone of the strip only along the
turn, where the transversals are vertical and run through upwards.

## Main statements

* `Skein.Bigon.IsWallExchangeForm.mem_turn_of_mem_exchangeBoxZone`: in the zone of the picture
  of the box the collar of the second germ has only points of the turn, with vectors towards the
  viewer.
* `Skein.Bigon.IsWallExchangeForm.exists_mem_germFraming_turnPt`: the turn between its feet
  lies in the collar of the second germ.
-/

open scoped Manifold ContDiff Topology
open Set Skein.KRel

noncomputable section

namespace Skein.Bigon

variable {r : Bool} {n₁ m₁ n₃ m₃ : ℕ} {c₁ : Fin n₁ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a₁ : Fin m₁ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {c₃ : Fin n₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a₃ : Fin m₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {ju jl : Fin m₁} {eu el : Bool}
  {e₀ e₁ : ℝ × ℝ} {ξ m ε : ℝ}

/-! ### The levels of the turn -/

/-- The levels of the turn of a pair of germs in normal form: between the parameters `-1` and
`1` the turn runs from its feet towards the wall, inside the strip, in the zone of the straight
legs. -/
theorem IsWallExchangeForm.level_mem
    (h : IsWallExchangeForm r c₁ a₁ c₃ a₃ ju jl eu el e₀ e₁ ξ m ε) {τ : ℝ}
    (hτ : τ ∈ Icc (-1 : ℝ) 1) :
    ξ + m * τ ^ 2 ∈ Icc (0 : ℝ) 1 ∧
      cond r (5 / 6 < ξ + m * τ ^ 2) (ξ + m * τ ^ 2 < 1 / 6) := by
  have hτ2 : τ ^ 2 ≤ 1 := by nlinarith [hτ.1, hτ.2]
  have hτ0 : 0 ≤ τ ^ 2 := sq_nonneg τ
  have hl := h.level
  cases r
  · simp only [cond_false] at hl ⊢
    obtain ⟨h1, h2, h3⟩ := hl
    refine ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith⟩
  · simp only [cond_true] at hl ⊢
    obtain ⟨h1, h2, h3⟩ := hl
    refine ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith⟩

/-- A point of the turn of the strip of a pair of germs in normal form which is not farther from
the wall than the feet of the turn has its parameter between `-1` and `1`. -/
theorem IsWallExchangeForm.mem_Icc_of_stripTurnPt
    (h : IsWallExchangeForm r c₁ a₁ c₃ a₃ ju jl eu el e₀ e₁ ξ m ε) {τ : ℝ}
    (hτ : cond r (ξ + m ≤ ((stripTurnPt e₀ e₁ ξ m τ).1.1 : ℝ))
      (((stripTurnPt e₀ e₁ ξ m τ).1.1 : ℝ) ≤ ξ + m)) : τ ∈ Icc (-1 : ℝ) 1 := by
  have hx : ((stripTurnPt e₀ e₁ ξ m τ).1.1 : ℝ) = max 0 (min 1 (ξ + m * τ ^ 2)) := by
    simp [stripTurnPt, segPt, stripPt, coe_projIcc]
  rw [hx] at hτ
  have hτ0 : 0 ≤ τ ^ 2 := sq_nonneg τ
  have hl := h.level
  have key : τ ^ 2 ≤ 1 := by
    cases r
    · simp only [cond_false] at hl hτ
      obtain ⟨h1, h2, h3⟩ := hl
      have h4 : min 1 (ξ + m * τ ^ 2) ≤ ξ + m := (le_max_right _ _).trans hτ
      have h5 : ξ + m * τ ^ 2 ≤ ξ + m := by
        rcases min_le_iff.1 h4 with h6 | h6
        · linarith
        · exact h6
      nlinarith
    · simp only [cond_true] at hl hτ
      obtain ⟨h1, h2, h3⟩ := hl
      have h4 : ξ + m ≤ min 1 (ξ + m * τ ^ 2) := by
        rcases le_max_iff.1 hτ with h6 | h6
        · linarith
        · exact h6
      have h5 : ξ + m ≤ ξ + m * τ ^ 2 := h4.trans (min_le_right _ _)
      nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- A point of the thickened strip which the squeeze of the collar sends into the zone of the
picture of the box lies in the zone of the picture of the strip. -/
private theorem mem_exchangeZone_of_boxMap_collarPt_mem {p : (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hp : boxMap (collarPt p) ∈ exchangeBoxZone r e₀ e₁ ((ξ + 1) / 3) (m / 3)) :
    p ∈ exchangeZone r e₀ e₁ ξ m := by
  obtain ⟨hlev, hmem⟩ := hp
  have hpx : (p.1.1 : ℝ) ∈ Icc (0 : ℝ) 1 := p.1.1.2
  have hbox : (boxMap (collarPt p)).2.2 = ((p.1.1 : ℝ) + 1) / 3 := coords_collarPt_fst p
  rw [hbox] at hlev
  refine ⟨?_, ?_⟩
  · cases r
    · simp only [cond_false] at hlev ⊢
      linarith
    · simp only [cond_true] at hlev ⊢
      linarith
  · have key : ∀ e : ℝ × ℝ, boxMap (collarPt p) = legPt e (((p.1.1 : ℝ) + 1) / 3) →
        p = segPt e p.1.1 := by
      intro e he
      rw [← boxMap_collarPt_segPt e hpx] at he
      exact collarPt_injective (eq_collarPt_of_boxMap_eq he)
    rcases hmem with ⟨e, he, hpe⟩ | ⟨τ, hτ⟩
    · rw [hbox] at hpe
      rcases List.mem_pair.1 he with rfl | rfl
      · exact Or.inl (key _ hpe)
      · exact Or.inr (Or.inl (key _ hpe))
    · have hl : (ξ + 1) / 3 + m / 3 * τ ^ 2 = ((p.1.1 : ℝ) + 1) / 3 := by
        rw [← hbox, ← hτ]
        rfl
      have hl' : ξ + m * τ ^ 2 = (p.1.1 : ℝ) := by linarith
      refine Or.inr (Or.inr ⟨τ, ?_⟩)
      have h1 := boxMap_collarPt_stripTurnPt e₀ e₁ (ξ := ξ) (m := m) (τ := τ)
        (by rw [hl']; exact hpx)
      rw [hτ] at h1
      exact collarPt_injective (eq_collarPt_of_boxMap_eq h1.symm).symm

/-! ### The cores of the second germ in the zone -/

/-- **The cores of the second germ in the zone of the picture.**  For a pair of germs in normal
form, a transversal of the second germ whose point on the core is sent by the squeeze of the
collar into the zone of the picture of the box is, on `[-1/2, 1/2]`, a vertical transversal
through a point of the turn of the strip, at a parameter between `-1` and `1`, run through
upwards. -/
theorem IsWallExchangeForm.exists_turnCore_of_boxMap_collarPt_mem
    (h : IsWallExchangeForm r c₁ a₁ c₃ a₃ ju jl eu el e₀ e₁ ξ m ε)
    {g : ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} (hg : IsTransversal c₃ a₃ g)
    (hz : boxMap (collarPt (g 0)) ∈ exchangeBoxZone r e₀ e₁ ((ξ + 1) / 3) (m / 3)) :
    ∃ τ ∈ Icc (-1 : ℝ) 1, ∃ f : ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ,
      f 0 = stripTurnPt e₀ e₁ ξ m τ ∧ (∀ t, (f t).1 = (f 0).1) ∧
      0 < deriv (fun t => (f t).2) 0 ∧ ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), g t = f t := by
  have hzone := mem_exchangeZone_of_boxMap_collarPt_mem hz
  obtain ⟨τ, hτ⟩ := h.core₃ g hg hzone
  have hτI : τ ∈ Icc (-1 : ℝ) 1 := h.mem_Icc_of_stripTurnPt (by rw [hτ]; exact hzone.1)
  obtain ⟨f, hf, hf0, hfv, hfup⟩ := h.turnCore τ hτI
  exact ⟨τ, hτI, f, hf0, hfv, hfup,
    IsTangleGerm.isTransversal_eqOn h.germ₃ hg hf (hτ.symm.trans hf0.symm)⟩

/-- A band whose transversal at the parameter `t` is the squeeze of a transversal of the second
germ of a pair in normal form: if its point of the parameter `t` lies, in the box, in the zone
of the picture, this point is a point of the turn of the box, at a parameter between `-1` and
`1`, and the framing vector points towards the viewer. -/
theorem IsWallExchangeForm.turnPt_of_forall_eq_collarPt
    (h : IsWallExchangeForm r c₁ a₁ c₃ a₃ ju jl eu el e₀ e₁ ξ m ε)
    {g : ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} (hg : IsTransversal c₃ a₃ g)
    {B : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {t : ℝ} (hB : ∀ u, B (t, u) = collarPt (g u))
    (hz : boxMap (B (t, 0)) ∈ exchangeBoxZone r e₀ e₁ ((ξ + 1) / 3) (m / 3)) :
    (∃ τ ∈ Icc (-1 : ℝ) 1, boxMap (B (t, 0)) = turnPt e₀ e₁ ((ξ + 1) / 3) (m / 3) τ) ∧
      ∃ l : ℝ, 0 < l ∧ boxFrame B t = l • ((0, -1, 0) : ℝ × ℝ × ℝ) := by
  rw [hB 0] at hz
  obtain ⟨τ, hτI, f, hf0, hfv, hfup, hgf⟩ := h.exists_turnCore_of_boxMap_collarPt_mem hg hz
  have h00 : (0 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ), B (t, u) = (fun p : ℝ × ℝ => collarPt (f p.2)) (0, u) := by
    filter_upwards [Icc_mem_nhds (by norm_num : (-(1 / 2) : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1 / 2)] with u hu
    rw [hB u, hgf u hu]
  have hpair := boxMap_boxFrame_congr (b := B) (b' := fun p : ℝ × ℝ => collarPt (f p.2))
    (t := t) (t' := 0) hev
  obtain ⟨l, hl, hfr⟩ := boxFrame_collarPt_of_vertical hfv hfup
  refine ⟨⟨τ, hτI, ?_⟩, l, hl, ?_⟩
  · rw [hB 0, hgf 0 h00, hf0]
    exact boxMap_collarPt_stripTurnPt e₀ e₁ (h.level_mem hτI).1
  · rw [← hfr]
    exact congrArg Prod.snd hpair

/-- The ends of the second germ of a pair in normal form are ends of the first germ: the same
points of the walls. -/
theorem IsWallExchangeForm.exists_end_eq
    (h : IsWallExchangeForm r c₁ a₁ c₃ a₃ ju jl eu el e₀ e₁ ξ m ε) (j : Fin m₃) (b : Bool) :
    ∃ (j₁ : Fin m₁) (b₁ : Bool),
      (∀ τ ∈ Icc (0 : ℝ) ε, ∀ s : ℝ, a₃ j (endAt b τ, s) = a₁ j₁ (endAt b₁ τ, s)) ∧
      a₃ j (endParam b, 0) = a₁ j₁ (endParam b₁, 0) ∧
      (((a₁ j₁ (endParam b₁, 0)).1.1 : ℝ) = 0 ∨ ((a₁ j₁ (endParam b₁, 0)).1.1 : ℝ) = 1) := by
  obtain ⟨j₁, b₁, h₁⟩ := h.ends₃ j b
  refine ⟨j₁, b₁, h₁, ?_, ?_⟩
  · have h0 := h₁ 0 ⟨le_rfl, h.pos.le⟩ 0
    cases b <;> cases b₁ <;> simpa [endAt, endParam] using h0
  · exact (mem_boundary_thickStrip_iff _).1
      ((h.germ₁.mem_boundary_iff j₁ (endParam b₁) (endParam_mem_Icc b₁) 0).2 (endParam_mem b₁))

/-- **The end zones of the collar of the second germ.**  For a pair of germs in normal form and
a small width, the collar of an arc of the second germ does not meet, up to the distance `1/4`
from its ends, the zone of the picture of the box. -/
theorem IsWallExchangeForm.collarArc_notMem_exchangeBoxZone
    (h : IsWallExchangeForm r c₁ a₁ c₃ a₃ ju jl eu el e₀ e₁ ξ m ε) {δ : ℝ} (hδ : 0 < δ)
    (hδε : δ ≤ ε) (hδ' : δ ≤ 1 / 8) (j : Fin m₃) (b : Bool) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) (1 / 4)) :
    boxMap (collarArc δ 1 (a₃ j) (endAt b τ, 0)) ∉
      exchangeBoxZone r e₀ e₁ ((ξ + 1) / 3) (m / 3) := by
  have hδI : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ.le, by linarith⟩
  obtain ⟨j₁, b₁, h₁, hend, hwall⟩ := h.exists_end_eq j b
  have hcol : collarArc δ 1 (a₃ j) (endAt b τ, 0) = collarArc δ 1 (a₁ j₁) (endAt b₁ τ, 0) :=
    collarArc_one_cond_eq (a := a₃ j) (a' := a₁ j₁) hδI hδε (e := b) (e' := b₁) h₁ hτ 0
  have hκ : collarParam δ 1 τ ≤ 1 / 8 :=
    (collarParam_le_of_le hδI (by norm_num) hτ.1 hτ.2).trans hδ'
  obtain ⟨hpt, -⟩ := h.straight.boxMap_collarArc h.germ₁.end_upward hδI (j₁, b₁)
    ⟨hτ.1, by linarith [hτ.2]⟩ hκ
  have hpt' : boxMap (collarArc δ 1 (a₁ j₁) (endAt b₁ τ, 0)) = legPt (endPt a₃ (j, b))
      ((((a₁ j₁ (endParam b₁, 0)).1.1 : ℝ) + (1 - 2 * ((a₁ j₁ (endParam b₁, 0)).1.1 : ℝ)) *
        (4 * collarParam δ 1 τ / 3 - collarShift τ) + 1) / 3) := by
    have he : endPt a₃ (j, b) = endPt a₁ (j₁, b₁) := by simp only [endPt, hend]
    rw [he]
    cases b₁ <;> exact hpt
  have hsh := collarShift_mem hτ.1
  intro hmem
  rw [hcol, hpt'] at hmem
  obtain ⟨hlev, hleg⟩ := hmem
  rw [legPt_snd_snd] at hlev
  have hl := h.level
  by_cases hx : ((a₁ j₁ (endParam b₁, 0)).1.1 : ℝ) = wallX r
  · have hno := h.legPt_notMem_exchangeBoxZone (j := j) (b := b) (by rw [hend]; exact hx)
      ((ξ + 1) / 3) (m / 3)
      ((((a₁ j₁ (endParam b₁, 0)).1.1 : ℝ) + (1 - 2 * ((a₁ j₁ (endParam b₁, 0)).1.1 : ℝ)) *
        (4 * collarParam δ 1 τ / 3 - collarShift τ) + 1) / 3)
    exact hleg.elim hno.1 hno.2
  · have hκ0 : 0 ≤ collarParam δ 1 τ := (collarParam_mem hδI 1 ⟨hτ.1, by linarith [hτ.2]⟩).1
    cases r
    · have h1 : ((a₁ j₁ (endParam b₁, 0)).1.1 : ℝ) = 1 := by
        rcases hwall with h0 | h1
        · exact absurd h0 hx
        · exact h1
      simp only [cond_false] at hl hlev
      rw [h1] at hlev
      linarith [hl.2.1, hsh.1, hsh.2]
    · have h0 : ((a₁ j₁ (endParam b₁, 0)).1.1 : ℝ) = 0 := by
        rcases hwall with h0 | h1
        · exact h0
        · exact absurd h1 hx
      simp only [cond_true] at hl hlev
      rw [h0] at hlev
      linarith [hl.2.1, hsh.1, hsh.2]

/-! ### The collar of the second germ in the zone of the picture -/

/-- **The collar of the second germ in the zone of the picture: only the turn.**  For a pair of
germs in normal form and a small width `δ`, a framed point in the box of the collar of the
second germ which lies in the zone of the picture is a point of the turn between the two legs,
and its vector points towards the viewer. -/
theorem IsWallExchangeForm.mem_turn_of_mem_exchangeBoxZone
    (h : IsWallExchangeForm r c₁ a₁ c₃ a₃ ju jl eu el e₀ e₁ ξ m ε) {δ : ℝ} (hδ : 0 < δ)
    (hδε : δ ≤ ε) (hδ' : δ ≤ 1 / 8) {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hq : q ∈ germFraming (fun i => collarClosed 1 (c₃ i)) (fun j => collarArc δ 1 (a₃ j)))
    (hz : q.1 ∈ exchangeBoxZone r e₀ e₁ ((ξ + 1) / 3) (m / 3)) :
    q.1 ∈ turn e₀ e₁ ((ξ + 1) / 3) (m / 3) ∧
      ∃ l : ℝ, 0 < l ∧ q.2 = l • ((0, -1, 0) : ℝ × ℝ × ℝ) := by
  have hδI : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ.le, by linarith⟩
  have key : ∀ {g : ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}, IsTransversal c₃ a₃ g →
      ∀ {B : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {t : ℝ}, (∀ u, B (t, u) = collarPt (g u)) →
      boxMap (B (t, 0)) ∈ exchangeBoxZone r e₀ e₁ ((ξ + 1) / 3) (m / 3) →
      boxMap (B (t, 0)) ∈ turn e₀ e₁ ((ξ + 1) / 3) (m / 3) ∧
        ∃ l : ℝ, 0 < l ∧ boxFrame B t = l • ((0, -1, 0) : ℝ × ℝ × ℝ) := by
    intro g hg B t hB hzB
    obtain ⟨⟨τ, -, hτ⟩, hfr⟩ := h.turnPt_of_forall_eq_collarPt hg hB hzB
    exact ⟨⟨τ, hτ.symm⟩, hfr⟩
  rcases hq with ⟨j, t, ht, rfl⟩ | ⟨i, t, rfl⟩
  · rcases le_total t (1 / 4) with h14 | h14
    · exact absurd hz (h.collarArc_notMem_exchangeBoxZone hδ hδε hδ' j false ⟨ht.1, h14⟩)
    · rcases le_total (3 / 4) t with h34 | h34
      · have hno := h.collarArc_notMem_exchangeBoxZone hδ hδε hδ' j true (τ := 1 - t)
          ⟨by linarith [ht.2], by linarith⟩
        rw [show endAt true (1 - t) = t from sub_sub_cancel 1 t] at hno
        exact absurd hz hno
      · exact key (isTransversal_elim c₃ a₃ (Sum.inr j) (s := collarParam δ 1 t)
          (collarParam_mem hδI 1 ht)) (B := collarArc δ 1 (a₃ j))
          (fun u => collarArc_one_of_mem δ (a₃ j) ⟨h14, h34⟩ u) hz
  · exact key (isTransversal_elim c₃ a₃ (Sum.inl i) (s := t) (mem_univ _))
      (B := collarClosed 1 (c₃ i)) (fun u => collarClosed_one (c₃ i) (t, u)) hz

/-- **The collar of the second germ in the zone of the picture: the whole turn.**  For a pair of
germs in normal form and a small width `δ`, every point of the turn of the box between the two
legs, at a parameter between `-1` and `1`, is a point in the box of the collar of the second
germ. -/
theorem IsWallExchangeForm.exists_mem_germFraming_turnPt
    (h : IsWallExchangeForm r c₁ a₁ c₃ a₃ ju jl eu el e₀ e₁ ξ m ε) {δ : ℝ} (hδ : 0 < δ)
    (hδε : δ ≤ ε) (hδ' : δ ≤ 1 / 8) {τ : ℝ} (hτ : τ ∈ Icc (-1 : ℝ) 1) :
    ∃ ν, (turnPt e₀ e₁ ((ξ + 1) / 3) (m / 3) τ, ν) ∈
      germFraming (fun i => collarClosed 1 (c₃ i)) (fun j => collarArc δ 1 (a₃ j)) := by
  have hδI : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ.le, by linarith⟩
  have hκδ : collarParam δ 1 (1 / 4) ≤ δ :=
    collarParam_le_of_le hδI (by norm_num) (by norm_num) le_rfl
  obtain ⟨f, hf, hf0, -, -⟩ := h.turnCore τ hτ
  have hlev := h.level_mem hτ
  have hmem := mem_germFraming_collar_of_isTransversal (c' := c₃) (a' := a₃) (δ := δ)
    ⟨hδ, by linarith⟩ hf ?_
  · rw [hf0, boxMap_collarPt_stripTurnPt e₀ e₁ hlev.1] at hmem
    exact ⟨_, hmem⟩
  · intro j' s' hs' hlt heq
    obtain ⟨b, σ, hσ0, hσ, rfl⟩ : ∃ (b : Bool) (σ : ℝ), 0 ≤ σ ∧
        σ < collarParam δ 1 (1 / 4) ∧ s' = endAt b σ := by
      rcases hlt with hlt | hlt
      · exact ⟨false, s', hs'.1, hlt, rfl⟩
      · exact ⟨true, 1 - s', by linarith [hs'.2], by linarith, (sub_sub_cancel 1 s').symm⟩
    obtain ⟨j₁, b₁, h₁, hend, hwall⟩ := h.exists_end_eq j' b
    have hP : a₁ j₁ (endAt b₁ σ, 0) = stripTurnPt e₀ e₁ ξ m τ :=
      ((h₁ σ ⟨hσ0, by linarith⟩ 0).symm.trans heq).trans hf0
    have hstr : ((a₁ j₁ (endAt b₁ σ, 0)).1.1 : ℝ) = ((a₁ j₁ (endParam b₁, 0)).1.1 : ℝ) +
          (1 - 2 * ((a₁ j₁ (endParam b₁, 0)).1.1 : ℝ)) * (4 * σ / 3) ∧
        (a₁ j₁ (endAt b₁ σ, 0)).1.2 = (a₁ j₁ (endParam b₁, 0)).1.2 ∧
        (a₁ j₁ (endAt b₁ σ, 0)).2 = (a₁ j₁ (endParam b₁, 0)).2 := by
      have := h.straight.apply_revParam j₁ b₁ (t := σ) ⟨hσ0, by linarith⟩ 0
      cases b₁ <;> exact this
    have hPx : ((a₁ j₁ (endAt b₁ σ, 0)).1.1 : ℝ) = ξ + m * τ ^ 2 := by
      rw [hP]
      simp [stripTurnPt, segPt, stripPt, projIcc_of_mem zero_le_one hlev.1]
    have hPh : (a₁ j₁ (endAt b₁ σ, 0)).2 =
        e₀.2 + Real.smoothTransition ((τ + 1) / 2) * (e₁.2 - e₀.2) := by
      rw [hP]
      simp [stripTurnPt, segPt, stripPt]
    have hs0 := Real.smoothTransition.nonneg ((τ + 1) / 2)
    have hs1 := Real.smoothTransition.le_one ((τ + 1) / 2)
    have h01 := h.height_lt
    have hl := hlev.2
    by_cases hx : ((a₁ j₁ (endParam b₁, 0)).1.1 : ℝ) = wallX r
    · have hgap := h.gap j' b (by rw [hend]; exact hx)
      rw [hend, ← hstr.2.2, hPh] at hgap
      rcases hgap with ⟨hg, -⟩ | ⟨hg, -⟩
      · nlinarith
      · nlinarith
    · cases r
      · have h1 : ((a₁ j₁ (endParam b₁, 0)).1.1 : ℝ) = 1 := by
          rcases hwall with h0 | h1
          · exact absurd h0 hx
          · exact h1
        simp only [cond_false] at hl
        rw [hstr.1, h1] at hPx
        linarith
      · have h0 : ((a₁ j₁ (endParam b₁, 0)).1.1 : ℝ) = 0 := by
          rcases hwall with h0 | h1
          · exact h0
          · exact absurd h1 hx
        simp only [cond_true] at hl
        rw [hstr.1, h0] at hPx
        linarith

end Skein.Bigon
