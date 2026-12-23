/-
The turns about spots beside the ends of a piece of winding zero.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.CutTimes
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.TurnSpots

/-!
# Turns beside a piece of winding zero

On a side along which a passage of the other strip returns, let each of the two levels have a
passage that goes on otherwise than by a turn to a spot. Then the piece of winding zero does not
go on by a turn either, and a turn from a gap passes no end of it: the turn is to the spot on the
side of the threshold on which it starts.

## Main definitions

* `Manifold3.SeifertIsotopy.gapPlace`: the place in a gap, the same on every line of spots.
* `Manifold3.SeifertIsotopy.LevelFrame.HasSideReturn`
* `Manifold3.SeifertIsotopy.LevelFrame.HasFreeLevel`

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.IsCutPair.exists_pairEnd`
* `Manifold3.SeifertIsotopy.LevelFrame.IsCutPair.not_isTurn`
* `Manifold3.SeifertIsotopy.LevelFrame.IsCutPair.turn_rule`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy

open Blowup

/-- The place of a height in its gap on a line of spots. -/
def gapPlace (y : ℝ) : ℝ :=
  (liftPoint ⟨0, y⟩).2 - ⌊y⌋

/-- A height in a gap is over one place on all lines of spots. -/
theorem gapPlace_eq {z : ℂ} {m : ℤ} (hm : z.re = m / 2) (hz : IsGap z.im) :
    (liftPoint z).2 - ⌊z.im⌋ = gapPlace z.im := by
  have hns : z ∉ spots := fun ⟨_, n, _, hn⟩ => by simp [IsGap, hn] at hz
  rw [gapPlace]
  congr 1
  refine eq_of_collapse_eq (x := z.re) ?_ (liftPoint_notMem hns)
  rw [collapse_liftPoint, hm, show ((m : ℤ) : ℝ) / 2 = 0 + (m : ℝ) / 2 from (zero_add _).symm,
    collapse_add_half, collapse_liftPoint ⟨0, z.im⟩]

theorem gapPlace_mem {y : ℝ} (hy : IsGap y) : gapPlace y ∈ Ioo (3 / 4 : ℝ) (5 / 4) :=
  liftPoint_sub_mem (z := ⟨0, y⟩) (m := 0) (by simp) hy

theorem gapPlace_add_intCast {y : ℝ} (hy : IsGap y) (n : ℤ) :
    gapPlace (y + n) = gapPlace y := by
  have hns : (⟨0, y⟩ : ℂ) ∉ spots := fun ⟨_, l, _, hl⟩ => by simp [IsGap, show y = l from hl] at hy
  rw [gapPlace, gapPlace, show (⟨0, y + n⟩ : ℂ) = ⟨0, y⟩ + n * Complex.I from
    Complex.ext (by simp) (by simp), liftPoint_add_intCast hns, Int.floor_add_intCast]
  push_cast
  ring

/-- In one gap the places are in the order of the heights. -/
theorem lt_of_gapPlace_lt {y y' : ℝ} (hf : ⌊y⌋ = ⌊y'⌋) (h : gapPlace y < gapPlace y') :
    y < y' := by
  by_contra hle
  rcases (not_lt.1 hle).eq_or_lt with rfl | hlt
  · exact lt_irrefl _ h
  · have := liftPoint_lt (z := ⟨0, y'⟩) (z' := ⟨0, y⟩) rfl hlt
    simp only [gapPlace, hf] at h
    linarith

theorem eq_of_gapPlace_eq {y y' : ℝ} (hf : ⌊y⌋ = ⌊y'⌋) (h : gapPlace y = gapPlace y') :
    y = y' := by
  simp only [gapPlace, hf, sub_left_inj] at h
  rcases lt_trichotomy y y' with g | g | g
  · exact absurd h (liftPoint_lt (z := ⟨0, y⟩) (z' := ⟨0, y'⟩) rfl g).ne
  · exact g
  · exact absurd h (liftPoint_lt (z := ⟨0, y'⟩) (z' := ⟨0, y⟩) rfl g).ne'

/-- The right edge of the strip before `k` is the left one of `k`, and its left edge a period
before the right one. -/
theorem edgeX_before (k : ℤ) (r : Bool) :
    edgeX k (!r) = edgeX (k - 1) r + ((if r then 0 else 1 : ℤ) : ℝ) := by
  cases r <;> simp [edgeX_eq]; ring

namespace LevelFrame

variable {M : Type*} [TopologicalSpace M] [T2Space M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  {F : LevelFrame L A A' D D' α β} {γ : C(ℝ, L)} {k d : ℤ} {σ : Bool}

/-- A passage that returns to the side it left, from gap to gap. -/
def HasSideReturn (F : LevelFrame L A A' D D' α β) (γ : C(ℝ, L)) (k : ℤ) (σ : Bool) : Prop :=
  ∃ u w c a b, F.IsPassage γ k u w c ∧ IsGap a ∧ IsGap b ∧ a < b ∧
    (c u = ⟨edgeX k σ, a⟩ ∧ c w = ⟨edgeX k σ, b⟩ ∨ c u = ⟨edgeX k σ, b⟩ ∧ c w = ⟨edgeX k σ, a⟩)

/-- A passage of the level `l` of the strip `k` that does not go on by a turn on the side `σ` of
the strip before it. -/
def HasFreeLevel (F : LevelFrame L A A' D D' α β) (γ : C(ℝ, L)) (k : ℤ) (σ : Bool) (l : ℤ) :
    Prop :=
  ∃ y z, (y, z) ∈ F.crossingEnds γ k ∧ IsGap y ∧ IsGap z ∧ ⌊z⌋ = ⌊y⌋ + l ∧
    ∀ N, ¬F.IsTurn γ (k - 1) σ (bif σ then y else z) N

omit [T2Space M] in
/-- The translates of a turn. -/
theorem IsTurn.add_intCast {y : ℝ} {N : ℤ} (h : F.IsTurn γ k σ y N) (n : ℤ) :
    F.IsTurn γ k σ (y + n) (N + n) := by
  obtain ⟨hy, u, w, c, hc, hends⟩ := h
  refine ⟨(isGap_add_intCast n).2 hy, u, w, _, hc.add_height n, hends.imp ?_ ?_⟩ <;>
    exact fun g => ⟨by rw [g.1]; exact Complex.ext (by simp) (by simp),
      by rw [g.2]; exact Complex.ext (by simp) (by simp)⟩

omit [T2Space M] in
/-- A point of the side before `k` is one of the edge of `k` a period on. -/
theorem chart_before (r : Bool) {y : ℝ} (hy : IsGap y) :
    F.chart ⟨edgeX (k - 1) r, y⟩ = F.chart ⟨edgeX k (!r), y⟩ :=
  (F.chart_eq_iff _ (notMem_spots_of_isGap hy) _ (notMem_spots_of_isGap hy)).2
    ⟨if r then 0 else 1, 0, by
      refine Complex.ext ?_ (by cases r <;> simp)
      cases r
      · simpa using edgeX_before k false
      · simpa using edgeX_before k true⟩

omit [T2Space M] in
/-- Two points of one side with one image differ by a period. -/
theorem exists_eq_add_of_chart {r : Bool} {y y' : ℝ} (hy : IsGap y) (hy' : IsGap y')
    (h : F.chart ⟨edgeX k r, y⟩ = F.chart ⟨edgeX k r, y'⟩) : ∃ n : ℤ, y' = y + n := by
  obtain ⟨m, n, hmn⟩ := (F.chart_eq_iff _ (notMem_spots_of_isGap hy) _
    (notMem_spots_of_isGap hy')).1 h
  exact ⟨n, by simpa using congrArg Complex.im hmn⟩

/-- A point at an end of a passage of the strip `k` starts one through the strip before. -/
theorem exists_passage_before (hT : F.IsTautCircle γ) {n : ℕ} {ν : ℕ → ℝ}
    (hν : F.IsCutTimes γ n ν) {r : Bool} {y : ℝ} (hy : IsGap y) {τ : ℝ}
    (hτ : F.chart ⟨edgeX k (!r), y⟩ = γ τ) :
    ∃ u w c z, F.IsPassage γ (k - 1) u w c ∧
      (c u = ⟨edgeX (k - 1) r, y⟩ ∧ c w = z ∨ c u = z ∧ c w = ⟨edgeX (k - 1) r, y⟩) := by
  obtain ⟨u, w, c, hc, he | he⟩ := hν.exists_passage_at hT
    (z := ⟨edgeX (k - 1) r, y⟩) (k := k - 1) (by cases r; exacts [.inl rfl, .inr rfl])
    (notMem_spots_of_isGap hy) ((chart_before r hy).trans hτ)
  exacts [⟨u, w, c, _, hc, .inl ⟨he, rfl⟩⟩, ⟨u, w, c, _, hc, .inr ⟨rfl, he⟩⟩]

namespace IsCutPair

variable {h₀ h₁ hs a t b : ℝ} (hP : F.IsCutPair γ k d h₀ h₁ hs a t b)
include hP

/-- **An end of the piece on each edge**, at the threshold there. -/
theorem exists_pairEnd (r : Bool) : ∃ τ y, (τ = a ∨ τ = b) ∧ IsGap y ∧
    gapPlace y = (if r then h₁ else h₀) ∧ F.chart ⟨edgeX k r, y⟩ = γ τ := by
  obtain ⟨u, w, ψ, ψ', m, ⟨c, e, he, hends⟩, huw, hm⟩ : ∃ u w ψ ψ' : ℝ, ∃ m : ℤ,
      F.HasArcAcross γ k u w ψ ψ' ∧ (u = a ∧ w = t ∨ u = t ∧ w = b) ∧
        (if r then ψ' else ψ) = (if r then h₁ else h₀) + m := by
    rcases hP.arcs with ⟨g, g'⟩ | ⟨g, g'⟩ <;> cases r
    exacts [⟨_, _, _, _, 0, g, .inl ⟨rfl, rfl⟩, by simp⟩,
      ⟨_, _, _, _, d - 1, g', .inr ⟨rfl, rfl⟩, by simp⟩,
      ⟨_, _, _, _, 0, g, .inr ⟨rfl, rfl⟩, by simp⟩,
      ⟨_, _, _, _, d - 1, g', .inl ⟨rfl, rfl⟩, by simp⟩]
  obtain ⟨τ, hτuw, hτe⟩ : ∃ τ, (τ = u ∨ τ = w) ∧
      e τ = (edgeX k r, (if r then h₁ else h₀) + m) := by
    rw [← hm]
    cases r <;> rcases hends with ⟨g, g'⟩ | ⟨g, g'⟩
    exacts [⟨u, .inl rfl, g⟩, ⟨w, .inr rfl, g'⟩, ⟨w, .inr rfl, g'⟩, ⟨u, .inl rfl, g⟩]
  have hτI : τ ∈ Icc u w := by
    rcases hτuw with rfl | rfl
    exacts [left_mem_Icc.2 he.lt.le, right_mem_Icc.2 he.lt.le]
  have hh : (if r then h₁ else h₀) ∈ Ioo (3 / 4 : ℝ) (5 / 4) := by
    cases r
    exacts [hP.left_mem, hP.right_mem]
  obtain ⟨hns, hre, hfl, hlift⟩ := he.end_of_gap hτI hτe (n := m) (by simpa using hh)
  have hg : IsGap (c τ).im := isGap_of_notMem_spots (hre.trans (edgeX_eq k r)) hns
  have hz : c τ = ⟨edgeX k r, (c τ).im⟩ := Complex.ext hre rfl
  have hab : τ = a ∨ τ = b := by
    have hne : τ ≠ t := fun g => (F.chart_mem hns).2 <| by
      rw [← he.toIsPassage.eq_chart_end hτuw hns, g]
      exact hP.mem_disc
    rcases huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hτuw with g | g
    exacts [.inl g, absurd g hne, absurd g hne, .inr g]
  refine ⟨τ, (c τ).im, hab, hg, ?_, ?_⟩
  · rw [← gapPlace_eq (hre.trans (edgeX_eq k r)) hg, hlift, hfl]
    ring
  · rw [← hz, he.toIsPassage.eq_chart_end hτuw hns]

variable (hT : F.IsTautCircle γ) {n : ℕ} {ν : ℕ → ℝ} (hν : F.IsCutTimes γ n ν)
  (hret : F.HasSideReturn γ (k - 1) σ)
  (hfree : ∀ high : Bool, F.HasFreeLevel γ k σ (if high then d else d - 1))
include hT hν hret hfree

/-- A free passage of each level in a given gap, on either side of the threshold. -/
private theorem exists_beside (f : ℤ) (above : Bool) :
    ∃ x, IsGap x ∧ ⌊x⌋ = f ∧ (∀ N, ¬F.IsTurn γ (k - 1) σ x N) ∧
      (if above then (if σ then h₀ else h₁) < gapPlace x
        else gapPlace x < if σ then h₀ else h₁) ∧
      ∃ u' w' c' z, F.IsPassage γ (k - 1) u' w' c' ∧
        (c' u' = ⟨edgeX (k - 1) σ, x⟩ ∧ c' w' = z ∨ c' u' = z ∧ c' w' = ⟨edgeX (k - 1) σ, x⟩) := by
  obtain ⟨y, z, hyz, hy, hz, hl, hfr⟩ := hfree (bif σ then above else !above)
  have hφ : ∀ r : Bool, ∀ x : ℝ, IsGap x →
      (liftPoint ⟨edgeX k r, x⟩).2 - ⌊x⌋ = gapPlace x := fun r x hx =>
    gapPlace_eq (z := ⟨edgeX k r, x⟩) (edgeX_eq k r) hx
  have hlt := hP.lt_of_level hT hyz hy hz hl
  simp only [hφ false y hy, hφ true z hz] at hlt
  set x₀ : ℝ := bif σ then y else z
  have hx₀ : IsGap x₀ := by cases σ <;> simpa [x₀]
  have hx : IsGap (x₀ + ((f - ⌊x₀⌋ : ℤ) : ℝ)) := (isGap_add_intCast _).2 hx₀
  refine ⟨x₀ + ((f - ⌊x₀⌋ : ℤ) : ℝ), hx, by rw [Int.floor_add_intCast]; ring, fun N h => ?_,
    ?_, ?_⟩
  · have := h.add_intCast (-(f - ⌊x₀⌋))
    rw [Int.cast_neg, add_neg_cancel_right] at this
    exact hfr _ this
  · rw [gapPlace_add_intCast hx₀]
    cases σ <;> cases above <;> simp [x₀] at hlt ⊢
    exacts [hlt.2, hlt.2, hlt.1, hlt.1]
  · obtain ⟨u, w, c, hc, hends⟩ := hyz
    obtain ⟨τ, hτ, hcτ⟩ : ∃ τ, (τ = u ∨ τ = w) ∧ c τ = ⟨edgeX k (!σ), x₀⟩ := by
      cases σ <;> rcases hends with ⟨g, g'⟩ | ⟨g, g'⟩
      exacts [⟨w, .inr rfl, g'⟩, ⟨u, .inl rfl, g⟩, ⟨u, .inl rfl, g⟩, ⟨w, .inr rfl, g'⟩]
    refine exists_passage_before hT hν hx (τ := τ) ?_
    have hns := notMem_spots_of_isGap (z := ⟨edgeX k (!σ), x₀⟩) hx₀
    rw [← (F.chart_eq_iff _ hns _ (notMem_spots_of_isGap hx)).2
      ⟨0, f - ⌊x₀⌋, Complex.ext (by simp) (by simp)⟩, ← hcτ,
      hc.eq_chart_end hτ (hcτ ▸ hns)]

/-- **The piece does not go on by a turn.** -/
theorem not_isTurn {y : ℝ} (hh : gapPlace y = if σ then h₀ else h₁) (N : ℤ) :
    ¬F.IsTurn γ (k - 1) σ y N := fun ht => by
  obtain ⟨u, w, c, p, q, hc, hp, hq, hpq, hends⟩ := hret
  have hadj : ⌊y⌋ = N ∨ ⌊y⌋ + 1 = N := by
    obtain ⟨-, u', w', c', h', he⟩ := ht
    exact (hT.exists_turn_of_spot hc hends hp hq hpq h' (z := ⟨edgeX (k - 1) σ, y⟩) he.symm).2.2
  have hret' : F.HasSideReturn γ (k - 1) σ := ⟨u, w, c, p, q, hc, hp, hq, hpq, hends⟩
  obtain ⟨y₀, g₀, f₀, n₀, l₀, p₀⟩ := hP.exists_beside hT hν hret' hfree ⌊y⌋ false
  obtain ⟨y₁, g₁, f₁, n₁, l₁, p₁⟩ := hP.exists_beside hT hν hret' hfree ⌊y⌋ true
  simp only [if_true, Bool.false_eq_true, if_false, ← hh] at l₀ l₁
  exact hT.not_isTurn_of_between g₀ g₁ f₀ f₁ (lt_of_gapPlace_lt f₀ l₀)
    (lt_of_gapPlace_lt f₁.symm l₁)
    (fun x hx => by rcases hx with rfl | rfl; exacts [p₀, p₁])
    (fun x hx => by rcases hx with rfl | rfl; exacts [n₀ N, n₁ N]) hadj ht

/-- **A turn goes to the spot on its side of the threshold.** -/
theorem turn_rule {y : ℝ} {N : ℤ} (ht : F.IsTurn γ (k - 1) σ y N) :
    ⌊y⌋ + (if (if σ then h₀ else h₁) < gapPlace y then 1 else 0) = N := by
  obtain ⟨u, w, c, p, q, hc, hp, hq, hpq, hends⟩ := id hret
  have hy := ht.1
  have hadj : ⌊y⌋ = N ∨ ⌊y⌋ + 1 = N := by
    obtain ⟨-, u', w', c', h', he⟩ := id ht
    exact (hT.exists_turn_of_spot hc hends hp hq hpq h' (z := ⟨edgeX (k - 1) σ, y⟩) he.symm).2.2
  obtain ⟨τ, yP, -, hyP, hhP, hcP⟩ := hP.exists_pairEnd (!σ)
  rw [show (if (!σ) then h₁ else h₀) = if σ then h₀ else h₁ by cases σ <;> rfl] at hhP
  set yP' : ℝ := yP + ((⌊y⌋ - ⌊yP⌋ : ℤ) : ℝ)
  have hg : IsGap yP' := (isGap_add_intCast _).2 hyP
  have hfl : ⌊yP'⌋ = ⌊y⌋ := by rw [Int.floor_add_intCast]; ring
  have hh : gapPlace yP' = if σ then h₀ else h₁ := (gapPlace_add_intCast hyP _).trans hhP
  have hno := hP.not_isTurn hT hν hret hfree hh
  have hne : gapPlace y ≠ gapPlace yP' := fun g => hno N (eq_of_gapPlace_eq hfl.symm g ▸ ht)
  have hcP' : F.chart ⟨edgeX k (!σ), yP'⟩ = γ τ := by
    rw [← hcP]
    exact ((F.chart_eq_iff _ (notMem_spots_of_isGap hyP) _ (notMem_spots_of_isGap hg)).2
      ⟨0, ⌊y⌋ - ⌊yP⌋, Complex.ext (by simp) (by simp [yP'])⟩).symm
  obtain ⟨u', w', c', z, h', he'⟩ := exists_passage_before hT hν hg hcP'
  rw [← hh]
  rcases hadj with g | g <;> by_cases hlt : gapPlace yP' < gapPlace y
  · -- the turn goes down past the end
    refine absurd (hT.isTurn_of_mem ht hg hfl (.inl g) (.inl ⟨?_, lt_of_gapPlace_lt hfl hlt⟩) h'
      he') (hno N)
    rw [← g, ← hfl]
    exact hg
  · simp [hlt, g]
  · simp [hlt, g]
  · refine absurd (hT.isTurn_of_mem ht hg hfl (.inr g)
      (.inr ⟨lt_of_gapPlace_lt hfl.symm (lt_of_le_of_ne (not_lt.1 hlt) hne), ?_⟩) h' he') (hno N)
    rw [← g, ← hfl]
    push_cast
    exact Int.lt_floor_add_one yP'

end IsCutPair

end LevelFrame

end Manifold3.SeifertIsotopy

end
