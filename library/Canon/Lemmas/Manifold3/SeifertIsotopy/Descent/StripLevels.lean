/-
The levels of disjoint chords across a periodic strip.
-/
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The levels of chords across a strip

Record a chord across a periodic strip by the heights of its ends, an integer for a spot and a
number between two integers for a point of a side. Disjoint chords keep their order, so with
their translates the chords between sides have two adjacent levels at most. If two levels occur
then no chord joins two spots, and a chord at a spot reaches one gap of the other side. Where two
strips share a side, the levels of the chords at a point of it are ordered alike, so of the pairs
of two higher and two lower levels one kind does not occur, and a chord from the side to a spot
between two points with one level on the other side has that level there.

## Main definitions

* `Manifold3.SeifertIsotopy.IsStripRel`: the ends of disjoint chords across a periodic strip.
* `Manifold3.SeifertIsotopy.HasLevel`: some chord between the sides has a given level.

## Main results

* `Manifold3.SeifertIsotopy.IsStripRel.level_sub_le_one`
* `Manifold3.SeifertIsotopy.IsStripRel.cases_of_levels`
* `Manifold3.SeifertIsotopy.IsStripRel.false_of_high_high_of_low_low`
* `Manifold3.SeifertIsotopy.IsStripRel.between_of_spot`
* `Manifold3.SeifertIsotopy.IsStripRel.level_before_spot`
* `Manifold3.SeifertIsotopy.IsStripRel.level_after_spot`

This file contains lemmas and auxiliary definitions only.
-/

namespace Manifold3.SeifertIsotopy

/-- A height between two integers. -/
def IsGap (x : ℝ) : Prop :=
  (⌊x⌋ : ℝ) < x

/-- The ends of disjoint chords across a periodic strip: they keep their order and meet at
integral heights only. -/
structure IsStripRel (S : Set (ℝ × ℝ)) : Prop where
  /-- The translates are among them. -/
  add_mem : ∀ p ∈ S, ∀ n : ℤ, (p.1 + n, p.2 + n) ∈ S
  /-- The order is kept. -/
  snd_le : ∀ p ∈ S, ∀ q ∈ S, p.1 < q.1 → p.2 ≤ q.2
  /-- Chords meet on the left at spots only. -/
  snd_eq : ∀ p ∈ S, ∀ q ∈ S, IsGap p.1 → p.1 = q.1 → p.2 = q.2
  /-- Chords meet on the right at spots only. -/
  fst_eq : ∀ p ∈ S, ∀ q ∈ S, IsGap p.2 → p.2 = q.2 → p.1 = q.1

/-- A chord of `S` joins a gap to the one `e` higher. -/
def HasLevel (S : Set (ℝ × ℝ)) (e : ℤ) : Prop :=
  ∃ p ∈ S, IsGap p.1 ∧ IsGap p.2 ∧ ⌊p.2⌋ = ⌊p.1⌋ + e

theorem isGap_add_intCast {x : ℝ} (n : ℤ) : IsGap (x + n) ↔ IsGap x := by
  simp [IsGap]

theorem isGap_of_floor_eq {x y : ℝ} (hx : IsGap x) (hxy : x ≤ y) (h : y < ⌊x⌋ + 1) :
    IsGap y ∧ ⌊y⌋ = ⌊x⌋ := by
  have e : ⌊y⌋ = ⌊x⌋ := Int.floor_eq_iff.2 ⟨hx.le.trans hxy, h⟩
  exact ⟨show (⌊y⌋ : ℝ) < y by rw [e]; exact hx.trans_le hxy, e⟩

theorem eq_floor_of_not_isGap {x : ℝ} (h : ¬IsGap x) : x = ⌊x⌋ :=
  le_antisymm (not_lt.1 h) (Int.floor_le x)

namespace IsStripRel

variable {S T : Set (ℝ × ℝ)}

theorem fst_le (h : IsStripRel S) {p q : ℝ × ℝ} (hp : p ∈ S) (hq : q ∈ S) (hlt : p.2 < q.2) :
    p.1 ≤ q.1 :=
  le_of_not_gt fun hgt => (h.snd_le q hq p hp hgt).not_gt hlt

theorem exists_level_at (h : IsStripRel S) {e : ℤ} (he : HasLevel S e) (n : ℤ) :
    ∃ p ∈ S, IsGap p.1 ∧ IsGap p.2 ∧ ⌊p.1⌋ = n ∧ ⌊p.2⌋ = n + e := by
  obtain ⟨p, hp, h1, h2, hl⟩ := he
  refine ⟨_, h.add_mem p hp (n - ⌊p.1⌋), (isGap_add_intCast _).2 h1, (isGap_add_intCast _).2 h2,
    ?_, ?_⟩ <;> simp only [Int.floor_add_intCast] <;> omega

/-- **Two levels differ by one at most.** -/
theorem level_sub_le_one (h : IsStripRel S) {e f : ℤ} (he : HasLevel S e) (hf : HasLevel S f) :
    e - f ≤ 1 := by
  by_contra hlt
  obtain ⟨p, hp, -, -, h1, h2⟩ := h.exists_level_at he 0
  obtain ⟨q, hq, -, -, h1', h2'⟩ := h.exists_level_at hf 1
  have hlt' : p.1 < q.1 := Int.floor_mono.reflect_lt (show ⌊p.1⌋ < ⌊q.1⌋ by omega)
  have := Int.floor_le_floor (h.snd_le p hp q hq hlt')
  omega

/-- **A strip with two levels**: chords between sides have these levels, one from a spot ends in
the gap at the lower level, one to a spot starts in the gap a higher level below it, and none
joins two spots. -/
theorem cases_of_levels (h : IsStripRel S) {e : ℤ} (he : HasLevel S e) (he' : HasLevel S (e + 1))
    {p : ℝ × ℝ} (hp : p ∈ S) :
    (IsGap p.1 ∧ IsGap p.2 ∧ (⌊p.2⌋ = ⌊p.1⌋ + e ∨ ⌊p.2⌋ = ⌊p.1⌋ + e + 1)) ∨
      (¬IsGap p.1 ∧ IsGap p.2 ∧ ⌊p.2⌋ = ⌊p.1⌋ + e) ∨
        (IsGap p.1 ∧ ¬IsGap p.2 ∧ ⌊p.2⌋ = ⌊p.1⌋ + e + 1) := by
  by_cases h1 : IsGap p.1
  · by_cases h2 : IsGap p.2
    · refine .inl ⟨h1, h2, ?_⟩
      have hl : HasLevel S (⌊p.2⌋ - ⌊p.1⌋) := ⟨p, hp, h1, h2, by omega⟩
      have := h.level_sub_le_one hl he
      have := h.level_sub_le_one he' hl
      omega
    · refine .inr (.inr ⟨h1, h2, ?_⟩)
      obtain ⟨u, hu, -, hu2, hu1, hu2'⟩ := h.exists_level_at he (⌊p.1⌋ + 1)
      obtain ⟨v, hv, -, hv2, hv1, hv2'⟩ := h.exists_level_at he' (⌊p.1⌋ - 1)
      have a1 := h.snd_le p hp u hu (Int.floor_mono.reflect_lt (by omega))
      have a2 := h.snd_le v hv p hp (Int.floor_mono.reflect_lt (by omega))
      have e2 := eq_floor_of_not_isGap h2
      have b1 := Int.floor_le_floor a1
      have b2 : ⌊v.2⌋ < ⌊p.2⌋ := by exact_mod_cast (hv2.trans_le a2).trans_eq e2
      omega
  · have e1 := eq_floor_of_not_isGap h1
    obtain ⟨u, hu, hu1g, hu2, hu1, hu2'⟩ := h.exists_level_at he ⌊p.1⌋
    obtain ⟨v, hv, -, hv2, hv1, hv2'⟩ := h.exists_level_at he' (⌊p.1⌋ - 1)
    have a1 := h.snd_le p hp u hu (lt_of_le_of_lt e1.le (hu1 ▸ hu1g))
    have a2 := h.snd_le v hv p hp (Int.floor_mono.reflect_lt (by omega))
    have hfl : ⌊v.2⌋ = ⌊p.1⌋ + e := by omega
    obtain ⟨hg, hgf⟩ := isGap_of_floor_eq hv2 a2
      (a1.trans_lt (by rw [hfl, ← hu2']; exact Int.lt_floor_add_one _))
    exact .inr (.inl ⟨h1, hg, hgf.trans hfl⟩)

/-- **A chord from a spot** rises by one of the levels or by one less. -/
theorem level_from_spot (h : IsStripRel S) {d : ℤ} (hd : HasLevel S d) {p : ℝ × ℝ} (hp : p ∈ S)
    (hg : ¬IsGap p.1) : ⌊p.2⌋ = ⌊p.1⌋ + d ∨ ⌊p.2⌋ = ⌊p.1⌋ + (d - 1) := by
  have e1 := eq_floor_of_not_isGap hg
  obtain ⟨u, hu, hu1g, -, hu1, hu2⟩ := h.exists_level_at hd ⌊p.1⌋
  obtain ⟨v, hv, -, -, hv1, hv2⟩ := h.exists_level_at hd (⌊p.1⌋ - 1)
  have a1 := Int.floor_le_floor (h.snd_le p hp u hu (e1.trans_lt (hu1 ▸ hu1g)))
  have a2 := Int.floor_le_floor (h.snd_le v hv p hp (Int.floor_mono.reflect_lt (by omega)))
  omega

/-- **Levels at a common side are ordered alike**: two higher levels at one point and two lower
ones at another do not both occur. -/
theorem false_of_high_high_of_low_low (hS : IsStripRel S) (hT : IsStripRel T) {x y z x' y' z' : ℝ}
    (h₁ : (x, y) ∈ S) (h₂ : (y, z) ∈ T) (h₁' : (x', y') ∈ S) (h₂' : (y', z') ∈ T)
    (hy : IsGap y) (hx : ⌊y'⌋ - ⌊x'⌋ < ⌊y⌋ - ⌊x⌋) (hz : ⌊z'⌋ - ⌊y'⌋ < ⌊z⌋ - ⌊y⌋) : False := by
  set n := ⌊y⌋ - ⌊y'⌋ with hn
  rcases lt_trichotomy y (y' + n) with h | h | h
  · have := Int.floor_le_floor (hT.snd_le _ h₂ _ (hT.add_mem _ h₂' n) h)
    simp only [Int.floor_add_intCast] at this
    omega
  · have := hS.fst_eq _ h₁ _ (hS.add_mem _ h₁' n) hy h
    have := congrArg Int.floor this
    simp only [Int.floor_add_intCast] at this
    omega
  · have := Int.floor_le_floor (hS.fst_le (hS.add_mem _ h₁' n) h₁ h)
    simp only [Int.floor_add_intCast] at this
    omega

/-- **The place of a chord to a spot.** It starts between the translates, to its gap, of a chord at
the lower level and one at the higher. -/
theorem between_of_spot (hT : IsStripRel T) {f : ℤ} {y z : ℝ} (h : (y, z) ∈ T) (hz : ¬IsGap z)
    {p q : ℝ × ℝ} (hp : p ∈ T) (hq : q ∈ T) (hp1 : IsGap p.1) (hp2 : IsGap p.2) (hq1 : IsGap q.1)
    (hq2 : IsGap q.2) (hpf : ⌊p.2⌋ = ⌊p.1⌋ + f) (hqf : ⌊q.2⌋ = ⌊q.1⌋ + (f + 1)) :
    p.1 + (⌊y⌋ - ⌊p.1⌋ : ℤ) ≤ y ∧ y ≤ q.1 + (⌊y⌋ - ⌊q.1⌋ : ℤ) := by
  obtain ⟨-, -, hzf⟩ := (hT.cases_of_levels ⟨p, hp, hp1, hp2, hpf⟩ ⟨q, hq, hq1, hq2, hqf⟩
    h).resolve_left (fun g => hz g.2.1) |>.resolve_left fun g => hz g.2.1
  simp only at hzf
  refine ⟨hT.fst_le (hT.add_mem _ hp _) h
    (Int.floor_mono.reflect_lt (by simp only [Int.floor_add_intCast]; omega)),
    hT.fst_le h (hT.add_mem _ hq _) ?_⟩
  set n := ⌊y⌋ - ⌊q.1⌋
  have hz' : ⌊z⌋ = ⌊q.2 + n⌋ := by simp only [Int.floor_add_intCast]; omega
  show z < q.2 + n
  rw [eq_floor_of_not_isGap hz, hz']
  exact (isGap_add_intCast _).2 hq2

/-- **The level before a chord to a spot.** Let two points of a common side have the level `L` in
the left strip and go on with the levels `f` and `f + 1`. A point whose chord goes on to a spot
also has the level `L`. -/
theorem level_before_spot (hS : IsStripRel S) (hT : IsStripRel T) {L f : ℤ} {x y z : ℝ}
    (h₁ : (x, y) ∈ S) (h₂ : (y, z) ∈ T) (hy : IsGap y) (hz : ¬IsGap z)
    (hlow : ∃ x' y' z', (x', y') ∈ S ∧ (y', z') ∈ T ∧ IsGap x' ∧ IsGap y' ∧ IsGap z' ∧
      ⌊y'⌋ = ⌊x'⌋ + L ∧ ⌊z'⌋ = ⌊y'⌋ + f)
    (hhigh : ∃ x' y' z', (x', y') ∈ S ∧ (y', z') ∈ T ∧ IsGap x' ∧ IsGap y' ∧ IsGap z' ∧
      ⌊y'⌋ = ⌊x'⌋ + L ∧ ⌊z'⌋ = ⌊y'⌋ + (f + 1)) :
    IsGap x ∧ ⌊y⌋ = ⌊x⌋ + L := by
  obtain ⟨x₀, y₀, z₀, hx₀, hz₀, gx₀, gy₀, gz₀, hL₀, hf₀⟩ := hlow
  obtain ⟨x₁, y₁, z₁, hx₁, hz₁, gx₁, gy₁, gz₁, hL₁, hf₁⟩ := hhigh
  set n₀ := ⌊y⌋ - ⌊y₀⌋
  set n₁ := ⌊y⌋ - ⌊y₁⌋
  obtain ⟨lo, hi⟩ : (y₀ + n₀ : ℝ) ≤ y ∧ y ≤ (y₁ + n₁ : ℝ) :=
    hT.between_of_spot h₂ hz hz₀ hz₁ gy₀ gz₀ gy₁ gz₁ hf₀ hf₁
  have lo' : (x₀ + n₀ : ℝ) ≤ x := by
    rcases lo.lt_or_eq with h | h
    · exact hS.fst_le (hS.add_mem _ hx₀ n₀) h₁ h
    · exact (hS.fst_eq _ (hS.add_mem _ hx₀ n₀) _ h₁ ((isGap_add_intCast _).2 gy₀) h).le
  have hi' : x ≤ (x₁ + n₁ : ℝ) := by
    rcases hi.lt_or_eq with h | h
    · exact hS.fst_le h₁ (hS.add_mem _ hx₁ n₁) h
    · exact (hS.fst_eq _ h₁ _ (hS.add_mem _ hx₁ n₁) hy h).le
  have hfloor : ⌊x₁ + n₁⌋ = ⌊x₀ + n₀⌋ := by simp only [Int.floor_add_intCast]; omega
  obtain ⟨hg, hgf⟩ := isGap_of_floor_eq ((isGap_add_intCast _).2 gx₀) lo'
    (hi'.trans_lt (by rw [← hfloor]; exact Int.lt_floor_add_one _))
  refine ⟨hg, ?_⟩
  simp only [Int.floor_add_intCast] at hgf
  omega

/-- The mirror of the strip. -/
theorem swap (h : IsStripRel S) : IsStripRel (Prod.swap ⁻¹' S) where
  add_mem _ hp n := h.add_mem _ hp n
  snd_le _ hp _ hq hlt := h.fst_le hp hq hlt
  snd_eq _ hp _ hq := h.fst_eq _ hp _ hq
  fst_eq _ hp _ hq := h.snd_eq _ hp _ hq

/-- **A chord to a spot** rises by one of the levels or by one more. -/
theorem level_to_spot (h : IsStripRel S) {d : ℤ} (hd : HasLevel S d) {p : ℝ × ℝ} (hp : p ∈ S)
    (hg : ¬IsGap p.2) : ⌊p.2⌋ = ⌊p.1⌋ + d ∨ ⌊p.2⌋ = ⌊p.1⌋ + (d + 1) := by
  obtain ⟨u, hu, h1, h2, hl⟩ := hd
  rcases h.swap.level_from_spot (d := -d) ⟨u.swap, hu, h2, h1, by simp; omega⟩
    (show p.swap ∈ Prod.swap ⁻¹' S from hp) hg with g | g <;> simp at g <;> omega

/-- **The level after a chord from a spot**, the mirror of `level_before_spot`. -/
theorem level_after_spot (hS : IsStripRel S) (hT : IsStripRel T) {L f : ℤ} {x y z : ℝ}
    (h₁ : (x, y) ∈ S) (h₂ : (y, z) ∈ T) (hy : IsGap y) (hx : ¬IsGap x)
    (hlow : ∃ x' y' z', (x', y') ∈ S ∧ (y', z') ∈ T ∧ IsGap x' ∧ IsGap y' ∧ IsGap z' ∧
      ⌊y'⌋ = ⌊x'⌋ + f ∧ ⌊z'⌋ = ⌊y'⌋ + L)
    (hhigh : ∃ x' y' z', (x', y') ∈ S ∧ (y', z') ∈ T ∧ IsGap x' ∧ IsGap y' ∧ IsGap z' ∧
      ⌊y'⌋ = ⌊x'⌋ + (f + 1) ∧ ⌊z'⌋ = ⌊y'⌋ + L) :
    IsGap z ∧ ⌊z⌋ = ⌊y⌋ + L := by
  obtain ⟨a, b, c, hab, hbc, ga, gb, gc, h0, h0'⟩ := hlow
  obtain ⟨a', b', c', hab', hbc', ga', gb', gc', h1, h1'⟩ := hhigh
  obtain ⟨hg, hl⟩ := hT.swap.level_before_spot hS.swap (L := -L) (f := -(f + 1))
    (show (z, y) ∈ Prod.swap ⁻¹' T from h₂) (show (y, x) ∈ Prod.swap ⁻¹' S from h₁) hy hx
    ⟨c', b', a', hbc', hab', gc', gb', ga', by omega, by omega⟩
    ⟨c, b, a, hbc, hab, gc, gb, ga, by omega, by omega⟩
  exact ⟨hg, by omega⟩

end IsStripRel

end Manifold3.SeifertIsotopy
