/-
Lists of slices with corresponding directed strings are read as the same words.
-/
import Canon.Lemmas.PlaneTangle.Reading
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Loops

/-!
# The word of a plane tangle is an invariant

Two plane tangles with directed strings are scanned upwards.  If their strings and regions
correspond, as for two tangles that are carried onto each other by a homeomorphism of the plane, and
the directions as well, then the words read from them are the same up to interchanges and zigzags.

## Main definitions

* `PlaneTangle.row`: the strands between two slabs of a word.
* `PlaneTangle.side`: the direction of a strand, seen from the regions beside it.

## Main results

* `PlaneTangle.same_of_carries`: the invariance.
-/

open Autonomous.WordCat ShadedPlanar FurtherNotions.PlanarIsotopy

namespace PlaneTangle

variable {ι : Type} {X : ι → Colour} {d : ι → Bool} {Y Z : List Bool} {w w' : List (Slice ι)}
  {ω ω' : List (Slab strandSig)}

/-- The strands of a word that starts from the strands `Y`, below its slab number `k`. -/
def row (Y : List Bool) (ω : List (Slab strandSig)) : ℕ → List Bool
  | 0 => Y
  | k + 1 => (ω[k]?.map Slab.tgt).getD []

/-- The direction of the strand `t` of the row `k`, seen from the regions beside it: these are
coloured alternately, and the strand has the colour of the region on its right if it points up. -/
def side (Y : List Bool) (ω : List (Slab strandSig)) (k t : ℕ) : Bool :=
  (row Y ω k).getD t false ^^ t.bodd

theorem row_succ {k : ℕ} (hk : k < ω.length) : row Y ω (k + 1) = ω[k].tgt := by
  simp [row, hk]

theorem row_src (h : IsPath Y ω Z) {k : ℕ} (hk : k < ω.length) : row Y ω k = ω[k].src := by
  induction ω generalizing Y k with
  | nil => exact absurd hk (Nat.not_lt_zero k)
  | cons s ω ih =>
    cases k with
    | zero => exact h.1
    | succ k =>
      rw [List.getElem_cons_succ, ← ih h.2 (Nat.lt_of_succ_lt_succ hk)]
      cases k with
      | zero => rfl
      | succ k => simp [row]

theorem row_length (h : IsPath Y ω Z) : row Y ω ω.length = Z := by
  induction ω generalizing Y with
  | nil => exact h
  | cons s ω ih =>
    rw [← ih h.2]
    cases ω with
    | nil => rfl
    | cons s' ω => simp [row]

/-- A word is read from a list of slices slab by slab. -/
theorem reads_iff : Reads d Y w ω Z ↔ IsPath Y ω Z ∧
    List.Forall₂ (fun g s => IsRead d g s.gen ∧ s.left.length = g.pos) w ω := by
  induction w generalizing Y ω with
  | nil =>
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, .nil⟩
    · rintro ⟨h, h'⟩
      cases h'
      exact ⟨rfl, h⟩
  | cons g w ih =>
    constructor
    · rintro ⟨l, o, r, ω', h₁, h₂, rfl, rfl, h⟩
      exact ⟨⟨rfl, (ih.1 h).1⟩, .cons ⟨h₁, h₂⟩ (ih.1 h).2⟩
    · rintro ⟨h, h'⟩
      cases h' with
      | @cons _ s _ ω' h₁ h₂ =>
        exact ⟨s.left, s.gen, s.right, ω', h₁.1, h₁.2, h.1, rfl, ih.2 ⟨h.2, h₂⟩⟩

/-- A strand on the right of a slab. -/
theorem getD_append_add (l a r : List Bool) {t : ℕ} (ht : l.length ≤ t) :
    (l ++ (a ++ r)).getD (t + a.length) false = r.getD (t - l.length) false := by
  rw [← List.append_assoc, List.getD_append_right _ _ _ _ (by simp; omega), List.length_append]
  congr 1
  omega

/-- The sides of the strands are a colouring of the strands. -/
theorem Reads.isStrandColouring {X : Empty → Colour} {d : Empty → Bool} {w : List (Slice Empty)}
    (e : Empty → ℕ → Bool) (h : Reads d Y w ω Z) : IsStrandColouring X w e (side Y ω) := by
  intro k hk
  obtain ⟨h₁, h₂⟩ := reads_iff.1 h
  have hk' : k < ω.length := h₂.length_eq ▸ hk
  obtain ⟨h₃, h₄⟩ := (List.forall₂_iff_get.1 h₂).2 k hk hk'
  have h₅ := row_src h₁ hk'
  have h₆ : row Y ω (k + 1) = _ := row_succ hk'
  simp only [List.get_eq_getElem] at h₃ h₄
  generalize ω[k] = s at h₃ h₄ h₅ h₆
  generalize w[k] = g at h₃ h₄
  obtain ⟨l, o, r⟩ := s
  replace h₅ : row Y ω k = l ++ (o.dom ++ r) := h₅
  replace h₆ : row Y ω (k + 1) = l ++ (o.cod ++ r) := h₆
  change IsRead d g o at h₃
  change l.length = g.pos at h₄
  have h₇ : ∀ t < g.pos, side Y ω (k + 1) t = side Y ω k t := fun t ht => by
    rw [← h₄] at ht
    rw [side, side, h₅, h₆, List.getD_append _ _ _ _ ht, List.getD_append _ _ _ _ ht]
  have h₈ : ∀ t, g.pos ≤ t → (row Y ω (k + 1)).getD (t + o.cod.length) false =
      (row Y ω k).getD (t + o.dom.length) false := fun t ht => by
    rw [← h₄] at ht
    rw [h₅, h₆, getD_append_add _ _ _ ht, getD_append_add _ _ _ ht]
  have hget : ∀ (a : List Bool) (x : ℕ), (l ++ (a ++ r)).getD (g.pos + x) false =
      (a ++ r).getD x false := fun a x => by
    rw [← h₄, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
  cases g with
  | min p =>
    obtain ⟨x, rfl⟩ := h₃
    refine ⟨h₇, fun t ht => ?_, ?_⟩
    · have h₉ := h₈ t ht
      change (row Y ω (k + 1)).getD (t + 2) false = (row Y ω k).getD t false at h₉
      change side Y ω (k + 1) (t + 2) = side Y ω k t
      rw [side, side, h₉]
      simp
    · have h₉ := hget [x, !x] 0
      have h₁₀ := hget [x, !x] 1
      change side Y ω (k + 1) p = side Y ω (k + 1) (p + 1)
      change (l ++ ([x, !x] ++ r)).getD p false = x at h₉
      change (l ++ ([x, !x] ++ r)).getD (p + 1) false = !x at h₁₀
      rw [side, side, h₆]
      change ((l ++ ([x, !x] ++ r)).getD p false ^^ _) =
        ((l ++ ([x, !x] ++ r)).getD (p + 1) false ^^ _)
      rw [h₉, h₁₀]
      simp
  | max p =>
    obtain ⟨x, rfl⟩ := h₃
    refine ⟨h₇, fun t ht => ?_, ?_⟩
    · have h₉ := h₈ t ht
      change (row Y ω (k + 1)).getD t false = (row Y ω k).getD (t + 2) false at h₉
      change side Y ω (k + 1) t = side Y ω k (t + 2)
      rw [side, side, h₉]
      simp
    · have h₉ := hget [!x, x] 0
      have h₁₀ := hget [!x, x] 1
      change side Y ω k p = side Y ω k (p + 1)
      change (l ++ ([!x, x] ++ r)).getD p false = !x at h₉
      change (l ++ ([!x, x] ++ r)).getD (p + 1) false = x at h₁₀
      rw [side, side, h₅]
      change ((l ++ ([!x, x] ++ r)).getD p false ^^ _) =
        ((l ++ ([!x, x] ++ r)).getD (p + 1) false ^^ _)
      rw [h₉, h₁₀]
      simp
  | disc p i => exact i.elim

/-- The number of strands of a row. -/
theorem Reads.runs_take (hX : ∀ i, (X i).2 = 1) (h : Reads d Y w ω Z) {k : ℕ} (hk : k ≤ w.length) :
    Runs X Y.length (w.take k) (row Y ω k).length := by
  rw [← List.take_append_drop k w] at h
  obtain ⟨Y', ω₁, ω₂, rfl, h₁, h₂⟩ := reads_append.1 h
  have h₃ : ω₁.length = k := by
    rw [← (reads_iff.1 h₁).2.length_eq, List.length_take, min_eq_left hk]
  have h₄ := row_length h₁.isPath
  rw [h₃] at h₄
  have h₅ : row Y (ω₁ ++ ω₂) k = row Y ω₁ k := by
    cases k with
    | zero => rfl
    | succ k => rw [row, row, List.getElem?_append_left (by omega)]
  rw [h₅, h₄]
  exact h₁.runs hX

variable {L : Type} {o : L} {U : ℕ → ℕ → L}

/-- The strands at a cup. -/
theorem side_cup {k : ℕ} {l r : List Bool} {x : Bool} (h : row Y ω k = l ++ x :: r) :
    side Y ω k l.length = (x ^^ l.length.bodd) := by
  rw [side, h, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
  rfl

/-- A word is read from a list of slices with marks on closed strings when it is read from the list
without marks and has the right directions at the marks. -/
theorem reads_mark_iff {d : Empty → Bool} {D : L → Bool} {w : List (Slice Empty)} :
    Reads (Sum.elim d D) Y (mark o U w) ω Z ↔ Reads d Y w ω Z ∧
      ∀ k (hk : k < w.length) p, w[k] = Slice.min p → IsLowest o U k p →
        side Y ω (k + 1) p = D (U (k + 1) p) := by
  have key : ∀ k (s : Slab strandSig) (g : Slice Empty), row Y ω (k + 1) = s.tgt →
      (IsRead (Sum.elim d D) (markSlice o U k g) s.gen ∧
          s.left.length = (markSlice o U k g).pos ↔
        (IsRead d g s.gen ∧ s.left.length = g.pos) ∧ ∀ p, g = Slice.min p → IsLowest o U k p →
          side Y ω (k + 1) p = D (U (k + 1) p)) := by
    rintro k ⟨l, e, r⟩ g hs
    cases g with
    | min p =>
      by_cases hp : IsLowest o U k p
      · rw [markSlice_min_pos hp]
        constructor
        · rintro ⟨h₁, h₂⟩
          obtain rfl : e = Gen.cup _ := h₁
          obtain rfl : l.length = p := h₂
          refine ⟨⟨⟨_, rfl⟩, rfl⟩, fun q hq _ => ?_⟩
          obtain rfl := Slice.min_inj.1 hq
          rw [side_cup hs]
          simp
        · rintro ⟨⟨⟨x, h₁⟩, h₂⟩, h₃⟩
          obtain rfl : e = Gen.cup x := h₁
          obtain rfl : l.length = p := h₂
          refine ⟨?_, rfl⟩
          have h₄ := h₃ _ rfl hp
          rw [side_cup hs] at h₄
          change Gen.cup x = Gen.cup (D _ ^^ l.length.bodd)
          rw [← h₄]
          simp
      · rw [markSlice_min_neg hp]
        exact ⟨fun h => ⟨h, fun q hq hl => absurd (Slice.min_inj.1 hq ▸ hl) hp⟩, fun h => h.1⟩
    | max p => exact ⟨fun h => ⟨h, nofun⟩, fun h => h.1⟩
    | disc p i => exact i.elim
  rw [reads_iff, reads_iff, List.forall₂_iff_get, List.forall₂_iff_get]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    rw [length_mark] at h₂
    have h₄ k (hk : k < w.length) := (key k _ _ (row_succ (h₂ ▸ hk))).1 (by
      have h₅ := h₃ k (by simpa using hk) (h₂ ▸ hk)
      simp only [List.get_eq_getElem, getElem_mark] at h₅
      exact h₅)
    exact ⟨⟨h₁, h₂, fun k hk _ => (h₄ k hk).1⟩, fun k hk p hp => (h₄ k hk).2 p hp⟩
  · rintro ⟨⟨h₁, h₂, h₃⟩, h₄⟩
    refine ⟨h₁, length_mark.trans h₂, fun k hk hk' => ?_⟩
    have hk'' : k < w.length := h₂ ▸ hk'
    simp only [List.get_eq_getElem, getElem_mark]
    exact (key k _ _ (row_succ hk')).2 ⟨h₃ k hk'' hk', fun p hp => h₄ k hk'' p hp⟩

/-- **The word is an invariant.**  If the strings and regions of two lists of slices correspond,
with the directions of the strings, then the words read from them are the same. -/
theorem same_of_carries {X : Empty → Colour} {d : Empty → Bool} {w w' : List (Slice Empty)}
    {R : ℕ × ℕ → ℕ × ℕ → Prop} (h : Carries X w w' R) (h' : Carries X w' w (flip R))
    (hω : Reads d [] w ω Z) (hω' : Reads d [] w' ω' Z)
    (hR : ∀ x x', R x x' → side [] ω' x'.1 x'.2 = side [] ω x.1 x.2) : Same [] ω ω' Z := by
  classical
  have hX : ∀ i, (X i).2 = 1 := nofun
  have hw := hω.runs hX
  have hw' := hω'.runs hX
  have hnil : ∀ l : List Empty, l = [] := fun l => by
    cases l with
    | nil => rfl
    | cons a => exact a.elim
  obtain ⟨L, o, U, U', hU, hU', hUR, hiso⟩ := exists_isoIn_mark hw hw'
    (by rw [hnil (discs w)]; simp) (by rw [hnil (discs w')]; simp) nofun h h'
  have hc := hω.isStrandColouring (X := X) nofun
  have hc' := hω'.isStrandColouring (X := X) nofun
  let D : L → Bool := fun a =>
    decide (∃ x, IsPlace X w x ∧ U x.1 x.2 = a ∧ side [] ω x.1 x.2 = true)
  -- the directions of closed strings
  have hD : ∀ x, IsPlace X w x → U x.1 x.2 ≠ o → side [] ω x.1 x.2 = D (U x.1 x.2) := by
    intro x hx ho
    rw [eq_comm, Bool.eq_iff_iff, decide_eq_true_iff]
    constructor
    · rintro ⟨y, hy, h₁, h₂⟩
      rw [← h₂]
      exact (hU.eq_of_eq hc hy hx h₁ ho).symm
    · exact fun h₁ => ⟨x, hx, rfl, h₁⟩
  have hD' : ∀ x', IsPlace X w' x' → U' x'.1 x'.2 ≠ o →
      side [] ω' x'.1 x'.2 = D (U' x'.1 x'.2) := by
    intro x' hx' ho
    obtain ⟨x, hx, hxx⟩ := h.exists_place x' hx'
    rw [hR x x' hxx, hUR x x' hxx]
    exact hD x hx (hUR x x' hxx ▸ ho)
  obtain ⟨ω₁, hω₁, hs⟩ := Reads.exists_of_isoIn (Y := [])
    (by rintro (i | a); exacts [i.elim, rfl]) hiso
    (reads_mark_iff.2 ⟨hω, fun k hk p hp hlow => hD (k + 1, p) (isPlace_of_min hw hk hp) hlow.1⟩)
  obtain ⟨hω₂, hmark⟩ := reads_mark_iff.1 hω₁
  suffices h₁ : ω₁ = ω' from h₁ ▸ hs
  have hc₂ := hω₂.isStrandColouring (X := X) nofun
  have hlen₂ : w'.length = ω₁.length := (reads_iff.1 hω₂).2.length_eq
  have hlen' : w'.length = ω'.length := (reads_iff.1 hω').2.length_eq
  -- the two words have the same directions
  have hside : ∀ x, IsPlace X w' x → side [] ω₁ x.1 x.2 = side [] ω' x.1 x.2 := by
    intro x hx
    by_cases ho : U' x.1 x.2 = o
    · refine not_not.1 (hU'.not_of_eq (fun k t => side [] ω₁ k t ≠ side [] ω' k t)
        ⟨fun k hk => ?_, fun t => not_not.2 ?_⟩ x hx ho)
      · have h₁ := hc₂.map₂ (fun a b => a ≠ b) hc' k hk
        generalize w'[k] = g at h₁ ⊢
        cases g with
        | min p => exact h₁
        | max p => exact h₁
        | disc p i => exact i.elim
      · rw [side, side]
        nth_rw 1 [hlen₂]
        rw [hlen', row_length hω₂.isPath, row_length hω'.isPath]
    · obtain ⟨k, hk, p, hp, hlow, h₁⟩ := hU'.exists_isLowest hw' ho hx.1 rfl
      have hp' := isPlace_of_min hw' hk hp
      rw [hD' x hx ho, ← h₁, ← hmark k hk p hp hlow]
      exact hU'.eq_of_eq hc₂ hx hp' h₁.symm (h₁ ▸ ho)
  have hrow : ∀ k ≤ w'.length, row [] ω₁ k = row [] ω' k := by
    intro k hk
    have h₁ := hω₂.runs_take hX hk
    have h₂ := hω'.runs_take hX hk
    refine List.ext_getElem (h₁.eq h₂) fun t ht ht' => ?_
    have h₃ := hside (k, t) ⟨hk, _, h₁, ht⟩
    rw [side, side, List.getD_eq_getElem _ _ ht, List.getD_eq_getElem _ _ ht'] at h₃
    exact Bool.xor_left_inj.1 h₃
  refine List.ext_getElem (hlen₂.symm.trans hlen') fun k hk hk' => ?_
  have hkw : k < w'.length := hlen₂ ▸ hk
  have h₁ := hrow k hkw.le
  have h₂ := hrow (k + 1) hkw
  rw [row_src hω₂.isPath hk, row_src hω'.isPath hk'] at h₁
  rw [row_succ hk, row_succ hk'] at h₂
  obtain ⟨h₃, h₄⟩ := (List.forall₂_iff_get.1 (reads_iff.1 hω₂).2).2 k hkw hk
  obtain ⟨h₅, h₆⟩ := (List.forall₂_iff_get.1 (reads_iff.1 hω').2).2 k hkw hk'
  simp only [List.get_eq_getElem] at h₃ h₄ h₅ h₆
  generalize ω₁[k] = s at *
  generalize ω'[k] = s' at *
  generalize w'[k] = g at *
  obtain ⟨l, e, r⟩ := s
  obtain ⟨l', e', r'⟩ := s'
  obtain ⟨rfl, h₁⟩ := List.append_inj h₁ (h₄.trans h₆.symm)
  have h₂ := List.append_cancel_left h₂
  cases g with
  | min p =>
    obtain ⟨x, rfl⟩ := h₃
    obtain ⟨x', rfl⟩ := h₅
    obtain ⟨rfl, -, rfl⟩ : x = x' ∧ (!x) = (!x') ∧ r = r' := by simpa [Gen.cod] using h₂
    rfl
  | max p =>
    obtain ⟨x, rfl⟩ := h₃
    obtain ⟨x', rfl⟩ := h₅
    obtain ⟨-, rfl, rfl⟩ : (!x) = (!x') ∧ x = x' ∧ r = r' := by simpa [Gen.dom] using h₁
    rfl
  | disc p i => exact i.elim

end PlaneTangle
