/-
Words of cups and caps with directed strands, read from lists of slices.
-/
import Canon.Lemmas.Autonomous.WordCat
import Canon.Lemmas.PlaneTangle.Strands
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.SliceMoves

/-!
# Directed strands in lists of slices

A plane tangle with directed strings, scanned upwards, gives a word of cups and caps between
directed strands.  Without the directions it gives a list of slices.  The direction of a closed
string may be noted at a mark, a disc with two marked points at one of its minima.  Isotopies of
lists of slices with such marks are isotopies of words.

## Main definitions

* `PlaneTangle.Reads`: a word is read from a list of slices.
* `PlaneTangle.Same`: two words are the same morphism of the category of words.

## Main results

* `PlaneTangle.Reads.exists_of_isoIn`: isotopic lists of slices have the same words.
-/

open CategoryTheory Autonomous.WordCat ShadedPlanar FurtherNotions.PlanarIsotopy

namespace PlaneTangle

variable {ι : Type} {X : ι → Colour} {d : ι → Bool} {Y Y' Z Z' : List Bool}
  {u v w w' : List (Slice ι)} {ω ω' : List (Slab strandSig)} {g : Slice ι} {o : Gen strandSig}

/-! ### Words read from lists of slices -/

/-- The slice `g` is the cup or cap `o`.  At a mark `i` the direction is noted as `d i`, which
tells how the string runs around the region on the left. -/
def IsRead (d : ι → Bool) (g : Slice ι) (o : Gen strandSig) : Prop :=
  match g with
  | .min _ => ∃ x, o = .cup x
  | .max _ => ∃ x, o = .cap x
  | .disc p i => o = .cup (d i ^^ p.bodd)

/-- The word `ω` from the strands `Y` to the strands `Z` is read from the slices `w`. -/
def Reads (d : ι → Bool) : List Bool → List (Slice ι) → List (Slab strandSig) → List Bool → Prop
  | Y, [], ω, Z => ω = [] ∧ Y = Z
  | Y, g :: w, ω, Z => ∃ l o r ω', IsRead d g o ∧ l.length = g.pos ∧ Y = l ++ (o.dom ++ r) ∧
      ω = ⟨l, o, r⟩ :: ω' ∧ Reads d (l ++ (o.cod ++ r)) w ω' Z

theorem IsRead.length_dom (h : IsRead d g o) : o.dom.length = g.inp := by
  cases g with
  | min p =>
    obtain ⟨x, rfl⟩ := h
    rfl
  | max p =>
    obtain ⟨x, rfl⟩ := h
    rfl
  | disc p i =>
    obtain rfl : o = _ := h
    rfl

theorem IsRead.length_cod (hX : ∀ i, (X i).2 = 1) (h : IsRead d g o) :
    o.cod.length = g.out X := by
  cases g with
  | min p =>
    obtain ⟨x, rfl⟩ := h
    rfl
  | max p =>
    obtain ⟨x, rfl⟩ := h
    rfl
  | disc p i =>
    obtain rfl : o = _ := h
    exact congrArg (2 * ·) (hX i).symm

theorem isRead_setPos {q : ℕ} (hq : q.bodd = g.pos.bodd) :
    IsRead d (g.setPos q) o ↔ IsRead d g o := by
  cases g with
  | min p => rfl
  | max p => rfl
  | disc p i =>
    change o = _ ↔ o = _
    rw [hq]
    rfl

theorem reads_append : Reads d Y (u ++ v) ω Z ↔
    ∃ Y' ω₁ ω₂, ω = ω₁ ++ ω₂ ∧ Reads d Y u ω₁ Y' ∧ Reads d Y' v ω₂ Z := by
  induction u generalizing Y ω with
  | nil => exact ⟨fun h => ⟨Y, [], ω, rfl, ⟨rfl, rfl⟩, h⟩, fun ⟨_, _, _, h, ⟨h₁, h₂⟩, h₃⟩ => by
      subst h₁ h₂ h; exact h₃⟩
  | cons g u ih =>
    constructor
    · rintro ⟨l, o, r, ω', h₁, h₂, h₃, rfl, h⟩
      obtain ⟨Y', ω₁, ω₂, rfl, h₄, h₅⟩ := ih.1 h
      exact ⟨Y', _, ω₂, rfl, ⟨l, o, r, ω₁, h₁, h₂, h₃, rfl, h₄⟩, h₅⟩
    · rintro ⟨Y', _, ω₂, rfl, ⟨l, o, r, ω₁, h₁, h₂, h₃, rfl, h₄⟩, h₅⟩
      exact ⟨l, o, r, _, h₁, h₂, h₃, rfl, ih.2 ⟨Y', ω₁, ω₂, rfl, h₄, h₅⟩⟩

/-- A word that is read from a list of slices is a path. -/
theorem Reads.isPath (h : Reads d Y w ω Z) : IsPath Y ω Z := by
  induction w generalizing Y ω with
  | nil =>
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | cons g w ih =>
    obtain ⟨l, o, r, ω', -, -, rfl, rfl, h⟩ := h
    exact ⟨rfl, ih h⟩

/-- A list from which a word is read leads from its lower strands to its upper strands. -/
theorem Reads.runs (hX : ∀ i, (X i).2 = 1) (h : Reads d Y w ω Z) : Runs X Y.length w Z.length := by
  induction w generalizing Y ω with
  | nil => exact congrArg List.length h.2
  | cons g w ih =>
    obtain ⟨l, o, r, ω', h₁, h₂, rfl, -, h⟩ := h
    have h₃ := ih h
    simp only [List.length_append, h₁.length_dom, h₁.length_cod hX, h₂] at h₃ ⊢
    refine ⟨by omega, ?_⟩
    rwa [show g.pos + (g.inp + r.length) - g.inp + g.out X = g.pos + (g.out X + r.length) by omega]

/-! ### Words with the same class -/

/-- The words `ω` and `ω'` from the strands `Y` to the strands `Z` are the same morphism. -/
def Same (Y : List Bool) (ω ω' : List (Slab strandSig)) (Z : List Bool) : Prop :=
  ∃ (h : IsPath Y ω Z) (h' : IsPath Y ω' Z),
    homMk (X := Obj.mk Y) (Y := Obj.mk Z) ⟨ω, h⟩ = homMk ⟨ω', h'⟩

theorem Same.refl (h : IsPath Y ω Z) : Same Y ω ω Z :=
  ⟨h, h, rfl⟩

theorem Same.symm (h : Same Y ω ω' Z) : Same Y ω' ω Z :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

theorem Same.trans {ω'' : List (Slab strandSig)} (h : Same Y ω ω' Z) (h' : Same Y ω' ω'' Z) :
    Same Y ω ω'' Z :=
  ⟨h.1, h'.2.1, h.2.2.trans h'.2.2⟩

theorem Same.append {χ χ' : List (Slab strandSig)} (h : Same Y ω ω' Y') (h' : Same Y' χ χ' Z) :
    Same Y (ω ++ χ) (ω' ++ χ') Z :=
  ⟨h.1.append h'.1, h.2.1.append h'.2.1, congrArg₂ (· ≫ ·) h.2.2 h'.2.2⟩

theorem same_of_basic (h : Basic ω ω') (hω : IsPath Y ω Z) : Same Y ω ω' Z :=
  ⟨hω, h.isPath hω, homMk_sound (by simpa using Step.mk [] [] h)⟩

/-- Two slabs side by side exchange their heights. -/
theorem same_interchange (l m r : List Bool) (o o' : Gen strandSig) :
    Same (l ++ (o.dom ++ (m ++ (o'.dom ++ r))))
      [⟨l, o, m ++ (o'.dom ++ r)⟩, ⟨l ++ (o.cod ++ m), o', r⟩]
      [⟨l ++ (o.dom ++ m), o', r⟩, ⟨l, o, m ++ (o'.cod ++ r)⟩]
      (l ++ (o.cod ++ (m ++ (o'.cod ++ r)))) :=
  same_of_basic (Basic.interchange (S := strandSig) l m r o o')
    ⟨rfl, by simp [Slab.src, Slab.tgt], by simp [Slab.tgt, IsPath]⟩

/-- A part of a row on the left of another one. -/
theorem exists_eq_append {l l' a b : List Bool} (h : l ++ a = l' ++ b)
    (hl : l.length ≤ l'.length) : ∃ m, l' = l ++ m ∧ a = m ++ b := by
  obtain ⟨m, rfl⟩ : ∃ m, l' = l ++ m :=
    (List.prefix_of_prefix_length_le (List.prefix_append l a) (h ▸ List.prefix_append l' b) hl).imp
      fun _ h => h.symm
  exact ⟨m, rfl, by simpa using h⟩

/-- A cup and a cap that share a leg are straightened. -/
theorem same_of_zigzag {l l' r r' : List Bool} {x y : Bool}
    (h : IsPath (S := strandSig) Y [⟨l, .cup x, r⟩, ⟨l', .cap y, r'⟩] Z)
    (hl : l'.length = l.length + 1 ∨ l.length = l'.length + 1) :
    Y = Z ∧ Same Y [⟨l, .cup x, r⟩, ⟨l', .cap y, r'⟩] [] Z := by
  obtain ⟨rfl, h₁, rfl⟩ := id h
  have h₂ : l ++ x :: (!x) :: r = l' ++ (!y) :: y :: r' := h₁
  rcases hl with hl | hl
  · obtain ⟨m, rfl, h₃⟩ := exists_eq_append h₂ (by omega)
    obtain ⟨a, rfl⟩ : ∃ a, m = [a] := List.length_eq_one_iff.1 (by simpa using hl)
    obtain ⟨rfl, rfl, rfl⟩ : x = a ∧ x = y ∧ r = y :: r' := by simpa using h₃
    exact ⟨by simp [Slab.src, Slab.tgt, Gen.dom, Gen.cod],
      same_of_basic (Basic.zig (S := strandSig) l r' x) h⟩
  · obtain ⟨m, rfl, h₃⟩ := exists_eq_append h₂.symm (by omega)
    obtain ⟨a, rfl⟩ : ∃ a, m = [a] := List.length_eq_one_iff.1 (by simpa using hl)
    obtain ⟨rfl, rfl, rfl⟩ : (!y) = a ∧ y = x ∧ r' = (!x) :: r := by simpa using h₃
    exact ⟨by simp [Slab.src, Slab.tgt, Gen.dom, Gen.cod],
      same_of_basic (Basic.zag (S := strandSig) l' r y) h⟩

/-! ### Moves -/

/-- Slices that exchange their heights are read as words with the same class. -/
theorem Reads.exists_of_exchange (hX : ∀ i, (X i).2 = 1) {g k : Slice ι} {n : ℕ} :
    (∀ {Y Z ω}, Reads d Y [g, k.setPos (g.pos + g.out X + n)] ω Z →
      ∃ ω', Reads d Y [k.setPos (g.pos + g.inp + n), g] ω' Z ∧ Same Y ω ω' Z) ∧
    (∀ {Y Z ω}, Reads d Y [k.setPos (g.pos + g.inp + n), g] ω Z →
      ∃ ω', Reads d Y [g, k.setPos (g.pos + g.out X + n)] ω' Z ∧ Same Y ω ω' Z) := by
  have hpar {o : Gen strandSig} : IsRead d (k.setPos (g.pos + g.out X + n)) o ↔
      IsRead d (k.setPos (g.pos + g.inp + n)) o := by
    have h : (g.pos + g.out X + n).bodd = (g.pos + g.inp + n).bodd := by
      cases g <;> simp [Slice.out, Slice.inp, hX]
    rw [← isRead_setPos (g := k.setPos (g.pos + g.inp + n)) (q := g.pos + g.out X + n)
      (by rw [pos_setPos, h])]
    cases k <;> rfl
  constructor
  · rintro Y Z ω ⟨l, o, r, _, h₁, h₂, rfl, rfl, l', o', r', _, h₃, h₄, h₅, rfl, rfl, rfl⟩
    have h₆ := h₁.length_cod hX
    have h₇ := h₁.length_dom
    rw [pos_setPos] at h₄
    rw [hpar] at h₃
    rw [← List.append_assoc] at h₅
    obtain ⟨m, rfl, rfl⟩ := exists_eq_append h₅ (by simp [h₄, h₂, h₆])
    simp only [List.length_append] at h₄
    refine ⟨_, ⟨l ++ (o.dom ++ m), o', r', _, h₃, ?_, by simp, rfl, l, o,
      m ++ (o'.cod ++ r'), _, h₁, h₂, by simp, rfl, rfl, by simp⟩, ?_⟩
    · simp only [List.length_append, pos_setPos]
      omega
    · simpa using same_interchange l m r' o o'
  · rintro Y Z ω ⟨l', o', r', _, h₃, h₄, rfl, rfl, l, o, r, _, h₁, h₂, h₅, rfl, rfl, rfl⟩
    have h₆ := h₁.length_cod hX
    have h₇ := h₁.length_dom
    rw [pos_setPos] at h₄
    rw [← List.append_assoc l] at h₅
    obtain ⟨m, rfl, rfl⟩ := exists_eq_append h₅.symm (by simp [h₄, h₂, h₇])
    simp only [List.length_append] at h₄
    refine ⟨_, ⟨l, o, m ++ (o'.dom ++ r'), _, h₁, h₂, by simp, rfl, l ++ (o.cod ++ m), o', r',
      _, hpar.2 h₃, ?_, by simp, rfl, rfl, by simp⟩, ?_⟩
    · simp only [List.length_append, pos_setPos]
      omega
    · simpa using (same_interchange l m r' o o').symm

/-- A minimum is read as a cup. -/
theorem reads_min {p : ℕ} : Reads d Y (.min p :: w) ω Z ↔ ∃ l x r ω', l.length = p ∧ Y = l ++ r ∧
    ω = ⟨l, .cup x, r⟩ :: ω' ∧ Reads d (l ++ x :: (!x) :: r) w ω' Z := by
  constructor
  · rintro ⟨l, _, r, ω', ⟨x, rfl⟩, h₁, h₂, h₃, h₄⟩
    exact ⟨l, x, r, ω', h₁, h₂, h₃, h₄⟩
  · rintro ⟨l, x, r, ω', h₁, h₂, h₃, h₄⟩
    exact ⟨l, _, r, ω', ⟨x, rfl⟩, h₁, h₂, h₃, h₄⟩

/-- A maximum is read as a cap. -/
theorem reads_max {p : ℕ} : Reads d Y (.max p :: w) ω Z ↔ ∃ l x r ω', l.length = p ∧
    Y = l ++ (!x) :: x :: r ∧ ω = ⟨l, .cap x, r⟩ :: ω' ∧ Reads d (l ++ r) w ω' Z := by
  constructor
  · rintro ⟨l, _, r, ω', ⟨x, rfl⟩, h₁, h₂, h₃, h₄⟩
    exact ⟨l, x, r, ω', h₁, h₂, h₃, h₄⟩
  · rintro ⟨l, x, r, ω', h₁, h₂, h₃, h₄⟩
    exact ⟨l, _, r, ω', ⟨x, rfl⟩, h₁, h₂, h₃, h₄⟩

/-- A mark is read as a cup with the given direction. -/
theorem reads_disc {p : ℕ} {i : ι} : Reads d Y (.disc p i :: w) ω Z ↔ ∃ l x r ω',
    x = (d i ^^ p.bodd) ∧ l.length = p ∧ Y = l ++ r ∧ ω = ⟨l, .cup x, r⟩ :: ω' ∧
      Reads d (l ++ x :: (!x) :: r) w ω' Z := by
  constructor
  · rintro ⟨l, _, r, ω', h, h₁, h₂, h₃, h₄⟩
    obtain rfl : _ = Gen.cup _ := h
    exact ⟨l, _, r, ω', rfl, h₁, h₂, h₃, h₄⟩
  · rintro ⟨l, x, r, ω', rfl, h₁, h₂, h₃, h₄⟩
    exact ⟨l, _, r, ω', rfl, h₁, h₂, h₃, h₄⟩

/-- A zigzag is read as a word that can be straightened. -/
theorem Reads.same_of_zigzag (h : Zigzag u) (hu : Reads d Y u ω Z) : Y = Z ∧ Same Y ω [] Z := by
  have hp := hu.isPath
  obtain ⟨p, rfl | rfl⟩ := h
  · obtain ⟨l, x, r, _, h₁, rfl, rfl, h⟩ := reads_min.1 hu
    obtain ⟨l', y, r', _, h₂, h₃, rfl, rfl, rfl⟩ := reads_max.1 h
    exact PlaneTangle.same_of_zigzag hp (by omega)
  · obtain ⟨l, x, r, _, h₁, rfl, rfl, h⟩ := reads_min.1 hu
    obtain ⟨l', y, r', _, h₂, h₃, rfl, rfl, rfl⟩ := reads_max.1 h
    exact PlaneTangle.same_of_zigzag hp (by omega)

/-- Every zigzag that fits is read. -/
theorem exists_reads_zigzag {b : ℕ} (h : Zigzag u) (hu : Runs X Y.length u b) :
    ∃ ω, Reads d Y u ω Y := by
  have key (p : ℕ) (hp : p < Y.length) : ∃ l x r, Y = l ++ x :: r ∧ l.length = p :=
    ⟨Y.take p, Y[p], Y.drop (p + 1), by simp, by simpa using hp.le⟩
  obtain ⟨p, rfl | rfl⟩ := h
  · have h₁ : p + 1 + 2 ≤ Y.length + 2 := hu.2.1
    obtain ⟨l, x, r, rfl, hl⟩ := key p (by omega)
    exact ⟨_, reads_min.2 ⟨l, x, x :: r, _, hl, rfl, rfl, reads_max.2 ⟨l ++ [x], x, r, _,
      by simp [hl], by simp, rfl, rfl, by simp⟩⟩⟩
  · have h₁ : p + 1 ≤ Y.length := hu.1
    obtain ⟨l, x, r, rfl, hl⟩ := key p (by omega)
    exact ⟨_, reads_min.2 ⟨l ++ [x], !x, r, _, by simp [hl], by simp, rfl, reads_max.2 ⟨l, !x,
      x :: r, _, hl, by simp, rfl, rfl, by simp⟩⟩⟩

/-- Two pairs of a cup and a cap that share a leg are straightened, one inside the other. -/
theorem same_of_turn {s : Slab strandSig} {l₁ l₂ l₃ l₄ r₁ r₂ r₃ r₄ : List Bool} {x₁ x₂ x₃ x₄ : Bool}
    (h : IsPath (S := strandSig) Y [s, ⟨l₁, .cup x₁, r₁⟩, ⟨l₂, .cup x₂, r₂⟩, ⟨l₃, .cap x₃, r₃⟩,
      ⟨l₄, .cap x₄, r₄⟩] Z)
    (h₂₃ : l₃.length = l₂.length + 1 ∨ l₂.length = l₃.length + 1)
    (h₁₄ : l₄.length = l₁.length + 1 ∨ l₁.length = l₄.length + 1) :
    Same Y [s, ⟨l₁, .cup x₁, r₁⟩, ⟨l₂, .cup x₂, r₂⟩, ⟨l₃, .cap x₃, r₃⟩, ⟨l₄, .cap x₄, r₄⟩] [s]
      Z := by
  obtain ⟨rfl, h₁, h₂, h₃, h₄, h₅⟩ := h
  obtain ⟨h₆, h₇⟩ := same_of_zigzag (Z := Slab.tgt (S := strandSig) ⟨l₃, .cap x₃, r₃⟩)
    ⟨h₂, h₃, rfl⟩ h₂₃
  obtain ⟨h₈, h₉⟩ := same_of_zigzag (Z := Z) ⟨h₁, h₆.trans h₄, h₅⟩ h₁₄
  have h₁₀ : Same s.src [s] [s] s.tgt := .refl ⟨rfl, rfl⟩
  have h₁₁ : Same s.tgt [⟨l₁, .cup x₁, r₁⟩] [⟨l₁, .cup x₁, r₁⟩]
      (Slab.tgt (S := strandSig) ⟨l₁, .cup x₁, r₁⟩) := .refl ⟨h₁, rfl⟩
  have h₁₂ : Same (Slab.tgt (S := strandSig) ⟨l₃, .cap x₃, r₃⟩) [⟨l₄, .cap x₄, r₄⟩]
      [⟨l₄, .cap x₄, r₄⟩] Z := .refl ⟨h₄, h₅⟩
  exact (h₁₀.append (h₁₁.append (h₇.append h₁₂))).trans (h₁₀.append h₉)

/-- A mark that is turned once around is read as the same word. -/
theorem Reads.exists_of_turn (hX : ∀ i, (X i).2 = 1) (h : Turn X u v) :
    (∀ {Y Z ω}, Reads d Y u ω Z → ∃ ω', Reads d Y v ω' Z ∧ Same Y ω ω' Z) ∧
    (∀ {Y Z ω}, Reads d Y v ω Z → ∃ ω', Reads d Y u ω' Z ∧ Same Y ω ω' Z) := by
  obtain ⟨p, i, rfl, h⟩ := h
  have h2 : 2 * (X i).2 = 2 := by rw [hX]
  have hp : (p + 2).bodd = p.bodd := by simp
  simp only [h2, mins, maxes, List.range_succ, List.range_zero] at h
  rcases h with rfl | rfl
  · constructor
    · intro Y Z ω h
      obtain ⟨l, x, r, _, hx, hl, rfl, rfl, rfl, rfl⟩ := reads_disc.1 h
      have h₁ : Reads d (l ++ r)
          [.min p, .min (p + 1), .disc (p + 2) i, .max (p + 2 + 1), .max (p + 2)]
          [⟨l, .cup x, r⟩, ⟨l ++ [x], .cup (!x), (!x) :: r⟩, ⟨l ++ [x, !x], .cup x, x :: (!x) :: r⟩,
            ⟨l ++ [x, !x, x], .cap x, (!x) :: r⟩, ⟨l ++ [x, !x], .cap (!x), r⟩]
          (l ++ x :: (!x) :: r) :=
        reads_min.2 ⟨_, _, _, _, hl, rfl, rfl, reads_min.2 ⟨_, _, _, _, by simp [hl], by simp, rfl,
          reads_disc.2 ⟨_, _, _, _, by rw [hp, hx], by simp [hl], by simp, rfl,
          reads_max.2 ⟨_, _, _, _, by simp [hl], by simp, rfl,
          reads_max.2 ⟨_, _, _, _, by simp [hl], by simp, rfl, rfl, by simp⟩⟩⟩⟩⟩
      exact ⟨_, h₁, (same_of_turn h₁.isPath (by simp) (by simp)).symm⟩
    · intro Y Z ω h
      have h₀ := h.isPath
      obtain ⟨l, y, r, _, hl, rfl, rfl, h₁⟩ := reads_min.1 h
      obtain ⟨l₁, y₁, r₁, _, hl₁, e₁, rfl, h₂⟩ := reads_min.1 h₁
      obtain ⟨l₂, y₂, r₂, _, hx, hl₂, e₂, rfl, h₃⟩ := reads_disc.1 h₂
      obtain ⟨l₃, y₃, r₃, _, hl₃, e₃, rfl, h₄⟩ := reads_max.1 h₃
      obtain ⟨l₄, y₄, r₄, _, hl₄, e₄, rfl, rfl, h₅⟩ := reads_max.1 h₄
      have h₂₃ : l₃.length = l₂.length + 1 := by omega
      have h₁₄ : l₄.length = l₁.length + 1 := by omega
      refine ⟨_, ?_, same_of_turn h₀ (.inl h₂₃) (.inl h₁₄)⟩
      obtain ⟨rfl, rfl⟩ := List.append_inj (s₁ := l ++ [y]) (t₁ := (!y) :: r) (by simpa using e₁)
        (by simp [hl, hl₁])
      obtain ⟨rfl, rfl⟩ := List.append_inj (s₁ := l ++ [y, y₁]) (t₁ := (!y₁) :: (!y) :: r)
        (by simpa using e₂) (by simp [hl, hl₂])
      obtain ⟨rfl, h₆⟩ := List.append_inj (s₁ := l ++ [y, y₁, y₂]) (by simpa using e₃)
        (by simp [hl, hl₃])
      obtain ⟨rfl, rfl, rfl⟩ : y₃ = y₂ ∧ y₃ = !y₁ ∧ r₃ = (!y) :: r := by simpa [eq_comm] using h₆
      obtain ⟨rfl, h₇⟩ := List.append_inj (s₁ := l ++ [y, y₁]) (by simpa using e₄)
        (by simp [hl, hl₄])
      obtain ⟨rfl, rfl, rfl⟩ : y₁ = y₄ ∧ y = !y₁ ∧ r₄ = r := by
        have h₈ : y₁ = y₄ ∧ (!y) = y₄ ∧ r = r₄ := by simpa using h₇
        obtain ⟨rfl, rfl, rfl⟩ := h₈
        simp
      exact reads_disc.2 ⟨l, _, r₄, [], hx.trans (by rw [hp]), hl, rfl, rfl, rfl, by simpa using h₅⟩
  · constructor
    · intro Y Z ω h
      obtain ⟨l, x, r, _, hx, hl, rfl, rfl, rfl, rfl⟩ := reads_disc.1 h
      have h₁ : Reads d (l ++ r) [.min p, .min (p + 1), .disc (p + 2) i, .max (p + 1), .max p]
          [⟨l, .cup x, r⟩, ⟨l ++ [x], .cup (!x), (!x) :: r⟩, ⟨l ++ [x, !x], .cup x, x :: (!x) :: r⟩,
            ⟨l ++ [x], .cap x, (!x) :: x :: (!x) :: r⟩, ⟨l, .cap (!x), x :: (!x) :: r⟩]
          (l ++ x :: (!x) :: r) :=
        reads_min.2 ⟨_, _, _, _, hl, rfl, rfl, reads_min.2 ⟨_, _, _, _, by simp [hl], by simp, rfl,
          reads_disc.2 ⟨_, _, _, _, by rw [hp, hx], by simp [hl], by simp, rfl,
          reads_max.2 ⟨_, _, _, _, by simp [hl], by simp, rfl,
          reads_max.2 ⟨_, _, _, _, by simp [hl], by simp, rfl, rfl, by simp⟩⟩⟩⟩⟩
      exact ⟨_, h₁, (same_of_turn h₁.isPath (by simp) (by simp)).symm⟩
    · intro Y Z ω h
      have h₀ := h.isPath
      obtain ⟨l, y, r, _, hl, rfl, rfl, h₁⟩ := reads_min.1 h
      obtain ⟨l₁, y₁, r₁, _, hl₁, e₁, rfl, h₂⟩ := reads_min.1 h₁
      obtain ⟨l₂, y₂, r₂, _, hx, hl₂, e₂, rfl, h₃⟩ := reads_disc.1 h₂
      obtain ⟨l₃, y₃, r₃, _, hl₃, e₃, rfl, h₄⟩ := reads_max.1 h₃
      obtain ⟨l₄, y₄, r₄, _, hl₄, e₄, rfl, rfl, h₅⟩ := reads_max.1 h₄
      have h₂₃ : l₂.length = l₃.length + 1 := by omega
      have h₁₄ : l₁.length = l₄.length + 1 := by omega
      refine ⟨_, ?_, same_of_turn h₀ (.inr h₂₃) (.inr h₁₄)⟩
      obtain ⟨rfl, rfl⟩ := List.append_inj (s₁ := l ++ [y]) (t₁ := (!y) :: r) (by simpa using e₁)
        (by simp [hl, hl₁])
      obtain ⟨rfl, rfl⟩ := List.append_inj (s₁ := l ++ [y, y₁]) (t₁ := (!y₁) :: (!y) :: r)
        (by simpa using e₂) (by simp [hl, hl₂])
      obtain ⟨rfl, h₆⟩ := List.append_inj (s₁ := l ++ [y])
        (t₁ := y₁ :: y₂ :: (!y₂) :: (!y₁) :: (!y) :: r) (by simpa using e₃) (by simp [hl, hl₃])
      obtain ⟨rfl, rfl, rfl⟩ : y₁ = (!y₃) ∧ y₂ = y₃ ∧ r₃ = (!y₂) :: (!y₁) :: (!y) :: r := by
        simpa [eq_comm] using h₆
      obtain ⟨rfl, h₇⟩ := List.append_inj (s₁ := l)
        (t₁ := y :: (!y₂) :: y₂ :: (!y) :: r) (by simpa using e₄) (by simp [hl, hl₄])
      obtain ⟨rfl, rfl, rfl⟩ : y = y₂ ∧ y₄ = (!y) ∧ r₄ = y :: (!y) :: r := by
        have h₈ : y = !y₄ ∧ (!y₂) = y₄ ∧ y₂ :: (!y) :: r = r₄ := by simpa using h₇
        obtain ⟨rfl, rfl, rfl⟩ := h₈
        simp
      exact reads_disc.2 ⟨l, _, r, [], hx.trans (by rw [hp]), hl, rfl, rfl, rfl, by simpa using h₅⟩

/-- A part of a list of slices may be replaced by one that is read as a word with the same class. -/
theorem Reads.exists_of_part (hX : ∀ i, (X i).2 = 1) {l l' : List (Slice ι)}
    (h : ∀ {Y' Z' ω b}, Runs X Y'.length l' b → Reads d Y' l ω Z' →
      ∃ ω', Reads d Y' l' ω' Z' ∧ Same Y' ω ω' Z')
    (hr : Runs X Y.length (u ++ l' ++ v) Z.length) (hw : Reads d Y (u ++ l ++ v) ω Z) :
    ∃ ω', Reads d Y (u ++ l' ++ v) ω' Z ∧ Same Y ω ω' Z := by
  obtain ⟨_, _, ω₃, rfl, h₁, h₂⟩ := reads_append.1 hw
  obtain ⟨Y', ω₁, ω₂, rfl, h₃, h₄⟩ := reads_append.1 h₁
  obtain ⟨_, h₅, -⟩ := hr.of_append
  obtain ⟨_, h₆, h₇⟩ := h₅.of_append
  rw [← (h₃.runs hX).eq h₆] at h₇
  obtain ⟨ω', h₈, h₉⟩ := h h₇ h₄
  exact ⟨_, reads_append.2 ⟨_, _, _, rfl, reads_append.2 ⟨_, _, _, rfl, h₃, h₈⟩, h₂⟩,
    ((Same.refl h₃.isPath).append h₉).append (.refl h₂.isPath)⟩

/-- **Isotopic lists of slices are read as the same words.** -/
theorem Reads.exists_of_isoIn (hX : ∀ i, (X i).2 = 1) (h : IsoIn X Y.length Z.length w w')
    (hw : Reads d Y w ω Z) : ∃ ω', Reads d Y w' ω' Z ∧ Same Y ω ω' Z := by
  have key : (∀ ω, Reads d Y w ω Z → ∃ ω', Reads d Y w' ω' Z ∧ Same Y ω ω' Z) ∧
      ∀ ω, Reads d Y w' ω Z → ∃ ω', Reads d Y w ω' Z ∧ Same Y ω ω' Z := by
    clear hw
    induction h with
    | rel w w' h =>
      obtain ⟨h₁, h₂, u, v, l, l', rfl, rfl, h⟩ := h
      rcases h with ⟨h, rfl⟩ | ⟨g, k, n, rfl, rfl⟩ | h
      · refine ⟨fun ω => Reads.exists_of_part hX (fun _ h₃ => ?_) h₂,
          fun ω => Reads.exists_of_part hX (fun h₃ h₄ => ?_) h₁⟩
        · obtain ⟨rfl, h₄⟩ := h₃.same_of_zigzag h
          exact ⟨[], ⟨rfl, rfl⟩, h₄⟩
        · obtain ⟨rfl, rfl⟩ := h₄
          obtain ⟨ω', h₅⟩ := exists_reads_zigzag (d := d) h h₃
          exact ⟨ω', h₅, (h₅.same_of_zigzag h).2.symm⟩
      · exact ⟨fun ω => Reads.exists_of_part hX (fun _ => (Reads.exists_of_exchange hX).1) h₂,
          fun ω => Reads.exists_of_part hX (fun _ => (Reads.exists_of_exchange hX).2) h₁⟩
      · exact ⟨fun ω => Reads.exists_of_part hX (fun _ => (Reads.exists_of_turn hX h).1) h₂,
          fun ω => Reads.exists_of_part hX (fun _ => (Reads.exists_of_turn hX h).2) h₁⟩
    | refl w => exact ⟨fun ω h => ⟨ω, h, .refl h.isPath⟩, fun ω h => ⟨ω, h, .refl h.isPath⟩⟩
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' =>
      refine ⟨fun ω h => ?_, fun ω h => ?_⟩
      · obtain ⟨ω', h₁, h₂⟩ := ih.1 ω h
        obtain ⟨ω'', h₃, h₄⟩ := ih'.1 ω' h₁
        exact ⟨ω'', h₃, h₂.trans h₄⟩
      · obtain ⟨ω', h₁, h₂⟩ := ih'.2 ω h
        obtain ⟨ω'', h₃, h₄⟩ := ih.2 ω' h₁
        exact ⟨ω'', h₃, h₂.trans h₄⟩
  exact key.1 ω hw

end PlaneTangle
