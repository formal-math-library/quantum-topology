/-
Layered diagrams of directed strands and the framed tangles that they draw.
-/
import Canon.Diagram.RegularIsotopy
import Canon.Lemmas.Links2.Proofs.Diagram.LayeredIsotopy
import Canon.Lemmas.Tangle.Ribbon.CuspRelations

/-!
# Layered diagrams of directed strands

A diagram of directed strands without nodes is a sequence of crossings, cups and caps.  The
presented ribbon category `TangleB.RibbonCat` has the same pieces, so every diagram has a morphism
of this category.  Regular isotopy keeps it.  Conversely, diagrams with the same morphism are
related by regular isotopy and two moves of curls: a curl may change its side, and two curls of
opposite signs cancel.  This is Reidemeister's theorem for framed tangles.

The label `false` stands for a strand that runs upwards, `true` for one that runs downwards.

## Main definitions

* `TangleB.LayeredDiagram.curlRight`, `TangleB.LayeredDiagram.curlLeft`: the curls of a strand.
* `TangleB.LayeredDiagram.Isotopic`, `TangleB.LayeredDiagram.FramedIsotopic`: regular isotopy, and
  regular isotopy with the moves of curls.
* `TangleB.LayeredDiagram.layerSlab`, `TangleB.LayeredDiagram.slabLayer`: layers and slabs.

## Main results

* `TangleB.LayeredDiagram.isotopic_curlRight`, `TangleB.LayeredDiagram.isotopic_curlLeft`: a curl of
  a downward strand is a curl of an upward strand, turned around.
* `TangleB.LayeredDiagram.ofWord_eq_of_isotopic`: regular isotopy keeps the morphism.
* `TangleB.LayeredDiagram.framedIsotopic_of_ofWord_eq`: diagrams with the same morphism are framed
  isotopic.
-/

open CategoryTheory MonoidalCategory
open Autonomous.WordCat (Slab Gen Word homMk)
open Diagram.Layered Published2.Links.LayeredIsotopy

namespace TangleB.LayeredDiagram

/-- A layer of a diagram of directed strands without nodes. -/
abbrev StrandLayer : Type := Layer Bool PEmpty.{1}

/-- A sequence of layers that is a diagram of directed strands between two words. -/
abbrev IsDiagram : List Bool → List StrandLayer → List Bool → Prop :=
  IsPath not PEmpty.elim PEmpty.elim

variable {u w p q : List Bool} {D D' B C M M' : List StrandLayer}

/-- A diagram that is put together from parts. -/
theorem isDiagram_of_parts {s t : List Bool} (hB : IsDiagram u B (p ++ (s ++ q)))
    (hM : IsDiagram s M t) (hC : IsDiagram (p ++ (t ++ q)) C w) :
    IsDiagram u (B ++ M.map (Layer.whisker p q) ++ C) w := by
  rw [← List.append_assoc] at hB hC
  exact isPath_append.2 ⟨_, isPath_append.2 ⟨_, hB, isPath_whisker p q hM⟩, hC⟩

/-- The parts of a diagram below and above a given part. -/
theorem isDiagram_parts {s t : List Bool} (hM : IsDiagram s M t) (hne : M ≠ [])
    (h : IsDiagram u (B ++ M.map (Layer.whisker p q) ++ C) w) :
    IsDiagram u B (p ++ (s ++ q)) ∧ IsDiagram (p ++ (t ++ q)) C w := by
  rw [← List.append_assoc, ← List.append_assoc]
  obtain ⟨b, h₀, h₃⟩ := isPath_append.1 h
  obtain ⟨a, h₁, h₂⟩ := isPath_append.1 h₀
  obtain rfl : a = p ++ s ++ q := by
    cases M with
    | nil => exact absurd rfl hne
    | cons l M => exact h₂.1.trans (isPath_whisker p q hM).1.symm
  obtain rfl : b = p ++ t ++ q := isPath_unique h₂ (isPath_whisker p q hM)
  exact ⟨h₁, h₃⟩

/-- A part of a diagram may be replaced by another part between the same words. -/
theorem isDiagram_replace {s t : List Bool} (hM : IsDiagram s M t) (hne : M ≠ [])
    (hM' : IsDiagram s M' t) (h : IsDiagram u (B ++ M.map (Layer.whisker p q) ++ C) w) :
    IsDiagram u (B ++ M'.map (Layer.whisker p q) ++ C) w :=
  isDiagram_of_parts (isDiagram_parts hM hne h).1 hM' (isDiagram_parts hM hne h).2

/-! ### Regular isotopy -/

/-- The local moves of regular isotopy. -/
abbrev IsMove : List StrandLayer → List StrandLayer → Prop :=
  Move not PEmpty.elim PEmpty.elim

/-- Regularly isotopic diagrams between two words. -/
abbrev Isotopic (u w : List Bool) : List StrandLayer → List StrandLayer → Prop :=
  Generated not PEmpty.elim PEmpty.elim IsMove u w

/-- A move inside a diagram. -/
theorem Isotopic.step (hM : IsMove M M') (p q : List Bool) (B C : List StrandLayer)
    (h : IsDiagram u (B ++ M.map (Layer.whisker p q) ++ C) w)
    (h' : IsDiagram u (B ++ M'.map (Layer.whisker p q) ++ C) w) :
    Isotopic u w (B ++ M.map (Layer.whisker p q) ++ C) (B ++ M'.map (Layer.whisker p q) ++ C) :=
  ⟨h, h', .rel _ _ ⟨B, C, M, M', p, q, hM, rfl, rfl⟩⟩

/-- Two pieces side by side are met in either order. -/
theorem move_swap (g k : Piece Bool PEmpty.{1}) (m : List Bool) :
    IsMove [([], g, m ++ k.dom not PEmpty.elim), (g.cod not PEmpty.elim ++ m, k, [])]
      [(g.dom not PEmpty.elim ++ m, k, []), ([], g, m ++ k.cod not PEmpty.elim)] :=
  .inl ⟨g, k, m, rfl, rfl⟩

/-- A zig-zag is a straight strand. -/
theorem move_zig (x : Bool) : IsMove [([], .cup x, [x]), ([x], .cap x, [])] [] :=
  .inr (.inl ⟨x, rfl, rfl⟩)

/-- The other zig-zag is a straight strand. -/
theorem move_zag (x : Bool) : IsMove [([!x], .cup x, []), ([], .cap x, [!x])] [] :=
  .inr (.inr (.inl ⟨x, rfl, rfl⟩))

/-- A crossing is pushed through the turning point of a cap. -/
theorem move_cap (z x o : Bool) : IsMove [([!x], .cross z x o, []), ([], .cap x, [z])]
    [([], .cross (!x) z (!o), [x]), ([z], .cap x, [])] :=
  .inr (.inr (.inr (.inl ⟨z, x, o, rfl, rfl⟩)))

/-- A crossing is pushed through the turning point of a cup. -/
theorem move_cup (z x o : Bool) : IsMove [([z], .cup x, []), ([], .cross z x o, [!x])]
    [([], .cup x, [z]), ([x], .cross (!x) z (!o), [])] :=
  .inr (.inr (.inr (.inr (.inl ⟨z, x, o, rfl, rfl⟩))))

/-- A crossing and the crossing back cancel. -/
theorem move_cancel (x y o : Bool) :
    IsMove [([], .cross x y o, []), ([], .cross y x (!o), [])] [] :=
  .inr (.inr (.inr (.inr (.inr (.inl ⟨x, y, o, rfl, rfl⟩)))))

/-- Three strands, the first over the others and the second over the third, or the other way
round. -/
theorem move_braid (x y z o : Bool) :
    IsMove [([], .cross x y o, [z]), ([y], .cross x z o, []), ([], .cross y z o, [x])]
      [([x], .cross y z o, []), ([], .cross x z o, [y]), ([z], .cross x y o, [])] :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨x, y, z, o, rfl, rfl⟩))))))

/-- A strand over a cup moves from its left to its right. -/
theorem isotopic_cupRight (s t : Bool) : Isotopic [t] [s, !s, t]
    [([t], .cup s, []), ([], .cross t s true, [!s]), ([s], .cross t (!s) true, [])]
    [([], .cup s, [t])] :=
  (Isotopic.step (move_cup t s true) [] [] [] [([s], .cross t (!s) true, [])]
    ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩).trans
  (Isotopic.step (move_cancel (!s) t false) [s] [] [([], .cup s, [t])] []
    ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩)

/-- A strand under a cup moves from its right to its left. -/
theorem isotopic_cupLeft (s t : Bool) : Isotopic [t] [t, s, !s]
    [([], .cup s, [t]), ([s], .cross (!s) t true, []), ([], .cross s t true, [!s])]
    [([t], .cup s, [])] :=
  (Isotopic.step (move_cup t s false) [] [] [] [([], .cross s t true, [!s])]
    ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩).symm.trans
  (Isotopic.step (move_cancel t s false) [] [!s] [([t], .cup s, [])] []
    ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩)

/-- A strand over a cap moves from its left to its right. -/
theorem isotopic_capRight (s t : Bool) : Isotopic [t, !s, s] [t]
    [([], .cross t (!s) true, [s]), ([!s], .cross t s true, []), ([], .cap s, [t])]
    [([t], .cap s, [])] :=
  (Isotopic.step (move_cap t s true) [] [] [([], .cross t (!s) true, [s])] []
    ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩).trans
  (Isotopic.step (move_cancel t (!s) true) [] [s] [] [([t], .cap s, [])]
    ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩)

/-- A strand under a cap moves from its right to its left. -/
theorem isotopic_capLeft (s t : Bool) : Isotopic [!s, s, t] [t]
    [([!s], .cross s t true, []), ([], .cross (!s) t true, [s]), ([t], .cap s, [])]
    [([], .cap s, [t])] :=
  (Isotopic.step (move_cap t s false) [] [] [([!s], .cross s t true, [])] []
    ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩).symm.trans
  (Isotopic.step (move_cancel s t true) [!s] [] [] [([], .cap s, [t])]
    ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩)

/-- A crossing is a diagram. -/
theorem isDiagram_cross (a b o : Bool) : IsDiagram [a, b] [([], .cross a b o, [])] [b, a] :=
  ⟨rfl, rfl⟩

/-- A circle is a diagram. -/
theorem isDiagram_circle (a : Bool) : IsDiagram [] [([], .cup a, []), ([], .cap (!a), [])] [] := by
  cases a <;> exact ⟨rfl, rfl, rfl⟩

/-! ### Curls -/

/-- A curl of the strand `s` with its loop on the right.  Its crossing is positive when `o` is
true. -/
def curlRight (o s : Bool) : List StrandLayer :=
  [([s], .cup s, []), ([], .cross s s o, [!s]), ([s], .cap (!s), [])]

/-- A curl of the strand `s` with its loop on the left.  Its crossing is positive when `o` is
true. -/
def curlLeft (o s : Bool) : List StrandLayer :=
  [([], .cup (!s), [s]), ([!s], .cross s s o, []), ([], .cap s, [s])]

/-- A curl is a diagram. -/
theorem isDiagram_curlRight (o s : Bool) : IsDiagram [s] (curlRight o s) [s] := by
  cases s <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- A curl is a diagram. -/
theorem isDiagram_curlLeft (o s : Bool) : IsDiagram [s] (curlLeft o s) [s] := by
  cases s <;> exact ⟨rfl, rfl, rfl, rfl⟩

open Piece in
/-- A left curl of an upward strand, turned around, is a right curl of a downward strand. -/
theorem isotopic_curlRight (o : Bool) : Isotopic [true] [true]
    ([([true], cup false, [])] ++ (curlLeft o false).map (Layer.whisker [true] [true]) ++
      [([], cap false, [true])]) (curlRight o true) := by
  obtain ⟨o, rfl⟩ : ∃ o', o = !o' := ⟨!o, (Bool.not_not o).symm⟩
  refine (Isotopic.step (move_cap false false (!o)) [true] [true]
    [([true], cup false, []), ([true], cup true, [false, true])] [([], cap false, [true])]
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩).trans ?_
  rw [Bool.not_not]
  refine (Isotopic.step (move_swap (cap false) (cap false) []) [] [true]
    [([true], cup false, []), ([true], cup true, [false, true]),
      ([true], cross true false o, [false, true])] []
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩).symm.trans ?_
  refine (Isotopic.step (move_cap true false o) [] [false, true]
    [([true], cup false, []), ([true], cup true, [false, true])] [([], cap false, [true])]
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩).trans ?_
  refine (Isotopic.step (move_swap (cup true) (cup false) []) [true] [] []
    [([], cross true true (!o), [false, false, true]), ([true], cap false, [false, true]),
      ([], cap false, [true])]
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩).symm.trans ?_
  refine (Isotopic.step (move_swap (cross true true (!o)) (cup false) [false]) [] []
    [([true], cup true, [])] [([true], cap false, [false, true]), ([], cap false, [true])]
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩).symm.trans ?_
  refine (Isotopic.step (move_swap (cap false) (cup false) []) [true] []
    [([true], cup true, []), ([], cross true true (!o), [false])] [([], cap false, [true])]
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩).symm.trans ?_
  exact Isotopic.step (move_zag false) [] []
    [([true], cup true, []), ([], cross true true (!o), [false]), ([true], cap false, [])] []
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩

open Piece in
/-- A right curl of an upward strand, turned around, is a left curl of a downward strand. -/
theorem isotopic_curlLeft (o : Bool) : Isotopic [true] [true]
    ([([], cup true, [true])] ++ (curlRight o false).map (Layer.whisker [true] [true]) ++
      [([true], cap true, [])]) (curlLeft o true) := by
  obtain ⟨o, rfl⟩ : ∃ o', o = !o' := ⟨!o, (Bool.not_not o).symm⟩
  refine (Isotopic.step (move_cap false true o) [true] [true]
    [([], cup true, [true]), ([true, false], cup false, [true])] [([true], cap true, [])]
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩).symm.trans ?_
  refine (Isotopic.step (move_swap (cap true) (cap true) []) [true] []
    [([], cup true, [true]), ([true, false], cup false, [true]),
      ([true, false], cross false true o, [true])] []
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩).trans ?_
  obtain ⟨o, rfl⟩ : ∃ o', o = !o' := ⟨!o, (Bool.not_not o).symm⟩
  refine (Isotopic.step (move_cap true true o) [true, false] []
    [([], cup true, [true]), ([true, false], cup false, [true])] [([true], cap true, [])]
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩).symm.trans ?_
  refine (Isotopic.step (move_swap (cup true) (cup false) []) [] [true] []
    [([true, false, false], cross true true o, []), ([true, false], cap true, [true]),
      ([true], cap true, [])]
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩).trans ?_
  refine (Isotopic.step (move_swap (cup true) (cross true true o) [false]) [] []
    [([], cup false, [true])] [([true, false], cap true, [true]), ([true], cap true, [])]
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩).trans ?_
  refine (Isotopic.step (move_swap (cup true) (cap true) []) [] [true]
    [([], cup false, [true]), ([false], cross true true o, [])] [([true], cap true, [])]
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩).trans ?_
  rw [Bool.not_not]
  exact Isotopic.step (move_zig true) [] []
    [([], cup false, [true]), ([false], cross true true o, []), ([], cap true, [true])] []
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩

/-! ### Framed isotopy -/

/-- The moves of framed diagrams: those of regular isotopy, the change of the side of a curl, and
the removal of two curls of opposite signs. -/
def FramedMove (M M' : List StrandLayer) : Prop :=
  IsMove M M' ∨ ∃ o s, M = curlLeft o s ∧ M' = curlRight o s ∨
    M = curlRight o s ++ curlRight (!o) s ∧ M' = []

/-- Framed isotopic diagrams between two words. -/
abbrev FramedIsotopic (u w : List Bool) : List StrandLayer → List StrandLayer → Prop :=
  Generated not PEmpty.elim PEmpty.elim FramedMove u w

/-- Regularly isotopic diagrams are framed isotopic. -/
theorem FramedIsotopic.of_isotopic (h : Isotopic u w D D') : FramedIsotopic u w D D' :=
  h.mono fun _ _ => .inl

/-- A curl may change its side. -/
theorem framedIsotopic_curl (o s : Bool) : FramedIsotopic [s] [s] (curlLeft o s) (curlRight o s) :=
  .of_move (.inr ⟨o, s, .inl ⟨rfl, rfl⟩⟩) (isDiagram_curlLeft o s) (isDiagram_curlRight o s)

/-- Two curls of opposite signs cancel. -/
theorem framedIsotopic_curls (o s : Bool) :
    FramedIsotopic [s] [s] (curlRight o s ++ curlRight (!o) s) [] :=
  .of_move (.inr ⟨o, s, .inr ⟨rfl, rfl⟩⟩)
    (isPath_append.2 ⟨_, isDiagram_curlRight o s, isDiagram_curlRight (!o) s⟩) rfl

/-- Framed isotopies one above the other. -/
theorem FramedIsotopic.append {v : List Bool} (h : FramedIsotopic u v D D')
    (h' : FramedIsotopic v w M M') : FramedIsotopic u w (D ++ M) (D' ++ M') := by
  have e : (Layer.whisker [] [] : StrandLayer → StrandLayer) = id :=
    funext fun l => by simp [Layer.whisker]
  have h₁ := h.inside (B := []) (C := M) (w := u) (w' := w) (p := []) (q := []) (by simp [IsPath])
    (by simpa using h'.1)
  have h₂ := h'.inside (B := D') (C := []) (w := u) (w' := w) (p := []) (q := [])
    (by simpa using h.2.1) (by simp [IsPath])
  rw [e] at h₁ h₂
  simp only [List.map_id, List.nil_append, List.append_nil] at h₁ h₂
  exact h₁.trans h₂

/-- A framed isotopy beside further strands. -/
theorem FramedIsotopic.whisker (h : FramedIsotopic u w D D') (p q : List Bool) :
    FramedIsotopic (p ++ u ++ q) (p ++ w ++ q) (D.map (Layer.whisker p q))
      (D'.map (Layer.whisker p q)) := by
  simpa using h.inside (B := []) (C := []) (p := p) (q := q) rfl rfl

/-! ### Layers and slabs -/

/-- The crossing, cup or cap of framed tangles as a piece of a diagram. -/
def genPiece : Gen RibbonCat.sig → Piece Bool PEmpty.{1}
  | .box (o, x, y) => .cross x y o
  | .cup x => .cup x
  | .cap x => .cap x

/-- The slab of framed tangles as a layer of a diagram. -/
def slabLayer (s : Slab RibbonCat.sig) : StrandLayer :=
  (s.left, genPiece s.gen, s.right)

/-- A piece of a diagram as a crossing, cup or cap of framed tangles. -/
def pieceGen : Piece Bool PEmpty.{1} → Gen RibbonCat.sig
  | .inl e => e.elim
  | .inr (.inl x) => .cap x
  | .inr (.inr (.inl x)) => .cup x
  | .inr (.inr (.inr (x, y, o))) => .box (o, x, y)

/-- A layer of a diagram as a slab of framed tangles. -/
def layerSlab (l : StrandLayer) : Slab RibbonCat.sig :=
  ⟨l.1, pieceGen l.2.1, l.2.2⟩

theorem dom_genPiece (g : Gen RibbonCat.sig) : (genPiece g).dom not PEmpty.elim = g.dom := by
  rcases g with ⟨o, x, y⟩ | x | x <;> rfl

theorem cod_genPiece (g : Gen RibbonCat.sig) : (genPiece g).cod not PEmpty.elim = g.cod := by
  rcases g with ⟨o, x, y⟩ | x | x <;> rfl

theorem genPiece_pieceGen (g : Piece Bool PEmpty.{1}) : genPiece (pieceGen g) = g := by
  rcases g with e | x | x | ⟨x, y, o⟩
  · exact e.elim
  all_goals rfl

theorem pieceGen_genPiece (g : Gen RibbonCat.sig) : pieceGen (genPiece g) = g := by
  rcases g with ⟨o, x, y⟩ | x | x <;> rfl

/-- A diagram is the diagram of its slabs. -/
theorem map_slabLayer_map_layerSlab (D : List StrandLayer) :
    (D.map layerSlab).map slabLayer = D := by
  simp [Function.comp_def, slabLayer, layerSlab, genPiece_pieceGen]

/-- A word of slabs is the word of its layers. -/
theorem map_layerSlab_map_slabLayer (W : List (Slab RibbonCat.sig)) :
    (W.map slabLayer).map layerSlab = W := by
  simp [Function.comp_def, slabLayer, layerSlab, pieceGen_genPiece]

/-- Slabs form a path when their layers form a diagram. -/
theorem isDiagram_map_slabLayer {W : List (Slab RibbonCat.sig)} :
    IsDiagram u (W.map slabLayer) w ↔ Autonomous.WordCat.IsPath u W w := by
  induction W generalizing u with
  | nil => rfl
  | cons s W ih =>
    have e : (slabLayer s).dom not PEmpty.elim = s.src := by
      simp [Slab.src, slabLayer, Layer.dom, dom_genPiece]
    have e' : (slabLayer s).cod not PEmpty.elim = s.tgt := by
      simp [Slab.tgt, slabLayer, Layer.cod, cod_genPiece]
    exact and_congr (by rw [e]) (by rw [e']; exact ih)

/-- The slabs of a diagram form a path. -/
theorem isPath_map_layerSlab (h : IsDiagram u D w) :
    Autonomous.WordCat.IsPath u (D.map layerSlab) w :=
  isDiagram_map_slabLayer.1 (by rwa [map_slabLayer_map_layerSlab])

/-! ### Regular isotopy keeps the morphism -/

/-- The moves of regular isotopy keep the morphism of the presented ribbon category. -/
theorem ofWord_eq_of_isMove (hm : IsMove M M')
    (h : Autonomous.WordCat.IsPath u (M.map layerSlab) w)
    (h' : Autonomous.WordCat.IsPath u (M'.map layerSlab) w) :
    RibbonCat.ofWord _ h = RibbonCat.ofWord _ h' := by
  rcases hm with ⟨g, k, m, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨z, x, o, rfl, rfl⟩ |
    ⟨z, x, o, rfl, rfl⟩ | ⟨x, y, o, rfl, rfl⟩ | ⟨x, y, z, o, rfl, rfl⟩ | ⟨-, e, -⟩
  · have e : ([([], g, m ++ k.dom not PEmpty.elim), (g.cod not PEmpty.elim ++ m, k, [])] :
        List StrandLayer).map layerSlab = [⟨[], pieceGen g, m ++ ((pieceGen k).dom ++ [])⟩,
          ⟨[] ++ ((pieceGen g).cod ++ m), pieceGen k, []⟩] := by
      simp [layerSlab, ← dom_genPiece, ← cod_genPiece, genPiece_pieceGen]
    have e' : ([(g.dom not PEmpty.elim ++ m, k, []), ([], g, m ++ k.cod not PEmpty.elim)] :
        List StrandLayer).map layerSlab = [⟨[] ++ ((pieceGen g).dom ++ m), pieceGen k, []⟩,
          ⟨[], pieceGen g, m ++ ((pieceGen k).cod ++ [])⟩] := by
      simp [layerSlab, ← dom_genPiece, ← cod_genPiece, genPiece_pieceGen]
    exact (RibbonCat.ofWord_congr e h (e ▸ h)).trans ((RibbonCat.ofWord_interchange [] m []
      (pieceGen g) (pieceGen k) (e ▸ h) (e' ▸ h')).trans
        (RibbonCat.ofWord_congr e' h' (e' ▸ h')).symm)
  · exact RibbonCat.ofWord_zig x h h'
  · exact RibbonCat.ofWord_zag x h h'
  · cases o
    · exact (RibbonCat.ofWord_cross_cap true x z h' h).symm
    · exact (RibbonCat.ofWord_cross_cap false x z h' h).symm
  · exact RibbonCat.ofWord_cup_cross o x z h h'
  · exact RibbonCat.ofWord_cross_cross o x y h h'
  · exact RibbonCat.ofWord_braid o o o x y z (by cases o <;> simp) h h'
  · exact e.elim

/-- **Regular isotopy keeps the morphism** of the presented ribbon category. -/
theorem ofWord_eq_of_isotopic (h : Isotopic u w D D') :
    RibbonCat.ofWord _ (isPath_map_layerSlab h.1) =
      RibbonCat.ofWord _ (isPath_map_layerSlab h.2.1) := by
  obtain ⟨h₁, h₂, h⟩ := h
  suffices ∀ D D' : {D : List StrandLayer // IsDiagram u D w}, Relation.EqvGen _ D D' →
      RibbonCat.ofWord _ (isPath_map_layerSlab D.2) =
        RibbonCat.ofWord _ (isPath_map_layerSlab D'.2) from this _ _ h
  intro D D' h
  induction h with
  | rel D D' h =>
    obtain ⟨⟨D, hD⟩, ⟨D', hD'⟩⟩ := D, D'
    obtain ⟨B, C, M, M', p, q, hm, rfl, rfl⟩ := h
    have e (M : List StrandLayer) : (B ++ M.map (Layer.whisker p q) ++ C).map layerSlab =
        B.map layerSlab ++ ((M.map layerSlab).map (Slab.addLeft p ∘ Slab.addRight q) ++
          C.map layerSlab) := by
      simp [layerSlab, Layer.whisker, Slab.addLeft, Slab.addRight, Function.comp_def]
    exact (RibbonCat.ofWord_congr (e M) _ (e M ▸ isPath_map_layerSlab hD)).trans
      ((RibbonCat.ofWord_eq_of_window _ _ fun _ _ k k' => ofWord_eq_of_isMove hm k k').trans
        (RibbonCat.ofWord_congr (e M') _ (e M' ▸ isPath_map_layerSlab hD')).symm)
  | refl D => rfl
  | symm D D' _ ih => exact ih.symm
  | trans D D' D'' _ _ ih ih' => exact ih.trans ih'

/-! ### Diagrams with the same morphism are framed isotopic -/

/-- A basic relation of words is a regular isotopy. -/
theorem framedIsotopic_of_basic {W W' : List (Slab RibbonCat.sig)}
    (h : Autonomous.WordCat.Basic W W') (hW : Autonomous.WordCat.IsPath u W w) :
    FramedIsotopic u w (W.map slabLayer) (W'.map slabLayer) := by
  refine ⟨isDiagram_map_slabLayer.2 hW, isDiagram_map_slabLayer.2 (h.isPath hW), .rel _ _ ?_⟩
  cases h with
  | interchange l m r g g' =>
    refine ⟨[], [], _, _, l, r, .inl (move_swap (genPiece g) (genPiece g') m), ?_, ?_⟩ <;>
      simp [slabLayer, Layer.whisker, dom_genPiece, cod_genPiece]
  | zig l r x =>
    refine ⟨[], [], _, _, l, r, .inl (move_zig x), ?_, ?_⟩ <;>
      simp [slabLayer, Layer.whisker, genPiece]
  | zag l r x =>
    refine ⟨[], [], _, _, l, r, .inl (move_zag x), ?_, ?_⟩ <;>
      simp [slabLayer, Layer.whisker, genPiece]

/-- Words with the same class are framed isotopic. -/
theorem framedIsotopic_of_homMk_eq {X Y : RibbonCat.Diag} {W W' : Word X Y}
    (e : homMk W = homMk W') :
    FramedIsotopic X.as Y.as (W.slabs.map slabLayer) (W'.slabs.map slabLayer) := by
  have h : Relation.EqvGen (Word.Rel (X := X) (Y := Y)) W W' := Quot.eqvGen_exact e
  clear e
  induction h with
  | rel W W' h =>
    obtain ⟨⟨W, hW⟩, ⟨W', hW'⟩⟩ := W, W'
    obtain ⟨p, q, h⟩ : Autonomous.WordCat.Step W W' := h
    obtain ⟨a, h₁, h₂⟩ := Autonomous.WordCat.isPath_append_iff.1 hW
    obtain ⟨b, h₃, h₄⟩ := Autonomous.WordCat.isPath_append_iff.1 h₂
    simp only [List.map_append]
    exact .append (.refl (isDiagram_map_slabLayer.2 h₁))
      (.append (framedIsotopic_of_basic h h₃) (.refl (isDiagram_map_slabLayer.2 h₄)))
  | refl W => exact .refl (isDiagram_map_slabLayer.2 W.isPath)
  | symm W W' _ ih => exact ih.symm
  | trans W W' W'' _ _ ih ih' => exact ih.trans ih'

/-- A right curl as a word of slabs. -/
def curlRightWord (o s : Bool) : Word (RibbonCat.Diag.pt s) (RibbonCat.Diag.pt s) where
  slabs := [⟨[s], .cup s, []⟩, ⟨[], .box (o, s, s), [!s]⟩, ⟨[s], .cap (!s), []⟩]
  isPath := isPath_map_layerSlab (isDiagram_curlRight o s)

/-- A left curl as a word of slabs. -/
def curlLeftWord (o s : Bool) : Word (RibbonCat.Diag.pt s) (RibbonCat.Diag.pt s) where
  slabs := [⟨[], .cup (!s), [s]⟩, ⟨[!s], .box (o, s, s), []⟩, ⟨[], .cap s, [s]⟩]
  isPath := isPath_map_layerSlab (isDiagram_curlLeft o s)

theorem homMk_curlRightWord (o s : Bool) :
    homMk (curlRightWord o s) = RibbonCat.Diag.curlR o s := by
  cases s <;> rfl

theorem homMk_curlLeftWord (o s : Bool) :
    homMk (curlLeftWord o s) = RibbonCat.Diag.curlL o s := by
  cases s <;> rfl

/-- The relations of the presented ribbon category are framed isotopies of diagrams. -/
theorem exists_framedIsotopic_of_rel {X Y : RibbonCat.Diag} {f g : X ⟶ Y}
    (h : RibbonCat.Rel f g) : ∃ W W' : Word X Y, homMk W = f ∧ homMk W' = g ∧
      FramedIsotopic X.as Y.as (W.slabs.map slabLayer) (W'.slabs.map slabLayer) := by
  cases h with
  | inv o s t =>
    exact ⟨⟨[⟨[], .box (o, s, t), []⟩, ⟨[], .box (!o, t, s), []⟩], rfl, rfl, rfl⟩, ⟨[], rfl⟩,
      rfl, rfl, .of_move (.inl (move_cancel s t o)) ⟨rfl, rfl, rfl⟩ rfl⟩
  | yangBaxter s t u =>
    exact ⟨⟨[⟨[], .box (true, s, t), [u]⟩, ⟨[t], .box (true, s, u), []⟩,
        ⟨[], .box (true, t, u), [s]⟩], rfl, rfl, rfl, rfl⟩,
      ⟨[⟨[s], .box (true, t, u), []⟩, ⟨[], .box (true, s, u), [t]⟩, ⟨[u], .box (true, s, t), []⟩],
        rfl, rfl, rfl, rfl⟩, rfl, rfl,
      .of_move (.inl (move_braid s t u true)) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩⟩
  | cupRight s t =>
    exact ⟨⟨[⟨[t], .cup s, []⟩, ⟨[], .box (true, t, s), [!s]⟩, ⟨[s], .box (true, t, !s), []⟩],
      rfl, rfl, rfl, rfl⟩, ⟨[⟨[], .cup s, [t]⟩], rfl, rfl⟩, rfl, rfl,
      .of_isotopic (isotopic_cupRight s t)⟩
  | cupLeft s t =>
    exact ⟨⟨[⟨[], .cup s, [t]⟩, ⟨[s], .box (true, !s, t), []⟩, ⟨[], .box (true, s, t), [!s]⟩],
      rfl, rfl, rfl, rfl⟩, ⟨[⟨[t], .cup s, []⟩], rfl, rfl⟩, rfl, rfl,
      .of_isotopic (isotopic_cupLeft s t)⟩
  | capRight s t =>
    exact ⟨⟨[⟨[], .box (true, t, !s), [s]⟩, ⟨[!s], .box (true, t, s), []⟩, ⟨[], .cap s, [t]⟩],
      rfl, rfl, rfl, rfl⟩, ⟨[⟨[t], .cap s, []⟩], rfl, rfl⟩, rfl, rfl,
      .of_isotopic (isotopic_capRight s t)⟩
  | capLeft s t =>
    exact ⟨⟨[⟨[!s], .box (true, s, t), []⟩, ⟨[], .box (true, !s, t), [s]⟩, ⟨[t], .cap s, []⟩],
      rfl, rfl, rfl, rfl⟩, ⟨[⟨[], .cap s, [t]⟩], rfl, rfl⟩, rfl, rfl,
      .of_isotopic (isotopic_capLeft s t)⟩
  | curlL_pos s =>
    exact ⟨_, _, homMk_curlLeftWord true s, homMk_curlRightWord true s, framedIsotopic_curl true s⟩
  | curlL_neg s =>
    exact ⟨_, _, homMk_curlLeftWord false s, homMk_curlRightWord false s,
      framedIsotopic_curl false s⟩
  | curlR_pos_neg s =>
    exact ⟨(curlRightWord true s).comp (curlRightWord false s), ⟨[], rfl⟩,
      congrArg₂ (· ≫ ·) (homMk_curlRightWord true s) (homMk_curlRightWord false s), rfl,
      framedIsotopic_curls true s⟩
  | curlR_neg_pos s =>
    exact ⟨(curlRightWord false s).comp (curlRightWord true s), ⟨[], rfl⟩,
      congrArg₂ (· ≫ ·) (homMk_curlRightWord false s) (homMk_curlRightWord true s), rfl,
      framedIsotopic_curls false s⟩

/-- The consequences of the relations are framed isotopies of diagrams. -/
theorem exists_framedIsotopic_of_closure {X Y : RibbonCat.Diag} {f g : X ⟶ Y}
    (h : MonoidalQuotient.Closure RibbonCat.Rel f g) :
    ∃ W W' : Word X Y, homMk W = f ∧ homMk W' = g ∧
      FramedIsotopic X.as Y.as (W.slabs.map slabLayer) (W'.slabs.map slabLayer) := by
  induction h with
  | of h => exact exists_framedIsotopic_of_rel h
  | whiskerLeft Z _ ih =>
    obtain ⟨W, W', rfl, rfl, h⟩ := ih
    refine ⟨W.whiskerLeft Z, W'.whiskerLeft Z, rfl, rfl, ?_⟩
    simpa [Autonomous.WordCat.tensor_as, Word.whiskerLeft, slabLayer, Layer.whisker, Slab.addLeft,
      Function.comp_def] using h.whisker Z.as []
  | whiskerRight Z _ ih =>
    obtain ⟨W, W', rfl, rfl, h⟩ := ih
    refine ⟨W.whiskerRight Z, W'.whiskerRight Z, rfl, rfl, ?_⟩
    simpa [Autonomous.WordCat.tensor_as, Word.whiskerRight, slabLayer, Layer.whisker,
      Slab.addRight, Function.comp_def] using h.whisker [] Z.as
  | comp_left f _ ih =>
    obtain ⟨W, W', rfl, rfl, h⟩ := ih
    induction f using Autonomous.WordCat.hom_induction with
    | h V =>
      refine ⟨V.comp W, V.comp W', rfl, rfl, ?_⟩
      simp only [Word.comp, List.map_append]
      exact .append (.refl (isDiagram_map_slabLayer.2 V.isPath)) h
  | comp_right g _ ih =>
    obtain ⟨W, W', rfl, rfl, h⟩ := ih
    induction g using Autonomous.WordCat.hom_induction with
    | h V =>
      refine ⟨W.comp V, W'.comp V, rfl, rfl, ?_⟩
      simp only [Word.comp, List.map_append]
      exact .append h (.refl (isDiagram_map_slabLayer.2 V.isPath))

/-- **Reidemeister's theorem for framed tangles**: diagrams with the same morphism of the presented
ribbon category are framed isotopic. -/
theorem framedIsotopic_of_ofWord_eq (h : IsDiagram u D w) (h' : IsDiagram u D' w)
    (e : RibbonCat.ofWord _ (isPath_map_layerSlab h) =
      RibbonCat.ofWord _ (isPath_map_layerSlab h')) : FramedIsotopic u w D D' := by
  have key : ∀ {X Y : RibbonCat.Diag} {f g : X ⟶ Y},
      Relation.EqvGen (@MonoidalQuotient.Closure _ _ _ RibbonCat.Rel X Y) f g →
      ∀ W W' : Word X Y, homMk W = f → homMk W' = g →
        FramedIsotopic X.as Y.as (W.slabs.map slabLayer) (W'.slabs.map slabLayer) := by
    intro X Y f g hfg
    induction hfg with
    | rel f g h =>
      intro W W' ef eg
      obtain ⟨V, V', ef', eg', hV⟩ := exists_framedIsotopic_of_closure h
      exact ((framedIsotopic_of_homMk_eq (ef.trans ef'.symm)).trans hV).trans
        (framedIsotopic_of_homMk_eq (eg'.trans eg.symm))
    | refl f => exact fun W W' ef eg => framedIsotopic_of_homMk_eq (ef.trans eg.symm)
    | symm f g _ ih => exact fun W W' ef eg => (ih W' W eg ef).symm
    | trans f g k _ _ ih ih' =>
      intro W W' ef ek
      induction g using Autonomous.WordCat.hom_induction with
      | h V => exact (ih W V ef rfl).trans (ih' V W' rfl ek)
  have := key (Quot.eqvGen_exact e) ⟨_, isPath_map_layerSlab h⟩ ⟨_, isPath_map_layerSlab h'⟩
    rfl rfl
  rwa [map_slabLayer_map_layerSlab, map_slabLayer_map_layerSlab] at this

end TangleB.LayeredDiagram
