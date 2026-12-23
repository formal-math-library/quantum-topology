/-
Words of simple tangles up to local replacements: stacking, vertical strands beside, and steps in
context.
-/
import Canon.Published3.Tangle.DualEnds
import Canon.Published3.Tangle.SlicedIsotopy
import Canon.Published3.Tangle.SlicedTangleOperations

/-!
# Words of simple tangles up to local replacements

For a set `R` of local replacements, `WordEquivalent R bot top s w w' t` says that the words `w` and
`w'` are diagrams from `s` to `t` and are equivalent under `R`.  The relation is compatible with
stacking and with vertical strands beside the diagrams.
-/

universe u v

namespace Published3

open Diagram.Layered

variable {I : Type u} {K : Type v} {bot top : K → List (TangleEnd I)}
  {R R' : List (SimpleTangle I K) → List (SimpleTangle I K) → Prop}

namespace SlicedWord

/-- A word that consists of two words is a diagram exactly when the two are. -/
theorem isPath_append_iff {w w' : List (SimpleTangle I K)} {s t : List (TangleEnd I)} :
    IsPath TangleEnd.flip bot top s (w ++ w') t ↔ ∃ r, IsPath TangleEnd.flip bot top s w r ∧
      IsPath TangleEnd.flip bot top r w' t := by
  constructor
  · intro h
    induction w generalizing s with
    | nil => exact ⟨s, rfl, h⟩
    | cons l w ih =>
      obtain ⟨r, h₁, h₂⟩ := ih h.2
      exact ⟨r, ⟨h.1, h₁⟩, h₂⟩
  · rintro ⟨r, h₁, h₂⟩
    exact SlicedTangle.isPath_append h₁ h₂

/-- The ends below a word and the word determine the ends above it. -/
theorem isPath_unique {w : List (SimpleTangle I K)} {s t t' : List (TangleEnd I)}
    (h : IsPath TangleEnd.flip bot top s w t) (h' : IsPath TangleEnd.flip bot top s w t') :
    t = t' := by
  induction w generalizing s with
  | nil => exact Eq.trans (Eq.symm h) h'
  | cons l w ih => exact ih h.2 h'.2

/-- The ends above a word and the word determine the ends below it. -/
theorem isPath_unique_bottom {w : List (SimpleTangle I K)} {s s' t : List (TangleEnd I)}
    (h : IsPath TangleEnd.flip bot top s w t) (h' : IsPath TangleEnd.flip bot top s' w t) :
    s = s' := by
  cases w with
  | nil => exact Eq.trans h (Eq.symm h')
  | cons l w => exact h.1.trans h'.1.symm

/-- A word beside vertical strands is a diagram only if the word itself is. -/
theorem exists_isPath_of_whisker {w : List (SimpleTangle I K)} {p q s t : List (TangleEnd I)}
    (h : IsPath TangleEnd.flip bot top (p ++ s ++ q) (w.map (Layer.whisker p q)) t) :
    ∃ r, t = p ++ r ++ q ∧ IsPath TangleEnd.flip bot top s w r := by
  induction w generalizing s with
  | nil => exact ⟨s, Eq.symm h, rfl⟩
  | cons l w ih =>
    obtain ⟨h₁, h₂⟩ := h
    have e : s = l.dom TangleEnd.flip bot := by
      have h₃ : p ++ s ++ q = p ++ l.dom TangleEnd.flip bot ++ q := by
        rw [h₁]
        simp [Layer.dom, Layer.whisker]
      exact List.append_cancel_left (List.append_cancel_right h₃)
    have e' : (Layer.whisker p q l).cod TangleEnd.flip top =
        p ++ l.cod TangleEnd.flip top ++ q := by
      simp [Layer.cod, Layer.whisker]
    rw [e'] at h₂
    obtain ⟨r, hr, h⟩ := ih h₂
    exact ⟨r, hr, e, h⟩

/-- Vertical strands on both sides of vertical strands on both sides of a simple tangle. -/
theorem whisker_whisker (p q p' q' : List (TangleEnd I)) (l : SimpleTangle I K) :
    Layer.whisker p q (Layer.whisker p' q' l) = Layer.whisker (p ++ p') (q' ++ q) l := by
  simp [Layer.whisker]

/-- No vertical strands beside a word. -/
theorem map_whisker_nil (w : List (SimpleTangle I K)) :
    w.map (Layer.whisker [] []) = w := by
  have h : Layer.whisker [] [] = (id : SimpleTangle I K → SimpleTangle I K) := by
    funext l
    simp [Layer.whisker]
  rw [h, List.map_id]

/-- Vertical strands on both sides of vertical strands on both sides of a word. -/
theorem map_whisker_map_whisker (p q p' q' : List (TangleEnd I)) (w : List (SimpleTangle I K)) :
    (w.map (Layer.whisker p' q')).map (Layer.whisker p q) =
      w.map (Layer.whisker (p ++ p') (q' ++ q)) := by
  rw [List.map_map]
  exact List.map_congr_left fun l _ => whisker_whisker p q p' q' l

end SlicedWord

open SlicedWord

/-- One replacement inside a longer word. -/
theorem LocalStep.append {w w' : List (SimpleTangle I K)} (h : LocalStep R w w')
    (A D : List (SimpleTangle I K)) : LocalStep R (A ++ w ++ D) (A ++ w' ++ D) := by
  obtain ⟨B, C, M, M', p, q, hR, rfl, rfl⟩ := h
  exact ⟨A ++ B, C ++ D, M, M', p, q, hR, by simp, by simp⟩

/-- One replacement beside vertical strands. -/
theorem LocalStep.whisker {w w' : List (SimpleTangle I K)} (h : LocalStep R w w')
    (p q : List (TangleEnd I)) :
    LocalStep R (w.map (Layer.whisker p q)) (w'.map (Layer.whisker p q)) := by
  obtain ⟨B, C, M, M', p', q', hR, rfl, rfl⟩ := h
  exact ⟨B.map (Layer.whisker p q), C.map (Layer.whisker p q), M, M', p ++ p', q' ++ q, hR,
    by rw [List.map_append, List.map_append, map_whisker_map_whisker],
    by rw [List.map_append, List.map_append, map_whisker_map_whisker]⟩

/-- A replacement of `R` is one step. -/
theorem LocalStep.of_rel {M M' : List (SimpleTangle I K)} (h : R M M') : LocalStep R M M' :=
  ⟨[], [], M, M', [], [], h, by simp [map_whisker_nil], by simp [map_whisker_nil]⟩

/-- More replacements allow more steps. -/
theorem LocalStep.mono (hR : ∀ M M', R M M' → R' M M') {w w' : List (SimpleTangle I K)}
    (h : LocalStep R w w') : LocalStep R' w w' := by
  obtain ⟨B, C, M, M', p, q, h, h₁, h₂⟩ := h
  exact ⟨B, C, M, M', p, q, hR _ _ h, h₁, h₂⟩

namespace SlicedTangle.LocallyEquivalent

variable {s t r : List (TangleEnd I)}

/-- Every diagram is equivalent to itself. -/
theorem refl (T : SlicedTangle bot top s t) : LocallyEquivalent R T T :=
  Relation.EqvGen.refl T

/-- The equivalence is symmetric. -/
theorem symm {T T' : SlicedTangle bot top s t} (h : LocallyEquivalent R T T') :
    LocallyEquivalent R T' T :=
  Relation.EqvGen.symm _ _ h

/-- The equivalence is transitive. -/
theorem trans {T T' T'' : SlicedTangle bot top s t} (h : LocallyEquivalent R T T')
    (h' : LocallyEquivalent R T' T'') : LocallyEquivalent R T T'' :=
  Relation.EqvGen.trans _ _ _ h h'

/-- One replacement gives equivalent diagrams. -/
theorem of_step {T T' : SlicedTangle bot top s t} (h : LocalStep R T.1 T'.1) :
    LocallyEquivalent R T T' :=
  Relation.EqvGen.rel _ _ h

/-- An operation on diagrams that carries steps to steps carries equivalent diagrams to equivalent
diagrams. -/
theorem map {s' t' : List (TangleEnd I)} {f : SlicedTangle bot top s t → SlicedTangle bot top s' t'}
    (hf : ∀ T T', LocalStep R T.1 T'.1 → LocalStep R' (f T).1 (f T').1)
    {T T' : SlicedTangle bot top s t} (h : LocallyEquivalent R T T') :
    LocallyEquivalent R' (f T) (f T') := by
  induction h with
  | rel T T' h => exact of_step (hf _ _ h)
  | refl T => exact refl _
  | symm T T' _ ih => exact ih.symm
  | trans T T' T'' _ _ ih ih' => exact ih.trans ih'

/-- More replacements give a coarser equivalence. -/
theorem mono (hR : ∀ M M', R M M' → R' M M') {T T' : SlicedTangle bot top s t}
    (h : LocallyEquivalent R T T') : LocallyEquivalent R' T T' :=
  h.map (f := fun T => T) fun _ _ h => h.mono hR

/-- Stacks of equivalent diagrams are equivalent. -/
theorem comp {T T' : SlicedTangle bot top s t} {S S' : SlicedTangle bot top t r}
    (h : LocallyEquivalent R T T') (h' : LocallyEquivalent R S S') :
    LocallyEquivalent R (T.comp S) (T'.comp S') :=
  (h.map (f := fun T => T.comp S) fun _ _ h => by
      simpa [SlicedTangle.comp] using h.append [] S.1).trans
    (h'.map (f := fun S => T'.comp S) fun _ _ h => by
      simpa [SlicedTangle.comp] using h.append T'.1 [])

/-- Equivalent diagrams stay equivalent with vertical strands on their left. -/
theorem whiskerLeft (p : List (TangleEnd I)) {T T' : SlicedTangle bot top s t}
    (h : LocallyEquivalent R T T') : LocallyEquivalent R (T.whiskerLeft p) (T'.whiskerLeft p) :=
  h.map (f := SlicedTangle.whiskerLeft p) fun _ _ h => h.whisker p []

/-- Equivalent diagrams stay equivalent with vertical strands on their right. -/
theorem whiskerRight {T T' : SlicedTangle bot top s t} (h : LocallyEquivalent R T T')
    (q : List (TangleEnd I)) : LocallyEquivalent R (T.whiskerRight q) (T'.whiskerRight q) :=
  h.map (f := fun T => SlicedTangle.whiskerRight T q) fun _ _ h => h.whisker [] q

/-- Equivalent diagrams side by side are equivalent. -/
theorem tensor {s' t' : List (TangleEnd I)} {T T' : SlicedTangle bot top s t}
    {S S' : SlicedTangle bot top s' t'} (h : LocallyEquivalent R T T')
    (h' : LocallyEquivalent R S S') : LocallyEquivalent R (T.tensor S) (T'.tensor S') :=
  (h.whiskerRight s').comp (h'.whiskerLeft t)

end SlicedTangle.LocallyEquivalent

/-- The words `w` and `w'` of simple tangles are diagrams from `s` to `t`, and they are equivalent
under the local replacements `R`. -/
def WordEquivalent (R : List (SimpleTangle I K) → List (SimpleTangle I K) → Prop)
    (bot top : K → List (TangleEnd I)) (s : List (TangleEnd I)) (w w' : List (SimpleTangle I K))
    (t : List (TangleEnd I)) : Prop :=
  ∃ (h : IsPath TangleEnd.flip bot top s w t) (h' : IsPath TangleEnd.flip bot top s w' t),
    SlicedTangle.LocallyEquivalent R (⟨w, h⟩ : SlicedTangle bot top s t) ⟨w', h'⟩

namespace WordEquivalent

variable {s t r : List (TangleEnd I)} {w w' w'' v v' : List (SimpleTangle I K)}

/-- The first word is a diagram. -/
theorem isPath (h : WordEquivalent R bot top s w w' t) : IsPath TangleEnd.flip bot top s w t :=
  h.1

/-- The second word is a diagram. -/
theorem isPath' (h : WordEquivalent R bot top s w w' t) : IsPath TangleEnd.flip bot top s w' t :=
  h.2.1

/-- A word that is a diagram is equivalent to itself. -/
theorem refl (h : IsPath TangleEnd.flip bot top s w t) : WordEquivalent R bot top s w w t :=
  ⟨h, h, .refl _⟩

/-- The relation is symmetric. -/
theorem symm (h : WordEquivalent R bot top s w w' t) : WordEquivalent R bot top s w' w t :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- The relation is transitive. -/
theorem trans (h : WordEquivalent R bot top s w w' t) (h' : WordEquivalent R bot top s w' w'' t) :
    WordEquivalent R bot top s w w'' t :=
  ⟨h.1, h'.2.1, h.2.2.trans h'.2.2⟩

/-- Two words that are diagrams with the same ends and differ by a replacement are equivalent. -/
theorem of_rel (hR : R w w') (h : IsPath TangleEnd.flip bot top s w t)
    (h' : IsPath TangleEnd.flip bot top s w' t) : WordEquivalent R bot top s w w' t :=
  ⟨h, h', .of_step (.of_rel hR)⟩

/-- A replacement inside a word, beside vertical strands. -/
theorem replace {M M' : List (SimpleTangle I K)} (hR : R M M') (B C : List (SimpleTangle I K))
    (p q : List (TangleEnd I)) (hw : w = B ++ M.map (Layer.whisker p q) ++ C)
    (hw' : w' = B ++ M'.map (Layer.whisker p q) ++ C) (h : IsPath TangleEnd.flip bot top s w t)
    (h' : IsPath TangleEnd.flip bot top s w' t) : WordEquivalent R bot top s w w' t :=
  ⟨h, h', .of_step ⟨B, C, M, M', p, q, hR, hw, hw'⟩⟩

/-- More replacements give a coarser relation. -/
theorem mono (hR : ∀ M M', R M M' → R' M M') (h : WordEquivalent R bot top s w w' t) :
    WordEquivalent R' bot top s w w' t :=
  ⟨h.1, h.2.1, h.2.2.mono hR⟩

/-- Equivalent words can be stacked. -/
theorem append (h : WordEquivalent R bot top s w w' t) (h' : WordEquivalent R bot top t v v' r) :
    WordEquivalent R bot top s (w ++ v) (w' ++ v') r :=
  ⟨SlicedTangle.isPath_append h.1 h'.1, SlicedTangle.isPath_append h.2.1 h'.2.1,
    h.2.2.comp h'.2.2⟩

/-- Equivalent words stay equivalent beside vertical strands. -/
theorem whisker (p q : List (TangleEnd I)) (h : WordEquivalent R bot top s w w' t) :
    WordEquivalent R bot top (p ++ s ++ q) (w.map (Layer.whisker p q))
      (w'.map (Layer.whisker p q)) (p ++ t ++ q) :=
  ⟨SlicedTangle.isPath_whisker p q h.1, SlicedTangle.isPath_whisker p q h.2.1,
    h.2.2.map (f := fun T => ⟨T.1.map (Layer.whisker p q), SlicedTangle.isPath_whisker p q T.2⟩)
      fun _ _ h => h.whisker p q⟩

/-- Equivalent words stay equivalent inside a longer word, beside vertical strands. -/
theorem context {x y : List (TangleEnd I)} (h : WordEquivalent R bot top x w w' y)
    (B C : List (SimpleTangle I K)) (p q : List (TangleEnd I))
    (hv : v = B ++ w.map (Layer.whisker p q) ++ C)
    (hv' : v' = B ++ w'.map (Layer.whisker p q) ++ C)
    (hB : IsPath TangleEnd.flip bot top s B (p ++ x ++ q))
    (hC : IsPath TangleEnd.flip bot top (p ++ y ++ q) C t) : WordEquivalent R bot top s v v' t := by
  subst hv hv'
  exact ((refl hB).append (h.whisker p q)).append (refl hC)

variable {s' t' : List (TangleEnd I)}

/-- Two simple tangles side by side are met in either order. -/
theorem interchange_layer
    (hR : ∀ (g h : ElementaryTangle I K) (m : List (TangleEnd I)),
      R [([], g, m ++ h.bottom bot), (g.top top ++ m, h, [])]
        [(g.bottom bot ++ m, h, []), ([], g, m ++ h.top top)]) (l l' : SimpleTangle I K) :
    WordEquivalent R bot top (l.bottom bot ++ l'.bottom bot)
      [Layer.whisker [] (l'.bottom bot) l, Layer.whisker (l.top top) [] l']
      [Layer.whisker (l.bottom bot) [] l', Layer.whisker [] (l'.top top) l]
      (l.top top ++ l'.top top) := by
  obtain ⟨p, g, q⟩ := l
  obtain ⟨p', g', q'⟩ := l'
  refine .replace (hR g g' (q ++ p')) [] [] p q' ?_ ?_ ?_ ?_
  · simp [Layer.whisker, SimpleTangle.bottom, SimpleTangle.top]
  · simp [Layer.whisker, SimpleTangle.bottom, SimpleTangle.top]
  · simp [IsPath, Layer.dom, Layer.cod, Layer.whisker, SimpleTangle.bottom, SimpleTangle.top,
      ElementaryTangle.bottom, ElementaryTangle.top]
  · simp [IsPath, Layer.dom, Layer.cod, Layer.whisker, SimpleTangle.bottom, SimpleTangle.top,
      ElementaryTangle.bottom, ElementaryTangle.top]

/-- A simple tangle and a diagram side by side are met in either order. -/
theorem interchange_layer_word
    (hR : ∀ (g h : ElementaryTangle I K) (m : List (TangleEnd I)),
      R [([], g, m ++ h.bottom bot), (g.top top ++ m, h, [])]
        [(g.bottom bot ++ m, h, []), ([], g, m ++ h.top top)]) (l : SimpleTangle I K)
    (h' : IsPath TangleEnd.flip bot top s' w' t') :
    WordEquivalent R bot top (l.bottom bot ++ s')
      (Layer.whisker [] s' l :: w'.map (Layer.whisker (l.top top) []))
      (w'.map (Layer.whisker (l.bottom bot) []) ++ [Layer.whisker [] t' l])
      (l.top top ++ t') := by
  have hl : ∀ q, IsPath TangleEnd.flip bot top (l.bottom bot ++ q) [Layer.whisker [] q l]
      (l.top top ++ q) := fun q => by
    have := SlicedTangle.isPath_whisker (bot := bot) (top := top) (s := l.bottom bot)
      (t := l.top top) (w := [l]) [] q ⟨rfl, rfl⟩
    simpa using this
  induction w' generalizing s' with
  | nil =>
    obtain rfl : s' = t' := h'
    exact refl (hl s')
  | cons l' w' ih =>
    obtain ⟨rfl, h'⟩ := h'
    have hw : IsPath TangleEnd.flip bot top (l.top top ++ l'.cod TangleEnd.flip top)
        (w'.map (Layer.whisker (l.top top) [])) (l.top top ++ t') := by
      simpa using SlicedTangle.isPath_whisker (l.top top) [] h'
    have h1 := (interchange_layer hR l l').append (refl (R := R) hw)
    have hl' : IsPath TangleEnd.flip bot top (l.bottom bot ++ l'.bottom bot)
        [Layer.whisker (l.bottom bot) [] l'] (l.bottom bot ++ l'.top top) := by
      have := SlicedTangle.isPath_whisker (bot := bot) (top := top) (s := l'.bottom bot)
        (t := l'.top top) (w := [l']) (l.bottom bot) [] ⟨rfl, rfl⟩
      simpa using this
    exact h1.trans ((refl (R := R) hl').append (ih h'))

/-- Two diagrams side by side are met in either order. -/
theorem interchange
    (hR : ∀ (g h : ElementaryTangle I K) (m : List (TangleEnd I)),
      R [([], g, m ++ h.bottom bot), (g.top top ++ m, h, [])]
        [(g.bottom bot ++ m, h, []), ([], g, m ++ h.top top)])
    (h : IsPath TangleEnd.flip bot top s w t) (h' : IsPath TangleEnd.flip bot top s' w' t') :
    WordEquivalent R bot top (s ++ s')
      (w.map (Layer.whisker [] s') ++ w'.map (Layer.whisker t []))
      (w'.map (Layer.whisker s []) ++ w.map (Layer.whisker [] t')) (t ++ t') := by
  induction w generalizing s with
  | nil =>
    obtain rfl : s = t := h
    simpa using refl (R := R) (SlicedTangle.isPath_whisker s [] h')
  | cons l w ih =>
    obtain ⟨rfl, h⟩ := h
    have hl : IsPath TangleEnd.flip bot top (l.bottom bot ++ s') [Layer.whisker [] s' l]
        (l.top top ++ s') := by
      have := SlicedTangle.isPath_whisker (bot := bot) (top := top) (s := l.bottom bot)
        (t := l.top top) (w := [l]) [] s' ⟨rfl, rfl⟩
      simpa using this
    have h1 := (refl (R := R) hl).append (ih h)
    have h2 := (interchange_layer_word hR l h').append
      (refl (R := R) (SlicedTangle.isPath_whisker [] t' h))
    rw [List.append_assoc] at h2
    exact h1.trans h2

end WordEquivalent

end Published3
