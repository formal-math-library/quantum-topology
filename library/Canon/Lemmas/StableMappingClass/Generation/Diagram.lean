/-
Chord diagrams with values in a group, and the extraction of handles.
-/
import Canon.Lemmas.GroupTheory.FreeGroup.Letter
import Canon.Lemmas.StableMappingClass.Generation.HandleMoves

/-!
# Chord diagrams with values in a group

A chord diagram is a word in which every letter occurs once and with it its inverse; the values
of the generators in a group give the word a value.  When two chords interleave, as in
`P x A y B x⁻¹ C y⁻¹ D`, the value is the commutator of a handle times the value of the diagram
`P C B A D`; repeating this reduces a diagram to a list of handles.

## Main definitions

* `StableMappingClass.Generation.letterValue`, `StableMappingClass.Generation.wordValue`: values.
* `StableMappingClass.Generation.Cut`: a decomposition at two interleaved chords.
* `StableMappingClass.Generation.Reduces`: a word reduces to a list of handles.
-/

open FreeGroup

namespace StableMappingClass.Generation

variable {ι κ G K : Type*}

/-- A word in which every letter occurs at most once and with it its inverse. -/
def Quadratic (W : List (ι × Bool)) : Prop :=
  W.Nodup ∧ ∀ x ∈ W, flipLetter x ∈ W

section Operations

variable [One G] [Mul G] [Inv G]

/-- The value of a letter. -/
def letterValue (f : ι → G) (x : ι × Bool) : G := bif x.2 then f x.1 else (f x.1)⁻¹

/-- The value of a word, multiplied from the right to the left. -/
def wordValue (f : ι → G) (W : List (ι × Bool)) : G :=
  W.foldr (fun x v => letterValue f x * v) 1

end Operations

/-- A decomposition of a word at two interleaved chords. -/
structure Cut (ι : Type*) where
  /-- The first letter. -/
  x : ι × Bool
  /-- The second letter. -/
  y : ι × Bool
  /-- The word before the first letter. -/
  P : List (ι × Bool)
  /-- The word between the two letters. -/
  A : List (ι × Bool)
  /-- The word between the second letter and the inverse of the first. -/
  B : List (ι × Bool)
  /-- The word between the two inverse letters. -/
  C : List (ι × Bool)
  /-- The word behind. -/
  D : List (ι × Bool)

namespace Cut

/-- The word that is decomposed. -/
def word (e : Cut ι) : List (ι × Bool) :=
  e.P ++ e.x :: e.A ++ e.y :: e.B ++ flipLetter e.x :: e.C ++ flipLetter e.y :: e.D

/-- The word that is left. -/
def rest (e : Cut ι) : List (ι × Bool) := e.P ++ e.C ++ e.B ++ e.A ++ e.D

/-- The handle that is taken out. -/
def handle [One G] [Mul G] [Inv G] (f : ι → G) (e : Cut ι) : G × G :=
  (wordValue f e.P * letterValue f e.x * (wordValue f e.B)⁻¹ * (wordValue f e.C)⁻¹ *
      (wordValue f e.P)⁻¹,
    wordValue f e.P * wordValue f e.C * wordValue f e.B * wordValue f e.A * letterValue f e.y *
      (wordValue f e.C)⁻¹ * (wordValue f e.P)⁻¹)

end Cut

/-- The word reduces to the list of handles. -/
inductive Reduces [One G] [Mul G] [Inv G] (f : ι → G) :
    List (ι × Bool) → List (G × G) → Prop
  /-- The empty word. -/
  | nil : Reduces f [] []
  /-- One handle is taken out. -/
  | cons (e : Cut ι) {H : List (G × G)} (h : Reduces f e.rest H) :
      Reduces f e.word (e.handle f :: H)

section Group

variable [Group G] [Group K] (f : ι → G)

/-- The value of the empty word. -/
@[simp] theorem wordValue_nil : wordValue f [] = 1 := rfl

/-- The value of a word with a first letter. -/
@[simp] theorem wordValue_cons (x : ι × Bool) (W : List (ι × Bool)) :
    wordValue f (x :: W) = letterValue f x * wordValue f W := rfl

/-- The value of a concatenation. -/
@[simp] theorem wordValue_append (V W : List (ι × Bool)) :
    wordValue f (V ++ W) = wordValue f V * wordValue f W := by
  induction V with
  | nil => simp
  | cons x V ih => simp [ih, mul_assoc]

/-- The value of a word is a product. -/
theorem wordValue_eq_prod (W : List (ι × Bool)) :
    wordValue f W = (W.map (letterValue f)).prod := by
  induction W with
  | nil => rfl
  | cons x W ih => simp [ih]

/-- Inverse letters have inverse values. -/
@[simp] theorem letterValue_flip (x : ι × Bool) :
    letterValue f (flipLetter x) = (letterValue f x)⁻¹ := by
  rcases x with ⟨i, b⟩
  cases b <;> simp [letterValue, flipLetter]

/-- The value of a word is the commutator of the handle times the value of the rest. -/
theorem Cut.value (e : Cut ι) :
    wordValue f e.word = (e.handle f).1 * (e.handle f).2 * (e.handle f).1⁻¹ * (e.handle f).2⁻¹ *
      wordValue f e.rest := by
  simp only [Cut.word, Cut.rest, Cut.handle, List.append_assoc, List.cons_append,
    wordValue_append, wordValue_cons, letterValue_flip]
  group

/-- Values that agree on the letters of a word give it the same value. -/
theorem wordValue_congr {f' : ι → G} {W : List (ι × Bool)} (h : ∀ x ∈ W, f x.1 = f' x.1) :
    wordValue f W = wordValue f' W := by
  rw [wordValue_eq_prod, wordValue_eq_prod]
  exact congrArg _ (List.map_congr_left fun x hx => by simp [letterValue, h x hx])

/-- A reduction only sees the values on the letters. -/
theorem Reduces.congr {f f' : ι → G} {W : List (ι × Bool)} {H : List (G × G)} (h : Reduces f W H)
    (hf : ∀ x ∈ W, f x.1 = f' x.1) : Reduces f' W H := by
  induction h with
  | nil => exact .nil
  | cons e h ih =>
    have hs : ∀ V : List (ι × Bool), (∀ z ∈ V, z ∈ e.word) →
        wordValue f V = wordValue f' V := fun V hV => wordValue_congr _ fun z hz => hf z (hV z hz)
    have hh : e.handle f = e.handle f' := by
      simp only [Cut.handle]
      rw [hs e.P (by simp +contextual [Cut.word]), hs e.A (by simp +contextual [Cut.word]),
        hs e.B (by simp +contextual [Cut.word]), hs e.C (by simp +contextual [Cut.word]),
        show letterValue f e.x = letterValue f' e.x by
          simp [letterValue, hf e.x (by simp [Cut.word])],
        show letterValue f e.y = letterValue f' e.y by
          simp [letterValue, hf e.y (by simp [Cut.word])]]
    rw [hh]
    refine .cons e (ih fun z hz => hf z ?_)
    simp only [Cut.rest, List.mem_append] at hz
    rcases hz with (((hz | hz) | hz) | hz) | hz <;> simp [Cut.word, hz]

end Group

section Words

variable {W : List (ι × Bool)}

/-- The letters of a cut word are those of the rest and the four of the two chords. -/
theorem Cut.word_perm (e : Cut ι) :
    e.word.Perm (e.x :: e.y :: flipLetter e.x :: flipLetter e.y :: e.rest) := by
  classical
  rw [List.perm_iff_count]
  intro z
  simp only [Cut.word, Cut.rest, List.count_append, List.count_cons]
  omega

/-- A word that reduces has four letters a handle. -/
theorem Cut.length_rest (e : Cut ι) : e.rest.length + 4 = e.word.length := by
  rw [e.word_perm.length_eq]
  simp

/-- What is left of a quadratic word is quadratic. -/
theorem Quadratic.rest {e : Cut ι} (h : Quadratic e.word) : Quadratic e.rest := by
  have hnd := (e.word_perm.nodup_iff).1 h.1
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  refine ⟨hnd.2.2.2.2, fun z hz => ?_⟩
  have hz' : flipLetter z ∈ e.x :: e.y :: flipLetter e.x :: flipLetter e.y :: e.rest :=
    e.word_perm.mem_iff.1 (h.2 z (e.word_perm.mem_iff.2 (by simp [hz])))
  simp only [List.mem_cons, flipLetter_eq_iff, flipLetter_flipLetter] at hz'
  rcases hz' with rfl | rfl | rfl | rfl | hz'
  · exact absurd hz hnd.2.2.1.2
  · exact absurd hz hnd.2.2.2.1
  · exact absurd hz hnd.1.2.2.2
  · exact absurd hz hnd.2.1.2.2
  · exact hz'

/-- The chords of what is left are not the two that are taken out. -/
theorem Quadratic.fst_ne_of_mem_rest {e : Cut ι} (h : Quadratic e.word) {z : ι × Bool}
    (hz : z ∈ e.rest) : z.1 ≠ e.x.1 ∧ z.1 ≠ e.y.1 := by
  have hnd := (e.word_perm.nodup_iff).1 h.1
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  constructor <;> intro he <;> rcases fst_eq_fst_iff.1 he with rfl | rfl
  exacts [hnd.1.2.2.2 hz, hnd.2.2.1.2 hz, hnd.2.1.2.2 hz, hnd.2.2.2.1 hz]

/-- A word with different letters splits in only one way at each of them. -/
theorem eq_of_append_cons_eq {α : Type*} {P P' Q Q' : List α} {z : α}
    (h : (P ++ z :: Q).Nodup) (he : P ++ z :: Q = P' ++ z :: Q') : P = P' ∧ Q = Q' := by
  induction P generalizing P' with
  | nil =>
    rcases P' with - | ⟨a, P'⟩
    · simpa using he
    · simp only [List.nil_append, List.cons_append, List.cons.injEq] at he
      simp [he.2] at h
  | cons a P ih =>
    rcases P' with - | ⟨b, P'⟩
    · simp only [List.nil_append, List.cons_append, List.cons.injEq] at he
      simp [he.1] at h
    · simp only [List.cons_append, List.cons.injEq] at he
      simp only [List.cons_append, List.nodup_cons] at h
      obtain ⟨rfl, rfl⟩ := ih h.2 he.2
      exact ⟨by rw [he.1], rfl⟩

end Words

end StableMappingClass.Generation
