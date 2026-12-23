/-
Lists of elementary slices of A2 webs and their isotopies.
-/
import Mathlib.Data.List.Basic
import Mathlib.Data.Bool.Basic
import Mathlib.Tactic.Cases

/-!
# Layered A2 webs

An upward end is `true`, a downward end is `false`. A web that starts at a word is read as a list
of layers, each with one arc or one vertex at a position. Two such lists are isotopic if they
differ by exchanges of distant layers, by straightening of arcs and by turns of vertices.

## Main definitions

* `Skein.A2Layers.Kind`: the three pieces of a layer, with their ends `dom` and `cod`.
* `Skein.A2Layers.exec`: the word after a list of layers, if the layers fit.
* `Skein.A2Layers.Iso`: isotopy of lists of layers starting at a word.

## Main results

* `Skein.A2Layers.Iso.exec_eq`: isotopic lists end at the same word.
* `Skein.A2Layers.Iso.append`: isotopy is a congruence for concatenation.
* `Skein.A2Layers.Iso.shift`: isotopy persists beside further strands.
* `Skein.A2Layers.Iso.exchange_list`: lists of layers on disjoint strands commute.
-/

namespace Skein.A2Layers

/-- An arc opening upwards, an arc opening downwards, or a vertex with three equal ends. -/
inductive Kind where
  | cup (x : Bool)
  | cap (x : Bool)
  | vert (x : Bool)
deriving DecidableEq

namespace Kind

/-- The ends of a piece on its lower side. -/
def dom : Kind → List Bool
  | cap x => [x, !x]
  | _ => []

/-- The ends of a piece on its upper side. -/
def cod : Kind → List Bool
  | cup x => [x, !x]
  | cap _ => []
  | vert x => [x, x, x]

/-- The number of vertices of a piece. -/
def vertices : Kind → ℕ
  | vert _ => 1
  | _ => 0

end Kind

/-- A layer: a piece and the number of strands to its left. -/
abbrev Layer := ℕ × Kind

/-- The word above a layer that stands on the word `w`. -/
def act (w : List Bool) (s : Layer) : Option (List Bool) :=
  if s.1 ≤ w.length ∧ (w.drop s.1).take s.2.dom.length = s.2.dom then
    some (w.take s.1 ++ s.2.cod ++ w.drop (s.1 + s.2.dom.length))
  else none

/-- A layer acts on the part of the word at its position. -/
theorem act_append (u v : List Bool) (k : Kind) :
    act (u ++ k.dom ++ v) (u.length, k) = some (u ++ k.cod ++ v) := by
  simp [act]

/-- A layer that fits stands at a piece of the word with its lower ends. -/
theorem exists_of_act {w t : List Bool} {i : ℕ} {k : Kind} (h : act w (i, k) = some t) :
    ∃ u v, u.length = i ∧ w = u ++ k.dom ++ v ∧ t = u ++ k.cod ++ v := by
  unfold act at h
  split at h
  case isTrue hc =>
    simp only at hc h
    refine ⟨w.take i, w.drop (i + k.dom.length), by simp [List.length_take, hc.1], ?_,
      (Option.some.inj h).symm⟩
    conv_lhs => rw [← List.take_append_drop i w,
      ← List.take_append_drop k.dom.length (w.drop i), hc.2, List.drop_drop]
    rw [List.append_assoc]
  case isFalse => simp at h

/-- The word above a list of layers that stands on the word `w`. -/
def exec : List Bool → List Layer → Option (List Bool)
  | w, [] => some w
  | w, s :: l => (act w s).bind fun t => exec t l

/-- The empty list keeps the word. -/
@[simp] theorem exec_nil (w : List Bool) : exec w [] = some w := rfl

/-- A list of layers is read from its first layer. -/
theorem exec_cons (w : List Bool) (s : Layer) (l : List Layer) :
    exec w (s :: l) = (act w s).bind fun t => exec t l := rfl

/-- A concatenation is read in two stages. -/
theorem exec_append (w : List Bool) (a b : List Layer) :
    exec w (a ++ b) = (exec w a).bind fun t => exec t b := by
  induction a generalizing w with
  | nil => rfl
  | cons s a ih =>
    simp only [List.cons_append, exec_cons, Option.bind_assoc]
    exact congrArg _ (funext ih)

/-- The layers moved to the right of `i` further strands. -/
def shift (i : ℕ) (l : List Layer) : List Layer :=
  l.map fun s => (i + s.1, s.2)

/-- Layers still fit beside further strands. -/
theorem act_shift {w t : List Bool} {s : Layer} (h : act w s = some t) (u v : List Bool) :
    act (u ++ w ++ v) (u.length + s.1, s.2) = some (u ++ t ++ v) := by
  obtain ⟨a, b, ha, rfl, rfl⟩ := exists_of_act h
  simpa [← ha] using act_append (u ++ a) (b ++ v) s.2

/-- Lists of layers still fit beside further strands. -/
theorem exec_shift {w t : List Bool} {l : List Layer} (h : exec w l = some t) (u v : List Bool) :
    exec (u ++ w ++ v) (shift u.length l) = some (u ++ t ++ v) := by
  induction l generalizing w with
  | nil => simp_all [shift]
  | cons s l ih =>
    obtain ⟨r, hr, hl⟩ := Option.bind_eq_some_iff.1 h
    simp only [shift, List.map_cons, exec_cons, act_shift hr u v, Option.bind_some]
    exact ih hl

/-- The number of vertices of a list of layers. -/
def vertices (l : List Layer) : ℕ :=
  (l.map fun s => s.2.vertices).sum

/-- The vertices of a concatenation. -/
@[simp] theorem vertices_append (a b : List Layer) :
    vertices (a ++ b) = vertices a + vertices b := by
  simp [vertices]

/-- Shifting keeps the vertices. -/
@[simp] theorem vertices_shift (i : ℕ) (l : List Layer) : vertices (shift i l) = vertices l := by
  simp [vertices, shift, List.map_map, Function.comp_def]

/-- The elementary isotopies on a word: exchange of distant layers, straightening of the two
bent strands, and the turn of a vertex by one end. -/
inductive Move : List Bool → List Layer → List Layer → Prop
  | exchange (u m v : List Bool) (j k : Kind) :
      Move (u ++ j.dom ++ m ++ k.dom ++ v)
        [(u.length, j), (u.length + j.cod.length + m.length, k)]
        [(u.length + j.dom.length + m.length, k), (u.length, j)]
  | zigLeft (u v : List Bool) (x : Bool) :
      Move (u ++ [x] ++ v) [(u.length + 1, .cup (!x)), (u.length, .cap x)] []
  | zigRight (u v : List Bool) (x : Bool) :
      Move (u ++ [x] ++ v) [(u.length, .cup x), (u.length + 1, .cap (!x))] []
  | turn (u v : List Bool) (x : Bool) :
      Move (u ++ v)
        [(u.length, .cup (!x)), (u.length + 1, .vert x), (u.length, .cap (!x))]
        [(u.length, .vert x)]

/-- An elementary isotopy keeps the number of vertices. -/
theorem Move.vertices_eq {w : List Bool} {a b : List Layer} (h : Move w a b) :
    vertices a = vertices b := by
  cases h <;> simp [vertices, Kind.vertices, Nat.add_comm]

/-- The two sides of an elementary isotopy end at one word. -/
theorem Move.exec_eq {w : List Bool} {a b : List Layer} (h : Move w a b) :
    ∃ t, exec w a = some t ∧ exec w b = some t := by
  cases h with
  | exchange u m v j k =>
    refine ⟨u ++ j.cod ++ m ++ k.cod ++ v, ?_, ?_⟩
    · have h₁ := act_append u (m ++ k.dom ++ v) j
      have h₂ := act_append (u ++ j.cod ++ m) v k
      simp only [List.length_append, List.append_assoc] at h₁ h₂
      simp [exec_cons, h₁, h₂, Nat.add_assoc]
    · have h₁ := act_append (u ++ j.dom ++ m) v k
      have h₂ := act_append u (m ++ k.cod ++ v) j
      simp only [List.length_append, List.append_assoc] at h₁ h₂
      simp [exec_cons, h₁, h₂, Nat.add_assoc]
  | zigLeft u v x =>
    refine ⟨_, ?_, rfl⟩
    have h₁ := act_append (u ++ [x]) v (.cup (!x))
    have h₂ := act_append u ([x] ++ v) (.cap x)
    simp only [Kind.dom, Kind.cod, List.length_append, List.length_singleton, Bool.not_not,
      List.append_assoc, List.cons_append, List.nil_append, List.append_nil] at h₁ h₂
    simp [exec_cons, h₁, h₂]
  | zigRight u v x =>
    refine ⟨_, ?_, rfl⟩
    have h₁ := act_append u ([x] ++ v) (.cup x)
    have h₂ := act_append (u ++ [x]) v (.cap (!x))
    simp only [Kind.dom, Kind.cod, List.length_append, List.length_singleton, Bool.not_not,
      List.append_assoc, List.cons_append, List.nil_append, List.append_nil] at h₁ h₂
    simp [exec_cons, h₁, h₂]
  | turn u v x =>
    refine ⟨u ++ [x, x, x] ++ v, ?_, ?_⟩
    · have h₁ := act_append u v (.cup (!x))
      have h₂ := act_append (u ++ [!x]) ([x] ++ v) (.vert x)
      have h₃ := act_append u ([x, x, x] ++ v) (.cap (!x))
      simp only [Kind.dom, Kind.cod, List.length_append, List.length_singleton, Bool.not_not,
        List.append_assoc, List.cons_append, List.nil_append, List.append_nil] at h₁ h₂ h₃
      simp [exec_cons, h₁, h₂, h₃]
    · have h₁ := act_append u v (.vert x)
      simp only [Kind.dom, Kind.cod, List.append_assoc, List.nil_append] at h₁
      simp [exec_cons, h₁]

/-- The same elementary isotopy beside further strands. -/
theorem Move.shift {w : List Bool} {a b : List Layer} (h : Move w a b) (u' v' : List Bool) :
    Move (u' ++ w ++ v') (A2Layers.shift u'.length a) (A2Layers.shift u'.length b) := by
  cases h with
  | exchange u m v j k =>
    simpa [A2Layers.shift, Nat.add_assoc] using Move.exchange (u' ++ u) m (v ++ v') j k
  | zigLeft u v x =>
    simpa [A2Layers.shift, Nat.add_assoc] using Move.zigLeft (u' ++ u) (v ++ v') x
  | zigRight u v x =>
    simpa [A2Layers.shift, Nat.add_assoc] using Move.zigRight (u' ++ u) (v ++ v') x
  | turn u v x =>
    simpa [A2Layers.shift, Nat.add_assoc] using Move.turn (u' ++ u) (v ++ v') x

/-- Isotopy of lists of layers that stand on the word `w`. -/
inductive Iso : List Bool → List Layer → List Layer → Prop
  | refl (w : List Bool) (l : List Layer) : Iso w l l
  | symm {w : List Bool} {a b : List Layer} : Iso w a b → Iso w b a
  | trans {w : List Bool} {a b c : List Layer} : Iso w a b → Iso w b c → Iso w a c
  | move {w m : List Bool} (p : List Layer) {a b : List Layer} (s : List Layer) :
      exec w p = some m → Move m a b → Iso w (p ++ a ++ s) (p ++ b ++ s)

instance (w : List Bool) : Trans (Iso w) (Iso w) (Iso w) := ⟨Iso.trans⟩

/-- A single elementary isotopy is an isotopy. -/
theorem Move.iso {w : List Bool} {a b : List Layer} (h : Move w a b) : Iso w a b := by
  simpa using Iso.move (m := w) [] [] rfl h

/-- Isotopic lists end at the same word. -/
theorem Iso.exec_eq {w : List Bool} {a b : List Layer} (h : Iso w a b) : exec w a = exec w b := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | move p s hp hm =>
    obtain ⟨t, ha, hb⟩ := hm.exec_eq
    simp [exec_append, hp, ha, hb]

/-- Isotopic lists have the same number of vertices. -/
theorem Iso.vertices_eq {w : List Bool} {a b : List Layer} (h : Iso w a b) :
    vertices a = vertices b := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | move p s _ hm => simp [hm.vertices_eq]

/-- Layers put after isotopic lists. -/
theorem Iso.append_right {w : List Bool} {a b : List Layer} (h : Iso w a b) (s : List Layer) :
    Iso w (a ++ s) (b ++ s) := by
  induction h with
  | refl => exact .refl _ _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | move p s' hp hm => simpa [List.append_assoc] using Iso.move p (s' ++ s) hp hm

/-- Layers put before isotopic lists. -/
theorem Iso.append_left {w m : List Bool} {p : List Layer} (hp : exec w p = some m)
    {a b : List Layer} (h : Iso m a b) : Iso w (p ++ a) (p ++ b) := by
  induction h generalizing w with
  | refl => exact .refl _ _
  | symm _ ih => exact (ih hp).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ hp).trans (ih₂ hp)
  | move p' s' hp' hm =>
    simpa [List.append_assoc] using
      Iso.move (w := w) (p ++ p') s' (by rw [exec_append, hp]; exact hp') hm

/-- Isotopy is a congruence for concatenation. -/
theorem Iso.append {w m : List Bool} {a a' b b' : List Layer} (h : Iso w a a')
    (hm : exec w a = some m) (h' : Iso m b b') : Iso w (a ++ b) (a' ++ b') :=
  (h'.append_left hm).trans (h.append_right b')

/-- An isotopy beside further strands. -/
theorem Iso.shift {w : List Bool} {a b : List Layer} (h : Iso w a b) (u v : List Bool) :
    Iso (u ++ w ++ v) (A2Layers.shift u.length a) (A2Layers.shift u.length b) := by
  induction h with
  | refl => exact .refl _ _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | move p s hp hm =>
    simpa [A2Layers.shift] using
      Iso.move (A2Layers.shift u.length p) (A2Layers.shift u.length s) (exec_shift hp u v)
        (hm.shift u v)

/-- A layer to the left commutes with layers to the right. -/
theorem Iso.exchange_layer {u u' v v' : List Bool} {s : Layer} {b : List Layer}
    (hs : act u s = some u') (hb : exec v b = some v') :
    Iso (u ++ v) (s :: A2Layers.shift u'.length b) (A2Layers.shift u.length b ++ [s]) := by
  induction b generalizing v with
  | nil => simpa [A2Layers.shift] using Iso.refl _ _
  | cons r b ih =>
    obtain ⟨m, hm, hl⟩ := Option.bind_eq_some_iff.1 hb
    obtain ⟨i, j⟩ := s
    obtain ⟨k, l⟩ := r
    obtain ⟨a, c, rfl, rfl, rfl⟩ := exists_of_act hs
    obtain ⟨a', c', rfl, rfl, rfl⟩ := exists_of_act hm
    have h₁ : Iso (a ++ j.dom ++ c ++ (a' ++ l.dom ++ c'))
        ([(a.length, j), ((a ++ j.cod ++ c).length + a'.length, l)])
        [((a ++ j.dom ++ c).length + a'.length, l), (a.length, j)] := by
      simpa [Nat.add_assoc] using (Move.exchange a (c ++ a') c' j l).iso
    have hr : exec (a ++ j.dom ++ c ++ (a' ++ l.dom ++ c'))
        [((a ++ j.dom ++ c).length + a'.length, l)] =
          some (a ++ j.dom ++ c ++ (a' ++ l.cod ++ c')) := by
      rw [exec_cons, show act (a ++ j.dom ++ c ++ (a' ++ l.dom ++ c'))
        ((a ++ j.dom ++ c).length + a'.length, l) = some _ by
          simpa using act_shift (act_append a' c' l) (a ++ j.dom ++ c) []]
      simp
    have h₂ := (ih hl).append_left hr
    have h₃ := h₁.append_right (A2Layers.shift (a ++ j.cod ++ c).length b)
    simp only [A2Layers.shift, List.map_cons, List.cons_append, List.nil_append] at h₂ h₃ ⊢
    exact h₃.trans h₂

/-- Lists of layers on disjoint sets of strands commute. -/
theorem Iso.exchange_list {u u' v v' : List Bool} {a b : List Layer}
    (ha : exec u a = some u') (hb : exec v b = some v') :
    Iso (u ++ v) (a ++ A2Layers.shift u'.length b) (A2Layers.shift u.length b ++ a) := by
  induction a generalizing u with
  | nil =>
    obtain rfl := Option.some.inj ha
    simpa using Iso.refl _ _
  | cons s a ih =>
    obtain ⟨m, hm, hl⟩ := Option.bind_eq_some_iff.1 ha
    have hs : exec (u ++ v) [s] = some (m ++ v) := by
      have h := act_shift hm [] v
      simp only [List.nil_append, List.length_nil, Nat.zero_add] at h
      rw [exec_cons, h]
      rfl
    have h₁ := (ih hl).append_left hs
    have h₂ := (Iso.exchange_layer hm hb).append_right a
    simp only [List.cons_append, List.nil_append, List.append_assoc] at h₁ h₂ ⊢
    exact h₁.trans h₂

end Skein.A2Layers
