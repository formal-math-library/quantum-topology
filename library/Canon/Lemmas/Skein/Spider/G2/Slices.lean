/-
Lists of slices of G2 webs on numbers of strands.
-/
import Canon.Lemmas.Skein.Spider.Reduction
import Canon.Lemmas.WebCategory.Slices
import Canon.Skein.Spider.G2Web

/-!
# Slices of G2 webs

All strands of a G2 web are alike, so the word under a list of slices is given by the number of
its strands.  This file restates running and isotopy of slices for such numbers.

## Main definitions

* `Skein.G2Layers.Layer`: a slice of a G2 web.
* `Skein.G2Layers.exec`: the number of strands above a list of slices, if they fit.
* `Skein.G2Layers.Iso`: isotopy of lists of slices on a number of strands.

## Main results

* `Skein.G2Layers.runs_eq_exec`: `exec` is the run of slices on strands.
* `Skein.G2Layers.Iso.vertices_eq`: isotopy keeps the vertices.
* `Skein.G2Layers.Iso.exchange_list`: lists of slices on disjoint strands commute.
-/

namespace Skein.G2Layers

open PlanarWebSignature PresentedBicategory

/-- A piece and the number of strands to its left. -/
abbrev Layer := G2.singleSignature.Slice

/-- Two strands are cut into a left and a right part. -/
theorem strands_add (a b : ℕ) : G2.strands (a + b) = G2.strands a ++ G2.strands b :=
  List.replicate_add ..

/-- Every word is a word of strands. -/
theorem eq_strands (w : List G2.singleSignature.Colour) : w = G2.strands w.length :=
  List.eq_replicate_iff.2 ⟨rfl, fun _ _ => rfl⟩

/-- The number of strands above a slice that stands on `n` strands. -/
def act (n : ℕ) (s : Layer) : Option ℕ :=
  if s.1 + s.2.dom.length ≤ n then some (n - s.2.dom.length + s.2.cod.length) else none

/-- A slice that fits. -/
theorem act_eq_some {n t : ℕ} {s : Layer} :
    act n s = some t ↔ s.1 + s.2.dom.length ≤ n ∧ t + s.2.dom.length = n + s.2.cod.length := by
  unfold act
  split <;> simp <;> omega

/-- The number of strands above a list of slices that stands on `n` strands. -/
def exec : ℕ → List Layer → Option ℕ
  | n, [] => some n
  | n, s :: l => (act n s).bind fun t => exec t l

/-- The empty list keeps the strands. -/
@[simp] theorem exec_nil (n : ℕ) : exec n [] = some n := rfl

/-- A list of slices is read from its first slice. -/
theorem exec_cons (n : ℕ) (s : Layer) (l : List Layer) :
    exec n (s :: l) = (act n s).bind fun t => exec t l := rfl

/-- A single slice. -/
theorem exec_single (n : ℕ) (s : Layer) : exec n [s] = act n s := by
  rw [exec_cons]
  cases act n s <;> rfl

/-- A concatenation is read in two stages. -/
theorem exec_append (n : ℕ) (a b : List Layer) :
    exec n (a ++ b) = (exec n a).bind fun t => exec t b := by
  induction a generalizing n with
  | nil => rfl
  | cons s a ih =>
    simp only [List.cons_append, exec_cons, Option.bind_assoc]
    exact congrArg _ (funext ih)

/-- A concatenation of lists that fit. -/
theorem exec_append_some {n m t : ℕ} {a b : List Layer} (ha : exec n a = some m)
    (hb : exec m b = some t) : exec n (a ++ b) = some t := by
  rw [exec_append, ha, Option.bind_some, hb]

/-- A slice on strands. -/
theorem step_eq_act (n : ℕ) (s : Layer) :
    step (G2.strands n) s = (act n s).map G2.strands := by
  rcases h : act n s with _ | t
  · rw [Option.map_none, Option.eq_none_iff_forall_not_mem]
    intro w hw
    obtain ⟨u, v, hu, e, rfl⟩ := exists_of_step hw
    have hl := congrArg List.length e
    simp [act] at h hl
    omega
  · obtain ⟨h₁, h₂⟩ := act_eq_some.1 h
    have hd := eq_strands s.2.dom
    have hc := eq_strands s.2.cod
    have e := step_append (G2.strands s.1) (G2.strands (n - s.1 - s.2.dom.length)) s.2
    rw [hd, hc, ← strands_add, ← strands_add, ← strands_add, ← strands_add,
      List.length_replicate] at e
    rw [List.length_replicate,
      show s.1 + s.2.dom.length + (n - s.1 - s.2.dom.length) = n by omega,
      show s.1 + s.2.cod.length + (n - s.1 - s.2.dom.length) = t by omega] at e
    exact e

/-- Counting the strands is running the slices on strands. -/
theorem runs_eq_exec (n : ℕ) (l : List Layer) :
    run (S := G2.singleSignature) (G2.strands n) l = (exec n l).map G2.strands := by
  induction l generalizing n with
  | nil => rfl
  | cons s l ih =>
    rw [runs_cons (S := G2.singleSignature), exec_cons, step_eq_act]
    cases act n s with
    | none => rfl
    | some t => exact ih t

/-- Slices that fit by count fit. -/
theorem runs_of_exec {n t : ℕ} {l : List Layer} (h : exec n l = some t) :
    run (G2.strands n) l = some (G2.strands t) := by
  rw [runs_eq_exec, h, Option.map_some]

/-- Lists of slices still fit beside further strands. -/
theorem exec_shift {n t : ℕ} {l : List Layer} (h : exec n l = some t) (u v : ℕ) :
    exec (u + n + v) (shift u l) = some (u + t + v) := by
  induction l generalizing n with
  | nil => simp_all [shift]
  | cons s l ih =>
    obtain ⟨r, hr, hl⟩ := Option.bind_eq_some_iff.1 h
    have hs : act (u + n + v) (u + s.1, s.2) = some (u + r + v) := by
      rw [act_eq_some] at hr ⊢
      simp only
      omega
    simp only [shift, List.map_cons, exec_cons, hs, Option.bind_some]
    exact ih hl

/-- The number of vertices of a list of slices. -/
def vertices (l : List Layer) : ℕ :=
  (l.map fun s => s.2.numVertices).sum

/-- The vertices of a concatenation. -/
@[simp] theorem vertices_append (a b : List Layer) :
    vertices (a ++ b) = vertices a + vertices b := by
  simp [vertices]

/-- Shifting keeps the vertices. -/
@[simp] theorem vertices_shift (i : ℕ) (l : List Layer) : vertices (shift i l) = vertices l := by
  simp [vertices, shift, List.map_map, Function.comp_def]

/-- The vertices of the slices of layers. -/
theorem vertices_slicesOf (d : List G2.singleSignature.Layer) :
    vertices (slicesOf d) = numVertices d := by
  simp [vertices, slicesOf, numVertices, Function.comp_def]

/-- Isotopy of lists of slices that stand on `n` strands. -/
abbrev Iso (n : ℕ) (a b : List Layer) : Prop :=
  SliceIso (G2.strands n) a b

namespace Iso

/-- Reflexivity. -/
theorem refl (n : ℕ) (l : List Layer) : Iso n l l :=
  SliceIso.refl _ _

/-- Symmetry. -/
theorem symm {n : ℕ} {a b : List Layer} (h : Iso n a b) : Iso n b a :=
  SliceIso.symm h

/-- Transitivity. -/
theorem trans {n : ℕ} {a b c : List Layer} (h : Iso n a b) (h' : Iso n b c) : Iso n a c :=
  SliceIso.trans h h'

/-- Isotopic lists end at the same number of strands. -/
theorem exec_eq {n : ℕ} {a b : List Layer} (h : Iso n a b) : exec n a = exec n b := by
  have e := SliceIso.runs_eq h
  rw [runs_eq_exec, runs_eq_exec] at e
  exact Option.map_injective (fun x y hxy => by simpa using congrArg List.length hxy) e

/-- Isotopic lists have the same number of vertices. -/
theorem vertices_eq {n : ℕ} {a b : List Layer} (h : Iso n a b) : vertices a = vertices b := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | move p s _ hm =>
    cases hm with
    | mk l r h => simp [vertices_slicesOf, h.numVertices_eq]

/-- Slices put after isotopic lists. -/
theorem append_right {n : ℕ} {a b : List Layer} (h : Iso n a b) (s : List Layer) :
    Iso n (a ++ s) (b ++ s) :=
  SliceIso.append_right h s

/-- Slices put before isotopic lists. -/
theorem append_left {n m : ℕ} {p a b : List Layer} (hp : exec n p = some m) (h : Iso m a b) :
    Iso n (p ++ a) (p ++ b) :=
  SliceIso.append_left (runs_of_exec hp) h

/-- An isotopy beside further strands. -/
theorem shift {n : ℕ} {a b : List Layer} (h : Iso n a b) (u v : ℕ) :
    Iso (u + n + v) (PlanarWebSignature.shift u a) (PlanarWebSignature.shift u b) := by
  simpa [Iso, strands_add, List.append_assoc] using SliceIso.shift h (G2.strands u) (G2.strands v)

/-- An isotopy between further slices. -/
theorem move {n m : ℕ} (p : List Layer) {a b : List Layer} (s : List Layer)
    (hp : exec n p = some m) (h : Iso m a b) : Iso n (p ++ a ++ s) (p ++ b ++ s) :=
  (append_left hp h).append_right s

/-- An isotopy inside a web. -/
theorem inside {n N : ℕ} {a b : List Layer} (h : Iso n a b) (u v : ℕ) (p s : List Layer)
    (hp : exec N p = some (u + n + v)) :
    Iso N (p ++ PlanarWebSignature.shift u a ++ s) (p ++ PlanarWebSignature.shift u b ++ s) :=
  move p s hp (shift h u v)

/-- An isotopy on fewer strands. -/
theorem beside {m n i : ℕ} {a b : List Layer} (h : Iso m a b) (hn : i + m ≤ n) :
    Iso n (PlanarWebSignature.shift i a) (PlanarWebSignature.shift i b) := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact shift h i v

/-- Lists of slices on disjoint sets of strands commute. -/
theorem exchange_list {n n' v v' : ℕ} {a b : List Layer}
    (ha : exec n a = some n') (hb : exec v b = some v') :
    Iso (n + v) (a ++ PlanarWebSignature.shift n' b) (PlanarWebSignature.shift n b ++ a) := by
  simpa [Iso, strands_add] using SliceIso.exchange_list (runs_of_exec ha) (runs_of_exec hb)

/-- Two distant slices exchange their heights. -/
theorem exchange {n : ℕ} (i g : ℕ) (a b : G2.singleSignature.Piece)
    (h : i + a.dom.length + g + b.dom.length ≤ n) :
    Iso n [(i, a), (i + a.cod.length + g, b)] [(i + a.dom.length + g, b), (i, a)] := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le h
  have e := SliceIso.exchange (G2.strands i) a (G2.strands g) b (G2.strands v)
  have hw : G2.strands i ++ a.dom ++ G2.strands g ++ b.dom ++ G2.strands v =
      G2.strands (i + a.dom.length + g + b.dom.length + v) := by
    rw [eq_strands a.dom, eq_strands b.dom, ← strands_add, ← strands_add, ← strands_add,
      ← strands_add, List.length_replicate, List.length_replicate]
  rw [hw] at e
  simpa using e

/-- An elementary isotopy at a position. -/
theorem of_move {n i : ℕ} {s t : List G2.singleSignature.Colour}
    {x y : List G2.singleSignature.Layer}
    (hm : G2.singleSignature.IsotopyMove s t x y) (h : i + s.length ≤ n) :
    Iso n (PlanarWebSignature.shift i (slicesOf x))
      (PlanarWebSignature.shift i (slicesOf y)) := by
  have e := (SliceMove.mk (G2.strands i) (G2.strands (n - (i + s.length))) hm).iso
  rw [eq_strands s, ← strands_add, ← strands_add, List.length_replicate,
    show i + s.length + (n - (i + s.length)) = n by omega, List.length_replicate] at e
  exact e

/-- A strand with a cup on its right end is straight. -/
theorem zigLeft {n : ℕ} (i : ℕ) (h : i + 1 ≤ n) :
    Iso n [(i + 1, .cup ()), (i, .cap ())] [] :=
  by simpa [slicesOf, PlanarWebSignature.shift, G2.singleSignature] using
    of_move (i := i) (IsotopyMove.zigzagRight ()) h

/-- A strand with a cup on its left end is straight. -/
theorem zigRight {n : ℕ} (i : ℕ) (h : i + 1 ≤ n) :
    Iso n [(i, .cup ()), (i + 1, .cap ())] [] :=
  by simpa [slicesOf, PlanarWebSignature.shift, G2.singleSignature] using
    of_move (i := i) (IsotopyMove.zigzagLeft ()) h

/-- A vertex turns. -/
theorem turn {n : ℕ} (i : ℕ) (h : i ≤ n) :
    Iso n [(i, .cup ()), (i + 1, .vertex ()), (i, .cap ())] [(i, .vertex ())] :=
  by simpa [slicesOf, PlanarWebSignature.shift, G2.singleSignature] using
    of_move (i := i) (IsotopyMove.turn () () [(), ()] rfl) h

end Iso

instance (n : ℕ) : Trans (Iso n) (Iso n) (Iso n) := ⟨Iso.trans⟩

end Skein.G2Layers
