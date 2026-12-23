/-
Forks, joins and H-shaped pieces of layered G2 webs, and the rewriting of short webs made of them.
-/
import Canon.Lemmas.Skein.Spider.G2.Slices

/-!
# Pieces of layered G2 webs

A fork turns one strand into two, a join does the reverse, and a fork followed by a join beside it
is an H-shaped piece.  Short webs are written with cups, caps and forks only; three kinds of
rewriting steps between such lists are isotopies, and a list of steps is checked by evaluation.

## Main definitions

* `Skein.G2Layers.fork`, `Skein.G2Layers.join`, `Skein.G2Layers.hPiece`.
* `Skein.G2Layers.rewrite`: exchange, zigzag and slide steps on lists of cups, caps and forks.

## Main results

* `Skein.G2Layers.iso_of_rewrite`: a rewriting gives an isotopy.
* `Skein.G2Layers.fork_hPiece`, `Skein.G2Layers.cup_hPiece_right`, …: meetings of two pieces.
-/

namespace Skein.G2Layers

open PlanarWebSignature

attribute [local simp] shift_shift

/-- The fork at position `i`: one strand becomes two. -/
def fork (i : ℕ) : List Layer :=
  [(i, .vertex ()), (i + 2, .cap ())]

/-- The join at position `i`: two strands become one. -/
def join (i : ℕ) : List Layer :=
  fork i ++ [(i + 1, .cap ())]

/-- The H-shaped piece at position `i`: two strands joined by a rung. -/
def hPiece (i : ℕ) : List Layer :=
  fork i ++ join (i + 1)

/-- Shifting a fork. -/
theorem shift_fork (j i : ℕ) : shift j (fork i) = fork (j + i) := by
  simp [shift, fork, Nat.add_assoc]

/-- Shifting a join. -/
theorem shift_join (j i : ℕ) : shift j (join i) = join (j + i) := by
  simp [shift, join, fork, Nat.add_assoc]

/-- Shifting an H-shaped piece. -/
theorem shift_hPiece (j i : ℕ) : shift j (hPiece i) = hPiece (j + i) := by
  simp [shift, hPiece, join, fork, Nat.add_assoc]

/-- Shifting a layer and the ones above it. -/
theorem shift_cons (i : ℕ) (s : Layer) (l : List Layer) :
    shift i (s :: l) = (i + s.1, s.2) :: shift i l :=
  List.map_cons ..

/-- A fork has one vertex. -/
@[simp] theorem vertices_fork (i : ℕ) : vertices (fork i) = 1 := rfl

/-- A join has one vertex. -/
@[simp] theorem vertices_join (i : ℕ) : vertices (join i) = 1 := rfl

/-- An H-shaped piece has two vertices. -/
@[simp] theorem vertices_hPiece (i : ℕ) : vertices (hPiece i) = 2 := rfl

/-- The fork with the vertex on the other side of the strand. -/
theorem fork_iso : Iso 1 (fork 0) [(1, .vertex ()), (0, .cap ())] :=
  calc
    Iso 1 (fork 0) [(0, .cup ()), (1, .vertex ()), (0, .cap ()), (2, .cap ())] :=
      (Iso.move [] [(2, .cap ())] rfl (Iso.turn 0 (by decide))).symm
    Iso 1 _ [(0, .cup ()), (1, .vertex ()), (4, .cap ()), (0, .cap ())] :=
      Iso.move [(0, .cup ()), (1, .vertex ())] [] rfl
        (Iso.exchange 0 2 (.cap ()) (.cap ()) (by decide))
    Iso 1 _ [(0, .cup ()), (1, .cap ()), (1, .vertex ()), (0, .cap ())] :=
      Iso.move [(0, .cup ())] [(0, .cap ())] rfl
        (Iso.exchange 1 0 (.vertex ()) (.cap ()) (by decide))
    Iso 1 _ [(1, .vertex ()), (0, .cap ())] :=
      Iso.move [] [(1, .vertex ()), (0, .cap ())] rfl (Iso.zigRight 0 (by decide))

/-- A join read from the right. -/
theorem fork_cap : Iso 2 (fork 0 ++ [(1, .cap ())]) (fork 1 ++ [(0, .cap ())]) :=
  calc
    Iso 2 (fork 0 ++ [(1, .cap ())]) [(1, .vertex ()), (0, .cap ()), (1, .cap ())] :=
      ((fork_iso.shift 0 1).append_right [(1, .cap ())])
    Iso 2 _ (fork 1 ++ [(0, .cap ())]) :=
      Iso.move [(1, .vertex ())] [] rfl (Iso.exchange 0 1 (.cap ()) (.cap ()) (by decide))

/-- An arc with a fork on one end is an arc with a fork on the other. -/
theorem cup_fork : Iso 0 ((0, .cup ()) :: fork 0) ((0, .cup ()) :: fork 1) := by
  have h₁ : Iso 0 ((0, .cup ()) :: fork 0) [(0, .vertex ())] :=
    (Iso.move [] [(2, .cap ())] rfl
      (Iso.exchange (n := 0) 0 0 (.vertex ()) (.cup ()) (by decide))).symm.trans
      (Iso.move [(0, .vertex ())] [] rfl (Iso.zigLeft (n := 3) 2 (by decide)))
  have h₂ : Iso 0 ((0, .cup ()) :: fork 1) [(0, .vertex ())] :=
    calc
      Iso 0 ((0, .cup ()) :: fork 1) [(0, .cup ()), (2, .vertex ()), (1, .cap ())] :=
        fork_iso.inside 1 0 [(0, .cup ())] [] rfl
      Iso 0 _ [(0, .vertex ()), (0, .cup ()), (1, .cap ())] :=
        Iso.move [] [(1, .cap ())] rfl
          (Iso.exchange (n := 0) 0 0 (.cup ()) (.vertex ()) (by decide))
      Iso 0 _ [(0, .vertex ())] :=
        Iso.move [(0, .vertex ())] [] rfl (Iso.zigRight (n := 3) 0 (by decide))
  exact h₁.trans h₂.symm

/-- An arc with a fork on its left end is a vertex. -/
theorem cup_fork_vert : Iso 0 ((0, .cup ()) :: fork 0) [(0, .vertex ())] :=
  (Iso.move [] [(2, .cap ())] rfl
    (Iso.exchange (n := 0) 0 0 (.vertex ()) (.cup ()) (by decide))).symm.trans
    (Iso.move [(0, .vertex ())] [] rfl (Iso.zigLeft (n := 3) 2 (by decide)))

/-- A cup, a cap or a fork. -/
inductive Atom where
  | cup
  | cap
  | fork
deriving DecidableEq

namespace Atom

/-- The number of lower ends of an atom. -/
def dom : Atom → ℕ
  | cup => 0
  | cap => 2
  | fork => 1

/-- The number of upper ends of an atom. -/
def cod : Atom → ℕ
  | cap => 0
  | _ => 2

/-- The layers of an atom at a position. -/
def layers : ℕ → Atom → List Layer
  | i, cup => [(i, .cup ())]
  | i, cap => [(i, .cap ())]
  | i, fork => G2Layers.fork i

/-- Shifting the layers of an atom. -/
theorem shift_layers (j i : ℕ) (a : Atom) : shift j (a.layers i) = a.layers (j + i) := by
  cases a <;> simp [layers, shift_fork] <;> simp [shift]

/-- An atom fits on its lower ends. -/
theorem exec_layers (a : Atom) : exec a.dom (a.layers 0) = some a.cod := by
  cases a <;> rfl

end Atom

/-- The layers of a list of atoms. -/
def expand (l : List (ℕ × Atom)) : List Layer :=
  l.flatMap fun x => x.2.layers x.1

/-- The layers of a concatenation. -/
theorem expand_append (a b : List (ℕ × Atom)) : expand (a ++ b) = expand a ++ expand b :=
  List.flatMap_append

/-- Two atoms in the opposite order of heights, if they are apart. -/
def swapPair (n : ℕ) : ℕ × Atom → ℕ × Atom → Option (List (ℕ × Atom))
  | (i, a), (j, b) =>
    if i + a.cod ≤ j ∧ j - a.cod + a.dom + b.dom ≤ n then
      some [(j - a.cod + a.dom, b), (i, a)]
    else if j + b.dom ≤ i ∧ i - b.dom + b.dom + a.dom ≤ n then
      some [(j, b), (i - b.dom + b.cod, a)]
    else none

/-- A straight strand for a zigzag, and the other form of a join or of a fork on an arc. -/
def slidePair (n : ℕ) : ℕ × Atom → ℕ × Atom → Option (List (ℕ × Atom))
  | (i, .cup), (j, .cap) =>
    if (j + 1 = i ∧ i ≤ n) ∨ (j = i + 1 ∧ j ≤ n) then some [] else none
  | (i, .fork), (j, .cap) =>
    if j = i + 1 ∧ i + 2 ≤ n then some [(i + 1, .fork), (i, .cap)]
    else if j + 1 = i ∧ j + 2 ≤ n then some [(j, .fork), (j + 1, .cap)]
    else none
  | (i, .cup), (j, .fork) =>
    if i ≤ n ∧ j = i then some [(i, .cup), (i + 1, .fork)]
    else if i ≤ n ∧ j = i + 1 then some [(i, .cup), (i, .fork)]
    else none
  | _, _ => none

/-- The kinds of rewriting steps. -/
inductive Rewrite where
  | swap
  | slide

/-- A rewriting step at two neighbours. -/
def Rewrite.pair : Rewrite → ℕ → ℕ × Atom → ℕ × Atom → Option (List (ℕ × Atom))
  | swap => swapPair
  | slide => slidePair

/-- One rewriting step at the height `k`. -/
def rewriteAt (n : ℕ) (l : List (ℕ × Atom)) (k : ℕ) (r : Rewrite) :
    Option (List (ℕ × Atom)) :=
  match l.drop k, exec n (expand (l.take k)) with
  | x :: y :: t, some m => (r.pair m x y).map fun e => l.take k ++ e ++ t
  | _, _ => none

/-- A sequence of rewriting steps, each given with its height. -/
def rewrite (n : ℕ) : List (ℕ × Atom) → List (ℕ × Rewrite) → Option (List (ℕ × Atom))
  | l, [] => some l
  | l, (k, r) :: rs => (rewriteAt n l k r).bind fun l' => rewrite n l' rs

/-- Atoms that are apart commute. -/
theorem iso_swap {n i g : ℕ} {a b : Atom} (h : i + a.dom + g + b.dom ≤ n) :
    Iso n (a.layers i ++ b.layers (i + a.cod + g)) (b.layers (i + a.dom + g) ++ a.layers i) := by
  have hb : exec (g + b.dom) (b.layers g) = some (g + b.cod) := by
    simpa [Atom.shift_layers] using exec_shift b.exec_layers g 0
  have := (Iso.exchange_list a.exec_layers hb).shift i (n - (i + a.dom + g + b.dom))
  rw [show i + (a.dom + (g + b.dom)) + (n - (i + a.dom + g + b.dom)) = n by omega] at this
  simpa [shift_append, Atom.shift_layers, Nat.add_assoc] using this

/-- A step at two neighbours is an isotopy. -/
theorem iso_of_pair {n : ℕ} {r : Rewrite} {x y : ℕ × Atom} {e : List (ℕ × Atom)}
    (h : r.pair n x y = some e) : Iso n (x.2.layers x.1 ++ y.2.layers y.1) (expand e) := by
  obtain ⟨i, a⟩ := x
  obtain ⟨j, b⟩ := y
  cases r with
  | swap =>
    simp only [Rewrite.pair, swapPair] at h
    split at h
    · next hc =>
      obtain rfl := Option.some.inj h
      obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le hc.1
      rw [show i + a.cod + g - a.cod + a.dom = i + a.dom + g by omega] at hc ⊢
      simpa [expand] using iso_swap hc.2
    · split at h
      · next hc =>
        obtain rfl := Option.some.inj h
        obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le hc.1
        rw [show j + b.dom + g - b.dom + b.cod = j + b.cod + g by omega]
        simpa [expand] using (iso_swap (a := b) (b := a) (i := j) (g := g) (n := n)
          (by omega)).symm
      · simp at h
  | slide =>
    cases a <;> cases b <;> simp only [Rewrite.pair, slidePair] at h <;>
      first | simp at h; done | skip
    · split at h
      · next hc =>
        obtain rfl := Option.some.inj h
        rcases hc with ⟨rfl, hc⟩ | ⟨rfl, hc⟩
        · simpa [expand, Atom.layers, shift] using (Iso.zigLeft (n := n) j hc)
        · simpa [expand, Atom.layers, shift] using (Iso.zigRight (n := n) i hc)
      · simp at h
    · split at h
      · next hc =>
        obtain rfl := Option.some.inj h
        obtain ⟨hn, hj⟩ := hc
        subst j
        simpa [expand, Atom.layers, shift_cons, shift_fork] using
          cup_fork.beside (i := i) (n := n) (by omega)
      · split at h
        · next hc =>
          obtain rfl := Option.some.inj h
          obtain ⟨hn, hj⟩ := hc
          subst j
          simpa [expand, Atom.layers, shift_cons, shift_fork] using
            (cup_fork.beside (i := i) (n := n) (by omega)).symm
        · simp at h
    · split at h
      · next hc =>
        obtain rfl := Option.some.inj h
        obtain ⟨rfl, hn⟩ := hc
        simpa [expand, Atom.layers, shift_append, shift_fork, shift, fork, Nat.add_assoc] using
          fork_cap.beside (i := i) (n := n) (by omega)
      · split at h
        · next hc =>
          obtain rfl := Option.some.inj h
          obtain ⟨rfl, hn⟩ := hc
          simpa [expand, Atom.layers, shift_append, shift_fork, shift, fork, Nat.add_assoc] using
            (fork_cap.beside (i := j) (n := n) (by omega)).symm
        · simp at h

/-- One rewriting step is an isotopy. -/
theorem iso_of_rewriteAt {n k : ℕ} {r : Rewrite} {l l' : List (ℕ × Atom)}
    (h : rewriteAt n l k r = some l') : Iso n (expand l) (expand l') := by
  unfold rewriteAt at h
  split at h
  · next x y t m hd hm =>
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
    have hl : expand l = expand (l.take k) ++ expand [x, y] ++ expand t := by
      rw [← expand_append, ← expand_append]
      conv_lhs => rw [← List.take_append_drop k l, hd]
      simp
    rw [hl]
    simp only [expand_append]
    exact Iso.append_right (Iso.append_left hm (by simpa [expand] using iso_of_pair he)) _
  · simp at h

/-- A sequence of rewriting steps is an isotopy. -/
theorem iso_of_rewrite {n : ℕ} {l l' : List (ℕ × Atom)} (rs : List (ℕ × Rewrite))
    (h : rewrite n l rs = some l') : Iso n (expand l) (expand l') := by
  induction rs generalizing l with
  | nil => exact Option.some.inj h ▸ .refl _ _
  | cons x rs ih =>
    obtain ⟨k, r⟩ := x
    obtain ⟨l₁, h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
    exact (iso_of_rewriteAt h₁).trans (ih h₂)

/-- The two orders of a fork and an H-shaped piece on neighbouring strands. -/
theorem fork_hPiece : Iso 2 (fork 1 ++ hPiece 0) (fork 0 ++ hPiece 1) :=
  iso_of_rewrite (l := [(1, .fork), (0, .fork), (1, .fork), (2, .cap)])
    (l' := [(0, .fork), (1, .fork), (2, .fork), (3, .cap)])
    [(0, .swap), (1, .swap), (2, .slide)] rfl

/-- An H-shaped piece beside an arc to its right is two nested forks. -/
theorem cup_hPiece_right : Iso 1 ((1, .cup ()) :: hPiece 0) (fork 0 ++ fork 1) :=
  iso_of_rewrite (l := [(1, .cup), (0, .fork), (1, .fork), (2, .cap)])
    (l' := [(0, .fork), (1, .fork)]) [(0, .swap), (1, .swap), (2, .slide)] rfl

/-- An H-shaped piece beside an arc to its left is two nested forks. -/
theorem cup_hPiece_left : Iso 1 ((0, .cup ()) :: hPiece 1) (fork 0 ++ fork 0) :=
  iso_of_rewrite (l := [(0, .cup), (1, .fork), (2, .fork), (3, .cap)])
    (l' := [(0, .fork), (0, .fork)])
    [(0, .slide), (1, .swap), (0, .slide), (2, .swap), (1, .swap), (0, .slide)] rfl

/-- A join of a strand with an arc to its right is a fork. -/
theorem cup_join_right : Iso 1 ((1, .cup ()) :: join 0) (fork 0) :=
  iso_of_rewrite (l := [(1, .cup), (0, .fork), (1, .cap)]) (l' := [(0, .fork)])
    [(0, .swap), (1, .slide)] rfl

/-- A join of a strand with an arc to its left is a fork. -/
theorem cup_join_left : Iso 1 ((0, .cup ()) :: join 1) (fork 0) :=
  iso_of_rewrite (l := [(0, .cup), (1, .fork), (2, .cap)]) (l' := [(0, .fork)])
    [(0, .slide), (1, .swap), (0, .slide)] rfl

/-- A join of a strand with a fork to its right is H-shaped. -/
theorem fork_join_right : Iso 2 (fork 1 ++ join 0) (hPiece 0) :=
  iso_of_rewrite (l := [(1, .fork), (0, .fork), (1, .cap)])
    (l' := [(0, .fork), (1, .fork), (2, .cap)]) [(0, .swap), (1, .slide)] rfl

/-- An H-shaped piece with an arc on its left foot is two joins. -/
theorem hPiece_cap_left : Iso 3 (hPiece 1 ++ [(0, .cap ())]) (join 0 ++ join 0) :=
  iso_of_rewrite (l := [(1, .fork), (2, .fork), (3, .cap), (0, .cap)])
    (l' := [(0, .fork), (1, .cap), (0, .fork), (1, .cap)])
    [(2, .swap), (1, .swap), (0, .slide)] rfl

/-- An H-shaped piece with an arc on its right foot is two joins. -/
theorem hPiece_cap_right : Iso 3 (hPiece 0 ++ [(1, .cap ())]) (join 1 ++ join 0) :=
  iso_of_rewrite (l := [(0, .fork), (1, .fork), (2, .cap), (1, .cap)])
    (l' := [(1, .fork), (2, .cap), (0, .fork), (1, .cap)])
    [(1, .slide), (0, .swap), (2, .swap), (1, .swap)] rfl

end Skein.G2Layers
