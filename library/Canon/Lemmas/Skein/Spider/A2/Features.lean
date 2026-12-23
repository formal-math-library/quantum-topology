/-
Loops, bigons and squares in layered A2 webs.
-/
import Canon.Lemmas.Skein.Spider.A2.Pieces

/-!
# Loops, bigons and squares

A list of layers is reducible if, after an isotopy, some consecutive layers are a bigon or a
square beside straight strands. Empty loops are erased. The file also has the isotopies that
expose a feature, or a simpler piece, where two neighbouring pieces meet.

## Main definitions

* `Skein.A2Layers.Bad`, `Skein.A2Layers.Reducible`: bigons, squares and their presence.
* `Skein.A2Layers.Erase`: isotopy and erasing of empty loops.

## Main results

* `Skein.A2Layers.hPiece_cap_left`, `Skein.A2Layers.hPiece_cap_right`: an H-shaped piece with an
  arc on one foot is two joins.
* `Skein.A2Layers.join_square_left`, `Skein.A2Layers.join_square_right`: a join on two
  neighbouring H-shaped pieces contains a square.
-/

namespace Skein.A2Layers

/-- An empty loop. -/
def loopWeb (x : Bool) : List Layer :=
  [(0, .cup x), (0, .cap x)]

/-- A loop ends at the word it starts from. -/
theorem exec_loopWeb (x : Bool) : exec [] (loopWeb x) = some [] := by
  cases x <;> rfl

/-- A bigon or a square, with the word below it. -/
inductive Bad : List Bool → List Layer → Prop
  | bigon (x : Bool) : Bad [!x] (fork 0 x ++ join 0 x)
  | square (x : Bool) : Bad [!x, x] (hPiece 0 x ++ hPiece 0 (!x))

/-- A feature ends at the word it starts from. -/
theorem Bad.exec_eq {d : List Bool} {B : List Layer} (h : Bad d B) : exec d B = some d := by
  cases h with
  | bigon x => cases x <;> rfl
  | square x => cases x <;> rfl

/-- Isotopy together with the erasing of empty loops. -/
inductive Erase : List Bool → List Layer → List Layer → Prop
  | iso {w : List Bool} {a b : List Layer} : Iso w a b → Erase w a b
  | erase {w u v : List Bool} (p : List Layer) (x : Bool) (q : List Layer) :
      exec w p = some (u ++ v) → Erase w (p ++ shift u.length (loopWeb x) ++ q) (p ++ q)
  | trans {w : List Bool} {a b c : List Layer} : Erase w a b → Erase w b c → Erase w a c

/-- Erasing loops keeps the word on top. -/
theorem Erase.exec_eq {w : List Bool} {a b : List Layer} (h : Erase w a b) :
    exec w a = exec w b := by
  induction h with
  | iso h => exact h.exec_eq
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | @erase u v p x q hp =>
    simp only [exec_append, hp, Option.bind_some]
    have := exec_shift (exec_loopWeb x) u v
    simp only [List.append_nil] at this
    rw [this, Option.bind_some]

/-- Erasing loops keeps the vertices. -/
theorem Erase.vertices_eq {w : List Bool} {a b : List Layer} (h : Erase w a b) :
    vertices a = vertices b := by
  induction h with
  | iso h => exact h.vertices_eq
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | erase p x q => simp [loopWeb, vertices, shift, Kind.vertices]

/-- Layers put after lists related by erasing. -/
theorem Erase.append_right {w : List Bool} {a b : List Layer} (h : Erase w a b) (s : List Layer) :
    Erase w (a ++ s) (b ++ s) := by
  induction h with
  | iso h => exact .iso (h.append_right s)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | erase p x q hp => simpa [List.append_assoc] using Erase.erase p x (q ++ s) hp

/-- An isotopic list has a feature beside straight strands. -/
def Reducible (w : List Bool) (l : List Layer) : Prop :=
  ∃ (u v d : List Bool) (B p q : List Layer),
    Bad d B ∧ exec w p = some (u ++ d ++ v) ∧ Iso w l (p ++ shift u.length B ++ q)

/-- Reducibility depends only on the isotopy class. -/
theorem Reducible.of_iso {w : List Bool} {l l' : List Layer} (h : Reducible w l')
    (hi : Iso w l l') : Reducible w l :=
  let ⟨u, v, d, B, p, q, hB, hp, h⟩ := h
  ⟨u, v, d, B, p, q, hB, hp, hi.trans h⟩

/-- Later layers keep a list reducible. -/
theorem Reducible.append_right {w : List Bool} {l : List Layer} (h : Reducible w l)
    (s : List Layer) : Reducible w (l ++ s) :=
  let ⟨u, v, d, B, p, q, hB, hp, h⟩ := h
  ⟨u, v, d, B, p, q ++ s, hB, hp, by simpa [List.append_assoc] using h.append_right s⟩

/-- Earlier layers keep a list reducible. -/
theorem Reducible.append_left {w m : List Bool} {l p₀ : List Layer} (hp₀ : exec w p₀ = some m)
    (h : Reducible m l) : Reducible w (p₀ ++ l) :=
  let ⟨u, v, d, B, p, q, hB, hp, h⟩ := h
  ⟨u, v, d, B, p₀ ++ p, q, hB, by simp [exec_append, hp₀, hp],
    by simpa [List.append_assoc] using h.append_left hp₀⟩

/-- Straight strands keep a list reducible. -/
theorem Reducible.shift {w : List Bool} {l : List Layer} (h : Reducible w l) (a c : List Bool) :
    Reducible (a ++ w ++ c) (A2Layers.shift a.length l) := by
  obtain ⟨u, v, d, B, p, q, hB, hp, h⟩ := h
  refine ⟨a ++ u, v ++ c, d, B, A2Layers.shift a.length p, A2Layers.shift a.length q, hB, ?_, ?_⟩
  · simpa using exec_shift hp a c
  · simpa [A2Layers.shift, Function.comp_def, Nat.add_assoc] using h.shift a c

/-- A feature beside straight strands is reducible. -/
theorem Bad.reducible {d : List Bool} {B : List Layer} (h : Bad d B) : Reducible d B :=
  ⟨[], [], d, B, [], [], h, by simp, by simpa [A2Layers.shift] using Iso.refl _ _⟩

/-- A fork with an arc to a strand on its right is a join. -/
theorem fork_cap_right (x : Bool) :
    Iso [!x, !x] (fork 0 x ++ [(1, .cap x)]) (join 0 (!x)) := by
  have h₁ : Iso [!x, !x] (fork 0 x ++ [(1, .cap x)])
      [(1, .vert x), (0, .cap (!x)), (1, .cap x)] := by
    simpa [shift, fork] using ((fork_iso x).shift [] [!x]).append_right [(1, .cap x)]
  exact h₁.trans (by simpa using (join_iso (!x)).symm)

/-- An H-shaped piece with an arc on its right foot is two joins. -/
theorem hPiece_cap_left (x : Bool) :
    Iso [x, !x, !x] (hPiece 0 (!x) ++ [(1, .cap x)]) (join 1 (!x) ++ join 0 x) := by
  have h₁ : Iso [!x, !x, !x, !x] (join 1 (!x) ++ [(1, .cap x)])
      (join 2 (!x) ++ [(1, .cap (!x))]) := by
    simpa [shift, join] using ((join_cap_iso (!x)).symm.shift [!x] [])
  refine Iso.trans (by
    simpa [hPiece] using h₁.append_left (w := [x, !x, !x]) (p := fork 0 (!x))
      (by cases x <;> rfl)) ?_
  have h₂ : Iso [x, !x, !x] (fork 0 (!x) ++ join 2 (!x)) (join 1 (!x) ++ fork 0 (!x)) := by
    cases x
    · exact Iso.exchange_list (u := [false]) (v := [true, true]) (a := fork 0 true)
        (b := join 0 true) (u' := [true, true]) (v' := [false]) rfl rfl
    · exact Iso.exchange_list (u := [true]) (v := [false, false]) (a := fork 0 false)
        (b := join 0 false) (u' := [false, false]) (v' := [true]) rfl rfl
  refine Iso.trans (by simpa using h₂.append_right [(1, .cap (!x))]) ?_
  cases x
  · exact (fork_cap_right true).append_left (w := [false, true, true]) (p := join 1 true) rfl
  · exact (fork_cap_right false).append_left (w := [true, false, false]) (p := join 1 false) rfl

/-- An H-shaped piece with an arc on its left foot is two joins. -/
theorem hPiece_cap_right (x : Bool) :
    Iso [x, x, !x] (hPiece 1 (!x) ++ [(0, .cap x)]) (join 0 x ++ join 0 (!x)) := by
  cases x
  · exact ((Iso.exchange_list (u := [false, true]) (v := [true, true]) (a := [(0, .cap false)])
      (b := join 0 true) (u' := []) (v' := [false]) rfl rfl).symm).append_left
      (w := [false, false, true]) (p := fork 1 true) rfl
  · exact ((Iso.exchange_list (u := [true, false]) (v := [false, false]) (a := [(0, .cap true)])
      (b := join 0 false) (u' := []) (v' := [true]) rfl rfl).symm).append_left
      (w := [true, true, false]) (p := fork 1 false) rfl

/-- An H-shaped piece with an arc on both feet has a bigon. -/
theorem hPiece_cap_bigon (x : Bool) :
    Reducible [!x, x] (hPiece 0 x ++ [(0, .cap x)]) := by
  have hi : Iso [!x, x] (hPiece 0 x ++ [(0, .cap x)])
      (fork 0 x ++ join 0 x ++ [(0, .cap (!x))]) := by
    simpa [hPiece, List.append_assoc] using
      (join_cap_iso x).append_left (w := [!x, x]) (p := fork 0 x) (by cases x <;> rfl)
  refine ⟨[], [x], [!x], _, [], [(0, .cap (!x))], Bad.bigon x, rfl, ?_⟩
  simpa [shift] using hi

/-- An H-shaped piece on an arc has a bigon. -/
theorem cup_hPiece_bigon (x : Bool) :
    Reducible [] ((0, .cup (!x)) :: hPiece 0 x) := by
  have hi : Iso [] ((0, .cup (!x)) :: hPiece 0 x)
      ([(0, .cup x)] ++ (fork 1 x ++ join 1 x)) := by
    simpa [hPiece] using
      ((cup_fork_left x).trans (cup_fork_right x).symm).append_right (join 1 x)
  refine ⟨[x], [], [!x], _, [(0, .cup x)], [], Bad.bigon x, by cases x <;> rfl, ?_⟩
  simpa [shift, fork, join] using hi

/-- Two nested forks under an H-shaped piece on their right have a square. -/
theorem fork_fork_square_left (x : Bool) :
    Reducible [!x] (fork 0 x ++ fork 0 (!x) ++ hPiece 1 x) := by
  have hi := (cup_hPiece_right (!x)).symm.append_right (hPiece 1 x)
  refine ⟨[!x], [], [x, !x], _, [(0, .cup (!x))], [], by simpa using Bad.square (!x),
    by cases x <;> rfl, ?_⟩
  simpa [shift, hPiece, fork, join] using hi

/-- Two nested forks under an H-shaped piece on their left have a square. -/
theorem fork_fork_square_right (x : Bool) :
    Reducible [x] (fork 0 (!x) ++ fork 1 x ++ hPiece 0 x) := by
  have hi : Iso [x] (fork 0 (!x) ++ fork 1 x ++ hPiece 0 x)
      ((1, .cup (!x)) :: hPiece 0 (!x) ++ hPiece 0 x) := by
    have h := cup_hPiece_left (!x)
    simp only [Bool.not_not] at h
    exact h.symm.append_right (hPiece 0 x)
  refine ⟨[], [x], [x, !x], _, [(1, .cup (!x))], [], by simpa using Bad.square (!x),
    by cases x <;> rfl, ?_⟩
  simpa [shift] using hi

/-- A fork under two H-shaped pieces has a square. -/
theorem fork_hPiece_square (x : Bool) :
    Reducible [x, x] (fork 0 (!x) ++ hPiece 1 x ++ hPiece 0 x) := by
  have hi : Iso [x, x] (fork 0 (!x) ++ hPiece 1 x ++ hPiece 0 x)
      (fork 1 (!x) ++ hPiece 0 (!x) ++ hPiece 0 x) := by
    simpa using (fork_hPiece (!x)).symm.append_right (hPiece 0 x)
  refine ⟨[], [!x], [x, !x], _, fork 1 (!x), [], by simpa using Bad.square (!x),
    by cases x <;> rfl, ?_⟩
  simpa [shift] using hi

/-- A join on two neighbouring H-shaped pieces, the lower one to the right, has a square. -/
theorem join_square_left (x : Bool) :
    Reducible [x, x, !x] (hPiece 1 (!x) ++ hPiece 0 (!x) ++ join 1 x) := by
  refine ⟨[!x], [!x], [!x, x], _, fork 0 (!x), [(2, .cap x)], Bad.square x,
    by cases x <;> rfl, ?_⟩
  cases x
  · calc
      Iso [false, false, true] (hPiece 1 true ++ hPiece 0 true ++ join 1 false)
          (fork 0 true ++ hPiece 2 true ++ (join 1 true ++ join 1 false)) :=
        (Iso.exchange_list (u := [false]) (v := [false, true]) (a := fork 0 true)
          (b := hPiece 0 true) (u' := [true, true]) (v' := [true, false]) rfl rfl).symm.append_right
          (join 1 true ++ join 1 false)
      Iso [false, false, true] _
          (fork 0 true ++ (fork 2 true ++ (join 1 true ++ join 2 true)) ++ join 1 false) :=
        (((Iso.exchange_list (u := [true, true]) (v := [true, true]) (a := join 0 true)
          (b := join 0 true) (u' := [false]) (v' := [false]) rfl rfl).shift [true] []).symm.append_left
          (w := [false, false, true]) (p := fork 0 true ++ fork 2 true) rfl).append_right
          (join 1 false)
      Iso [false, false, true] _
          (fork 0 true ++ hPiece 1 false ++ (join 2 true ++ join 1 false)) :=
        ((((hPiece_iso false).symm.shift [true] [true]).append_left (w := [false, false, true])
          (p := fork 0 true) rfl).append_right (join 2 true ++ join 1 false))
      Iso [false, false, true] _
          (fork 0 true ++ hPiece 1 false ++ (hPiece 1 true ++ [(2, Kind.cap false)])) :=
        Iso.append_left (m := [true, false, true, true]) (p := fork 0 true ++ hPiece 1 false)
          (a := join 2 true ++ join 1 false) (b := hPiece 1 true ++ [(2, Kind.cap false)]) rfl
          (by simpa [A2Layers.shift, join, hPiece, fork] using
            (hPiece_cap_left false).symm.shift [true] [])
  · calc
      Iso [true, true, false] (hPiece 1 false ++ hPiece 0 false ++ join 1 true)
          (fork 0 false ++ hPiece 2 false ++ (join 1 false ++ join 1 true)) :=
        (Iso.exchange_list (u := [true]) (v := [true, false]) (a := fork 0 false)
          (b := hPiece 0 false) (u' := [false, false]) (v' := [false, true]) rfl rfl).symm.append_right
          (join 1 false ++ join 1 true)
      Iso [true, true, false] _
          (fork 0 false ++ (fork 2 false ++ (join 1 false ++ join 2 false)) ++ join 1 true) :=
        (((Iso.exchange_list (u := [false, false]) (v := [false, false]) (a := join 0 false)
          (b := join 0 false) (u' := [true]) (v' := [true]) rfl rfl).shift [false] []).symm.append_left
          (w := [true, true, false]) (p := fork 0 false ++ fork 2 false) rfl).append_right
          (join 1 true)
      Iso [true, true, false] _
          (fork 0 false ++ hPiece 1 true ++ (join 2 false ++ join 1 true)) :=
        ((((hPiece_iso true).symm.shift [false] [false]).append_left (w := [true, true, false])
          (p := fork 0 false) rfl).append_right (join 2 false ++ join 1 true))
      Iso [true, true, false] _
          (fork 0 false ++ hPiece 1 true ++ (hPiece 1 false ++ [(2, Kind.cap true)])) :=
        Iso.append_left (m := [false, true, false, false]) (p := fork 0 false ++ hPiece 1 true)
          (a := join 2 false ++ join 1 true) (b := hPiece 1 false ++ [(2, Kind.cap true)]) rfl
          (by simpa [A2Layers.shift, join, hPiece, fork] using
            (hPiece_cap_left true).symm.shift [false] [])

/-- A join on two neighbouring H-shaped pieces, the lower one to the left, has a square. -/
theorem join_square_right (x : Bool) :
    Reducible [!x, x, x] (hPiece 0 x ++ hPiece 1 x ++ join 0 x) := by
  refine ⟨[], [!x, !x], [!x, x], _, fork 2 (!x), [(1, .cap x)], Bad.square x,
    by cases x <;> rfl, ?_⟩
  cases x
  · calc
      Iso [true, false, false] (hPiece 0 false ++ hPiece 1 false ++ join 0 false)
          (hPiece 0 false ++ fork 2 true ++ (join 1 true ++ join 0 false)) :=
        (((hPiece_iso false).shift [false] []).append_left (w := [true, false, false])
          (p := hPiece 0 false) rfl).append_right (join 0 false)
      Iso [true, false, false] _
          (fork 2 true ++ hPiece 0 false ++ (join 1 true ++ join 0 false)) :=
        (Iso.exchange_list (u := [true, false]) (v := [false]) (a := hPiece 0 false)
          (b := fork 0 true) (u' := [false, true]) (v' := [true, true]) rfl rfl).append_right
          (join 1 true ++ join 0 false)
      Iso [true, false, false] _
          (fork 2 true ++ hPiece 0 false ++ (hPiece 0 true ++ [(1, Kind.cap false)])) :=
        Iso.append_left (m := [false, true, true, true]) (p := fork 2 true ++ hPiece 0 false)
          (a := join 1 true ++ join 0 false) (b := hPiece 0 true ++ [(1, Kind.cap false)]) rfl
          (by simpa [A2Layers.shift, join, hPiece, fork] using
            (hPiece_cap_left false).symm.shift [] [true])
  · calc
      Iso [false, true, true] (hPiece 0 true ++ hPiece 1 true ++ join 0 true)
          (hPiece 0 true ++ fork 2 false ++ (join 1 false ++ join 0 true)) :=
        (((hPiece_iso true).shift [true] []).append_left (w := [false, true, true])
          (p := hPiece 0 true) rfl).append_right (join 0 true)
      Iso [false, true, true] _
          (fork 2 false ++ hPiece 0 true ++ (join 1 false ++ join 0 true)) :=
        (Iso.exchange_list (u := [false, true]) (v := [true]) (a := hPiece 0 true)
          (b := fork 0 false) (u' := [true, false]) (v' := [false, false]) rfl rfl).append_right
          (join 1 false ++ join 0 true)
      Iso [false, true, true] _
          (fork 2 false ++ hPiece 0 true ++ (hPiece 0 false ++ [(1, Kind.cap true)])) :=
        Iso.append_left (m := [true, false, false, false]) (p := fork 2 false ++ hPiece 0 true)
          (a := join 1 false ++ join 0 true) (b := hPiece 0 false ++ [(1, Kind.cap true)]) rfl
          (by simpa [A2Layers.shift, join, hPiece, fork] using
            (hPiece_cap_left true).symm.shift [] [false])

end Skein.A2Layers
