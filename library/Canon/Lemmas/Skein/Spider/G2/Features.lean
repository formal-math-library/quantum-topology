/-
Loops and small faces in layered G2 webs.
-/
import Canon.Lemmas.Skein.Spider.G2.Pieces

/-!
# Loops and small faces

A list of layers is reducible if, after an isotopy, some consecutive layers are a loop, or a face
with fewer than six sides, beside straight strands.  The file collects the features that appear
where two or three pieces meet.

## Main definitions

* `Skein.G2Layers.chain`: a face with `m + 2` sides, one leg below and the others above.
* `Skein.G2Layers.Bad`, `Skein.G2Layers.Reducible`: the small faces and their presence.

## Main results

* `Skein.G2Layers.Reducible.of_iso`, `Skein.G2Layers.Reducible.inside`: reducibility is local.
* `Skein.G2Layers.hPiece_hPiece_square`, …: the features where pieces meet.
-/

namespace Skein.G2Layers

open PlanarWebSignature

attribute [local simp] shift_shift

/-- A face with `m + 2` sides with one leg below: two forks, `m` forks along the left side, and an
arc that closes the face. -/
def chain (m : ℕ) : List Layer :=
  fork 0 ++ fork 1 ++ (List.range m).flatMap fork ++ [(m, .cap ())]

/-- A loop or a face with fewer than six sides, with the number of strands below it. -/
inductive Bad : ℕ → List Layer → Prop
  | loop : Bad 0 [(0, .cup ()), (0, .cap ())]
  | monogon : Bad 1 (fork 0 ++ [(0, .cap ())])
  | face (m : Fin 4) : Bad 1 (chain m)

/-- An isotopic list has a feature beside straight strands. -/
def Reducible (n : ℕ) (l : List Layer) : Prop :=
  ∃ (u v d : ℕ) (B p q : List Layer),
    Bad d B ∧ exec n p = some (u + d + v) ∧ Iso n l (p ++ shift u B ++ q)

/-- Reducibility depends only on the isotopy class. -/
theorem Reducible.of_iso {n : ℕ} {l l' : List Layer} (h : Reducible n l')
    (hi : Iso n l l') : Reducible n l :=
  let ⟨u, v, d, B, p, q, hB, hp, h⟩ := h
  ⟨u, v, d, B, p, q, hB, hp, hi.trans h⟩

/-- Later layers keep a list reducible. -/
theorem Reducible.append_right {n : ℕ} {l : List Layer} (h : Reducible n l) (s : List Layer) :
    Reducible n (l ++ s) :=
  let ⟨u, v, d, B, p, q, hB, hp, h⟩ := h
  ⟨u, v, d, B, p, q ++ s, hB, hp, by simpa [List.append_assoc] using h.append_right s⟩

/-- Earlier layers keep a list reducible. -/
theorem Reducible.append_left {n m : ℕ} {l p₀ : List Layer} (hp₀ : exec n p₀ = some m)
    (h : Reducible m l) : Reducible n (p₀ ++ l) :=
  let ⟨u, v, d, B, p, q, hB, hp, h⟩ := h
  ⟨u, v, d, B, p₀ ++ p, q, hB, exec_append_some hp₀ hp,
    by simpa [List.append_assoc] using h.append_left hp₀⟩

/-- Straight strands keep a list reducible. -/
theorem Reducible.shift {n : ℕ} {l : List Layer} (h : Reducible n l) (a c : ℕ) :
    Reducible (a + n + c) (PlanarWebSignature.shift a l) := by
  obtain ⟨u, v, d, B, p, q, hB, hp, h⟩ := h
  refine ⟨a + u, v + c, d, B, PlanarWebSignature.shift a p, PlanarWebSignature.shift a q,
    hB, ?_, ?_⟩
  · rw [exec_shift hp a c]
    congr 1
    omega
  · simpa [shift_append] using h.shift a c

/-- A feature inside a web. -/
theorem Reducible.inside {n N : ℕ} {l : List Layer} (h : Reducible n l) (u v : ℕ) (p : List Layer)
    (hp : exec N p = some (u + n + v)) : Reducible N (p ++ PlanarWebSignature.shift u l) :=
  (h.shift u v).append_left hp

/-- A rewriting that exposes a feature. -/
theorem reducible_of_rewrite {n u v d : ℕ} {l l' p q : List (ℕ × Atom)} {B : List Layer}
    (rs : List (ℕ × Rewrite)) (hB : Bad d B) (h : rewrite n l rs = some l')
    (hp : exec n (expand p) = some (u + d + v))
    (he : expand l' = expand p ++ PlanarWebSignature.shift u B ++ expand q) :
    Reducible n (expand l) :=
  ⟨u, v, d, B, expand p, expand q, hB, hp, he ▸ iso_of_rewrite rs h⟩

/-- An H-shaped piece with an arc on both feet has a bigon. -/
theorem hPiece_cap_bigon : Reducible 2 (hPiece 0 ++ [(0, .cap ())]) :=
  reducible_of_rewrite (l := [(0, .fork), (1, .fork), (2, .cap), (0, .cap)]) (p := [])
    (q := [(0, .cap)]) (u := 0) (v := 1) [(2, .swap)] (Bad.face 0) rfl rfl rfl

/-- A join on an arc has a monogon. -/
theorem cup_join_monogon : Reducible 0 ((0, .cup ()) :: join 0) :=
  reducible_of_rewrite (l := [(0, .cup), (0, .fork), (1, .cap)]) (p := [(0, .cup)]) (q := [])
    (u := 1) (v := 0) [(0, .slide)] Bad.monogon rfl rfl rfl

/-- A join on a fork has a bigon. -/
theorem fork_join_bigon : Reducible 1 (fork 0 ++ join 0) :=
  reducible_of_rewrite (l := [(0, .fork), (0, .fork), (1, .cap)]) (p := []) (q := [])
    (u := 0) (v := 0) [(1, .slide)] (Bad.face 0) rfl rfl rfl

/-- A join on an H-shaped piece has a triangle. -/
theorem hPiece_join_triangle : Reducible 2 (hPiece 0 ++ join 0) :=
  reducible_of_rewrite (l := [(0, .fork), (1, .fork), (2, .cap), (0, .fork), (1, .cap)]) (p := [])
    (q := [(1, .cap)]) (u := 0) (v := 1) [(2, .swap), (3, .swap)] (Bad.face 1) rfl rfl rfl

/-- An H-shaped piece on an arc has a bigon. -/
theorem cup_hPiece_bigon : Reducible 0 ((0, .cup ()) :: hPiece 0) :=
  reducible_of_rewrite (l := [(0, .cup), (0, .fork), (1, .fork), (2, .cap)])
    (p := [(0, .cup)]) (q := []) (u := 1) (v := 0) [(0, .slide), (2, .slide)] (Bad.face 0)
    rfl rfl rfl

/-- An H-shaped piece on a fork has a triangle. -/
theorem fork_hPiece_triangle : Reducible 1 (fork 0 ++ hPiece 0) :=
  reducible_of_rewrite (l := [(0, .fork), (0, .fork), (1, .fork), (2, .cap)]) (p := []) (q := [])
    (u := 0) (v := 0) [(2, .slide), (1, .swap)] (Bad.face 1) rfl rfl rfl

/-- Two H-shaped pieces on one pair of strands have a square. -/
theorem hPiece_hPiece_square : Reducible 2 (hPiece 0 ++ hPiece 0) :=
  reducible_of_rewrite
    (l := [(0, .fork), (1, .fork), (2, .cap), (0, .fork), (1, .fork), (2, .cap)]) (p := [])
    (q := [(2, .cap)]) (u := 0) (v := 1) [(2, .swap), (3, .swap), (4, .swap)] (Bad.face 2)
    rfl rfl rfl

/-- A fork on the right end of a fork, under an H-shaped piece on the left, has a square. -/
theorem fork_fork_square_left : Reducible 1 (fork 0 ++ fork 1 ++ hPiece 0) :=
  reducible_of_rewrite (l := [(0, .fork), (1, .fork), (0, .fork), (1, .fork), (2, .cap)])
    (p := []) (q := []) (u := 0) (v := 0) [] (Bad.face 2) rfl rfl rfl

/-- A fork on the left end of a fork, under an H-shaped piece on the right, has a square. -/
theorem fork_fork_square_right : Reducible 1 (fork 0 ++ fork 0 ++ hPiece 1) :=
  reducible_of_rewrite (l := [(0, .fork), (0, .fork), (1, .fork), (2, .fork), (3, .cap)])
    (p := []) (q := []) (u := 0) (v := 0) [(3, .slide), (2, .swap), (1, .swap)] (Bad.face 2)
    rfl rfl rfl

/-- Two H-shaped pieces and a fork between them on the right have a pentagon. -/
theorem hPiece_fork_pentagon_left : Reducible 2 (hPiece 0 ++ fork 1 ++ hPiece 0) :=
  reducible_of_rewrite
    (l := [(0, .fork), (1, .fork), (2, .cap), (1, .fork), (0, .fork), (1, .fork), (2, .cap)])
    (p := []) (q := [(3, .cap)]) (u := 0) (v := 1)
    [(2, .swap), (3, .swap), (2, .swap), (4, .swap), (3, .swap), (5, .swap), (4, .slide)]
    (Bad.face 3) rfl rfl rfl

/-- Two H-shaped pieces and a fork between them on the left have a pentagon. -/
theorem hPiece_fork_pentagon_right : Reducible 2 (hPiece 0 ++ fork 0 ++ hPiece 1) :=
  reducible_of_rewrite
    (l := [(0, .fork), (1, .fork), (2, .cap), (0, .fork), (1, .fork), (2, .fork), (3, .cap)])
    (p := []) (q := [(3, .cap)]) (u := 0) (v := 1)
    [(2, .swap), (3, .swap), (4, .swap), (5, .swap)] (Bad.face 3) rfl rfl rfl

/-- Three H-shaped pieces on neighbouring pairs of strands have a pentagon. -/
theorem hPiece_pentagon : Reducible 3 (hPiece 1 ++ hPiece 0 ++ hPiece 1) :=
  reducible_of_rewrite
    (l := [(1, .fork), (2, .fork), (3, .cap), (0, .fork), (1, .fork), (2, .cap), (1, .fork),
      (2, .fork), (3, .cap)])
    (p := [(0, .fork)]) (q := [(5, .cap), (1, .cap)]) (u := 2) (v := 1)
    [(2, .swap), (1, .swap), (0, .swap), (4, .slide), (3, .swap), (5, .swap), (4, .swap),
      (6, .swap), (5, .swap), (7, .swap), (6, .swap)] (Bad.face 3) rfl rfl rfl

/-- A join on two neighbouring H-shaped pieces has a square. -/
theorem hPiece_join_square : Reducible 3 (hPiece 1 ++ hPiece 0 ++ join 1) :=
  reducible_of_rewrite
    (l := [(1, .fork), (2, .fork), (3, .cap), (0, .fork), (1, .fork), (2, .cap), (1, .fork),
      (2, .cap)])
    (p := [(0, .fork)]) (q := [(4, .cap), (1, .cap)]) (u := 2) (v := 1)
    [(2, .swap), (1, .swap), (0, .swap), (4, .slide), (3, .swap), (5, .swap), (4, .swap),
      (6, .swap), (5, .swap)] (Bad.face 2) rfl rfl rfl

end Skein.G2Layers
