import Mathlib.Data.List.Dedup

/-!
# A computable model of the squares and hexagons of the cube of resolutions

A code with at most three crossings is given by the table of its edges, the slot `s` of the
crossing `c` having the number `4 c + s`. A state is the set of `B`-smoothed crossings and a
labelling the set of the slots labelled `x`, both as bit masks; tables are packed into single
numbers, which the kernel handles fast. The functions below list the steps along the edges of the
cube, their partners across squares by the right pair rule, and test the squares and the hexagon.
They are run once on every planar code.
-/

namespace Canon

namespace LinkHomology

namespace SquareModel

/-- Hands a number to a continuation after it is brought to a literal, so that the kernel
computes it once. -/
def forced {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

/-- The entry `i` of a table packed into one number, sixteen bits to an entry. -/
def entry (M i : Nat) : Nat := (M >>> (16 * i)) % 65536

/-- Whether bit `i` of `m` is set, by primitive operations. -/
def hasBit (m i : Nat) : Bool := Nat.beq (Nat.mod (Nat.shiftRight m i) 2) 1

/-- The table of the values of `f` below `N`, packed into one number. -/
def pack (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => pack f k + f k * 2 ^ (16 * k)

/-- The slot joined to `i` by the smoothing of the state `T`. -/
def smoothed (T i : Nat) : Nat :=
  bif hasBit T (i / 4) then 8 * (i / 4) + 3 - i else bif Nat.beq (i % 2) 0 then i + 1 else i - 1

/-- The slots met in following `g` and `f` in turn from `i`. -/
def walk (f g : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, m => m
  | k + 1, i, m => bif hasBit m i then m else walk f g k (f (g i)) (m ||| 2 ^ i ||| 2 ^ g i)

/-- One round of a search under `f` and `g` among the numbers below `N`. -/
def grow (f g : Nat → Nat) (N m : Nat) : Nat :=
  (List.range N).foldl (fun m i => bif hasBit m i then m ||| 2 ^ f i ||| 2 ^ g i else m) m

/-- The search from `i` in `N` rounds, stopped when nothing is gained. -/
def search (f g : Nat → Nat) (N : Nat) : Nat → Nat → Nat
  | 0, m => m
  | k + 1, m => bif Nat.beq (grow f g N m) m then m else search f g N k (grow f g N m)

/-- Whether every set of a table contains its own index and the images of an index under `f` and
`g` have the same set. -/
def isClosed (f g : Nat → Nat) (N : Nat) (M : Nat → Nat) : Bool :=
  (List.range N).all fun i => hasBit (M i) i &&
    Nat.beq (M (f i)) (M i) && Nat.beq (M (g i)) (M i)

/-- The circles of the state `T` through the slots. -/
def circles (P n T : Nat) : Nat :=
  pack (fun i => walk (entry P) (smoothed T) (4 * n) i 0) (4 * n)

/-- The circles of all the states, packed with two hundred bits to a state. -/
def allCircles (P n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => allCircles P n k + circles P n k * 2 ^ (200 * k)

/-- The circles of one state in the table of all. -/
def atState (Ms T : Nat) : Nat := (Ms >>> (200 * T)) % 2 ^ 200

/-- Whether the tables are circles, no change of smoothing keeps two circles apart, and each
change only affects the circles through the arcs at its crossing. -/
def isValid (P n Ms : Nat) : Bool :=
  (List.range (2 ^ n)).all fun T =>
    let M := atState Ms T
    isClosed (entry P) (smoothed T) (4 * n) (entry M) &&
      (List.range n).all fun a => hasBit T a ||
        let M' := atState Ms (T ||| 2 ^ a)
        let C := entry M (4 * a) ||| entry M (4 * a + 2)
        (Nat.beq (entry M (4 * a)) (entry M (4 * a + 2)) ||
            Nat.beq (entry M' (4 * a)) (entry M' (4 * a + 2))) &&
          Nat.beq (entry M' (4 * a) ||| entry M' (4 * a + 2)) C &&
          (List.range (4 * n)).all fun i => hasBit C i || Nat.beq (entry M' i) (entry M i)

/-- A set of slots, kept if the condition holds. -/
def keep (b : Bool) (m : Nat) : Nat := bif b then m else 0

/-- The labellings joined to the labelling `l` by the edge at `a` from the circles `M` to `M'`. -/
def next (M M' : Nat → Nat) (a l : Nat) : List Nat :=
  let p := 4 * a
  let q := 4 * a + 2
  let rest := l ^^^ (l &&& (M p ||| M q))
  bif !Nat.beq (M p) (M q) then
    bif !Nat.beq (M' p) (M' q) || (hasBit l p && hasBit l q) then []
    else [rest ||| keep (hasBit l p || hasBit l q) (M' p)]
  else bif !Nat.beq (M' p) (M' q) then
    bif hasBit l p then [rest ||| M' p ||| M' q]
    else [rest ||| M' p, rest ||| M' q]
  else []

/-- Whether the arcs at `a` and `b` form a ladybug, `M` and `M'` being the circles before and
after surgery at `a`. -/
def isLadybug (M M' a b : Nat) : Bool :=
  Nat.beq (entry M (4 * a + 2)) (entry M (4 * a)) &&
    Nat.beq (entry M (4 * b)) (entry M (4 * a)) &&
      Nat.beq (entry M (4 * b + 2)) (entry M (4 * a)) &&
        !Nat.beq (entry M' (4 * b)) (entry M' (4 * b + 2))

/-- The partners of the middle labelling `h` of a path from `g` to `y` over the state `T`, along
`a` and then `b`, by the right pair rule. -/
def partners (Ms : Nat) (T a b g h y : Nat) : List Nat :=
  let M := atState Ms T
  let Ma := atState Ms (T ||| 2 ^ a)
  let Mb := atState Ms (T ||| 2 ^ b)
  let lady := isLadybug M Ma a b
  (next (entry M) (entry Mb) b g).filter fun k =>
    (next (entry Mb) (entry (atState Ms (T ||| 2 ^ a ||| 2 ^ b))) a k).any (Nat.beq y) &&
    (!lady || (hasBit k (4 * a) == hasBit h (4 * a) &&
      hasBit k (4 * a + 2) == hasBit h (4 * a + 2)))

/-- The unions of subfamilies of a list of sets. -/
def unions : List Nat → List Nat
  | [] => [0]
  | m :: ms => unions ms ++ (unions ms).map (m ||| ·)

/-- Whether all squares of a two-crossing code have single mutual partners. -/
def squareOK (code : Nat) : Bool :=
  forced code fun P => forced (allCircles P 2 4) fun Ms =>
  isValid P 2 Ms && (unions ((List.range 8).map (entry (atState Ms 0))).dedup).all fun g =>
    (next (entry (atState Ms 0)) (entry (atState Ms 1)) 0 g).all (fun h =>
      (next (entry (atState Ms 1)) (entry (atState Ms 3)) 1 h).all fun y =>
        match partners Ms 0 0 1 g h y with
        | [k] => (partners Ms 0 1 0 g k y).any (Nat.beq h)
        | _ => false) &&
    (next (entry (atState Ms 0)) (entry (atState Ms 2)) 1 g).all fun h =>
      (next (entry (atState Ms 2)) (entry (atState Ms 3)) 0 h).all fun y =>
        match partners Ms 0 1 0 g h y with
        | [k] => (partners Ms 0 0 1 g k y).any (Nat.beq h)
        | _ => false

/-- The paths reached by six moves round the three crossings from the path through `h` and `y`. -/
def hexagonEnds (Ms : Nat) (g h y z : Nat) : List (Nat × Nat) :=
  let s₁ := (partners Ms 0 0 1 g h y).map fun k => (k, y)
  let s₂ := s₁.flatMap fun p => (partners Ms 2 0 2 p.1 p.2 z).map fun m => (p.1, m)
  let s₃ := s₂.flatMap fun p => (partners Ms 0 1 2 g p.1 p.2).map fun k => (k, p.2)
  let s₄ := s₃.flatMap fun p => (partners Ms 4 1 0 p.1 p.2 z).map fun m => (p.1, m)
  let s₅ := s₄.flatMap fun p => (partners Ms 0 2 0 g p.1 p.2).map fun k => (k, p.2)
  s₅.flatMap fun p => (partners Ms 1 2 1 p.1 p.2 z).map fun m => (p.1, m)

/-- Whether the hexagon of a three-crossing code closes. -/
def hexagonOK (code : Nat) : Bool :=
  forced code fun P => forced (allCircles P 3 8) fun Ms =>
  isValid P 3 Ms && (unions ((List.range 12).map (entry (atState Ms 0))).dedup).all fun g =>
    (next (entry (atState Ms 0)) (entry (atState Ms 1)) 0 g).all fun h =>
      (next (entry (atState Ms 1)) (entry (atState Ms 3)) 1 h).all fun y =>
        (next (entry (atState Ms 3)) (entry (atState Ms 7)) 2 y).all fun z =>
          (hexagonEnds Ms g h y z).all fun p => Nat.beq p.1 h && Nat.beq p.2 y

/-- The slot after `i` round its crossing. -/
def turned (i : Nat) : Nat := 4 * (i / 4) + (i + 1) % 4

/-- The faces of a code. -/
def faces (P n : Nat) : Nat :=
  pack (fun i => walk (fun j => turned (entry P j)) id (4 * n + 1) i 0) (4 * n)

/-- The pieces of a code. -/
def pieces (P n : Nat) : Nat :=
  pack (fun i => search (entry P) turned (4 * n) (4 * n) (2 ^ i)) (4 * n)

/-- Whether a code is non-planar, certified by its faces and pieces. -/
def isNotPlanar (code n : Nat) : Bool :=
  forced code fun P => forced (faces P n) fun F => forced (pieces P n) fun K =>
  isClosed (fun j => turned (entry P j)) id (4 * n) (entry F) &&
    isClosed (entry P) turned (4 * n) (entry K) &&
    ((List.range (4 * n)).map (entry F)).dedup.length !=
      n + 2 * ((List.range (4 * n)).map (entry K)).dedup.length

/-- The number of the unshaded slot number `m` when slot `0` of crossing `c` has shade `r c`. -/
def unshaded (r : List Bool) (m : Nat) : Nat :=
  4 * (m / 2) + 2 * (m % 2) + if r.getD (m / 2) false then 1 else 0

/-- The number of the shaded slot number `m`. -/
def shaded (r : List Bool) (m : Nat) : Nat :=
  4 * (m / 2) + 2 * (m % 2) + if r.getD (m / 2) false then 0 else 1

/-- The code in which the unshaded slot number `m` is joined to the shaded slot number `p m`. -/
def codeOf (n : Nat) (r : List Bool) (p : List Nat) : Nat :=
  pack (fun i => if i == unshaded r (i / 2) then shaded r (p.getD (i / 2) 0)
    else unshaded r (p.idxOf (i / 2))) (4 * n)

/-- All orders of a list. -/
def orders : List Nat → List (List Nat)
  | [] => [[]]
  | a :: l => (orders l).flatMap fun q =>
      (List.range (q.length + 1)).map fun k => q.take k ++ a :: q.drop k

end SquareModel

end LinkHomology

end Canon
