/-
The finite checks on symbolic chord diagrams.
-/
import Canon.Lemmas.StableMappingClass.Generation.Symbolic

/-!
# Checks on symbolic diagrams

For a diagram of `j` handles' worth of chords, that is `2 j` chords, all ways of taking out `j`
handles are compared by given sequences of moves; the same is done before and after sliding one
chord over a neighbouring one.

## Main definitions

* `StableMappingClass.Generation.chains`: all ways of taking out several handles.
* `StableMappingClass.Generation.checkChains`: they agree up to the given moves.
* `StableMappingClass.Generation.checkSlides`: slides keep them up to the given moves.
-/

open FreeGroup

namespace StableMappingClass.Generation

variable {ι G : Type*}

/-- All sequences of `j` cuts at chords below `n`, one after the other. -/
def chains (n : ℕ) : ℕ → List (ℕ × Bool) → List (List (Cut ℕ))
  | 0, _ => [[]]
  | j + 1, S => (cuts n S).flatMap fun e => (chains n j e.rest).map (e :: ·)

/-- What is left after a sequence of cuts. -/
def chainRest (S : List (ι × Bool)) : List (Cut ι) → List (ι × Bool)
  | [] => S
  | e :: es => chainRest e.rest es

/-- The handles of a sequence of cuts. -/
def chainHandles [One G] [Mul G] [Inv G] (f : ι → G) (es : List (Cut ι)) : List (G × G) :=
  es.map (Cut.handle f)

/-- The new value of the chord of `l` when `l` slides over `m`. -/
def slideValue [One G] [Mul G] [Inv G] (f : ι → G) (l m : ι × Bool) : G :=
  bif l.2 then letterValue f l * letterValue f m else (letterValue f l * letterValue f m)⁻¹

/-- All sequences of cuts of the word give the handles of the first up to the moves, and leave
the same. -/
def checkChains (j : ℕ) (T : List (ℕ × Bool)) (certs : List (List ℕ)) : Bool :=
  let S := symWord (2 * j) T
  match chains (2 * j) j S with
  | [] => true
  | d :: ds => certs.length == (d :: ds).length && ((d :: ds).zip certs).all fun p =>
      chainRest S p.1 == chainRest S d &&
        applyCodes p.2 (chainHandles Sym.atom d) == chainHandles Sym.atom p.1

/-- Every first cut of a diagram of two handles is completed, unless there is no completion at
all; then two cuts without common chord are joined by one that meets both. -/
def checkLinks (T : List (ℕ × Bool)) : Bool :=
  let S := symWord 4 T
  if (chains 4 2 S).isEmpty then
    (cuts 4 S).all fun e => (cuts 4 S).all fun e' =>
      e.x.1 == e'.x.1 || e.x.1 == e'.y.1 || e.y.1 == e'.x.1 || e.y.1 == e'.y.1 ||
        (cuts 4 S).any fun c =>
          (c.x.1 == e.x.1 || c.x.1 == e.y.1 || c.y.1 == e.x.1 || c.y.1 == e.y.1) &&
          (c.x.1 == e'.x.1 || c.x.1 == e'.y.1 || c.y.1 == e'.x.1 || c.y.1 == e'.y.1)
  else (cuts 4 S).all fun e => !(cuts 4 e.rest).isEmpty

/-- The word before and after the slide of the letter `l` over `m`, with nothing between them,
as the inverse of `l` stands behind or before them. -/
def slideWords [DecidableEq ι] (A C : List (ι × Bool)) (l m : ι × Bool) :
    List (List (ι × Bool)) :=
  ((splits C).filterMap fun s =>
      if s.2.1 = flipLetter l then some (A ++ l :: s.1 ++ m :: flipLetter l :: s.2.2) else none) ++
    (splits A).filterMap fun s =>
      if s.2.1 = flipLetter l then some (s.1 ++ m :: flipLetter l :: s.2.2 ++ l :: C) else none

/-- One slide of a symbolic word agrees up to the moves. -/
def checkSlide (j : ℕ) (A C : List (ℕ × Bool)) (l m : ℕ × Bool) (cert : List ℕ) : Bool :=
  let W := A ++ l :: m :: C
  let f := Function.update Sym.atom l.1 (slideValue Sym.atom l m)
  match chains (2 * j) j W with
  | [] => true
  | d :: _ => (slideWords A C l m).all fun W' =>
      match chains (2 * j) j W' with
      | [] => false
      | d' :: _ => chainRest W d == chainRest W' d' &&
          applyCodes cert (chainHandles Sym.atom d) == chainHandles f d'

/-- All slides of neighbouring chords agree up to the moves. -/
def checkSlides (j : ℕ) (T : List (ℕ × Bool)) (certs : List (List ℕ)) : Bool :=
  (splits (symWord (2 * j) T)).all fun s => (splits s.2.2).all fun t =>
    !(decide (s.2.1.1 < 2 * j) && decide (t.2.1.1 < 2 * j) && decide (s.2.1.1 ≠ t.2.1.1) &&
        t.1.all fun z => decide (2 * j ≤ z.1)) ||
      checkSlide j s.1 t.2.2 s.2.1 t.2.1 (certs.getD (s.1.countP fun z => decide (z.1 < 2 * j)) [])

end StableMappingClass.Generation
