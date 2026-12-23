import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.LevelMove

/-!
# The complex of the webs of a coloured braid word

The cohomology of the webs for all levels of the letters of a coloured braid word is a complex. The
differential of a negative letter goes to the next level, and the one of a positive letter to the
level before.

## Main definitions

* `WebsterWilliamson.letterMap`: the differential of one letter, for modules for all levels.
* `WebsterWilliamson.levelDiff`: the total differential.
* `WebsterWilliamson.levelPiece`: the part of one internal and one homological degree.
* `WebsterWilliamson.levelHomology`: the homology.
* `WebsterWilliamson.LevelWebs μ w`: webs for all levels, with the moves between them.
-/

open Soergel

noncomputable section

namespace WebsterWilliamson

variable {n : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)}

/-- One letter gets the next level. The levels of the other letters do not change. -/
def Levels.IsNext (t : Fin w.length) (I J : Levels μ w) : Prop :=
  (J t : ℕ) = I t + 1 ∧ ∀ s ≠ t, (J s : ℕ) = I s

/-- The homological degree. -/
def Levels.degree (I : Levels μ w) : ℤ :=
  ∑ t, if w[t].2 then -(I t : ℤ) else I t

/-- The internal degree of the unit class. -/
def Levels.shift (I : Levels μ w) : ℤ :=
  ∑ t : Fin w.length, ((I t : ℤ) ^ 2 -
    Singular.endColours (w.take t) μ (lo n w[t].1) * Singular.endColours (w.take t) μ (hi n w[t].1))
      - I.degree

section Total

variable {R : Type*} [CommRing R] {X : Levels μ w → Type*} [∀ I, AddCommGroup (X I)]
  [∀ I, Module R (X I)]

open scoped Classical in
/-- The map of one letter. It goes to the next level if the letter is negative, and to the level
before if it is positive. -/
def letterMap (up : ∀ {t} {I J : Levels μ w}, I.IsNext t J → X I →ₗ[R] X J)
    (down : ∀ {t} {I J : Levels μ w}, I.IsNext t J → X J →ₗ[R] X I) (t : Fin w.length)
    (I J : Levels μ w) : X I →ₗ[R] X J :=
  if w[t].2 then if h : J.IsNext t I then down h else 0
  else if h : I.IsNext t J then up h else 0

variable (f : Fin w.length → ∀ I J, X I →ₗ[R] X J) (P : ∀ I, ℤ → Submodule R (X I)) (p b : ℤ)

/-- The differential of the total complex of modules for all levels. The map `f t` changes the level
of the letter `t`. -/
def levelDiff : Module.End R (∀ I, X I) :=
  LinearMap.pi fun J ↦ ∑ I, ∑ t,
    ((-1 : R) ^ (∑ s ∈ Finset.Iio t, (I s : ℕ)) • f t I J) ∘ₗ LinearMap.proj I

/-- The part of the internal degree `p` and the homological degree `b`. -/
def levelPiece : Submodule R (∀ I, X I) :=
  Submodule.pi Set.univ fun I ↦ if I.degree = b then P I (p - I.shift) else ⊥

/-- The cycles of the internal degree `p` and the homological degree `b`. -/
def levelCycles : Submodule R (∀ I, X I) :=
  levelPiece P p b ⊓ LinearMap.ker (levelDiff f)

/-- The homology in the internal degree `p` and the homological degree `b`. -/
abbrev levelHomology : Type _ :=
  levelCycles f P p b ⧸
    ((levelPiece P p (b - 1)).map (levelDiff f)).submoduleOf (levelCycles f P p b)

end Total

variable (μ w) in
/-- Webs for all levels of the letters of a word. If a letter gets the next level, then one index is
moved to another strand. -/
structure LevelWebs where
  /-- The web for given levels. -/
  web : Levels μ w → Web (∑ r, μ r)
  [finite_vertex (I : Levels μ w) : Finite (web I).Vertex]
  [finite_edge (I : Levels μ w) : Finite (web I).Edge]
  /-- A letter gets the next level. -/
  move {t : Fin w.length} {I J : Levels μ w} (h : I.IsNext t J) : (web I).Move (web J)

namespace LevelWebs

theorem lt_maxLevel {t : Fin w.length} {I J : Levels μ w} (h : I.IsNext t J) :
    (I t : ℕ) < maxLevel μ w t := by
  have := (J t).2
  have := h.1
  omega

/-- The closed webs of a word. -/
@[simps]
def closed : LevelWebs μ w where
  web I := wordWeb μ w fun t ↦ I t
  finite_vertex _ := inferInstanceAs (Finite (Fin _))
  finite_edge _ := inferInstanceAs (Finite (Fin _))
  move h := wordWeb.move (lt_maxLevel h) h.1 h.2

/-- The open webs of a word. -/
@[simps]
def opened : LevelWebs μ w where
  web I := openWordWeb μ w fun t ↦ I t
  finite_vertex _ := inferInstanceAs (Finite (Fin _))
  finite_edge _ := inferInstanceAs (Finite (Fin _))
  move h := openWordWeb.move (lt_maxLevel h) h.1 h.2

end LevelWebs

end WebsterWilliamson
