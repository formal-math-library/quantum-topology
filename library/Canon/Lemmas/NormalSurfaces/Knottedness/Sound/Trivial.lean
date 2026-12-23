/-
Trivial walks in the boundary and complexes useful for the fundamental group.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Groups

/-!
# Trivial walks

A closed walk in the lakes that crosses the marks at most three times is trivial when it is what
the boundary of a small disc would be: without crossings it is null in its face; with two it
crosses one line of marks there and back; with three it goes round a vertex where three marks
meet. The segments between the crossings are compared in the universal group of face cochains,
after sliding the crossings along lines of marks. A complex is useful for the fundamental group
when every such walk that is null in the complex is trivial; this is the predicate by which
soundness of the certificate is proved.

## Main definitions

* `PatternedComplex.Sector`: two marks that follow one another round a vertex.
* `PatternedComplex.Slide`: moving a crossing along a line of marks.
* `PatternedComplex.IsTrivialWalk`, `PatternedComplex.IsPiUseful`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

variable (C : PatternedComplex)

/-- The value of a walk in the complex. -/
noncomputable def piValue (l : List (Fin C.size)) : C.Pi :=
  C.walkValue C.piCochain.corner l

/-- The value of a walk in the faces. -/
noncomputable def faceValue (l : List (Fin C.size)) : C.FacePi :=
  C.walkValue C.faceCochain.corner l

/-- The potential at a corner in the universal group of face cochains. -/
noncomputable def faceCorner (d : Fin C.size) : C.FacePi :=
  C.faceCochain.corner d

/-- The marked corner `y` is the first one after the marked corner `x` round their vertex. -/
def Sector (x y : Fin C.size) : Prop :=
  C.mark x = true ∧ C.mark y = true ∧
    ∃ n, 0 < n ∧ (C.turn ^ n) x = y ∧ ∀ i, 0 < i → i < n → C.mark ((C.turn ^ i) x) = false

/-- Crossing the mark of `d` is moving by `a`, crossing that of `d'` and moving by `b`, as one
slides along a line of marks through vertices where only two marks meet. -/
inductive Slide : Fin C.size → C.FacePi → Fin C.size → C.FacePi → Prop
  /-- Staying. -/
  | refl (d : Fin C.size) : Slide d 1 d 1
  /-- Past a vertex at the tail where two marks meet. -/
  | vertex {d x : Fin C.size} : C.Sector d x → C.Sector x d → d ≠ x →
      Slide d (C.faceCorner d * (C.faceCorner (C.turn x))⁻¹) (C.boundaryMate x)
        (C.faceCorner x * (C.faceCorner (C.turn d))⁻¹)
  /-- Crossing backwards. -/
  | reverse {d d' : Fin C.size} {a b : C.FacePi} : Slide d a d' b →
      Slide (C.boundaryMate d) b⁻¹ (C.boundaryMate d') a⁻¹
  /-- Sliding back. -/
  | symm {d d' : Fin C.size} {a b : C.FacePi} : Slide d a d' b → Slide d' a⁻¹ d b⁻¹
  /-- Sliding on. -/
  | trans {d d' d'' : Fin C.size} {a b a' b' : C.FacePi} : Slide d a d' b → Slide d' a' d'' b' →
      Slide d (a * a') d'' (b' * b)

/-- The walk `l` up to rotation crosses no mark and is null in its face, or crosses one line of
marks there and back, or goes round a vertex of three marks. -/
inductive IsTrivialWalk (l : List (Fin C.size)) : Prop
  /-- No crossing. -/
  | null : (∀ d ∈ l, C.mark d = false) → C.faceValue l = 1 → IsTrivialWalk l
  /-- One line there and back. -/
  | line (n : ℕ) {d x : Fin C.size} {s t : List (Fin C.size)} {a b : C.FacePi} :
      l.rotate n = d :: s ++ C.boundaryMate x :: t → C.mark d = true → C.mark x = true →
      (∀ e ∈ s ++ t, C.mark e = false) → C.Slide d a x b →
      b * C.faceValue s = 1 → C.faceValue t * a = 1 → IsTrivialWalk l
  /-- Round a vertex of three marks, with the vertex or against it. -/
  | tripod (n : ℕ) (d x : Fin 3 → Fin C.size) (s : Fin 3 → List (Fin C.size))
      (a b : Fin 3 → C.FacePi) :
      l.rotate n = d 0 :: s 0 ++ d 1 :: s 1 ++ d 2 :: s 2 → (∀ i, C.mark (d i) = true) →
      (∀ i, ∀ e ∈ s i, C.mark e = false) → Function.Injective x →
      ((∀ i, C.Sector (x i) (x (i + 1)) ∧ C.Slide (d i) (a i) (x i) (b i) ∧
          b i * C.faceValue (s i) * a (i + 1) =
            C.faceCorner (C.turn (x i)) * (C.faceCorner (x (i + 1)))⁻¹) ∨
        ∀ i, C.Sector (x (i + 1)) (x i) ∧ C.Slide (d i) (a i) (C.boundaryMate (x i)) (b i) ∧
          b i * C.faceValue (s i) * a (i + 1) =
            C.faceCorner (x i) * (C.faceCorner (C.turn (x (i + 1))))⁻¹) →
      IsTrivialWalk l

/-- Every closed walk in the lakes that crosses the marks at most three times and is null in the
complex is trivial. -/
def IsPiUseful : Prop :=
  ∀ l, C.IsWalk l → l.countP C.mark ≤ 3 → C.piValue l = 1 → C.IsTrivialWalk l

end NormalSurfaces.Knottedness.PatternedComplex
