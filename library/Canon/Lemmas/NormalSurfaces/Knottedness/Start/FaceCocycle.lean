/-
Values mod two on the edges of the boundary triangles of listed tetrahedra.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Stage
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two

/-!
# Cocycles on the boundary of listed tetrahedra

The first homology of the boundary of listed tetrahedra enters the certificate of knottedness
through values mod two on the edges of the faces without partner, adding up round each of them.
Against these stand the walks along such faces and the values in a group that add up round every
tetrahedron.

## Main definitions

* `Stage.IsFaceCocycle`: values on pairs in a boundary face, adding up round it.
* `Stage.IsBoundaryWalk`: closed walks along boundary faces.
* `Stage.IsTetraCocycle`: values in a group on pairs in a tetrahedron, multiplying round it.
* `Stage.HasOddWalksEssential`, `Stage.HasFourFaceClasses`: the two facts about the exterior of a
  knot that make its first stage useful.
-/

namespace NormalSurfaces.Knottedness.Stage

variable {V : Type*} [DecidableEq V] {n : ℕ} (v : Fin n → Fin 4 → V)

/-- Values on pairs of vertices that add up round every face without partner. -/
def IsFaceCocycle (w : V → V → ZMod 2) : Prop :=
  ∀ p, partner v p = none → ∀ a ∈ faceSet v p, ∀ b ∈ faceSet v p, ∀ c ∈ faceSet v p,
    w a b + w b c = w a c

/-- A closed walk of `k` steps, each inside a face without partner. -/
def IsBoundaryWalk (x : ℕ → V) (k : ℕ) : Prop :=
  x k = x 0 ∧ ∀ i < k, ∃ p, partner v p = none ∧ x i ∈ faceSet v p ∧ x (i + 1) ∈ faceSet v p

/-- Values in a group on pairs of vertices that multiply round every tetrahedron. -/
def IsTetraCocycle {G : Type*} [Group G] (ρ : V → V → G) : Prop :=
  ∀ t a b c, ρ (v t a) (v t b) * ρ (v t b) (v t c) = ρ (v t a) (v t c)

/-- A boundary walk on which some face cocycle is odd is not null in the tetrahedra: some values
in a group are nontrivial along it. -/
def HasOddWalksEssential : Prop :=
  ∀ w, IsFaceCocycle v w → ∀ x k, IsBoundaryWalk v x k →
    ∑ i ∈ Finset.range k, w (x i) (x (i + 1)) = 1 →
      ∃ (G : Type) (_ : Group G) (ρ : V → V → G), IsTetraCocycle v ρ ∧
        ((List.range k).map fun i => ρ (x i) (x (i + 1))).prod ≠ 1

/-- The face cocycles have at most four classes. -/
def HasFourFaceClasses : Prop :=
  ∃ F : (V → V → ZMod 2) → ZMod 2 × ZMod 2, ∀ w w', IsFaceCocycle v w → IsFaceCocycle v w' →
    F w = F w' → ∃ f : V → ZMod 2, ∀ p, partner v p = none → ∀ a ∈ faceSet v p, ∀ b ∈ faceSet v p,
      w a b + w' a b = f a + f b

variable {v}

/-- A face cocycle is zero on equal ends. -/
theorem IsFaceCocycle.apply_self {w : V → V → ZMod 2} (hw : IsFaceCocycle v w) {p : Fin n × Fin 4}
    (hp : partner v p = none) {a : V} (ha : a ∈ faceSet v p) : w a a = 0 := by
  simpa using hw p hp a ha a ha a ha

/-- A face cocycle is symmetric. -/
theorem IsFaceCocycle.comm {w : V → V → ZMod 2} (hw : IsFaceCocycle v w) {p : Fin n × Fin 4}
    (hp : partner v p = none) {a b : V} (ha : a ∈ faceSet v p) (hb : b ∈ faceSet v p) :
    w a b = w b a := by
  have h := hw p hp a ha b hb a ha
  rwa [hw.apply_self hp ha, CharTwo.add_eq_zero] at h

end NormalSurfaces.Knottedness.Stage
