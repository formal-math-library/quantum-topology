import Canon.AlgebraicTopology.LoopSpace.Recognition
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homotopy.HomotopyGroup

open scoped unitInterval Topology Topology.Homotopy

namespace WeakEquivalence

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- `f` lifts maps of `K` relative to `A`, up to homotopy relative to `A`: every `b : K → Y`
whose restriction to `A` is `f ∘ a` is homotopic relative to `A` to `f ∘ c` for an extension `c`
of `a`. -/
def Help (f : C(X, Y)) (K : Type*) [TopologicalSpace K] (A : Set K) : Prop :=
  ∀ (a : C(A, X)) (b : C(K, Y)), (∀ z : A, f (a z) = b z) →
    ∃ c : C(K, X), (∀ z : A, c z = a z) ∧ (f.comp c).HomotopicRel b A

/-- The same with a prescribed homotopy on `A`: given `a : A → X`, `b : K → Y` and a homotopy `h`
from `f ∘ a` to `b` on `A`, there are an extension `c` of `a` and a homotopy from `f ∘ c` to `b`
that extends `h`. -/
def HelpHomotopy (f : C(X, Y)) (K : Type*) [TopologicalSpace K] (A : Set K) : Prop :=
  ∀ (a : C(A, X)) (b : C(K, Y)) (h : C(A × I, Y)), (∀ z, h (z, 0) = f (a z)) →
    (∀ z : A, h (z, 1) = b z) →
    ∃ (c : C(K, X)) (Γ : C(K × I, Y)), (∀ z : A, c z = a z) ∧ (∀ k, Γ (k, 0) = f (c k)) ∧
      (∀ k, Γ (k, 1) = b k) ∧ ∀ (z : A) (t : I), Γ (z, t) = h (z, t)

/-- The part `J` of the boundary of the cube `I × Iⁿ`: the bottom `t = 0` and the sides. -/
def cubeJ (n : ℕ) : Set (Fin (n + 1) → I) :=
  {y | y 0 = 0 ∨ ∃ j : Fin n, y j.succ = 0 ∨ y j.succ = 1}

/-- The lifting property for cubes with data constant on `J`: `u : I × Iⁿ → Y` is `f x₀` on `J`
and `f ∘ v` on the top `t = 1`, where `v : Iⁿ → X` is `x₀` on the boundary. Then `u` is homotopic
relative to the boundary to `f ∘ w`, with `w` equal to `x₀` on `J` and to `v` on the top. -/
def CubeHelp (f : C(X, Y)) (n : ℕ) : Prop :=
  ∀ (x₀ : X) (v : C(Fin n → I, X)) (u : C(Fin (n + 1) → I, Y)),
    (∀ s ∈ Cube.boundary (Fin n), v s = x₀) → (∀ y ∈ cubeJ n, u y = f x₀) →
    (∀ s, u (Fin.cons 1 s) = f (v s)) →
    ∃ w : C(Fin (n + 1) → I, X), (∀ y ∈ cubeJ n, w y = x₀) ∧ (∀ s, w (Fin.cons 1 s) = v s) ∧
      (f.comp w).HomotopicRel u (Cube.boundary (Fin (n + 1)))

/-- The closed unit ball of `ℝⁿ`. -/
abbrev Ball (n : ℕ) : Type := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1

/-- The unit sphere, as a subset of the closed unit ball. -/
def ballSphere (n : ℕ) : Set (Ball n) := {z | ‖(z : EuclideanSpace ℝ (Fin n))‖ = 1}

/-- The standard `n`-simplex. -/
abbrev Simplex (n : ℕ) : Type := stdSimplex ℝ (Fin (n + 1))

/-- The boundary of the standard simplex: the points with a vanishing coordinate. -/
def simplexBoundary (n : ℕ) : Set (Simplex n) := {x | ∃ i, (x : Fin (n + 1) → ℝ) i = 0}

end WeakEquivalence
