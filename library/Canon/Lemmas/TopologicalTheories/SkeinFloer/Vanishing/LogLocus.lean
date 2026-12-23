/-
The logarithms of a function over a set and the classes pulled back to them by the direction map.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Quadratic.Direction

/-!
# Logarithms of a function over a set

For `f : U → ℂ` and a set `S` the space `logLocus f S` of pairs `(u, w)` with `u` in `S` and
`exp w = f u` is one sheet of the pulled back cover over `S`.  A map `y` on `S` with
`splitSquare ∘ y = f` sends it to the unit sphere by the direction map.  The vanishing class of
`y` is the pull-back of a fixed generator of the sphere; modulo classes of a point it depends on
`y` only through its homotopy class, and changes by the determinant under orthogonal matrices.

## Main results

* `FarTopology.SkeinFloer.logLocus`, `FarTopology.SkeinFloer.vanishingClass`.
* `FarTopology.SkeinFloer.vanishingClass_eq_of_homotopy`: invariance.
* `FarTopology.SkeinFloer.vanishingClass_matrix`: the determinant rule.
* `FarTopology.SkeinFloer.map_vanishingClass`: naturality.
-/

open AlgebraicTopology Metric Matrix

universe w

noncomputable section

namespace FarTopology.SkeinFloer

variable {U : Type} [TopologicalSpace U]

/-- The points of `S` with a logarithm of the value of `f`. -/
def logLocus (f : U → ℂ) (S : Set U) : Set (U × ℂ) := {p | p.1 ∈ S ∧ Complex.exp p.2 = f p.1}

/-- The map of logarithms over a map of spaces which preserves the function. -/
def logLocusMap {U' : Type} [TopologicalSpace U'] {f : U → ℂ} {f' : U' → ℂ} {S : Set U}
    {S' : Set U'} (G : C(U', U)) (hS : Set.MapsTo G S' S) (hf : ∀ u ∈ S', f' u = f (G u)) :
    C(logLocus f' S', logLocus f S) where
  toFun p := ⟨(G p.1.1, p.1.2), hS p.2.1, p.2.2.trans (hf _ p.2.1)⟩

variable {f : U → ℂ} {S : Set U} {d : ℕ}

/-- The vectors of `d + 1` complex coordinates, as pairs of real vectors. -/
abbrev SplitCoord (d : ℕ) : Type := EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin (d + 1))

/-- The lift of `y` to the logarithms, into the pairs of a vector and a logarithm. -/
def squareLogLift (y : C(S, SplitCoord d)) (hy : ∀ u, splitSquare (y u) = f u) :
    C(logLocus f S, standardSquareLogSet d) where
  toFun p := ⟨(y ⟨p.1.1, p.2.1⟩, p.1.2), (hy _).trans p.2.2.symm⟩
  continuous_toFun := by fun_prop

/-- The direction of `y` on the logarithms. -/
def directionMap (y : C(S, SplitCoord d)) (hy : ∀ u, splitSquare (y u) = f u) :
    C(logLocus f S, unitSphere d) :=
  quadraticDirection.comp (squareLogLift y hy)

/-- Maps homotopic through maps with the same square have homotopic directions. -/
theorem directionMap_homotopic (H : C(unitInterval × S, SplitCoord d))
    (hH : ∀ t u, splitSquare (H (t, u)) = f u) (y₀ y₁ : C(S, SplitCoord d))
    (hy₀ : ∀ u, splitSquare (y₀ u) = f u) (hy₁ : ∀ u, splitSquare (y₁ u) = f u)
    (h₀ : ∀ u, H (0, u) = y₀ u) (h₁ : ∀ u, H (1, u) = y₁ u) :
    (directionMap y₀ hy₀).Homotopic (directionMap y₁ hy₁) :=
  ⟨{  toFun := fun q => quadraticDirection
        ⟨(H (q.1, ⟨q.2.1.1, q.2.2.1⟩), q.2.1.2), (hH _ _).trans q.2.2.2.symm⟩
      continuous_toFun := quadraticDirection.continuous.comp (by fun_prop)
      map_zero_left := fun p => by simp only [h₀]; rfl
      map_one_left := fun p => by simp only [h₁]; rfl }⟩

variable (R : Type w) [CommRing R]

/-- A generator of the top cohomology of the sphere modulo the classes of a point. -/
def sphereGenerator (d : ℕ) : singularCohomologyB R (unitSphere d) R d :=
  (exists_isReducedGenerator_of_isSphereClass
    (exists_isSphereClass_sphere R d).choose_spec.choose_spec).choose

/-- The chosen class is a generator. -/
theorem isReducedGenerator_sphereGenerator (d : ℕ) :
    IsReducedGenerator R (sphereGenerator R d) :=
  (exists_isReducedGenerator_of_isSphereClass
    (exists_isSphereClass_sphere R d).choose_spec.choose_spec).choose_spec

/-- **The vanishing class of `y`.** -/
def vanishingClass (y : C(S, SplitCoord d)) (hy : ∀ u, splitSquare (y u) = f u) :
    singularCohomologyB R (logLocus f S) R d :=
  singularCohomologyB.map R R d (directionMap y hy) (sphereGenerator R d)

variable {R}

/-- Homotopic maps have the same vanishing class. -/
theorem vanishingClass_eq_of_homotopy (H : C(unitInterval × S, SplitCoord d))
    (hH : ∀ t u, splitSquare (H (t, u)) = f u) (y₀ y₁ : C(S, SplitCoord d))
    (hy₀ : ∀ u, splitSquare (y₀ u) = f u) (hy₁ : ∀ u, splitSquare (y₁ u) = f u)
    (h₀ : ∀ u, H (0, u) = y₀ u) (h₁ : ∀ u, H (1, u) = y₁ u) :
    vanishingClass R y₀ hy₀ = vanishingClass R y₁ hy₁ := by
  rw [vanishingClass, singularCohomologyB.map_eq_of_homotopic R R d
    (directionMap_homotopic H hH y₀ y₁ hy₀ hy₁ h₀ h₁)]
  rfl

/-- **An orthogonal change of coordinates multiplies the vanishing class by its determinant**,
modulo the classes of a point. -/
theorem vanishingClass_matrix {P : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hP : P ∈ complexOrthogonalSet (Fin (d + 1))) (ε : R)
    (hε : P.det = 1 ∧ ε = 1 ∨ P.det = -1 ∧ ε = -1) (y y' : C(S, SplitCoord d))
    (hy : ∀ u, splitSquare (y u) = f u) (hy' : ∀ u, splitSquare (y' u) = f u)
    (h : ∀ u, y' u = splitMulVec P (y u)) :
    vanishingClass R y' hy' - ε • vanishingClass R y hy ∈ pointClasses R (logLocus f S) d := by
  have e : directionMap y' hy' =
      (quadraticDirection.comp (squareLogMatrixMap P hP)).comp (squareLogLift y hy) :=
    ContinuousMap.ext fun p => congrArg quadraticDirection (Subtype.ext (Prod.ext (h _) rfl))
  rw [vanishingClass, e]
  exact map_direction_matrix hP ε hε _ _

/-- **Naturality**: pulled back along a map preserving the function, the class is that of the
composite. -/
theorem map_vanishingClass {U' : Type} [TopologicalSpace U'] {f' : U' → ℂ} {S' : Set U'}
    (G : C(U', U)) (hS : Set.MapsTo G S' S) (hf : ∀ u ∈ S', f' u = f (G u))
    (y : C(S, SplitCoord d)) (hy : ∀ u, splitSquare (y u) = f u) (y' : C(S', SplitCoord d))
    (hy' : ∀ u, splitSquare (y' u) = f' u) (h : ∀ u : S', y' u = y ⟨G u, hS u.2⟩) :
    singularCohomologyB.map R R d (logLocusMap G hS hf) (vanishingClass R y hy) =
      vanishingClass R y' hy' := by
  rw [vanishingClass, singularCohomologyB.map_map]
  refine congrArg (fun g => singularCohomologyB.map R R d g (sphereGenerator R d)) ?_
  exact ContinuousMap.ext fun p =>
    congrArg quadraticDirection (Subtype.ext (Prod.ext (h ⟨p.1.1, p.2.1⟩).symm rfl))

end FarTopology.SkeinFloer
