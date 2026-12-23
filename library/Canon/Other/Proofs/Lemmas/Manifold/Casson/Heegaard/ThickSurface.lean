import Canon.Other.Proofs.Manifold.Casson.Heegaard
import Canon.Other.Proofs.Manifold.Casson.ReciprocalSurgery

/-!
# Thickened surfaces of genus one in a marked splitting

A thickened surface of genus one with one boundary circle is a positive smooth embedding of the
product of a punctured torus and a line. A splitting runs along it when it cuts that product at
height `0`; a marking is adapted to it when its first two generators are the two circles of the
torus through the point opposite the puncture.

## Main definitions

* `Canon.CassonHeegaard.IsThickSurface`
* `Canon.CassonHeegaard.SplitsAlong`
* `Canon.CassonHeegaard.IsAdapted`
* `Canon.CassonHeegaard.IsStabilisation`
-/

noncomputable section

open Set Topology Module
open scoped Manifold ContDiff

namespace Canon.CassonHeegaard

/-- The closed disc of radius one about `(1, 1)` in angle coordinates of the torus. -/
def puncture : Set (Circle × Circle) :=
  (fun v : ℝ × ℝ => (Circle.exp v.1, Circle.exp v.2)) '' {v | v.1 ^ 2 + v.2 ^ 2 ≤ 1}

/-- The punctured torus times a line. -/
def thickDomain : Set ((Circle × Circle) × ℝ) := {p | p.1 ∉ puncture}

/-- The circle of radius two about the puncture, at height `0`. -/
def surfaceBoundary : Set ((Circle × Circle) × ℝ) :=
  range fun t : ℝ => ((Circle.exp (2 * Real.cos t), Circle.exp (2 * Real.sin t)), 0)

/-- Angle coordinates on the torus times a line. -/
def thickCoord (v : EuclideanSpace ℝ (Fin 3)) : (Circle × Circle) × ℝ :=
  ((Circle.exp (v 0), Circle.exp (v 1)), v 2)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The map `e` is a positive thickening of a surface of genus one bounded by `K`. -/
structure IsThickSurface (o : ManifoldOrientation (𝓡 3) M) (K : Set M)
    (e : (Circle × Circle) × ℝ → M) : Prop where
  injOn : InjOn e thickDomain
  contMDiffOn : ContMDiffOn (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e thickDomain
  orientation : ∀ v, thickCoord v ∈ thickDomain →
    ∃ h : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3, IsPositiveFrame (o.orient (e (thickCoord v)))
      fun i => differential (𝓡 3) (𝓡 3) (e ∘ thickCoord) v
        (EuclideanSpace.single (Fin.cast h i) 1)
  image_boundary : e '' surfaceBoundary = K

/-- The sets cut the thickened surface at height `0`, the first below. -/
structure SplitsAlong (U V : Set M) (e : (Circle × Circle) × ℝ → M) : Prop where
  mem_left : ∀ p ∈ thickDomain, e p ∈ U ↔ p.2 ≤ 0
  mem_right : ∀ p ∈ thickDomain, e p ∈ V ↔ 0 ≤ p.2

/-- The first two generators of the marking are the circles of the torus through `(-1, -1)` at
height `0`, each run once with increasing angle. -/
def IsAdapted {o : ManifoldOrientation (𝓡 3) M} {g : ℕ} {U V : Set M}
    (m : HeegaardMarking o g U V) (e : (Circle × Circle) × ℝ → M) : Prop :=
  ∀ i : Fin g, (i : ℕ) = 0 → ∃ p q : Path m.base m.base,
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = m.a i ∧
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) = m.b i ∧
    (∀ t : unitInterval, (p t : M) =
      e ((Circle.exp (Real.pi + 2 * Real.pi * t), Circle.exp Real.pi), 0)) ∧
    ∀ t : unitInterval, (q t : M) =
      e ((Circle.exp Real.pi, Circle.exp (Real.pi + 2 * Real.pi * t)), 0)

/-- The upper half of the solid torus of core radius `2` and thickness `1 / 2` about the second
axis. -/
def unknottedHandle : Set (EuclideanSpace ℝ (Fin 3)) :=
  {v | 0 ≤ v 2 ∧ (Real.sqrt (v 0 ^ 2 + v 2 ^ 2) - 2) ^ 2 + v 1 ^ 2 ≤ 1 / 4}

/-- `U'` is `U` with an unknotted handle across the surface added, and `V'` what is left of `V`. -/
def IsStabilisation (U V U' V' : Set M) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin 3) → M, IsOpenEmbedding φ ∧ φ ⁻¹' U = {v | v 2 ≤ 0} ∧
    φ ⁻¹' V = {v | 0 ≤ v 2} ∧ U' = U ∪ φ '' unknottedHandle ∧
    V' = closure (V \ φ '' unknottedHandle)

end Canon.CassonHeegaard

end
