/-
Almost normal 2-spheres: statements.
-/
import Canon.NormalSurface.Gluing
import Canon.TopManifold.Closed
import Canon.TopManifold.Orientation
import Mathlib.Computability.Partrec
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Almost normal 2-spheres

The criterion of Rubinstein and Thompson for the 3-sphere, and the bound that makes almost
normal 2-spheres detectable by a finite search.
-/

open Metric

namespace TetrahedralGluing

/-- Rubinstein–Thompson: let a closed, connected, orientable 3-manifold be triangulated by gluing
the faces of finitely many tetrahedra in pairs, and suppose that every normal 2-sphere is the
linking sphere of a vertex.  Then the manifold is the 3-sphere exactly when it contains an almost
normal 2-sphere with no tube between parallel discs.

Convention: a tube may not join two discs of one type (¬ HasParallelTube): two parallel vertex links so tubed are an almost normal sphere in every triangulation, so the claim fails as we read it literally; the manifold is the space of the gluing.

Catalogue: qt-thm-w-rubinsteinthompson-almost-normal-2-sphere-criter
First proved or stated (we believe): Rubinstein (1995), An algorithm to recognize the 3-sphere; Thompson (1994), Thin position and the recognition problem for S^3. -/
theorem homeomorph_sphere_iff_exists_almostNormal_sphere {n : ℕ}
    (g : TetrahedralGluing (Fin n)) [ConnectedSpace g.space]
    (hM : TopManifold.IsClosedManifold 3 g.space)
    (hO : Nonempty (TopManifold.Orientation 3 g.space))
    (hN : ∀ S : Set g.space, g.IsNormalSurface S →
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ∃ v, g.IsVertexLink v S) :
    Nonempty (g.space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ↔
      ∃ S : Set g.space, g.IsAlmostNormalSurface S ∧ ¬ g.HasParallelTube S ∧
        Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  sorry

/-- Almost normal 2-spheres, in the octagon-only sense, are detectable by a bounded search.  A
computable function `B` of the number of tetrahedra bounds the weight of some almost normal
2-sphere, if there is one and every normal 2-sphere is vertex-linking; so an algorithm decides
whether there is one.  For each weight there are only finitely many almost normal surfaces up to
normal isotopy, and their coordinates can be listed by an algorithm.

Convention: algorithms read a gluing as its list of numbers; a surface is listed by its piece coordinates, tetrahedron after tetrahedron, which determine it up to normal isotopy.

Catalogue: qt-thm-w-almost-normal-2-spheres-are-detectable-by-a-boun
First proved or stated (we believe): Thompson (1994), Thin position and the recognition problem for S^3 [octagons, modifying Haken's algorithm]; Rubinstein (1995), An algorithm to recognize the 3-sphere; Haken (1961), Theorie der Normalflächen [search for normal surfaces]. -/
theorem exists_weight_bound_almostNormal_sphere :
    (∃ B : ℕ → ℕ, Computable B ∧
      ∀ (t : ℕ) (g : TetrahedralGluing (Fin t)), TopManifold.IsClosedManifold 3 g.space →
        (∀ S : Set g.space, g.IsNormalSurface S →
          Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ∃ v, g.IsVertexLink v S) →
        (∃ S : Set g.space, g.IsOctagonalAlmostNormalSurface S ∧
          Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) →
        ∃ S : Set g.space, g.IsOctagonalAlmostNormalSurface S ∧
          Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
            g.surfaceWeight S ≤ B t) ∧
    (∃ f : List ℕ →. Bool, Partrec f ∧
      ∀ (t : ℕ) (g : TetrahedralGluing (Fin t)), TopManifold.IsClosedManifold 3 g.space →
        (∀ S : Set g.space, g.IsNormalSurface S →
          Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ∃ v, g.IsVertexLink v S) →
        ∃ b : Bool, b ∈ f g.numberList ∧
          (b = true ↔ ∃ S : Set g.space, g.IsOctagonalAlmostNormalSurface S ∧
            Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) ∧
    ∃ L : List ℕ × ℕ → List (List ℕ), Computable L ∧
      ∀ (t : ℕ) (g : TetrahedralGluing (Fin t)) (w : ℕ),
        TopManifold.IsClosedManifold 3 g.space →
        (∀ S : Set g.space, g.IsOctagonalAlmostNormalSurface S → g.surfaceWeight S = w →
          ∃ x : Fin t × Fin 10 → ℕ,
            ((List.finRange t).flatMap fun i => List.ofFn fun k => x (i, k)) ∈ L (g.numberList, w) ∧
              g.HasPieceCoordinates S x ∧
              ∀ S' : Set g.space, g.IsOctagonalAlmostNormalSurface S' →
                g.HasPieceCoordinates S' x → g.IsNormallyIsotopic S S') ∧
        ∀ l ∈ L (g.numberList, w), ∃ (x : Fin t × Fin 10 → ℕ) (S : Set g.space),
          ((List.finRange t).flatMap fun i => List.ofFn fun k => x (i, k)) = l ∧
            g.IsOctagonalAlmostNormalSurface S ∧ g.surfaceWeight S = w ∧
              g.HasPieceCoordinates S x :=
  sorry

end TetrahedralGluing
