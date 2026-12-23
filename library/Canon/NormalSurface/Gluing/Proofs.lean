/-
Almost normal 2-spheres are detectable by a bounded search.
-/
import Canon.NormalSurface.Gluing.Statements
import Canon.Lemmas.NormalSurface.Gluing.CellDictionary

/-!
# Almost normal 2-spheres: proofs

The weight bound for octagonal almost normal 2-spheres and the searches that follow from it.
-/

namespace TetrahedralGluing

open NormalSurface Metric

/-- Octagonal almost normal 2-spheres are detectable by a bounded search.

Route: surfaces are read through their piece coordinates. These solve the matching equations
(`solvesAll_of_hasPieceCoordinates`), every admissible solution is realised
(`exists_hasPieceCoordinates`) and determines the surface up to normal isotopy
(`HasPieceCoordinates.isNormallyIsotopic`). A surface is a sphere exactly when its cells are
connected of Euler characteristic two (`HasPieceCoordinates.nonempty_homeomorph_sphere_iff`, by the
classification of surfaces from polygons). An octagonal sphere of least coordinate sum is an
indecomposable solution (`exists_indecomposable_sphereCoordinates`, by the additivity
`HasEulerCharacteristic.add`), and these are bounded (`sum_le_of_indecomposable`, Hilbert bases of
linear systems). Departure: no regular exchange of surfaces is made; summands are handled on the
cells of the coordinates, and a summand of Euler characteristic one is excluded by doubling and by
the orientation parity of the tetrahedra (`not_hasEulerCharacteristic_one`), so orientability is
not needed. The searches are `sphereSearch` and `coordinateSearch`. -/
theorem exists_weight_bound_almostNormal_sphere_proved :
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
              g.HasPieceCoordinates S x := by
  have hD : ∀ (t : ℕ) (g : TetrahedralGluing (Fin t)), TopManifold.IsClosedManifold 3 g.space →
      g.IsCellDictionary := fun t g hM =>
    g.isCellDictionary (g.hasNoReversedEdge_of_isClosedManifold hM)
  refine ⟨⟨fun t => 12 * solutionBound 1 (16 * t), computable_weightBound, ?_⟩,
    ⟨fun c => Part.some (sphereSearch c), computable_sphereSearch.partrec, ?_⟩,
    ⟨coordinateSearch, computable_coordinateSearch, ?_⟩⟩
  · intro t g hM hN h
    obtain ⟨x, hx, hi⟩ := (hD t g hM).exists_indecomposable_of_sphere
      (g.hasNoReversedEdge_of_isClosedManifold hM) hN h
    exact (hD t g hM).exists_sphere_of_indecomposable hx hi
  · intro t g hM hN
    exact ⟨_, Part.mem_some _, (hD t g hM).sphereSearch_eq_true_iff
      (g.hasNoReversedEdge_of_isClosedManifold hM) hN⟩
  · intro t g w hM
    exact (hD t g hM).coordinateSearch_spec hM w

end TetrahedralGluing
