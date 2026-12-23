import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.StdBasis

namespace FilledTriangleModel

open Geometry

/-- The three vertices of the standard `2`-simplex `Δ²`: the standard basis vectors of `ℝ³`.
See more: none printed.
Catalogue: none; auxiliary to qt-def-simplicial-complex-2. -/
noncomputable def vertexSet : Finset (Fin 3 → ℝ) :=
  Finset.univ.map ⟨Pi.basisFun ℝ (Fin 3), (Pi.basisFun ℝ (Fin 3)).injective⟩

/-- The vertex set of `Δ²` has exactly three points.
See more: none printed.
Catalogue: none; auxiliary to qt-def-simplicial-complex-2. -/
theorem card_vertexSet : vertexSet.card = 3 := by
  simp [vertexSet]

/-- The vertices of `Δ²` are affinely independent, since they are linearly independent.
See more: none printed.
Catalogue: none; auxiliary to qt-def-simplicial-complex-2. -/
theorem vertexSet_affineIndependent :
    AffineIndependent ℝ ((↑) : vertexSet → (Fin 3 → ℝ)) := by
  have h := (Pi.basisFun ℝ (Fin 3)).linearIndependent.affineIndependent.range
  have hr : Set.range (Pi.basisFun ℝ (Fin 3)) = ((vertexSet : Finset (Fin 3 → ℝ)) : Set _) := by
    ext x
    simp [vertexSet]
  rw [hr] at h
  exact h

/-- The filled triangle: the simplicial complex whose faces are the nonempty subsets of the
vertex set of `Δ²` (seven faces: three vertices, three edges, one triangle).
See more: none printed.
Catalogue: none; auxiliary to qt-def-simplicial-complex-2. -/
noncomputable def filledTriangle : SimplicialComplex ℝ (Fin 3 → ℝ) :=
  SimplicialComplex.ofErase ((vertexSet.powerset : Finset (Finset (Fin 3 → ℝ))) : Set _)
    (fun _ hs => vertexSet_affineIndependent.mono
      (Finset.coe_subset.2 (Finset.mem_powerset.1 (Finset.mem_coe.1 hs))))
    (fun _ _ hts hs => Finset.mem_coe.2 (Finset.mem_powerset.2
      (le_trans hts (Finset.mem_powerset.1 (Finset.mem_coe.1 hs)))))
    (fun _ hs _ ht =>(vertexSet_affineIndependent.convexHull_inter
      (Finset.mem_powerset.1 (Finset.mem_coe.1 hs))
      (Finset.mem_powerset.1 (Finset.mem_coe.1 ht))).symm.subset)

/-- The faces of the filled triangle are the nonempty subsets of the vertex set of `Δ²`.
See more: none printed; helper.
Catalogue: none; auxiliary to qt-def-simplicial-complex-2. -/
theorem filledTriangle_faces :
    filledTriangle.faces = ((vertexSet.powerset : Finset (Finset (Fin 3 → ℝ))) : Set _) \ {∅} :=
  rfl

end FilledTriangleModel
