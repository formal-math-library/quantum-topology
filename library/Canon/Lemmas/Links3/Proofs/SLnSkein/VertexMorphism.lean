import Canon.Lemmas.Links3.Proofs.Skein.VertexMatrix
import Canon.Published3.SLnSkein.VertexMorphism

/-!
# The vertex of a web as a morphism

In the proofs a source of `n` strands is a morphism `SLnSkein.VectorCat.vertexOutHom` given by a
matrix, with one entry for every state of the strands.  The entries are the coordinates of the
official vertex, a linear map from the unit to the tensor power of a strand.

## Main result

* `Published3.Links.VertexMorphism.vertex_apply`.
-/

open CategoryTheory MonoidalCategory

namespace Published3.Links.VertexMorphism

/-- **The vertex as a morphism**: the official vertex sends `1` to the sum of the words of letters
at the strands, each with the entry of the matrix of the vertex in the proofs. -/
theorem vertex_apply (v : ℂˣ) (n : ℕ) (x : Bool) :
    FDComod.Hom.toLinearMap (SLnVector.VectorCat.vertex v n).hom (1 : ℂ) =
      ∑ q : ((SLnSkein.vectorBraiding n v).val (SLnSkein.genPow x n)).ι,
        (SLnSkein.VectorCat.vertexOutHom v x).1.1 PUnit.unit q •
          SLnVector.VectorCat.strandWord v n n (SLnSkein.powStates v x n q) := by
  have h1 : FDComod.Hom.toLinearMap (SLnVector.VectorCat.vertex v n).hom (1 : ℂ) =
      SLnVector.VectorCat.ofTensor v n n (SLnVector.vertexTensor v n) := one_smul ℂ _
  have h2 : ∀ q : ((SLnSkein.vectorBraiding n v).val (SLnSkein.genPow x n)).ι,
      (SLnSkein.VectorCat.vertexOutHom v x).1.1 PUnit.unit q =
        (WordCoordinates.wordBasis ℂ n n).repr (SLnVector.vertexTensor v n)
          (SLnSkein.powStates v x n q) := fun q =>
    congrFun (congrFun (VertexMatrix.vertexOutMat_eq v x) PUnit.unit) q
  rw [h1, SLnVector.VectorCat.ofTensor, Module.Basis.constr_apply_fintype]
  simp only [h2]
  exact (SLnSkein.sum_powStates v x fun w => (WordCoordinates.wordBasis ℂ n n).repr
    (SLnVector.vertexTensor v n) w • SLnVector.VectorCat.strandWord v n n w).symm

end Published3.Links.VertexMorphism
