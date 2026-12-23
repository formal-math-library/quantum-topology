import Canon.Lemmas.FurtherTheory.ClassicalRMatrix.Weights
import Canon.Published3.QuantumGroup.VectorDynkinLabel

/-!
# Dynkin labels of the weights of the vector representation: two versions that agree

The coordinates in the fundamental weights that a proof in the library uses for the weights of the
vector representation of a classical Lie algebra are the official Dynkin labels.
-/

namespace Published3.Links.VectorDynkinLabel

/-- The two versions of the Dynkin labels of the weights of the vector representation agree. -/
theorem coordinate_eq : FurtherTheory.ClassicalRMatrix.coordinate = vectorDynkinLabel := rfl

end Published3.Links.VectorDynkinLabel
