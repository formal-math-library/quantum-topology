import Canon.Other.Proofs.Knot.Framed.FramingNumber
import Canon.Other.Proofs.Manifold.IntegralForm

/-!
# The linking matrix of a framed knot

For a link with one component the real form of the linking matrix is multiplication by the
framing number.
-/

noncomputable section

namespace Canon.SpatialFramedLink

/-- The linking matrix of a one-component link is its framing number. -/
theorem realForm_linkingMatrix_of_numComponents_eq_one (L : SpatialFramedLink)
    (hL : L.numComponents = 1) {c : ℤ}
    (hc : ∀ i, L.framingNumber i = c) : IntegralForm.realForm L.linkingMatrix =
      QuadraticMap.weightedSumSquares ℝ fun _ : Fin L.numComponents => (c : ℝ) := by
  have : Subsingleton (Fin L.numComponents) := by rw [hL]; infer_instance
  have : L.linkingMatrix = Matrix.diagonal fun _ => c := by
    ext i j
    obtain rfl : i = j := Subsingleton.elim i j
    simp [SpatialFramedLink.linkingMatrix, hc]
  rw [this]
  ext x
  simp [IntegralForm.realForm, Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply, QuadraticMap.weightedSumSquares_apply, Matrix.diagonal_apply,
    mul_comm, mul_assoc]

end Canon.SpatialFramedLink

end
