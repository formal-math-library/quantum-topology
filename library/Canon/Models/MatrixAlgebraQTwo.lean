import Canon.CategoryTheory.Monoidal.Fusion.Distinguished.DoubleDualAlgebra
import Canon.Models.EnvelopingVecQ

namespace MatrixAlgebraQTwo

open CategoryTheory MonoidalCategory EnvelopingVecQ

noncomputable section

/-- The algebra `End(ℚ²) = ℚ² ⊗ 1 ⊗ (ℚ²)∗` of `Vec_ℚ`, with the conjugation multiplication
(evaluate the inner `(ℚ²)∗ ⊗ ℚ²`) and the coevaluation as unit: the matrix algebra.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, formula
(7.65), pdf p. 194 (the algebra `X ⊗ A ⊗ X∗`, here `X = ℚ²`, `A = 1`).
-/
def endQTwo : Mon V :=
  letI := ExactPairing.conjugationMonObj qTwo (qTwoᘁ : V) (𝟙_ V)
  Mon.mk (qTwo ⊗ (𝟙_ V ⊗ (qTwoᘁ : V)))

end

end MatrixAlgebraQTwo
