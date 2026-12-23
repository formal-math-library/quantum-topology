import Canon.Other.Proofs.Lemmas.Knot.DiagramLinkingMatrix
import Canon.Other.Proofs.Lemmas.LinearAlgebra.Unimodular.RealForm
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.HandleSlideCongruence
import Canon.Other.Proofs.Manifold.Surgery.Presentation

/-!
# The indices of inertia under slides

Isotopy and band slides keep the numbers `σ₊` and `σ₋` of a framed link.

## Main results

* `Canon.SpatialFramedLink.IsBandSlide.sigma_eq`
-/

noncomputable section

namespace Canon.SpatialFramedLink

variable {A B : SpatialFramedLink}

/-- Links isotopic without directions have equal numbers `σ₊` and `σ₋`. -/
theorem IsIsotopicUnoriented.sigma_eq (h : A.IsIsotopicUnoriented B) :
    B.sigmaPos = A.sigmaPos ∧ B.sigmaNeg = A.sigmaNeg :=
  h.inertia_eq

/-- A band slide keeps the numbers `σ₊` and `σ₋`. -/
theorem IsBandSlide.sigma_eq (h : A.IsBandSlide B) :
    B.sigmaPos = A.sigmaPos ∧ B.sigmaNeg = A.sigmaNeg :=
  ⟨h.matrixCongruent_linkingMatrix.equivalent_realForm.sigPos_eq,
    h.matrixCongruent_linkingMatrix.equivalent_realForm.sigNeg_eq⟩

end Canon.SpatialFramedLink

end
