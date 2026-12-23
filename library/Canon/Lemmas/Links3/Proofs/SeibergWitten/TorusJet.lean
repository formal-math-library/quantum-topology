import Canon.Lemmas.SeibergWitten.TorusLinearization
import Canon.Published3.Manifold.SobolevJet

/-!
# Sobolev jets on the flat torus

The element of the Sobolev space `L²_1` of the flat torus that the proofs attach to a continuously
differentiable function is the official one.
-/

open Manifold FlatTorus
open scoped ContDiff Manifold

namespace Published3.Links.TorusJet

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- The two elements of `L²_1` of a continuously differentiable function on the flat torus are
equal. -/
theorem torusJet_eq (F : FlatTorus d → V) (hF : ContDiff ℝ 1 (F ∘ proj)) :
    torusJet F hF = toSobolevJets V isLocalFrameOn_torusFrame
      ⟨F, (contMDiff_iff_contDiff_comp_proj F).2 hF⟩ :=
  rfl

end Published3.Links.TorusJet
