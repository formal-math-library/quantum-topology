import Canon.Other.Proofs.Knot.SurgeryCoefficient

/-!
# The meridian in a knot exterior
-/

noncomputable section

namespace Canon

variable {X : Type*} [TopologicalSpace X] {τ : SolidTorus → X}

/-- The boundary torus `S¹ × ∂D²` of a tube, as a continuous map into the exterior.
-/
def IsTube.exteriorTorusMap (hτ : IsTube τ) : C(Torus, ↥(knotExterior τ)) :=
  ⟨hτ.isTubeFamily.boundaryTorus (),
    (hτ.isEmbedding.continuous.comp SolidTorus.continuous_boundaryMap).subtype_mk _⟩

lemma IsOrientationPreservingTube.isTube {τ : SolidTorus → SphereThree}
    (hτ : IsOrientationPreservingTube τ) : IsTube τ :=
  let ⟨f, hf, hτf, _⟩ := hτ; ⟨f, hf, hτf⟩

/-- The meridian in the group of the exterior of an orientation-preserving tube in the 3-sphere:
the class of `w ↦ τ (1, w)`, based at the boundary point `τ (1, 1)`, so oriented that its linking
number with the core is `+1`.

-/
def IsOrientationPreservingTube.exteriorMeridianClass {τ : SolidTorus → SphereThree}
    (hτ : IsOrientationPreservingTube τ) :
    FundamentalGroup ↥(knotExterior τ) (hτ.isTube.exteriorTorusMap (1, 1)) :=
  curveClass (hτ.isTube.exteriorTorusMap.comp ⟨fun w => (1, w), by fun_prop⟩)

end Canon
