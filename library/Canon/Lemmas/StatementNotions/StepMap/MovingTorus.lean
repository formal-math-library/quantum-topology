/-
Vertices on the torus of the three-sphere with different complex structures.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.MovingTorus

/-!
# A torus with other complex structures

The records of the standard diagram of genus one of the three-sphere with a twisted complex
structure are vertices, each with the path that stays at the complex structure.

## Main results

* `StatementNotions.movingVertex`: the vertices.
-/

open FurtherTheory.MovingTorus FloerAnalysis HeegaardFloer Set

open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions

open ConjugateTorus (cliffordSphere isAdmissibleFor_of_marked)

/-- The path at the complex structure of a record is nearly symmetric. -/
theorem isNearlySymmetricPathFor_record (a : ℝ) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk (record a).nearDiagonal (record a).metric
      (recordPath a) := by
  obtain ⟨-, ⟨-, -, -, h, -⟩, -⟩ := StabilisationExample.cliffordBase.exists_isNearlySymmetric
  exact ComplexStructurePath.isNearlySymmetricPathFor_smul_I h _

/-- The path at the complex structure of a record is generic: the nearly symmetric structures are
contractible and the torus has no spheres. -/
theorem mem_genericPaths_record (a : ℝ) : recordPath a ∈ GenericPaths (record a) := by
  obtain ⟨J₀, hd, hJ₀⟩ := (record a).exists_isNearlySymmetric
  have h0 : IsNearlySymmetric (range ∘ (record a).lower) (range ∘ (record a).upper)
      (record a).marked (record a).nearDiagonal (record a).metric
      (complexStructure (record a).SymProduct) :=
    ⟨hd, isNearlySymmetricPathFor_record a⟩
  refine ⟨isNearlySymmetricPathFor_record a,
    ⟨{F | IsNearlySymmetric (range ∘ (record a).lower) (range ∘ (record a).upper)
      (record a).marked (record a).nearDiagonal (record a).metric F},
      ⟨⟨univ, isOpen_univ, (inter_univ _).symm⟩, h0, ?_, TorusSpheres.isSphereFree _ _ _ _⟩,
      fun _ _ => h0⟩, StabilisedVertex.isTransverse⟩
  have := NearlySymmetricContractible.contractibleSpace hd.2.2.2.1 hd.2.2.2.2.2.2 ⟨J₀, hJ₀⟩
  exact (Homeomorph.setCongr (Set.ext fun F => ⟨fun h => h.2, fun h => ⟨hd, h⟩⟩ :
    {F : EndomorphismField 𝓘(ℝ, Fin ((record a).genus + 1 - 1) → ℂ)
      (record a).SymProduct | IsNearlySymmetric (range ∘ (record a).lower)
        (range ∘ (record a).upper) (record a).marked (record a).nearDiagonal (record a).metric F} =
      NearlySymmetricContractible.structures (record a).nearDiagonal
        (record a).metric)).contractibleSpace

/-- The torus of the three-sphere with the complex structure after the twist with parameter `a`. -/
def movingVertex (f : Flavour) (s : cliffordSphere.SpinClass) (a : ℝ) :
    FloerVertex cliffordSphere f s where
  diagram := record a
  path := recordPath a
  inclusion_basepoint := congrArg StabilisationExample.torusEmbed (isTwist a).basepoint
  isAdmissible := isAdmissibleFor_of_marked (record a) rfl f s
  mem_generic := mem_genericPaths_record a

end StatementNotions

end
