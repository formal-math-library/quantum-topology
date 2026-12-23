/-
The stabilisation map of the diagram of genus zero of the three-sphere.
-/
import Canon.FloerAnalysis.Naturality.System.Sanity
import Canon.Lemmas.FloerTheory.StabilisationExample.Witnesses.Value
import Canon.Lemmas.FloerTheory.StabilisedVertexValues
import Canon.Lemmas.StatementNotions.StepMap.PointDiagram

/-!
# The stabilisation of the three-sphere

The diagram of genus zero of the three-sphere and its stabilisation of genus one have one generator
each, and the stabilisation map matches them at each level.

## Main results

* `StatementNotions.exists_isStabilisationMap_sphere`: the stabilisation map.
-/

open FloerTheory FloerTheory.StabilisationValue FloerAnalysis HeegaardFloer Set

open scoped Manifold ContDiff Polynomial

noncomputable section

namespace StatementNotions

open StabilisationExample (base basePath baseSphere stabilisedBase)

/-- **The stabilisation map of the three-sphere** is an isomorphism that matches the generators at
each level. -/
theorem exists_isStabilisationMap_sphere (f : Flavour) (s : baseSphere.SpinClass) :
    ∃ e : (sphereVertex f s).floerGroup ≃ₗ[(ZMod 2)[X]]
        (StabilisedVertexValues.vertex f s).floerGroup,
      IsStabilisationMap StabilisationTests.datum (1 / 8) f s stabilisedBase StabilisedVertex.path
        e.toLinearMap ∧
      ∀ (x : base.spinGenerators s) (y : stabilisedBase.spinGenerators s) (j : f.levels),
        e (singleClass (fun a b => levelCount_base basePath a.1 b.1) x j) =
          singleClass (fun a b => levelCount_stabilisedBase StabilisedVertex.path a.1 b.1) y j := by
  have hone := StabilisedVertex.subsingleton_spinGenerators s
  have hpoint := SphereDiagram.subsingleton_symmetricProduct base.Surface
  obtain ⟨⟨x₀⟩, ⟨y₀⟩⟩ := nonempty_spinGenerators s
  let _ : Unique (base.spinGenerators s) :=
    ⟨⟨x₀⟩, fun _ => Subtype.ext (Subtype.ext (hpoint.elim _ _))⟩
  let _ : Unique (stabilisedBase.spinGenerators s) := ⟨⟨y₀⟩, fun _ => hone.elim _ _⟩
  obtain ⟨e, he⟩ := SystemSanity.exists_linearEquiv_matching (L := f.levels)
    (fun (x y : base.spinGenerators s) k => levelCount_base basePath x.1 y.1 k)
    (fun (x y : stabilisedBase.spinGenerators s) k =>
      levelCount_stabilisedBase StabilisedVertex.path x.1 y.1 k)
  have hr : (fun (x : base.spinGenerators s) (y : stabilisedBase.spinGenerators s) =>
      StabilisationTests.datum.AppendsCrossing StabilisationTests.eighth
        (Homeomorph.refl AngleTorus) x.1.1 y.1.1) = fun _ _ => True :=
    funext fun x => funext fun y => eq_true (by
      rw [StabilisedVertex.coe_generator y.1]
      exact StabilisationTests.appendsCrossing_sphere _ x.1.1)
  have hσ : IsStabilisationMap StabilisationTests.datum (1 / 8) f s stabilisedBase
      StabilisedVertex.path e.toLinearMap :=
    ⟨rfl, StabilisationTests.eighth.2, Homeomorph.refl AngleTorus,
      StabilisationTests.isPlacedBy_example, by
        show InducesOnHomology (levelMap (pointCoefficient fun (x : base.spinGenerators s)
          (y : stabilisedBase.spinGenerators s) => StabilisationTests.datum.AppendsCrossing
            StabilisationTests.eighth (Homeomorph.refl AngleTorus) x.1.1 y.1.1) f.levels) _
        rw [hr]
        exact he⟩
  exact ⟨e, hσ, fun x y j => isStabilisationMap_apply_single hσ x y j⟩

end StatementNotions

end
