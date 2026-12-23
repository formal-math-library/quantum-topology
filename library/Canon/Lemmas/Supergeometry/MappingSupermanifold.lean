import Canon.Lemmas.Supergeometry.OddTangentForms

/-!
# Mapping supermanifolds and the parity-reversed tangent bundle

A universal family of maps from the odd line to a manifold `X` has the parity-reversed tangent
bundle `ΠTX` as its parameter supermanifold: `SM(ℝ^{0|1}, X) ≅ ΠTX`.

## Main result

* `Supermanifold.MappingSupermanifold.existsUnique_ofOddTangent`
-/

open scoped Manifold ContDiff

noncomputable section

namespace Supermanifold.MappingSupermanifold

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X]

/-- **The mapping supermanifold is `ΠTX`**: exactly one morphism from the parity-reversed tangent
bundle of `X` carries a universal family to that of the bundle, and it is an isomorphism. -/
theorem existsUnique_ofOddTangent (C : MappingSupermanifold I X) :
    ∃! f : Supermanifold.Hom (OddTangent.base I X) C.base, C.eval.comp f = OddTangent.eval I X ∧
      ∃ g : Supermanifold.Hom C.base (OddTangent.base I X),
        f.comp g = .id C.base ∧ g.comp f = .id (OddTangent.base I X) := by
  obtain ⟨f, hf, huniq⟩ := C.existsUnique_classify (OddTangent.eval I X)
  obtain ⟨g, hg, -⟩ := OddTangent.existsUnique_classify (I := I) (X := X) C.eval
  refine ⟨f, ⟨hf, g, (C.existsUnique_classify C.eval).unique ?_ rfl,
    (OddTangent.existsUnique_classify (OddTangent.eval I X)).unique ?_ rfl⟩,
    fun k hk => huniq k hk.1⟩
  · exact (congrArg (OddPath.comp · g) hf).trans hg
  · exact (congrArg (OddPath.comp · f) hg).trans hf

end Supermanifold.MappingSupermanifold
