import Canon.AlgebraicGeometry.EtaleCohomology.Stalk
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

noncomputable section

open AlgebraicGeometry

namespace NT.Witnesses.AlgebraicGeometry.EtaleCohomology.Stalk

/-- The geometric generic point `Spec ℚ̄ → Spec ℤ` of `Spec ℤ`: the field is the algebraic closure
`ℚ̄` of `ℚ`, a separably closed field, and the morphism is `Spec` of the structure map `ℤ → ℚ̄`. -/
def gpt : (Spec (.of ℤ)).GeometricPoint where
  field := AlgebraicClosure ℚ
  hom := Spec.map (CommRingCat.ofHom (algebraMap ℤ (AlgebraicClosure ℚ)))

theorem gpt_field :
    gpt.field = AlgebraicClosure ℚ := rfl

end NT.Witnesses.AlgebraicGeometry.EtaleCohomology.Stalk

