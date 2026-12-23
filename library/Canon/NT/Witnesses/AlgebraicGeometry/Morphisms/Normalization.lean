import Canon.AlgebraicGeometry.Morphisms.Normalization
import Canon.AlgebraicGeometry.Morphisms.Normalization.Sanity

open CategoryTheory Limits AlgebraicGeometry

namespace NT.Witnesses.AlgebraicGeometry.Morphisms.Normalization

/-- Milne's norm map `ν_* G_m → G_m` for the split double cover
`ν : Spec ℤ ⨿ Spec ℤ → Spec ℤ` (the normalization of `Spec ℤ` in `ℚ × ℚ`): on `V` étale over
`Spec ℤ`, `Nm(s) = s₁ · s₂` on the two sheets of `V ⨿ V`.
See more: Milne, Arithmetic duality theorems, Lemma 3.9(a), p. 181. -/
noncomputable def unitsNormSpecIntSplit :
    Scheme.Hom.UnitsNorm (coprod.desc (𝟙 (Spec (.of ℤ))) (𝟙 (Spec (.of ℤ)))) :=
  Scheme.Hom.UnitsNorm.split

end NT.Witnesses.AlgebraicGeometry.Morphisms.Normalization
