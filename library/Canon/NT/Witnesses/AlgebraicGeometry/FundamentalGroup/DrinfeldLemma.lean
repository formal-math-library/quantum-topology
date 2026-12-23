import Canon.AlgebraicGeometry.FundamentalGroup.DrinfeldLemma
import Canon.AlgebraicGeometry.FundamentalGroup.DrinfeldLemma.Sanity

open AlgebraicGeometry

namespace NT.Witnesses.AlgebraicGeometry.FundamentalGroup.DrinfeldLemma

/-- `Spec ℂ ⟶ Spec ℝ` is an étale covering. -/
example : IsEtaleCovering (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))) :=
  Sanity.isEtaleCovering_spec_complex

end NT.Witnesses.AlgebraicGeometry.FundamentalGroup.DrinfeldLemma
