import Canon.AlgebraicGeometry.FarguesFontaine.VectorBundle
import Canon.AlgebraicGeometry.FarguesFontaine.VectorBundle.Sanity

noncomputable section

open CategoryTheory TensorProduct FarguesFontaine
open scoped Isocrystal

namespace NT.Witnesses.AlgebraicGeometry.FarguesFontaine.VectorBundle

/-- The line bundle `O(1)` at the point `(L, σ)`, `L = K(2, 𝔽₂)`: `L ⊗_L L` with `Φ = 2 σ`. -/
abbrev lineBundleOne :=
  lineBundle (p := 2) (k := ZMod 2) (WittVector.FractionRing.frobenius 2 (ZMod 2))
    frobenius_algebraMap_self 1

/-- The Harder–Narasimhan filtration `0 ⊊ O(1)` of `O(1)` at the point `(L, σ)`,
`L = K(2, 𝔽₂)`: length `1`, the single step of degree `1`, rank `1`, slope `1`. -/
def lineBundleOneHN :
    HarderNarasimhanFiltration (p := 2) (k := ZMod 2)
      (WittVector.FractionRing.frobenius 2 (ZMod 2)) lineBundleOne :=
  (lineBundle_point_exists_hn (p := 2) (k := ZMod 2) 1).choose

/-- Non-degeneracy: `lineBundleOneHN` has length `1` (a genuine step `0 ⊊ O(1)`). -/
theorem lineBundleOneHN_length : lineBundleOneHN.length = 1 :=
  (lineBundle_point_exists_hn (p := 2) (k := ZMod 2) 1).choose_spec.1

/-- Non-degeneracy: the slope of the step of `lineBundleOneHN` is `1`. -/
theorem lineBundleOneHN_slope (i : Fin lineBundleOneHN.length) : lineBundleOneHN.slope i = 1 :=
  (lineBundle_point_exists_hn (p := 2) (k := ZMod 2) 1).choose_spec.2 i

end NT.Witnesses.AlgebraicGeometry.FarguesFontaine.VectorBundle

