import Canon.AlgebraicGeometry.Group.Torsor.Galois
import Canon.AlgebraicGeometry.Group.Torsor.Galois.Sanity
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry

noncomputable section

namespace NT.Witnesses.AlgebraicGeometry.Group.Torsor.Galois

/-- The multiplicative group `𝔾_m = Spec ℤ[T, T⁻¹]` over `Spec ℤ`. -/
abbrev Gm : Over (Spec (.of ℤ)) := (Spec (.of (LaurentPolynomial ℤ))).asOver (Spec (.of ℤ))

attribute [local instance] RightActObj.regular ModObj.regular

/-- The trivial `𝔾_m`-`𝔾_m`-bitorsor `𝔾_m` over `Spec ℤ`: left and right translation.
Original citation: Poonen, Rational Points on Varieties, §5.12.5.1.
See more: Gille, Introduction to reductive group schemes over rings, §15.2; Edixhoven, van der Geer,
Moonen, Abelian Varieties, 11.35; Česnavičius, Problems about torsors over regular rings,
arXiv:2201.06424, 1.2.1. -/
theorem isBitorsor_Gm : Scheme.IsBitorsor Gm Gm Gm :=
  Scheme.isBitorsor_regular Gm

/-- The contracted product `𝔾_m ×^{𝔾_m} 𝔾_m = 𝔾_m` over `Spec ℤ`, `[x, g] ↦ x g`, of the right and
left regular actions.
Original citation: Poonen, Rational Points on Varieties, §6.5.6.3.
See more: Calmès, Fasel, Groupes classiques, arXiv:1401.1992, Définition 2.2.2.9; Gille, Introduction
to reductive group schemes over rings; May, Sigurdsson, Parametrized Homotopy Theory,
arXiv:math/0411656. -/
def contractedProduct_Gm : Scheme.ContractedProduct Gm Gm Gm :=
  (Scheme.exists_contractedProduct_regular Gm Gm).choose

/-- The contracted product `𝔾_m ×^{𝔾_m} 𝔾_m` is `𝔾_m` itself. -/
theorem contractedProduct_Gm_obj : contractedProduct_Gm.obj = Gm :=
  (Scheme.exists_contractedProduct_regular Gm Gm).choose_spec

end NT.Witnesses.AlgebraicGeometry.Group.Torsor.Galois
