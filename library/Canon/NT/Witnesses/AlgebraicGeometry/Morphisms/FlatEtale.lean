import Canon.AlgebraicGeometry.Morphisms.FlatEtale
import Canon.AlgebraicGeometry.Morphisms.FlatEtale.Sanity

namespace NT.Witnesses.AlgebraicGeometry.Morphisms.FlatEtale

open CategoryTheory _root_.AlgebraicGeometry

/-- The open immersion `Spec ℤ[1/2] ⟶ Spec ℤ` of the basic open `D(2)`. -/
noncomputable abbrev specAwayTwoToInt :
    Spec (CommRingCat.of (Localization.Away (2 : ℤ))) ⟶ Spec (CommRingCat.of ℤ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℤ (Localization.Away (2 : ℤ))))

/-- The open immersion `Spec ℤ[1/2] ⟶ Spec ℤ` is étale in Milne's sense (flat, unramified, of
finite type): a quasi-compact open immersion between affine schemes.
Catalogue: nt-def-tale-morphism-3. -/
theorem etaleOfFiniteType_specAwayTwoToInt : EtaleOfFiniteType specAwayTwoToInt :=
  etaleOfFiniteType_of_isOpenImmersion _

end NT.Witnesses.AlgebraicGeometry.Morphisms.FlatEtale
