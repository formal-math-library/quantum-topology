/-
The classification of two-dimensional unoriented extended theories: the proof.
-/
import Canon.Bridge.Proofs.Bord2.Assembly.UnorientedTarget
import Canon.Bridge.Proofs.Bord2.Geometry.UnorientedHomomorphism
import Canon.Bridge.Proofs.Bord2.Morita.SymMon.Equivalence
import Canon.Morita.FrobStarBicategory.Statements

/-!
# Unoriented theories and stellar Frobenius algebras: proof

The statement of `Canon.Morita.FrobStarBicategory.Statements` is assembled from the model of
points and Moore bordisms of the unoriented bordism bicategory and the classification of
theories out of the presented bicategory.
-/

open CategoryTheory CategoryTheory.Bicategory

namespace Morita

/-- The classification of unoriented extended theories by stellar Frobenius algebras, proved.

Route: as in Schommer-Pries, §3.8: the unoriented bordism bicategory has a presentation
(Theorem 3.44), so theories are the images of its generators and relations in the Morita bicategory,
and these are the stellar separable symmetric Frobenius algebras
(`Canon.StellarFrobenius.isBiequivalence_theoryPseudofunctor`,
`Canon.Bridge.isBiequivalence_toFrobStar`).  That theories, transformations and modifications are
given on the generators (Theorem 2.78 and Proposition 2.74) is
`Canon.SymmetricMonoidalPresentation.Free.exists_model_areEquivalentObjects`,
`Canon.SymmetricMonoidalPresentation.Free.exists_evalComponents_iso` and
`Canon.SymmetricMonoidalPresentation.Free.existsUnique_evalModification`.  Of Lemma 3.71 it is used
that the value of the circle is a quotient of the algebra which does not see the order of a product
(`Canon.Alg2.surjective_circleEltMap`, `Canon.Alg2.circleEltMap_mul`).  The saddle and the disc give
a symmetric Frobenius algebra (Lemma 3.74, `Canon.Alg2.exists_frobeniusTriple_of_dual`), which is
separable (Lemma 3.77, `Canon.StellarStructure.isSeparableAlgebra_of_sandwich`).  Transformations
are the Morita contexts which respect the structures (Proposition 3.51 and Theorem 3.52,
`Canon.StellarFrobenius.Hom.exists_transformation_iso`).  Departures: the element which shows
separability is read off the other disc (`Canon.Alg2.exists_eq_cupHom`), so the circle is not
compared with the centre (Lemma 3.75); the presentation is proved for the bicategory of points in
Hilbert space and Moore bordisms (`Canon.Bord2.Unoriented.isEquivalence_evalHomomorphism`), which is
equivalent to that of collared bordisms by the slabs of Moore bordisms
(`Bridge.Bord2.Unsigned.exists_isEquivalence`); and `A ↦ Aᵐᵒᵖ` (`Canon.Bridge.opMoritaHom`) compares
two conventions for bimodules. -/
theorem exists_equivalence_symBicat_frobStar_proved.{u} (k : Type u) [CommRing k] :
    ∃ Φ : Pseudofunctor
        (SymmetricMonoidalHomomorphism (Unoriented.BordismBicat 0) (Alg2.symMonBicat k))
        (FrobStar k),
      Φ.IsEquivalence := by
  let := Canon.Bridge.symMon (Unoriented.BordismBicat 0)
  let := Canon.Bridge.symMon (Alg2.symMonBicat k)
  obtain ⟨W, hW⟩ := Bridge.Bord2.Unsigned.exists_isEquivalence (ε := PUnit.{1})
  exact Canon.Bridge.Unoriented.exists_isEquivalence_frobStar_of_target hW k
    (V := Canon.Bridge.opMoritaHom k) (Canon.Bridge.isBiequivalence_opMorita k)

end Morita
