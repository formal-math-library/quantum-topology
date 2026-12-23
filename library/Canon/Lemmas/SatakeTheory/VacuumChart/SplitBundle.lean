import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.DeformationValue
import Canon.Lemmas.SatakeTheory.VacuumChart.SplitCovector

/-!
# Split covectors of the stack of bundles

A covector of the stack of bundles at a bundle with fixed torus bundle is split if the bundle has a
section over the torus bundle whose image lies in a reduction to the opposite Borel subgroup, and the
covector vanishes on the deformations of this reduction over the dual numbers.

## Main definitions

* `SatakeTheory.CoarseFunctor.VanishesAlong`
* `SatakeTheory.MainEquivalence.IsSplit`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
open AlgebraicGeometry.SchemeTorsor HopfAlgebra LanglandsStatement DerivedGeometry
open DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor
open LanglandsSpectral (TorsorMapAlong)

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))}

/-- A covector of the stack of bundles vanishes on the deformations of a reduction of the bundle over
the dual numbers. -/
def SatakeTheory.CoarseFunctor.VanishesAlong {R : CommAlgCat.{u} k}
    {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme R)}
    (η : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) (bunPoint R E))
    {H' : Type u} [CommRing H'] [HopfAlgebra k H'] {π : H →ₐc[k] H'}
    {Z : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) (X ⊗ testScheme R)}
    (z : TorsorMapAlong π Z E) : Prop :=
  ∀ ⦃N : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme (dual R))⦄
    ⦃W : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) (X ⊗ testScheme (dual R))⦄
    (w : TorsorMapAlong π W N) (m : MapOver (X ◁ testHom (dualπ R)) Z W)
    (n : MapOver (X ◁ testHom (dualπ R)) E N), z.hom ≫ n.hom = m.hom ≫ w.hom →
      deformationValue η n = 0

/-- A covector of the stack of bundles is split at a bundle with fixed torus bundle. -/
def SatakeTheory.MainEquivalence.IsSplit [IsAlgClosed k] {Λ : Type u} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ} {F : SchemeTorsor P.torusGroup X}
    {z : BunUnipotentPoint P X F} (η : Covector (X := bunStack X P.ambientGroup) z.groupPoint) :
    Prop :=
  ∃ (Q : BorelTorus k H Λ) (Z : SchemeTorsor Q.borelGroup (X ⊗ testScheme z.borel.algebra))
    (q : TorsorMapAlong (Bialgebra.Quotient.mkBialgHom Q.borel) Z z.group)
    (s : z.torusTorsor.tot ⟶ z.borel.torsor.tot) (s' : z.torusTorsor.tot ⟶ Z.tot),
    Q.torus = P.torus ∧ (∀ α, α ∈ Q.positiveRoots ↔ -α ∈ P.positiveRoots) ∧
      BunUnipotentPoint.IsTorusSection s ∧ s ≫ z.toGroup = s' ≫ q.hom ∧ VanishesAlong η q

end
