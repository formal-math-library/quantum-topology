import Canon.LanglandsStatement.RootSection
import Canon.Lemmas.DerivedGeometry.Covectors.Basic
import Canon.Lemmas.SatakeTheory.VacuumChart.TorusSection

/-!
# Split covectors

A covector of the stack of bundles at a bundle with a reduction to a Borel subgroup is split if the
reduction comes from a torus bundle and the covector vanishes on the deformations of the reduction
to the opposite Borel subgroup.

## Main definitions

* `SatakeTheory.MainEquivalence.VanishesOnDeformations`
* `SatakeTheory.MainEquivalence.IsSplitAt`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
open HopfAlgebra HopfAlgebra.BorelTorus LanglandsStatement DerivedGeometry
open DerivedGeometry.ClassicalPrestack
open LanglandsSpectral (TorsorMapAlong)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))}
  {L : StackLine (bunStack X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))}
  {y : (squareRootGerbe L).obj} (ζ : Covector y)

/-- A covector of the gerbe of square roots vanishes on the deformations of a reduction of its
bundle: on the tangent vectors of all maps from a bundle with a reduction that restricts to it. -/
def VanishesOnDeformations {H' : Type u} [CommRing H'] [HopfAlgebra k H'] {π : H →ₐc[k] H'}
    {Z : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k)))
      (X ⊗ (algSpec (CommRingCat.of k)).obj (.op (BunPoint.algebra y.point)))}
    (z : TorsorMapAlong π Z (BunPoint.torsor y.point)) : Prop :=
  ∀ ⦃t : (squareRootGerbe L).obj⦄ (p : t ⟶ y)
    (W : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k)))
      (X ⊗ (algSpec (CommRingCat.of k)).obj (.op (BunPoint.algebra t.point))))
    (w : TorsorMapAlong π W (BunPoint.torsor t.point))
    (m : SchemeTorsor.MapOver (X ◁ (algSpec (CommRingCat.of k)).map (BunPoint.Hom.map p.point).op) Z W),
    z.hom ≫ (BunPoint.Hom.torsor p.point).hom = m.hom ≫ w.hom →
      ∀ D : tangentVectors ((squareRootGerbe L).p.map p).hom, ζ.toFun p D = 0

variable [IsAlgClosed k] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : BorelTorus k H Λ} {F : SchemeTorsor P.torusGroup X} {V : ModuleCat.{u} k}
  [Module.Invertible k V]
  (i : StackLine.Iso ((StackLine.constant (bunUnipotentStack P X F) V).tensor
    (StackLine.constant (bunUnipotentStack P X F) V)) (L.pullback (bunUnipotentToBunGroup P X F)))

/-- A covector is split at a bundle with fixed torus bundle over its point: the bundle has a section
over the torus bundle whose image lies in a reduction to the opposite Borel subgroup, and the
covector vanishes on the deformations of this reduction. -/
def IsSplitAt {z : BunUnipotentPoint P X F}
    (m : (rootSection (bunUnipotentToBunGroup P X F) i).obj z ⟶ y) : Prop :=
  ∃ (Q : BorelTorus k H Λ) (Z : SchemeTorsor Q.borelGroup
      (X ⊗ (algSpec (CommRingCat.of k)).obj (.op (BunPoint.algebra y.point))))
    (q : TorsorMapAlong (Bialgebra.Quotient.mkBialgHom Q.borel) Z (BunPoint.torsor y.point))
    (s : z.torusTorsor.tot ⟶ z.borel.torsor.tot) (s' : z.torusTorsor.tot ⟶ Z.tot),
    Q.torus = P.torus ∧ (∀ α, α ∈ Q.positiveRoots ↔ -α ∈ P.positiveRoots) ∧
      BunUnipotentPoint.IsTorusSection s ∧
      s ≫ z.toGroup = s' ≫ q.hom ≫ (BunPoint.Hom.torsor m.point).hom ∧ VanishesOnDeformations ζ q

end SatakeTheory.MainEquivalence

end
