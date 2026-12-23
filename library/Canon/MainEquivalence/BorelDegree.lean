import Canon.ClassicalLanglands.BunBorel
import Canon.ClassicalLanglands.BunStack
import Canon.ClassicalLanglands.Picard.Degree
import Canon.ClassicalLanglands.Representation.Character
import Canon.ClassicalLanglands.TorsorBundle

/-!
# Degrees of reductions to a Borel subgroup

A reduction of a bundle to a Borel subgroup gives a bundle for the maximal torus, whose lines have
degrees on the curve.

## Main definition

* `MainEquivalence.HasBorelDegree`: bundles with a reduction of given degrees.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry ClassicalLanglands HopfAlgebra
  HopfAlgebra.BorelTorus

namespace MainEquivalence

/-- A family of bundles has the *Borel degree* `d` if it has a reduction to the Borel subgroup whose
bundle for the torus has the degrees `d`. -/
def HasBorelDegree {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {X : Over (Spec (CommRingCat.of k))} (P : BorelTorus k H Λ) (E : BunPoint X P.ambientGroup)
    (d : Λ →+ ℤ) : Prop :=
  ∃ (B : SchemeTorsor P.borelGroup (X ⊗ (algSpec (CommRingCat.of k)).obj (op E.algebra)))
    (F : SchemeTorsor P.torusGroup (X ⊗ (algSpec (CommRingCat.of k)).obj (op E.algebra)))
    (j : B.tot ⟶ E.torsor.tot) (t : B.tot ⟶ F.tot), InducesGroupTorsor (𝟙 _) B E.torsor j ∧
      InducesTorusTorsor (𝟙 _) B F t ∧
        ∀ χ, HasFibreDegree (F.associatedBundle (FDComod.character k χ)) (d χ)

end MainEquivalence

end
