import Canon.MainEquivalence.BorelDegree
import Canon.MainEquivalence.DiscFrame

/-!
# Frames of reductions to a Borel subgroup

A frame of a bundle on the disc at a point may come from a reduction of the bundle to a Borel
subgroup.  Loops in that subgroup then change the bundle and the reduction together.

## Main definition

* `MainEquivalence.IsBorelFrame`: frames that come from a reduction of given degrees.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry ClassicalLanglands HopfAlgebra
  HopfAlgebra.BorelTorus SatakeTheory.MainEquivalence

namespace MainEquivalence

/-- The frame on the disc comes from a reduction to the Borel subgroup whose bundle for the torus has
the degrees `d`. -/
def IsBorelFrame {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {X : Over (Spec (CommRingCat.of k))} {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
    {t : X.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t} (P : BorelTorus k H Λ)
    {E : BunPoint X P.ambientGroup} (r : DiscFrame ht E) (d : Λ →+ ℤ) : Prop :=
  ∃ (B : SchemeTorsor P.borelGroup (X ⊗ (algSpec (CommRingCat.of k)).obj (op E.algebra)))
    (F : SchemeTorsor P.torusGroup (X ⊗ (algSpec (CommRingCat.of k)).obj (op E.algebra)))
    (j : B.tot ⟶ E.torsor.tot) (q : B.tot ⟶ F.tot), InducesGroupTorsor (𝟙 _) B E.torsor j ∧
      InducesTorusTorsor (𝟙 _) B F q ∧
        (∀ χ, HasFibreDegree (F.associatedBundle (FDComod.character k χ)) (d χ)) ∧
          ∃ s, s ≫ j = r.hom

end MainEquivalence

end
