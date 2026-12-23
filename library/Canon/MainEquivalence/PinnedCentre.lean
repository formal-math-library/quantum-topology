import Canon.ClassicalLanglands.Pinning
import Canon.LanglandsStatement.SatakeFunctor.DiscSections
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Points

/-!
# The centre of a pinned group

The centre of a pinned reductive group is the subgroup of the torus on which all roots are trivial.
It is diagonalisable, and its characters are those of the torus modulo roots. So such a class has
values at the points of the centre over the base.

## Main definitions

* `HopfAlgebra.Pinning.centreHom`: the centre, on functions.
* `SatakeTheory.MainEquivalence.pointCharacter`: characters on the points of a diagonalisable group.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LanglandsStatement
  WithConv
open scoped MonObj

/-- The centre of a pinned group, on functions. -/
def HopfAlgebra.Pinning.centreHom {k H Λ : Type u} [Field k] [IsAlgClosed k] [CommRing H]
    [HopfAlgebra k H] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : Pinning k H Λ) :
    H →ₐc[k] AddMonoidAlgebra k (Λ ⧸ AddSubgroup.closure P.simpleRoots) :=
  (AddMonoidAlgebra.mapDomainBialgHom k (QuotientAddGroup.mk' _)).comp P.torus

namespace SatakeTheory.MainEquivalence

variable {k A : Type u} [Field k] [AddCommGroup A]

/-- The character `χ` on the points of the diagonalisable group with the characters `A`. -/
def pointCharacter (χ : A) :
    (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ hopfGroup k (AddMonoidAlgebra k A)) →* kˣ :=
  MonoidHom.toHomUnits
    { toFun z := algHomEquivSpec.symm (toUnit ((Spec (.of k)).asOver (Spec (.of k))) ≫ z)
        (AddMonoidAlgebra.single χ (1 : k))
      map_one' := by
        rw [MonObj.comp_one, ← algHomEquivSpec_one, Equiv.symm_apply_apply]
        simp
      map_mul' z w := by
        let p (z : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ hopfGroup k (AddMonoidAlgebra k A)) :=
          algHomEquivSpec.symm (toUnit ((Spec (.of k)).asOver (Spec (.of k))) ≫ z)
        have h := algHomEquivSpec_mul (toConv (p z)) (toConv (p w))
        rw [ofConv_toConv, ofConv_toConv, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
          ← MonObj.comp_mul] at h
        rw [← h, Equiv.symm_apply_apply]
        simp [AlgHom.convMul_apply, p] }

end SatakeTheory.MainEquivalence

end
