import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.Squares
import Canon.Lemmas.WebsterWilliamson.Resolution.SpaceMap
import Canon.StatementNotions.WebsterWilliamson.Adic.Perverse.Forget

/-!
# Underlying complexes and inverse images

A smooth map of quotient stacks gives a map of the spaces. If this map is smooth, too, then the
forgetful functors commute with the inverse images under the two maps.

## Main definition

* `WebsterWilliamson.Adic.forgetGroupSquare`: the isomorphism.
-/

open CategoryTheory FurtherNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open QuotientStack LisseEtale

variable {k : Type} [Field k] {S T : QuotientStack k} [S.IsAlgebraic] [T.IsAlgebraic] {φ : Map S T}
  (hφ : φ.IsSmooth) (hφ' : φ.onSpace.IsSmooth) (F : Type) [Field F] [Algebra k F]

/-- The inverse images of sheaves under the two composites of a map with the maps from the spaces to
their quotients. -/
def Weil.sheafSpaceSquare [Algebra.IsSeparable k F] (R : Type) [CommRing R] :
    sheafInverseImage F hφ R ⋙ sheafInverseImage F S.isSmooth_fromSpace R ≅
      sheafInverseImage F T.isSmooth_fromSpace R ⋙ sheafInverseImage F hφ' R :=
  NatIso.ofComponents fun K ↦ (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {p q} f ↦
      (Category.comp_id _).trans (Eq.trans (congrArg K.obj.map (congrArg Quiver.Hom.op (by
        refine Hom.ext rfl ?_
        exact map_one (φ.onGroup q.unop.ring)))) (Category.id_comp _).symm))

variable [Fintype k]

/-- The same for Weil systems. -/
def Weil.systemSpaceSquare [Algebra.IsAlgebraic k F] (R : Type) [CommRing R] :
    Weil.inverseImage F hφ R ⋙ Weil.inverseImage F S.isSmooth_fromSpace R ≅
      Weil.inverseImage F T.isSmooth_fromSpace R ⋙ Weil.inverseImage F hφ' R :=
  mapSystemSquare (sheafSpaceSquare hφ hφ' F R) fun _ ↦ ObjectProperty.hom_ext _
    (NatTrans.ext (funext fun _ ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)))

variable [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))

namespace Adic

/-- The same for `ℓ`-adic systems. -/
def spaceSquare : adicInverseImage F hφ E ⋙ adicInverseImage F S.isSmooth_fromSpace E ≅
    adicInverseImage F T.isSmooth_fromSpace E ⋙ adicInverseImage F hφ' E :=
  let e := Weil.systemSpaceSquare hφ hφ' F (IntegerRing E)
  NatIso.ofComponents (fun K ↦ ObjectProperty.isoMk _ (e.app K.obj)) fun f ↦
    ObjectProperty.hom_ext _ (e.hom.naturality f.hom)

/-- The forgetful functors commute with the inverse images under a smooth map. -/
def forgetGroupSquare [NeZero (ℓ : k)] [FiniteDimensional ℚ_[ℓ] E] :
    latticeInverseImage F hφ E ⋙ forgetGroup S F E ≅
      forgetGroup T F E ⋙ latticeInverseImage F hφ' E :=
  let e := derivedSquare (spaceSquare hφ hφ' F E)
  NatIso.ofComponents (fun L ↦ ObjectProperty.isoMk _ (e.app L.obj)) fun f ↦
    ObjectProperty.hom_ext _ (e.hom.naturality f.hom)

end Adic

end WebsterWilliamson
