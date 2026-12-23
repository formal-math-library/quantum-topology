import Canon.Lemmas.ClassicalLanglands.BunUnipotent.BorelPoints
import Canon.Lemmas.Comodule.ExternalTensor
import Canon.Lemmas.MainEquivalence.Kunneth.TorsorTransfer
import Canon.Lemmas.MainEquivalence.Torsors.TorsorPairs

/-!
# Products with a fixed torsor

For a torsor `P` of a second group on a base, the product with the inverse images of `P` takes
torsors of the first group on schemes over the base to torsors of the product of the groups.

## Main definitions

* `MainEquivalence.productTransfer`: for any group that is a product of two.
* `MainEquivalence.pairTransfer`: for the product of two affine groups.
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry AlgebraicGeometry.SchemeTorsor
  HopfAlgebra LanglandsStatement
open scoped TensorProduct

namespace MainEquivalence

variable {k : Type u} [Field k]

/-- **Products with a fixed torsor**, for a product of two groups. -/
abbrev productTransfer {G G₁ G₂ B : Over (Spec (CommRingCat.of k))} [GrpObj G] [GrpObj G₁]
    [GrpObj G₂] (π₁ : G ⟶ G₁) (π₂ : G ⟶ G₂) [IsMonHom π₁] [IsMonHom π₂] [IsIso (lift π₁ π₂)]
    (P : SchemeTorsor G₂ B) : TorsorTransfer G₁ G B where
  Along y E F := PairMaps π₁ π₂ F E P y
  exists_along y E := exists_pairMaps π₁ π₂ E P y
  map h _ _ v _ _ v' m := v.mapOver v' h m
  hom_map_id h _ _ v m hm := v.hom_ext
    (by rw [PairMaps.mapOver_left, hm, Category.comp_id, Category.id_comp])
    (by rw [PairMaps.mapOver_right, Category.id_comp])
  hom_map_comp hf hg hl _ _ v _ _ v' _ _ v'' a b c h := v.hom_ext
    (by rw [Category.assoc, PairMaps.mapOver_left, PairMaps.mapOver_left_assoc, h,
      PairMaps.mapOver_left])
    (by rw [Category.assoc, PairMaps.mapOver_right, PairMaps.mapOver_right,
      PairMaps.mapOver_right])

attribute [local instance] BorelTorus.isMonHom_algHomEquivSpec

variable {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂]
  {B : Over (Spec (CommRingCat.of k))}

/-- A product of affine groups is the product by its projections. -/
instance isIso_lift_include :
    IsIso (lift (algHomEquivSpec (FDComod.includeLeftBialgHom k H₁ H₂ : H₁ →ₐ[k] H₁ ⊗[k] H₂))
      (algHomEquivSpec (FDComod.includeRightBialgHom k H₁ H₂ : H₂ →ₐ[k] H₁ ⊗[k] H₂))) :=
  isIso_specTensorHom

variable (H₁) in
/-- **Products with a fixed torsor**, for the product of two affine groups. -/
abbrev pairTransfer (P : SchemeTorsor (hopfGroup k H₂) B) :
    TorsorTransfer (hopfGroup k H₁) (hopfGroup k (H₁ ⊗[k] H₂)) B :=
  productTransfer (algHomEquivSpec (FDComod.includeLeftBialgHom k H₁ H₂ : H₁ →ₐ[k] H₁ ⊗[k] H₂))
    (algHomEquivSpec (FDComod.includeRightBialgHom k H₁ H₂ : H₂ →ₐ[k] H₁ ⊗[k] H₂)) P

end MainEquivalence

end
