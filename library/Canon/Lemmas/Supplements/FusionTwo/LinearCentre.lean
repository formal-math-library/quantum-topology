/-
The sylleptic centre of a linear braided monoidal 2-category is linear.
-/
import Canon.CategoryTheory.Bicategory.Linear.Basic
import Canon.HigherFusion.FusionTwo.SyllepticCentre

/-!
# The centre of a linear braided monoidal 2-category

* `Supplements.locallyLinear_syllepticCentre`: the centre of a linear braided monoidal 2-category
  is linear.
-/

universe w w₁ v₁ u₁

open CategoryTheory Bicategory Checks.MonoidalBicategory HigherFusion

namespace Supplements

variable {k : Type w} [Field k] {B : Type u₁} [Bicategory.{w₁, v₁} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]
  {MB : MonoidalBicategory B} {Br : BraidedMonoidalBicategory MB.toTensorAssociator MB.pentagonator
    MB.associahedron (monoidalUnit MB).toTensorUnit (monoidalUnit MB).twoUnitors}

/-- The centre of a linear braided monoidal 2-category is linear. -/
theorem locallyLinear_syllepticCentre : LocallyLinear k (HigherFusion.SyllepticCentre Br) where
  homFinite a b := ⟨fun f g =>
    let P := (SyllepticCentre.IsCompatible a b).ι
    have : FiniteDimensional k (P.obj f ⟶ P.obj g) :=
      (LocallyLinear.homFinite (k := k) a.obj b.obj).finiteDimensional_hom f.1 g.1
    Module.Finite.of_injective (P.mapLinearMap k) P.map_injective⟩
  whiskerLeft_add f _ _ η θ := ObjectProperty.hom_ext _
    (LocallyLinear.whiskerLeft_add (k := k) f.1 η.hom θ.hom)
  whiskerLeft_smul f _ _ r η := ObjectProperty.hom_ext _
    (LocallyLinear.whiskerLeft_smul f.1 r η.hom)
  add_whiskerRight η θ h := ObjectProperty.hom_ext _
    (LocallyLinear.add_whiskerRight (k := k) η.hom θ.hom h.1)
  smul_whiskerRight r η h := ObjectProperty.hom_ext _
    (LocallyLinear.smul_whiskerRight r η.hom h.1)

end Supplements
