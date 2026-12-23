import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.ValueTransformations
import Canon.Lemmas.PrTensor.PrOp2.Charts
import Canon.Lemmas.PrTensor.Proofs.GridCells.UnitTransformations

/-!
# Transformations of values with an inverse

Let `Φ` be a normal pseudofunctor of two variables.  If a 1-cell of the first variable has an
inverse up to isomorphism, so have all 1-cells of its transformation of diagrams of values.  For the
families of presentable categories with charts these are equivalences over identities if they keep
the indices.

## Main results

* `Supplements.HasInverse.map`: pseudofunctors keep 1-cells with an inverse.
* `Supplements.HasInverse.valueTrans`: the 1-cells of the transformation have inverses.
* `PrTensor.isUnitArrow_valueTrans`: they are equivalences over identities.
-/

universe u w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory ComparisonTheorems.TCPresentation

namespace Supplements

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u₂} [Bicategory.{w₂, v₂} D] {x y : B}
  {f : x ⟶ y}

/-- The image of a 1-cell with an inverse has one. -/
theorem HasInverse.map (hf : HasInverse f) (F : Pseudofunctor B D) : HasInverse (F.map f) := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := hf
  exact ⟨F.map g, ⟨(F.mapComp f g).symm ≪≫ F.map₂Iso η ≪≫ F.mapId x⟩,
    ⟨(F.mapComp g f).symm ≪≫ F.map₂Iso ε ≪≫ F.mapId y⟩⟩

variable {C : Type u} [Category.{0} C]

/-- A 1-cell of a product with a discrete bicategory, given by a 1-cell with an inverse and an
identity, has an inverse. -/
theorem HasInverse.prod_id (hf : HasInverse f) (p : C) :
    HasInverse (B := B × LocallyDiscrete C) (x := (x, ⟨p⟩)) (y := (y, ⟨p⟩)) (f, ⟨𝟙 p⟩) := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := hf
  exact ⟨(g, ⟨𝟙 p⟩), ⟨Iso.prod η (λ_ (𝟙 (⟨p⟩ : LocallyDiscrete C)))⟩,
    ⟨Iso.prod ε (λ_ (𝟙 (⟨p⟩ : LocallyDiscrete C)))⟩⟩

/-- The 1-cells of the transformation of diagrams of values of a 1-cell with an inverse have
inverses. -/
theorem HasInverse.valueTrans (hf : HasInverse f)
    (Φ : StrictlyUnitaryPseudofunctor (B × LocallyDiscrete C) D) {K : SSet.{u}} (P : K ⟶ nerve C)
    (s) : HasInverse (((valueTrans Φ P x y).obj f).app s) :=
  (hf.prod_id _).map Φ.toPseudofunctor

end Supplements

namespace PrTensor

open Supplements (HasInverse)
open PrTensor.AlgebraPoints (IsUnitArrow)

variable {k : Type w} [Field k] {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type (w + 2)}
  [Category.{0} C] (Φ : StrictlyUnitaryPseudofunctor (B × LocallyDiscrete C) (PrOp2.Chart.{w} k))
  {K : SSet.{w + 2}} (P : K ⟶ nerve C) {x y : B} {f : x ⟶ y}

/-- The transformation of families of categories of a 1-cell keeps the indices if its values in
charts do. -/
theorem keepsIndices_valueTrans (h : ∀ p i, Option.map Fin.val
      (((valueMap Φ x y (𝟙 p)).obj f).index i) = some (Fin.val i)) :
    KeepsIndices ((valueTrans (Φ.comp (PrOp2.Chart.realize k)) P x y).obj f) :=
  fun _ i => (congrArg (Option.map Fin.val)
    (congrFun (PrOp2.Chart.realization _).index_eq i)).trans (h _ i)

/-- **The transformation of families of categories of a 1-cell with an inverse** consists of
equivalences over identities if its values in charts keep the indices. -/
theorem isUnitArrow_valueTrans (hf : HasInverse f) (h : ∀ p i, Option.map Fin.val
      (((valueMap Φ x y (𝟙 p)).obj f).index i) = some (Fin.val i)) (s) :
    IsUnitArrow (PrOp2.proj k)
      (((valueTrans (Φ.comp (PrOp2.Chart.realize k)) P x y).obj f).app s) :=
  isUnitArrow_of_hasInverse (hf.valueTrans _ P s) (keepsIndices_valueTrans Φ P h s)

end PrTensor
