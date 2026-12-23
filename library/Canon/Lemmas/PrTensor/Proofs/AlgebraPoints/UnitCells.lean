/-
Equivalences over identities in the rows of a bicategory.
-/
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Transformations.InverseCells

/-!
# Equivalences over identities

Let `P` be a functor from a bicategory `B` to a category.  A chain of 2-cells of `B`, as a 1-cell of
the bicategory of chains, is an equivalence over an identity if it has an inverse up to isomorphism
and lies over an identity.

## Main definitions and results

* `PrTensor.AlgebraPoints.IsUnitArrow`, `PrTensor.AlgebraPoints.IsUnitCell`: equivalences over
  identities, among the 1-cells and among the chains.
* `PrTensor.AlgebraPoints.IsUnitArrow.const`: constant chains of these.
-/

universe u v w w'

open CategoryTheory Simplicial SSet Bicategory Published2.DuskinNerve
open InfinityCat HigherCat.Bridge ComparisonTheorems.TCPresentation
open Supplements (HasInverse hasInverse_of_isEquivalenceEdge)

namespace PrTensor.AlgebraPoints

variable {B : Type v} [Bicategory.{w, w'} B] {D : Type u} [Category.{0} D]
  (P : Pseudofunctor B (LocallyDiscrete D)) {l : SimplexCategory}

/-- A 1-cell is an *equivalence over an identity* if it has an inverse up to isomorphism and lies
over an identity. -/
def IsUnitArrow {a b : B} (f : a ⟶ b) : Prop :=
  HasInverse f ∧ ComposableArrows.mk₁ (baseMap P f) = ComposableArrows.mk₁ (𝟙 (P.obj a).as)

/-- A chain of 2-cells is an *equivalence over an identity* if it has an inverse up to isomorphism,
as a 1-cell between chains, and lies over an identity. -/
def IsUnitCell {a b : Chains B l} (f : a ⟶ b) : Prop :=
  HasInverse f ∧ ComposableArrows.mk₁ (baseMap P (f.obj 0)) =
    ComposableArrows.mk₁ (𝟙 (P.obj a.as).as)

variable {P}

/-- The edge of a 1-cell with an inverse is an equivalence. -/
theorem isEquivalenceEdge_of_hasInverse {a b : B} {f : a ⟶ b} (hf : HasInverse f) :
    IsEquivalenceEdge_o (Edge.mk' (X := duskinNerve B) (cellEdge f)) := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := hf
  exact isEquivalenceEdge_cellEdge η ε

/-- A 1-cell isomorphic to one with an inverse has an inverse. -/
theorem hasInverse_of_iso {a b : B} {f g : a ⟶ b} (e : f ≅ g) (hf : HasInverse f) :
    HasInverse g := by
  obtain ⟨f', ⟨η⟩, ⟨ε⟩⟩ := hf
  exact ⟨f', ⟨whiskerRightIso e.symm f' ≪≫ η⟩, ⟨whiskerLeftIso f' e.symm ≪≫ ε⟩⟩

/-- The constant chain of an equivalence over an identity is one. -/
theorem IsUnitArrow.const {a b : B} {f : a ⟶ b} (hf : IsUnitArrow P f) :
    IsUnitCell P (Chains.const l f) :=
  ⟨hf.1.const, hf.2⟩

/-- A 1-cell equal to an identity is an equivalence over an identity. -/
theorem isUnitArrow_of_heq {a b c : B} (ha : a = c) (hb : b = c) {f : a ⟶ b} (h : f ≍ 𝟙 c) :
    IsUnitArrow P f := by
  subst ha hb h
  exact ⟨⟨𝟙 _, ⟨λ_ (𝟙 _)⟩, ⟨λ_ (𝟙 _)⟩⟩, congrArg _ (baseMap_id P _)⟩

end PrTensor.AlgebraPoints
