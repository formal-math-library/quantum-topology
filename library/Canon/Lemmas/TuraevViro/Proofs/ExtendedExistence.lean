/-
Every spherical fusion category of nonzero dimension has an extended Turaev–Viro theory.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.CircleCentre

/-!
# Existence of the extended Turaev–Viro theory

`TuraevViro.IsExtendedTheory` says when a homomorphism out of the bordism bicategory has the values
of Kirillov and Balsam.  Here such a homomorphism is shown to exist, and to be unique up to
equivalence.

## Main results

* `TuraevViro.exists_isExtendedTheory_of_ne_zero`: existence and uniqueness.
-/

open CategoryTheory Bicategory MonoidalCategory BordismB BordismPresentation
open BordismPresentation.Classification

universe v u

namespace TuraevViro

/-- **The extended Turaev–Viro theory exists**, for every spherical fusion category of nonzero
dimension over an algebraically closed field, every choice of the square roots of the dimensions
and every symmetric monoidal bicategory of finite semisimple categories with the Deligne product,
and it is unique up to equivalence. -/
theorem exists_isExtendedTheory_of_ne_zero {k : Type} [Field k] [IsAlgClosed k]
    (V : FinSemisimpleLinCat.DeligneSymMonBicat.{0, v, max u v} k)
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
    [IsSpherical C] [TensorCat.IsFusion k C]
    (r : {r : TensorCat.SimpleClass C → k //
      (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
        (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
    (D : {D : k // TensorCat.IsGlobalDimension k C D}) (hD : D.1 ≠ 0) :
    ∃ Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat,
      IsExtendedTheory Z C r D ∧ ∀ Z', IsExtendedTheory Z' C r D → Z'.IsEquivalentTo Z := by
  obtain ⟨Z, hZ⟩ := Comparison.exists_isBalancedCategoryOfImage_center C r V D.2 hD
  obtain ⟨P, hP⟩ := exists_isCirclePseudomonoid
  obtain ⟨I, hI, rfl⟩ := exists_eq_circlePseudomonoid hP
  exact ⟨Z, ShortProofs.TuraevViroExtended.isExtendedTheory_of_isCircleInput hI Z hD hZ,
    fun Z' hZ' => Comparison.isEquivalentTo_of_isBalancedCategoryOfImage_center C V D.2 hD hP
      (hZ'.isBalancedCategoryOfImage_center hD (FurtherNotions.isCirclePseudomonoid_iff.2 hP))
      (hZ _ hP)⟩

end TuraevViro
