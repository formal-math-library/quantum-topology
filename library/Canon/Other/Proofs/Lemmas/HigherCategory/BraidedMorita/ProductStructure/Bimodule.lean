import Canon.Other.Proofs.HigherCategory.BraidedMorita.HigherProduct
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.ProductStructure.Centering
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.ProductStructure.Middle

/-!
# Products of centred bimodules on a Deligne–Kelly product

A Deligne–Kelly product of the underlying categories of two centred bimodules is a product of the
centred bimodules: products of the acting algebras act componentwise, commute and are centred
componentwise.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 3.2.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u

section

variable {k : Type w} [CommRing k] {A A' B B' PA PB : BraidedTensorCat.{w, v, u} k}
  {πA : BraidedTensorCatProduct A A' PA} {πB : BraidedTensorCatProduct B B' PB}
  {C : CentralAlgebra A B} {D : CentralAlgebra A' B'} {E : CentralAlgebra PA PB}

/-- The left central functor of a product of central algebras is that of pairs. -/
noncomputable def CentralAlgebraProduct.pairedLeft (π : CentralAlgebraProduct πA πB C D E) :
    PairedCentral πA.toTensorCatProduct π.toTensorCatProduct C.central.left D.central.left
      E.central.left where
  iso x := π.leftIso.app x
  naturality f := π.leftIso.hom.naturality f
  tensor x x' := by
    have h : ((𝟙 _ ≫ (μ E.central.left (πA.box.obj x) (πA.box.obj x')).f) ≫
        (E.central.left.map (μ πA.box x x')).f) ≫ π.leftIso.hom.app (x ⊗ x') =
        (π.leftIso.hom.app x ⊗ₘ π.leftIso.hom.app x') ≫ μ π.box _ _ ≫
          π.box.map ((𝟙 _ ≫ (μ C.central.left x.1 x'.1).f) ×ₘ
            (𝟙 _ ≫ (μ D.central.left x.2 x'.2).f)) :=
      (π.leftIso_isMonoidal).tensor x x'
    erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.assoc] at h
    exact h
  crossing := π.leftIso_crossing

/-- The right central functor of a product of central algebras is that of pairs. -/
noncomputable def CentralAlgebraProduct.pairedRight (π : CentralAlgebraProduct πA πB C D E) :
    PairedCentral πB.toTensorCatProduct π.toTensorCatProduct C.central.right D.central.right
      E.central.right where
  iso y := π.rightIso.app y
  naturality f := π.rightIso.hom.naturality f
  tensor x x' := by
    have h : ((𝟙 _ ≫ (μ E.central.right (πB.box.obj x) (πB.box.obj x')).f) ≫
        (E.central.right.map (μ πB.box x x')).f) ≫ π.rightIso.hom.app (x ⊗ x') =
        (π.rightIso.hom.app x ⊗ₘ π.rightIso.hom.app x') ≫ μ π.box _ _ ≫
          π.box.map ((𝟙 _ ≫ (μ C.central.right x.1 x'.1).f) ×ₘ
            (𝟙 _ ≫ (μ D.central.right x.2 x'.2).f)) :=
      (π.rightIso_isMonoidal).tensor x x'
    erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.assoc] at h
    exact h
  crossing := π.rightIso_crossing

end

variable {k : Type w} [Field k] {A A' B B' PA PB : BraidedTensorCat.{w, w, w + 1} k}
  {πA : BraidedTensorCatProduct A A' PA} {πB : BraidedTensorCatProduct B B' PB}
  {C C₁ : CentralAlgebra A B} {D D₁ : CentralAlgebra A' B'} {E E₁ : CentralAlgebra PA PB}

/-- A Deligne–Kelly product of the underlying categories of two centred bimodules is a product
of centred bimodules. -/
theorem IsDeligneKellyProduct.exists_centeredBimoduleProduct
    (π : CentralAlgebraProduct πA πB C D E) (π₁ : CentralAlgebraProduct πA πB C₁ D₁ E₁)
    (M : CenteredBimodule C C₁) (N : CenteredBimodule D D₁)
    {P : PresentableLinearCategory.{w, w, w + 1} k} {box : M.carrier × N.carrier ⥤ P.carrier}
    (h : IsDeligneKellyProduct k (Functor.curry.obj box)) :
    ∃ Z : CenteredBimodule E E₁, Z.toPresentableLinearCategory = P ∧
      Nonempty (CenteredBimoduleProduct π π₁ M N Z) := by
  obtain ⟨A₁, hl, hl', ι, hι, hι₂, hι₀⟩ := π.toTensorCatProduct.exists_action h
    M.isCocontinuousLinear_left M.isCocontinuousLinear_left'
    N.isCocontinuousLinear_left N.isCocontinuousLinear_left'
  let := A₁
  obtain ⟨R₁, hr, hr', κ, hκ, hκ₂, hκ₀⟩ := π₁.toTensorCatProduct.exists_rightAction h
    M.isCocontinuousLinear_right M.isCocontinuousLinear_right'
    N.isCocontinuousLinear_right N.isCocontinuousLinear_right'
  let := R₁
  let L : ComponentwiseLeft π.box box :=
    { iso := fun p m n ↦ ι p (m, n)
      naturality := fun {p p'} f {m m'} g {n n'} g' ↦ hι f (y := (m, n)) (y' := (m', n')) (g ×ₘ g')
      assoc := fun p p' m n ↦ hι₂ p p' (m, n)
      unit := fun m n ↦ hι₀ (m, n) }
  let R : ComponentwiseRight π₁.box box :=
    { iso := κ, naturality := hκ, assoc := hκ₂, unit := hκ₀ }
  obtain ⟨B₁, hmid⟩ := L.exists_bimoduleCategory R h hl hl' hr hr'
  let := B₁
  obtain ⟨ξ, hξ⟩ := exists_centeredStructure_of_componentwise π.pairedLeft π₁.pairedLeft L R h
    hl hl' hr hr'
    ⟨E.central.left_additive, E.central.left_linear, E.central.left_preservesColimits⟩
    ⟨E₁.central.left_additive, E₁.central.left_linear, E₁.central.left_preservesColimits⟩
    hmid M.centeredLeft N.centeredLeft
  obtain ⟨ξ', hξ'⟩ := exists_centeredStructure_of_componentwise π.pairedRight π₁.pairedRight L R h
    hl hl' hr hr'
    ⟨E.central.right_additive, E.central.right_linear, E.central.right_preservesColimits⟩
    ⟨E₁.central.right_additive, E₁.central.right_linear, E₁.central.right_preservesColimits⟩
    hmid M.centeredRight N.centeredRight
  exact ⟨
    { toPresentableLinearCategory := P
      leftAction := A₁
      rightAction := R₁
      bimodule := B₁
      preservesColimits_left := fun c ↦ (hl c).preservesColimits
      preservesColimits_left' := fun z ↦ (hl' z).preservesColimits
      preservesColimits_right := fun d ↦ (hr d).preservesColimits
      preservesColimits_right' := fun z ↦ (hr' z).preservesColimits
      centeredLeft := ξ
      centeredRight := ξ' }, rfl,
    ⟨{ box := box
       isDeligneKellyProduct := h
       leftIso := L.iso
       rightIso := R.iso
       leftIso_naturality := L.naturality
       rightIso_naturality := R.naturality
       leftIso_assoc := L.assoc
       rightIso_assoc := R.assoc
       leftIso_unit := L.unit
       rightIso_unit := R.unit
       leftIso_rightIso := hmid
       centeredLeft := hξ
       centeredRight := hξ' }⟩⟩

end Canon
