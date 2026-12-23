/-
The pivotal cover of a fusion category is a fusion category: it is equivalent to the category
of the objects with a two-sided dual on which the two traces agree.
-/
import Canon.TensorCat.PivotalCover
import Canon.Lemmas.SphericalCover.Simples
import Canon.Lemmas.SphericalCover.OfIso
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.FourthDual

/-!
# The pivotal cover and the spherical cover

The functor that sends an object `(V, ψ)` of the pivotal cover to `V` with its two-sided dual
`Vᘁ`, the second pairing being given by `ψ`, is a linear monoidal equivalence onto the category
of the objects of `C` with a two-sided dual on which the two traces agree
(`TensorCat.PivotalCover.toSphericalCover`,
`TensorCat.PivotalCover.isTensorEquivalent_sphericalCover`). Hence, in characteristic different
from `2`, the pivotal cover of a fusion category is a fusion category
(`TensorCat.PivotalCover.isFusion`).

Nothing here uses the global dimension, so that the tests of the global dimension can build on
this file; the global dimension of the pivotal cover is in
`Canon/Lemmas/TensorCat/PivotalCoverFusion.lean`.

The tests in `Canon/TensorCat/PivotalCover/Sanity.lean` derive the same equivalence on their
own: they are replayed on changed copies of the definitions file, so they cannot import this
file, which imports it.
-/

namespace TensorCat.PivotalCover

open CategoryTheory MonoidalCategory

universe w v u

section

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [IsFusion k C]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
include k in
/-- The isomorphism `ψ` of an object `(V, ψ)` of the pivotal cover is balanced: the
two traces which it defines on the endomorphisms of `V` agree. -/
theorem isBalancedIso_iso {g : canonicalFourthDual.FamilyOver k C} (X : Obj g) :
    IsBalancedIso X.iso :=
  (isBalancedIso_iff_comp_doubleMate_eq k g.naturality g.simple X.iso).2 X.comp_eq

/-- The functor from the pivotal cover to the category of objects with a two-sided dual on
which the two traces agree: it sends `(V, ψ)` to `V` with the dual `Vᘁ`, whose second pairing
is given by `ψ`, and is the identity on the underlying morphisms. -/
def toSphericalCover (g : canonicalFourthDual.FamilyOver k C) :
    Obj g ⥤ SphericalCover C where
  obj X := SphericalCover.ofIso X.iso (isBalancedIso_iso k X)
  map f := ⟨f.1, (SphericalCover.matesAgree_congrRight_iff _ _ _).2 f.2⟩

/-- The functor `toSphericalCover k g` is faithful. -/
instance (g : canonicalFourthDual.FamilyOver k C) : (toSphericalCover k g).Faithful where
  map_injective h := Subtype.ext (congrArg SphericalCover.Hom.hom h)

/-- The functor `toSphericalCover k g` is full. -/
instance (g : canonicalFourthDual.FamilyOver k C) : (toSphericalCover k g).Full where
  map_surjective m :=
    ⟨⟨m.hom, (SphericalCover.matesAgree_congrRight_iff _ _ _).1 m.agree⟩, rfl⟩

/-- The functor `toSphericalCover k g` is essentially surjective. -/
instance (g : canonicalFourthDual.FamilyOver k C) : (toSphericalCover k g).EssSurj where
  mem_essImage A := by
    obtain ⟨ψ, h, ⟨e⟩⟩ := SphericalCover.exists_iso_ofIso A
    exact ⟨Obj.mk A.obj ψ
      ((isBalancedIso_iff_comp_doubleMate_eq k g.naturality g.simple ψ).1 h), ⟨e.symm⟩⟩

/-- The functor `toSphericalCover k g` is an equivalence of categories. -/
instance (g : canonicalFourthDual.FamilyOver k C) : (toSphericalCover k g).IsEquivalence where

/-- The functor `toSphericalCover k g` is additive. -/
instance (g : canonicalFourthDual.FamilyOver k C) : (toSphericalCover k g).Additive where
  map_add := rfl

/-- The functor `toSphericalCover k g` is `k`-linear. -/
instance (g : canonicalFourthDual.FamilyOver k C) : (toSphericalCover k g).Linear k where
  map_smul _ _ := rfl

attribute [local instance 2000] RightRigidCategory.rightDual

/-- The monoidal structure of the functor to the spherical cover: both comparisons are
identities of the underlying objects. -/
noncomputable instance (g : canonicalFourthDual.FamilyOver k C) : (toSphericalCover k g).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := SphericalCover.unitIsoOfIso (unitIso C)
        (isBalancedIso_iso k (𝟙_ (Obj g))) rfl
      μIso := fun X Y => SphericalCover.tensorIsoOfIso X.iso Y.iso (X ⊗ Y).iso
        (isBalancedIso_iso k X) (isBalancedIso_iso k Y) (by
        change ((X.iso.hom ⊗ₘ Y.iso.hom) ≫ inv (doubleDualTensorHom X.obj Y.obj)) ≫ _ = _
        rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id])
      μIso_hom_natural_left := fun {X₁ X₂} f Y => SphericalCover.hom_ext (by
        change f.1 ▷ Y.obj ≫ 𝟙 (X₂.obj ⊗ Y.obj) = 𝟙 (X₁.obj ⊗ Y.obj) ≫ f.1 ▷ Y.obj
        rw [Category.comp_id, Category.id_comp])
      μIso_hom_natural_right := fun {Y₁ Y₂} X f => SphericalCover.hom_ext (by
        change X.obj ◁ f.1 ≫ 𝟙 (X.obj ⊗ Y₂.obj) = 𝟙 (X.obj ⊗ Y₁.obj) ≫ X.obj ◁ f.1
        rw [Category.comp_id, Category.id_comp])
      associativity := fun X Y Z => SphericalCover.hom_ext (by
        change 𝟙 (X.obj ⊗ Y.obj) ▷ Z.obj ≫ 𝟙 ((X.obj ⊗ Y.obj) ⊗ Z.obj) ≫
            (α_ X.obj Y.obj Z.obj).hom =
          (α_ X.obj Y.obj Z.obj).hom ≫ X.obj ◁ 𝟙 (Y.obj ⊗ Z.obj) ≫
            𝟙 (X.obj ⊗ (Y.obj ⊗ Z.obj))
        simp)
      left_unitality := fun X => SphericalCover.hom_ext (by
        change (λ_ X.obj).hom = 𝟙 (𝟙_ C) ▷ X.obj ≫ 𝟙 (𝟙_ C ⊗ X.obj) ≫ (λ_ X.obj).hom
        simp)
      right_unitality := fun X => SphericalCover.hom_ext (by
        change (ρ_ X.obj).hom = X.obj ◁ 𝟙 (𝟙_ C) ≫ 𝟙 (X.obj ⊗ 𝟙_ C) ≫ (ρ_ X.obj).hom
        simp) }

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The pivotal cover of a fusion category, with its additive and linear structures,
those of the underlying morphisms, is tensor equivalent to the category of its objects with a
two-sided dual on which the two traces agree. -/
theorem isTensorEquivalent_sphericalCover :
    haveI := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
    haveI := IsMultitensor.monoidalLinear (k := k) (C := C)
    IsTensorEquivalent k (PivotalCover k C).1 (SphericalCover C) :=
  haveI := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  haveI := IsMultitensor.monoidalLinear (k := k) (C := C)
  ⟨toSphericalCover k (canonicalFourthDual.family k C), inferInstance,
    IsTensorFunctor.of_isEquivalence _, inferInstance⟩

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- In characteristic different from `2` the pivotal cover of a fusion category,
with its additive and linear structures, those of the underlying morphisms, is a fusion
category. -/
theorem isFusion (h2 : (2 : k) ≠ 0) : IsFusion k (PivotalCover k C).1 := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  exact (isTensorEquivalent_sphericalCover k).isFusion_iff.2 (SphericalCover.isFusion k h2)

end

end TensorCat.PivotalCover
