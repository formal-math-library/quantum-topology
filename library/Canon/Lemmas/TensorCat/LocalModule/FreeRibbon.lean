import Canon.Lemmas.TensorCat.CondensationDim.LocalTwist
import Canon.Lemmas.TensorCat.Equivalence.Ribbon
import Canon.Lemmas.TensorCat.LocalModule.FreeFunctor
import Canon.Lemmas.TensorCat.SubcategoryModular
import Canon.TensorCat.Centralizer.Subcategory

/-!
# The ribbon data of free local modules

Let `C` be a braided linear monoidal category with duals and a twist `θ`, and `A` a commutative
algebra with `θ_A = 𝟙` whose unit is a split monomorphism.  On the objects that centralize `A` the
free module functor `X ↦ X ⊗ A` is a faithful braided monoidal functor to the local `A`-modules,
and it preserves the twists.  So the twist, the dimension and the trace of the double braiding are
those of `C`:

* `TensorCat.LocalMod.twistScalar_free`: `θ_{X ⊗ A} = θ_X`;
* `TensorCat.LocalMod.ribbonScalarDim_free`: `dim_A (X ⊗ A) = dim X`;
* `TensorCat.LocalMod.endScalar_sPairing_free`: `s_{X ⊗ A, Y ⊗ A} = s_{X, Y}`.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj BraidedCategory

namespace TensorCat

namespace LocalMod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- For a twist that is the identity on `A`, the twist of `X ⊗ A` is that of `X`, when `X`
centralizes `A`. -/
theorem twist_app_tensor {A : C} (hθ : IsTwist θ) (hθA : θ.hom.app A = 𝟙 A) {X : C}
    (hX : Centralize X A) : θ.hom.app (X ⊗ A) = θ.hom.app X ▷ A := by
  have h : (β_ X A).hom ≫ (β_ A X).hom = 𝟙 (X ⊗ A) := hX
  rw [hθ X A, hθA, reassoc_of% h]
  exact tensorHom_id _ _

variable (A : C) [MonObj A] [IsCommMonObj A]

/-- The free module functor `X ↦ X ⊗ A` on the objects that centralize the algebra `A`. -/
abbrev freeOnCentralizer : (centralizer fun Y : C => Y = A).FullSubcategory ⥤ LocalMod A :=
  freeFunctor (centralizer fun Y : C => Y = A).ι fun X => X.property A rfl

variable {A}

/-- The free module functor is faithful when the unit of the algebra is a split monomorphism. -/
theorem freeOnCentralizer_faithful (r : A ⟶ 𝟙_ C) (hr : η[A] ≫ r = 𝟙 (𝟙_ C)) :
    (freeOnCentralizer A).Faithful where
  map_injective {X Y f g} hfg := by
    have h : f.hom ▷ A = g.hom ▷ A := congrArg Subtype.val hfg
    have h2 : ∀ u : X.obj ⟶ Y.obj, u ▷ 𝟙_ C = X.obj ◁ η[A] ≫ u ▷ A ≫ Y.obj ◁ r := fun u => by
      rw [← whisker_exchange, ← MonoidalCategory.whiskerLeft_comp_assoc, hr,
        MonoidalCategory.whiskerLeft_id, Category.id_comp]
    have h3 : f.hom ▷ 𝟙_ C = g.hom ▷ 𝟙_ C := by rw [h2, h, ← h2]
    refine ObjectProperty.hom_ext _ ?_
    rw [← cancel_epi (ρ_ X.obj).hom, ← rightUnitor_naturality, ← rightUnitor_naturality, h3]

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The free module functor preserves the twists. -/
theorem preservesTwist_freeOnCentralizer (hθ : IsTwist θ) (hθA : θ.hom.app A = 𝟙 A) :
    PreservesTwist (freeOnCentralizer A) (restrictTwist _ θ) (twistIso hθ hθA) := fun X =>
  hom_ext (twist_app_tensor hθ hθA (X.property A rfl)).symm

section Values

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [RightRigidCategory (LocalMod A)]
  (r : A ⟶ 𝟙_ C) (hr : η[A] ≫ r = 𝟙 (𝟙_ C)) (hθ : IsTwist θ) (hθA : θ.hom.app A = 𝟙 A)

include hr in
/-- The twist of a free local module is that of the generating object. -/
theorem twistScalar_free {X : C} (hX : Centralize X A) :
    twistScalar k (twistIso hθ hθA) (free A X hX) = twistScalar k θ X := by
  have := freeOnCentralizer_faithful r hr
  let X' : (centralizer fun Y : C => Y = A).FullSubcategory := ⟨X, fun Y hY => hY ▸ hX⟩
  exact (twistScalar_map k (freeOnCentralizer A)
    (preservesTwist_freeOnCentralizer hθ hθA) X').trans (endScalar_fullSubcategory k _ _)

include hr in
/-- The dimension of a free local module is that of the generating object. -/
theorem ribbonScalarDim_free {X : C} (hX : Centralize X A) :
    ribbonScalarDim k (twistIso hθ hθA) (free A X hX) = ribbonScalarDim k θ X := by
  have := freeOnCentralizer_faithful r hr
  let X' : (centralizer fun Y : C => Y = A).FullSubcategory := ⟨X, fun Y hY => hY ▸ hX⟩
  exact (ribbonScalarDim_map k (freeOnCentralizer A)
    (preservesTwist_freeOnCentralizer hθ hθA) X').trans (endScalar_fullSubcategory k _ _)

include hr in
/-- The trace of the double braiding of two free local modules is that of the generating
objects. -/
theorem endScalar_sPairing_free {X Y : C} (hX : Centralize X A) (hY : Centralize Y A) :
    endScalar k (sPairing (twistIso hθ hθA) (free A X hX) (free A Y hY)) =
      endScalar k (sPairing θ X Y) := by
  have := freeOnCentralizer_faithful r hr
  let X' : (centralizer fun Y : C => Y = A).FullSubcategory := ⟨X, fun Z hZ => hZ ▸ hX⟩
  let Y' : (centralizer fun Y : C => Y = A).FullSubcategory := ⟨Y, fun Z hZ => hZ ▸ hY⟩
  exact (endScalar_sPairing_map k (freeOnCentralizer A)
    (preservesTwist_freeOnCentralizer hθ hθA) X' Y').trans (endScalar_fullSubcategory k _ _)

end Values

end LocalMod

end TensorCat
