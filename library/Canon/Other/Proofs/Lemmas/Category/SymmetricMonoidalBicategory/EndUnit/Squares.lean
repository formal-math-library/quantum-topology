import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Zigzag
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Mate
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Solve
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorFunctor

/-!
# The two squares of an endomorphism of the unit object

An endomorphism `u` of the unit object commutes with the unitor of `1 ⊗ 1` and becomes `u ⊗ 1` or
`1 ⊗ u` on the other side. Both squares, and the interchange square between the two factors, are
natural, and the first is compatible with composites.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData

universe w v u

namespace BicatSquare

section

variable {B : Type u} [Bicategory.{w, v} B] {a a' a'' a₃ b b' b'' b₃ : B}

/-- The 2-cell of a square over an equivalence is determined by the one below it. -/
theorem IsNatural.unique {u : a ⟶ b} {v : a' ⟶ b'} {v₀ : b' ⟶ a'} (i : WeakInverse v v₀)
    {f f₁ : a ⟶ a'} {g g₁ : b ⟶ b'} {s : BicatSquare u v f g} {t : BicatSquare u v f₁ g₁}
    {p p' : f ⟶ f₁} {q : g ⟶ g₁} (h : IsNatural s t p q) (h' : IsNatural s t p' q) : p = p' := by
  exact whiskerRight_injective_of_iso i.unit.symm
    ((cancel_mono t.hom).1 (Eq.trans h (Eq.symm h')))

end

end BicatSquare

namespace SymmetricMonoidalBicategoryData

open BicatSquare

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryData B]

/-- The square on the unitor of `1 ⊗ 1` which puts an endomorphism of the unit object in the
second factor. -/
abbrev unitSquareSnd (v : (unit : B) ⟶ unit) :
    BicatSquare (rightUnitor (unit : B)).hom (rightUnitor (unit : B)).hom v
      (tensorHom (𝟙 (unit : B)) v) :=
  changeEnds rightUnitorUnitIso.symm rightUnitorUnitIso.symm (leftUnitorNat v).mate

/-- The interchange of composites in the first factor is the composite of the interchanges. -/
theorem isNatural_interchange_comp {a a' a'' b b' : B} (f : a ⟶ a') (f' : a' ⟶ a'') (g : b ⟶ b') :
    IsNatural (u := tensorHom (𝟙 a) g) (v := tensorHom (𝟙 a'') g)
      (BicatSquare.comp (u := tensorHom (𝟙 a) g) (v := tensorHom (𝟙 a') g)
        (w := tensorHom (𝟙 a'') g) (interchange f g) (interchange f' g))
      (interchange (f ≫ f') g) (compTensorRight f f' b).hom (compTensorRight f f' b').hom := by
  have h₁ := BicatSquare.tensor_comp (id f) (id f') (idSides g) (idSides g)
  have h₂ := IsNatural.tensor (isNatural_refl (id (f ≫ f'))) (isNatural_idSides_comp (idSides g))
  rw [← id_comp, h₁, id_comp] at h₂
  exact (BicatSquare.isNatural_changeSides _ _ _).trans h₂

/-- The interchange is natural in the first 1-morphism. -/
theorem isNatural_interchange {a a' b b' : B} {f f' : a ⟶ a'} (η : f ⟶ f') (g : b ⟶ b') :
    IsNatural (u := tensorHom (𝟙 a) g) (v := tensorHom (𝟙 a') g) (interchange f g)
      (interchange f' g) (tensorHom₂ η (𝟙 (𝟙 b))) (tensorHom₂ η (𝟙 (𝟙 b'))) :=
  (isNatural_id η).tensor (isNatural_refl (idSides g))

end SymmetricMonoidalBicategoryData

namespace SymmetricMonoidalBicategory

open BicatSquare

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- The right unitor squares are natural. -/
theorem isNatural_rightUnitorNat {a a' : B} {f f₁ : a ⟶ a'} (η : f ⟶ f₁) :
    IsNatural (rightUnitorNat f) (rightUnitorNat f₁) η (tensorHom₂ η (𝟙 (𝟙 unit))) :=
  isTransformation.rightUnitorNat_natural η

/-- The right unitor square of a composite is the composite of the squares. -/
theorem isNatural_rightUnitorNat_comp {a a' a'' : B} (f : a ⟶ a') (f' : a' ⟶ a'') :
    IsNatural (BicatSquare.comp (rightUnitorNat f) (rightUnitorNat f')) (rightUnitorNat (f ≫ f'))
      (𝟙 (f ≫ f')) (compTensorRight f f' unit).hom := by
  rw [isTransformation.rightUnitorNat_comp' f f']
  exact isNatural_changeSides _ (Iso.refl _) _

/-- The squares of the second factor are natural. -/
theorem isNatural_unitSquareSnd {v v' : (unit : B) ⟶ unit} (η : v ⟶ v') :
    IsNatural (unitSquareSnd v) (unitSquareSnd v') η (tensorHom₂ (𝟙 (𝟙 unit)) η) :=
  (show IsNatural (leftUnitorNat v).mate (leftUnitorNat v').mate η (tensorHom₂ (𝟙 (𝟙 unit)) η)
    from mate_natural _ _ η _ (isTransformation.leftUnitorNat_natural η)).congr
      (isCompatible_changeEnds _ _ _) (isCompatible_changeEnds _ _ _)

end SymmetricMonoidalBicategory

end Canon
