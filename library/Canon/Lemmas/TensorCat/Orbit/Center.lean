import Canon.Lemmas.TensorCat.Orbit.Monoidal

/-!
# Objects of the centre of an orbit category

Let `B` be a central involution of a preadditive monoidal category `C`, with underlying object
`Z` of the Drinfeld centre.  An object `T` of the centre of `C` that centralises `Z`, in the sense
that the half-braiding of `T` at `Z` followed by the half-braiding of `Z` at `T` is the identity,
gives an object of the centre of the orbit category of `B`: the object `T` with the half-braiding
of `T`, seen as isomorphisms of the orbit category with no twisted part.

The half-braiding is natural for the twisted parts of the morphisms of the orbit category
because moving `T` past a factor `Z` and then `Z` past `T` is the identity.

## Main definitions

* `TensorCat.Orbit.centerObj`: the object of the centre of the orbit category given by an object
  of the centre of `C` that centralises `Z`.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace TensorCat

namespace Orbit

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {B : CentralInvolution C}
variable [Preadditive C] [MonoidalPreadditive C]

/-- The object of the centre of the orbit category given by an object of the centre of `C` that
centralises `Z`: the half-braiding has no twisted part. -/
def centerObj (B : CentralInvolution C) (T : Center C)
    (hT : (T.2.β B.Z.1).hom ≫ (B.Z.2.β T.1).hom = 𝟙 (T.1 ⊗ B.Z.1)) : Center (Orbit B) :=
  ⟨of T.1,
    { β := fun W => incIso (T.2.β W.obj)
      monoidal := fun U U' => by
        change inc (T.2.β (U.obj ⊗ U'.obj)).hom =
          inc (α_ T.1 U.obj U'.obj).inv ≫ inc (T.2.β U.obj).hom ▷ U' ≫
            inc (α_ U.obj T.1 U'.obj).hom ≫ U ◁ inc (T.2.β U'.obj).hom ≫
              inc (α_ U.obj U'.obj T.1).inv
        rw [inc_whiskerRight, whiskerLeft_inc, ← inc_comp, ← inc_comp, ← inc_comp, ← inc_comp,
          T.2.monoidal]
      naturality := fun {U U'} f => by
        change of T.1 ◁ f ≫ inc (T.2.β U'.obj).hom = inc (T.2.β U.obj).hom ≫ f ▷ of T.1
        ext
        · rw [comp_inc_f₀, inc_comp_f₀, whiskerLeft_f₀, whiskerRight_f₀]
          exact T.2.naturality f.f₀
        · rw [comp_inc_f₁, inc_comp_f₁, whiskerLeft_f₁, whiskerRight_f₁, slide]
          have h1 := T.2.naturality f.f₁
          have h2 := T.2.monoidal U'.obj B.Z.1
          rw [h2] at h1
          change (T.1 ◁ f.f₁ ≫ (α_ T.1 U'.obj B.Z.1).inv) ≫ (T.2.β U'.obj).hom ▷ B.Z.1 =
            (T.2.β U.obj).hom ≫ f.f₁ ▷ T.1 ≫ (α_ U'.obj B.Z.1 T.1).hom ≫
              U'.obj ◁ (B.Z.2.β T.1).hom ≫ (α_ U'.obj T.1 B.Z.1).inv
          rw [← Category.assoc (T.2.β U.obj).hom, ← h1]
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
          rw [← MonoidalCategory.whiskerLeft_comp_assoc, hT, MonoidalCategory.whiskerLeft_id,
            Category.id_comp, Iso.hom_inv_id, Category.comp_id] }⟩

/-- The half-braiding of `centerObj B T hT` is that of `T`, with no twisted part. -/
theorem centerObj_β (T : Center C)
    (hT : (T.2.β B.Z.1).hom ≫ (B.Z.2.β T.1).hom = 𝟙 (T.1 ⊗ B.Z.1)) (W : Orbit B) :
    (centerObj B T hT).2.β W = incIso (T.2.β W.obj) := rfl

end Orbit

end TensorCat
