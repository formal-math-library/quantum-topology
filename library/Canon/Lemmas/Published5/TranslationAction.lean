/-
The translations of the families of objects indexed by a group.
-/
import Canon.TensorCat.GroupAction
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Translations of families of objects

A group `G` acts by translations on the families of objects of a monoidal category `C` that are
indexed by `G`, with the tensor product of each pair of values as tensor product of two families.

## Main results

* `Published5.translationAction G C`: this action.
-/

noncomputable section

namespace Published5

open CategoryTheory MonoidalCategory TensorCat

universe w v u

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C]

/-- The translation by `g` of the families of objects of `C` indexed by `G`: it takes the family `X`
to the family with the value `X (g⁻¹ * x)` at `x`. -/
def translateFamily (g : G) : (Discrete G ⥤ C) ⥤ (Discrete G ⥤ C) :=
  (Functor.whiskeringLeft _ _ _).obj (Discrete.functor fun x => ⟨g⁻¹ * x⟩)

variable [MonoidalCategory C]

instance (g : G) : (translateFamily (C := C) g).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Discrete.natIso fun _ => Iso.refl _
      μIso := fun _ _ => Discrete.natIso fun _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => NatTrans.ext (funext fun _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm)
      μIso_hom_natural_right := fun _ _ => NatTrans.ext (funext fun _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm)
      associativity := fun _ _ _ => NatTrans.ext (funext fun _ => by
        change 𝟙 _ ▷ _ ≫ 𝟙 _ ≫ (α_ _ _ _).hom = (α_ _ _ _).hom ≫ _ ◁ 𝟙 _ ≫ 𝟙 _
        simp)
      left_unitality := fun _ => NatTrans.ext (funext fun _ => by
        change (λ_ _).hom = 𝟙 _ ▷ _ ≫ 𝟙 _ ≫ (λ_ _).hom
        simp)
      right_unitality := fun _ => NatTrans.ext (funext fun _ => by
        change (ρ_ _).hom = _ ◁ 𝟙 _ ≫ 𝟙 _ ≫ (ρ_ _).hom
        simp) }

/-- The composite of two translations. -/
def translateFamilyComp (g h : G) :
    translateFamily (C := C) h ⋙ translateFamily g ≅ translateFamily (g * h) :=
  NatIso.ofComponents (fun X => Discrete.natIso fun x => X.mapIso
    (Discrete.eqToIso (show h⁻¹ * (g⁻¹ * x.as) = (g * h)⁻¹ * x.as by simp [mul_assoc])))
    fun f => by ext; simp [translateFamily]

variable (G C) in
/-- The action of a group `G` by translations on the families of objects of `C` indexed by `G`. -/
def translationAction : GroupAction G (Discrete G ⥤ C) where
  F := translateFamily
  monoidal _ := inferInstance
  isEquivalence g := inferInstanceAs
    (Discrete.equivalence (Equiv.mulLeft g)).congrLeft.functor.IsEquivalence
  γ := translateFamilyComp
  γ_monoidal g h :=
    { unit := NatTrans.ext (funext fun _ => by
        change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _
        simp)
      tensor := fun X Y => NatTrans.ext (funext fun _ => by
        change (𝟙 _ ≫ 𝟙 _) ≫ (X.map _ ⊗ₘ Y.map _) = (X.map _ ⊗ₘ Y.map _) ≫ 𝟙 _
        simp) }
  assoc g h k X := NatTrans.ext (funext fun x => by
    have h1 : (⟨(g * (h * k))⁻¹ * x.as⟩ : Discrete G) = ⟨(g * h * k)⁻¹ * x.as⟩ := by
      rw [mul_assoc]
    rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, eqToHom_app]
    refine Eq.trans ?_ (congrArg (fun t => X.map _ ≫ X.map _ ≫ t) (eqToHom_map X h1))
    refine (X.map_comp _ _).symm.trans (Eq.trans ?_ ((X.map_comp _ _).trans
      (congrArg (X.map _ ≫ ·) (X.map_comp _ _))))
    exact congrArg X.map (Subsingleton.elim _ _))

instance [Preadditive C] (g : G) : ((translationAction G C).F g).Additive where
  map_add := rfl

end Published5

end
