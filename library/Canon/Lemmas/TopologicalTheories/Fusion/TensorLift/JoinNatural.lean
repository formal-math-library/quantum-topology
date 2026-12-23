/-
The naturality squares of the inverse associativities at a point over themselves, with the two
1-morphisms applied one after the other.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.ConjOver

/-!
# Joining two successive 1-morphisms

Applying `g` inside and then `f` outside, followed by joining, is joining followed by `f ⊗ g`.
Along a module 2-functor this cell lies over itself.

* `FarTopology.Fusion.joinNat`: the cell.
* `FarTopology.Fusion.splitNat_id_inner`: splitting with an identity inside.
* `FarTopology.Fusion.overCell_joinNat`: it lies over itself.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]

/-- One after the other on the two factors is both at once. -/
def splitNat (A : ModuleTwoCategory MC M) {x x' y y' : C} (f : x ⟶ x') (g : y ⟶ y') (m : M) :
    A.actHom (𝟙 x) (A.actHom g (𝟙 m)) ≫ A.actHom f (𝟙 (A.actObj y' m)) ≅
      A.actHom f (A.actHom g (𝟙 m)) :=
  A.actComp (𝟙 x) f (A.actHom g (𝟙 m)) (𝟙 (A.actObj y' m)) ≪≫ A.actHomIso (λ_ f) (ρ_ _)

/-- Splitting with an identity inside changes the acted identity. -/
theorem splitNat_id_inner (A : ModuleTwoCategory MC M) {x x' : C} (f : x ⟶ x') (y : C) (m : M) :
    (A.actBy x).map₂ (A.actIdIso y m).inv ▷ A.actHom f (𝟙 (A.actObj y m)) ≫
        (splitNat A f (𝟙 y) m).hom =
      (A.actIdIso x (A.actObj y m)).hom ▷ A.actHom f (𝟙 (A.actObj y m)) ≫ (λ_ _).hom ≫
        (A.actHomIso (Iso.refl f) (A.actIdIso y m).symm).hom := by
  let p : (x, A.actObj y m) ⟶ (x, A.actObj y m) := 𝟙 x ×ₘ 𝟙 _
  let q : (x, A.actObj y m) ⟶ (x', A.actObj y m) := f ×ₘ 𝟙 _
  let p' : (x, A.actObj y m) ⟶ (x, A.actObj y m) := 𝟙 x ×ₘ A.actHom (𝟙 y) (𝟙 m)
  let σ : p ⟶ p' := 𝟙 (𝟙 x) ×ₘ (A.actIdIso y m).inv
  have h₁ : A.act.map₂ σ ▷ A.act.map q ≫ (A.act.mapComp p' q).inv =
      (A.act.mapComp p q).inv ≫ A.act.map₂ (σ ▷ q) := by simp
  have h₂ : (A.act.mapComp p q).inv ≫ A.act.map₂ (λ_ q).hom =
      (A.act.mapId (x, A.actObj y m)).hom ▷ A.act.map q ≫ (λ_ (A.act.map q)).hom := by
    rw [Pseudofunctor.map₂_left_unitor]
    exact Iso.inv_hom_id_assoc (A.act.mapComp p q) _
  change A.act.map₂ σ ▷ A.act.map q ≫ (A.act.mapComp p' q).inv ≫
      A.act.map₂ ((λ_ f).hom ×ₘ (ρ_ (A.actHom (𝟙 y) (𝟙 m))).hom) =
    (A.act.mapId _).hom ▷ A.act.map q ≫ (λ_ (A.act.map q)).hom ≫
      A.act.map₂ (f := q) (𝟙 f ×ₘ (A.actIdIso y m).inv)
  rw [reassoc_of% h₁, ← reassoc_of% h₂, ← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp]
  congr 2
  exact Prod.ext (by simp [p, q, σ]) (by simp [p, q, σ, unitors_equal])

/-- One after the other followed by joining is joining followed by the tensor product. -/
def joinNat (A : ModuleTwoCategory MC M) {x x' y y' : C} (f : x ⟶ x') (g : y ⟶ y') (m : M) :
    (A.actHom (𝟙 x) (A.actHom g (𝟙 m)) ≫ A.actHom f (𝟙 (A.actObj y' m))) ≫
        actInvApp A x' y' m ≅
      actInvApp A x y m ≫ A.actHom (MC.tensorHom f g) (𝟙 m) :=
  whiskerRightIso (splitNat A f g m) _ ≪≫ actInvNat A f g (𝟙 m)

variable {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} (F : ModuleTwoFunctor A B)

/-- The two 1-morphisms one after the other lie over themselves. -/
theorem overCell_splitNat {x x' y y' : C} (f : x ⟶ x') (g : y ⟶ y') (m : M) :
    F.toPseudofunctor.OverCell
      (F.toPseudofunctor.compOver (actSquare F (𝟙 x) (passNat F g m))
        (actSquare F f (F.toPseudofunctor.idOver (F.χApp y' m))))
      (actSquare F f (passNat F g m))
      (splitNat B f g (F.obj m)).hom (splitNat A f g m).hom :=
  (overCell_actComp F (𝟙 x) f (passNat F g m) (F.toPseudofunctor.idOver (F.χApp y' m))).comp
    (overCell_actHomIso F (λ_ f) (t := ρ_ _) (s := ρ_ _)
      (Pseudofunctor.OverCell.rightUnitor_hom (passNat F g m)))

/-- **The cell lies over itself.** -/
theorem overCell_joinNat {x x' y y' : C} (f : x ⟶ x') (g : y ⟶ y') (m : M) :
    F.toPseudofunctor.OverCell
      (F.toPseudofunctor.compOver
        (F.toPseudofunctor.compOver (actSquare F (𝟙 x) (passNat F g m))
          (actSquare F f (F.toPseudofunctor.idOver (F.χApp y' m))))
        (liftCell F x' y' m))
      (F.toPseudofunctor.compOver (liftCell F x y m) (passNat F (MC.tensorHom f g) m))
      (joinNat B f g (F.obj m)).hom (joinNat A f g m).hom :=
  ((overCell_splitNat F f g m).whiskerRight (liftCell F x' y' m)).comp
    (overCell_actInvNat_point F f g m)

end FarTopology.Fusion

end
