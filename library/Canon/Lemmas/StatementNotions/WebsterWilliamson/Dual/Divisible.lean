import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Maps

/-!
# Divisible transition maps

A transformation `t` from the identity to a functor `s` on a site gives a map from the inverse image
along `s` of every sheaf to the sheaf. If this map is divisible by a scalar, then it is divisible
also for the restrictions of the sheaf to the objects of the site, extended by zero.

## Main definitions and results

* `WebsterWilliamson.transition t M`: the map.
* `WebsterWilliamson.exists_transition_tensor_eq_smul`: tensor products.
* `WebsterWilliamson.exists_transition_eq_smul`: the restrictions.
-/

open CategoryTheory Limits MonoidalCategory Opposite

noncomputable section

namespace WebsterWilliamson

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
  {R : Type} [CommRing R] {s : C ⥤ C} (t : 𝟭 C ⟶ s) [s.IsContinuous J J]

/-- The map from the inverse image of a sheaf along a functor `s` to the sheaf that belongs to a
transformation `t` from the identity to `s`: the restriction from the objects `s X` to the objects
`X`. -/
def transition (M : Sheaf J (ModuleCat.{0} R)) :
    (s.sheafPushforwardContinuous _ J J).obj M ⟶ M :=
  ⟨Functor.whiskerRight (NatTrans.op t) M.obj⟩

variable [EssentiallySmall.{0} C]

instance {D : Type 1} [Category.{0} D] (s : C ⥤ D) (G : Cᵒᵖ ⥤ ModuleCat.{0} R) :
    s.op.HasPointwiseRightKanExtension G := fun X ↦
  have : HasLimitsOfShape (StructuredArrow X s.op) (ModuleCat.{0} R) :=
    hasLimitsOfShape_of_essentiallySmall.{0, 0} _ _
  inferInstance

variable [s.IsCocontinuous J J]

theorem sheafify_transition (P : Cᵒᵖ ⥤ ModuleCat.{0} R) :
    (s.pushforwardContinuousSheafificationCompatibility (ModuleCat.{0} R) J J).hom.app P ≫
      transition t ((presheafToSheaf J _).obj P) =
        (presheafToSheaf J _).map (Functor.whiskerRight (NatTrans.op t) P) := by
  refine ObjectProperty.hom_ext _ (sheafify_hom_ext J _ _
    (ObjectProperty.FullSubcategory.property _) ?_)
  refine (Category.assoc ..).symm.trans ((congrArg (· ≫ _)
    (s.toSheafify_pullbackSheafificationCompatibility (ModuleCat.{0} R) J J P)).trans ?_)
  refine Eq.trans ?_ (toSheafify_naturality J (Functor.whiskerRight (NatTrans.op t) P))
  exact NatTrans.ext (funext fun Y ↦ ((toSheafify J P).naturality (t.app Y.unop).op).symm)

theorem exists_transition_sheafify_eq_smul {P : Cᵒᵖ ⥤ ModuleCat.{0} R} {r : R} {b : s.op ⋙ P ⟶ P}
    (h : Functor.whiskerRight (NatTrans.op t) P = r • b) :
    ∃ β, transition t ((presheafToSheaf J _).obj P) = r • β := by
  refine ⟨(s.pushforwardContinuousSheafificationCompatibility (ModuleCat.{0} R) J J).inv.app P ≫
    (presheafToSheaf J _).map b, ?_⟩
  have h₁ := sheafify_transition (J := J) t P
  rw [h, Functor.map_smul] at h₁
  exact ((Iso.eq_inv_comp ((s.pushforwardContinuousSheafificationCompatibility
    (ModuleCat.{0} R) J J).app P)).2 h₁).trans (Linear.comp_smul ..)

/-- If the transition map of a sheaf is divisible by `r`, then so is that of its tensor product with
a presheaf. -/
theorem exists_transition_tensor_eq_smul {M : Sheaf J (ModuleCat.{0} R)} {r : R}
    {β : (s.sheafPushforwardContinuous _ J J).obj M ⟶ M} (hβ : transition t M = r • β)
    (Q : Cᵒᵖ ⥤ ModuleCat.{0} R) :
    ∃ β', transition t ((presheafToSheaf J _).obj (Q ⊗ M.obj)) = r • β' := by
  let b : s.op ⋙ (Q ⊗ M.obj) ⟶ Q ⊗ M.obj := Functor.whiskerRight (NatTrans.op t) Q ⊗ₘ β.hom
  have key {A B A' B' : ModuleCat.{0} R} (f : A ⟶ B) (g : A' ⟶ B') :
      f ⊗ₘ (r • g) = r • (f ⊗ₘ g) := by
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def,
      MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]
  refine exists_transition_sheafify_eq_smul t (b := b) (NatTrans.ext (funext fun Y ↦ ?_))
  exact (congrArg (Q.map (t.app Y.unop).op ⊗ₘ ·) congr(($hβ).hom.app Y)).trans (key _ _)

/-- If the transition map of a sheaf is divisible by `r`, then so is that of its restriction to an
object, extended by zero. -/
theorem exists_transition_eq_smul {M : Sheaf J (ModuleCat.{0} R)} {r : R}
    {β : (s.sheafPushforwardContinuous _ J J).obj M ⟶ M} (hβ : transition t M = r • β) (X : C) :
    ∃ β', transition t (((extendedRestriction J R).obj X).obj M) = r • β' :=
  exists_transition_tensor_eq_smul t hβ (yoneda.obj X ⋙ ModuleCat.free R)

end WebsterWilliamson
