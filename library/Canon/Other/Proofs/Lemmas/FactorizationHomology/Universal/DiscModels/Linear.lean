import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.Colimits

/-!
# The linear category of models

The maps which commute with the operators form a submodule of the maps of underlying objects, so
objects with operators, and with them the models, are a linear category over the coefficients.
-/

open CategoryTheory Limits MonoidalCategory Opposite

noncomputable section

universe w v u uM

namespace Canon.DiscTuple

attribute [local instance] ModuleActions.linearOpposite

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] {r : ℕ}

/-- Maps into a sum of maps add up. -/
theorem tensorYoneda_map_op_add {N N' : A} (f g : N ⟶ N') :
    (tensorYoneda k A r).map (f + g).op =
      (tensorYoneda k A r).map f.op + (tensorYoneda k A r).map g.op :=
  NatTrans.ext (funext fun _ => Quiver.Hom.unop_inj (ModuleCat.hom_ext (LinearMap.ext fun h =>
    Preadditive.comp_add _ _ _ h f g)))

/-- Maps into a multiple of a map are multiples. -/
theorem tensorYoneda_map_op_smul {N N' : A} (c : k) (f : N ⟶ N') :
    (tensorYoneda k A r).map (c • f).op = c • (tensorYoneda k A r).map f.op :=
  NatTrans.ext (funext fun _ => Quiver.Hom.unop_inj (ModuleCat.hom_ext (LinearMap.ext fun h =>
    Linear.comp_smul _ _ _ h c f)))

theorem tensorYoneda_map_op_zero (N N' : A) :
    (tensorYoneda k A r).map (0 : N ⟶ N').op = 0 :=
  NatTrans.ext (funext fun _ => Quiver.Hom.unop_inj (ModuleCat.hom_ext (LinearMap.ext fun _ =>
    comp_zero)))

end Canon.DiscTuple

namespace Canon.ModuleCocone

attribute [local instance] ModuleActions.linearOpposite

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [Preadditive A] [Linear k A] {M : Type uM} [TopologicalSpace M]
  {o : SurfaceOrientation M}

/-- The maps which commute with the operators. -/
def OperatorObject.commutesSubmodule (X Y : OperatorObject k A o) :
    Submodule k (X.obj ⟶ Y.obj) where
  carrier := { f | Commutes f }
  zero_mem' i := by
    show _ ≫ _ = _ ≫ _
    rw [DiscTuple.tensorYoneda_map_op_zero, zero_comp, comp_zero]
  add_mem' {f g} hf hg i := by
    rw [DiscTuple.tensorYoneda_map_op_add, Preadditive.add_comp, Preadditive.comp_add, hf i, hg i]
  smul_mem' c f hf i := by
    rw [DiscTuple.tensorYoneda_map_op_smul, Linear.smul_comp, Linear.comp_smul, hf i]

instance : Preadditive (OperatorObject k A o) where
  homGroup X Y := inferInstanceAs (AddCommGroup (X.commutesSubmodule Y))
  add_comp _ _ _ f g h := Subtype.ext (Preadditive.add_comp _ _ _ f.1 g.1 h.1)
  comp_add _ _ _ f g h := Subtype.ext (Preadditive.comp_add _ _ _ f.1 g.1 h.1)

instance : Linear k (OperatorObject k A o) where
  homModule X Y := inferInstanceAs (Module k (X.commutesSubmodule Y))
  smul_comp _ _ _ c f g := Subtype.ext (Linear.smul_comp _ _ _ c f.1 g.1)
  comp_smul _ _ _ f c g := Subtype.ext (Linear.comp_smul _ _ _ f.1 c g.1)

instance : (OperatorObject.forget k A (o := o)).Additive where

instance : (OperatorObject.forget k A (o := o)).Linear k where

variable [BalancedBraided A] [IsLocallyPresentable.{v} A] {e₁ : DiscEmbeddings o 1}
  [∀ r, PathConnectedSpace (DiscEmbeddings o r)]

instance : (Models.forget (k := k) (A := A) e₁).Additive :=
  inferInstanceAs ((_ ⋙ _ : Models k A e₁ ⥤ A).Additive)

instance : (Models.forget (k := k) (A := A) e₁).Linear k :=
  inferInstanceAs ((_ ⋙ _ : Models k A e₁ ⥤ A).Linear k)

end Canon.ModuleCocone

end
