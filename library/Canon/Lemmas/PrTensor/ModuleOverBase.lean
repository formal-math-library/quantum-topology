/-
Left module categories with an action of a second monoidal category over which the first action is
balanced.
-/
import Canon.TensorCat.BimoduleBalanced
import Mathlib.CategoryTheory.Monoidal.Action.End

/-!
# Balanced actions and the action along a monoidal functor

Let `Φ : W ⥤ V` be a monoidal functor and `M` a left module category of `V`. Then `W` acts on `M`
by `w ⊙ₗ m = Φ w ⊙ₗ m`, and the action of `V` is balanced over `W` by its associators
`(v ⊗ Φ w) ⊙ₗ m ≅ v ⊙ₗ (Φ w ⊙ₗ m)`. Conversely an action of `W` on `M` over which the action of `V`
is balanced is isomorphic to the action along `Φ`. This is how Brochier, Jordan and Snyder prove
their Lemma 3.5, where `Φ` is the central functor of an algebra over a braided tensor category.

* `PrTensorLemmas.actionAlong Φ M`: the action `w ⊙ₗ m = Φ w ⊙ₗ m`.
* `PrTensorLemmas.ActionBalancing Φ M`: a balancing over `W` of the action of `V` on `M`.
* `PrTensorLemmas.ActionBalancing.along Φ M`: the balancing for the action along `Φ`.
* `PrTensorLemmas.ActionBalancing.leftLinear b`: the isomorphism of the action along `Φ` with an
  action that has a balancing `b`.
-/

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory

open Functor.OplaxMonoidal

open scoped MonoidalLeftAction

variable {W : Type*} [Category* W] [MonoidalCategory W] {V : Type*} [Category* V]
  [MonoidalCategory V] (Φ : W ⥤ V) [Φ.Monoidal] (M : Type*) [Category* M]

section Along

attribute [local instance] endofunctorMonoidalCategory

/-- The left action `w ⊙ₗ m = Φ w ⊙ₗ m` of `W` on a left module category of `V` along a monoidal
functor `Φ : W ⥤ V`. -/
@[instance_reducible]
noncomputable def actionAlong [MonoidalLeftAction V M] : MonoidalLeftAction W M :=
  MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop
    (Φ ⋙ MonoidalLeftAction.curriedActionMop V M)

end Along

/-- A balancing over `W`, along a monoidal functor `Φ : W ⥤ V`, of the action of `V` on a category
`M` on which `W` acts too: isomorphisms `(v ⊗ Φ w) ⊙ₗ m ≅ v ⊙ₗ (w ⊙ₗ m)`, natural in the three
variables and compatible with the associators of both actions and with the unitor of the action of
`W`. -/
structure ActionBalancing [MonoidalLeftAction V M] [MonoidalLeftAction W M] where
  /-- The balancing isomorphism `(v ⊗ Φ w) ⊙ₗ m ≅ v ⊙ₗ (w ⊙ₗ m)`. -/
  iso (v : V) (w : W) (m : M) : (v ⊗ Φ.obj w) ⊙ₗ m ≅ v ⊙ₗ (w ⊙ₗ m)
  /-- The balancing is natural in the three variables. -/
  naturality {v v' : V} {w w' : W} {m m' : M} (f : v ⟶ v') (g : w ⟶ w') (h : m ⟶ m') :
    ((f ⊗ₘ Φ.map g) ⊙ₗₘ h) ≫ (iso v' w' m').hom = (iso v w m).hom ≫ (f ⊙ₗₘ (g ⊙ₗₘ h))
  /-- The balancing is compatible with the associator of the action of `V`. -/
  assoc_left (v v' : V) (w : W) (m : M) :
    (iso (v ⊗ v') w m).hom ≫ (αₗ v v' (w ⊙ₗ m)).hom =
      (α_ v v' (Φ.obj w)).hom ⊵ₗ m ≫ (αₗ v (v' ⊗ Φ.obj w) m).hom ≫ v ⊴ₗ (iso v' w m).hom
  /-- The balancing is compatible with the associator of the action of `W`. -/
  assoc_right (v : V) (w w' : W) (m : M) :
    (iso v (w ⊗ w') m).hom ≫ v ⊴ₗ (αₗ w w' m).hom =
      (v ◁ δ Φ w w' ≫ (α_ v (Φ.obj w) (Φ.obj w')).inv) ⊵ₗ m ≫
        (iso (v ⊗ Φ.obj w) w' m).hom ≫ (iso v w (w' ⊙ₗ m)).hom
  /-- The balancing is compatible with the unitor of the action of `W`. -/
  unit (v : V) (m : M) :
    (iso v (𝟙_ W) m).hom ≫ v ⊴ₗ (λₗ m).hom = (v ◁ η Φ ≫ (ρ_ v).hom) ⊵ₗ m

section Action

variable {M} [MonoidalLeftAction V M]

/-- The pentagon of a left action, with the inverse of the associator of the acting category. -/
theorem associator_inv_comp_actionAssoc (v v' v'' : V) (m : M) :
    (α_ v v' v'').inv ⊵ₗ m ≫ (αₗ (v ⊗ v') v'' m).hom ≫ (αₗ v v' (v'' ⊙ₗ m)).hom =
      (αₗ v (v' ⊗ v'') m).hom ≫ v ⊴ₗ (αₗ v' v'' m).hom := by
  rw [← MonoidalLeftAction.associator_actionHom, MonoidalLeftAction.inv_hom_actionHomLeft_assoc]

/-- Two morphisms of a left module category are equal if every object acts in the same way on
them. -/
theorem eq_of_actionHomRight_eq {m m' : M} {f g : m ⟶ m'} (h : ∀ v : V, v ⊴ₗ f = v ⊴ₗ g) :
    f = g := by
  have h := h (𝟙_ V)
  rw [MonoidalLeftAction.unit_actionHomRight, MonoidalLeftAction.unit_actionHomRight,
    cancel_epi] at h
  exact (cancel_mono (λₗ[V] m').inv).1 h

end Action

namespace ActionBalancing

/-- For the action of `W` along `Φ` the associators `(v ⊗ Φ w) ⊙ₗ m ≅ v ⊙ₗ (Φ w ⊙ₗ m)` of the action
of `V` are a balancing. -/
noncomputable def along [MonoidalLeftAction V M] :
    letI := actionAlong Φ M
    ActionBalancing Φ M :=
  letI := actionAlong Φ M
  { iso := fun v w m => αₗ v (Φ.obj w) m
    naturality := fun f g h => by
      refine (MonoidalLeftAction.actionAssocIso_hom_naturality f (Φ.map g) h).trans ?_
      rw [MonoidalLeftAction.actionHom_def (Φ.map g) h]
      rfl
    assoc_left := fun v v' w m => (MonoidalLeftAction.associator_actionHom v v' (Φ.obj w) m).symm
    assoc_right := fun v w w' m => by
      change (αₗ v (Φ.obj (w ⊗ w')) m).hom ≫
          v ⊴ₗ (δ Φ w w' ⊵ₗ m ≫ (αₗ (Φ.obj w) (Φ.obj w') m).hom) =
        _ ≫ (αₗ (v ⊗ Φ.obj w) (Φ.obj w') m).hom ≫ (αₗ v (Φ.obj w) (Φ.obj w' ⊙ₗ m)).hom
      rw [MonoidalLeftAction.comp_actionHomLeft, Category.assoc, associator_inv_comp_actionAssoc]
      simp
    unit := fun v m => by
      change (αₗ v (Φ.obj (𝟙_ W)) m).hom ≫ v ⊴ₗ (η Φ ⊵ₗ m ≫ (λₗ m).hom) = _
      simp }

variable {Φ M} [MonoidalLeftAction V M] [act : MonoidalLeftAction W M] (b : ActionBalancing Φ M)

/-- The isomorphism `Φ w ⊙ₗ m ≅ w ⊙ₗ m` that a balancing gives: the balancing at the unit object. -/
def unitIso (w : W) (m : M) : Φ.obj w ⊙ₗ m ≅ w ⊙ₗ m :=
  ((MonoidalLeftAction.curriedAction V M).mapIso (λ_ (Φ.obj w)).symm).app m ≪≫
    b.iso (𝟙_ V) w m ≪≫ λₗ (w ⊙ₗ m)

/-- The isomorphism `Φ w ⊙ₗ m ≅ w ⊙ₗ m` as a composite of morphisms. -/
theorem unitIso_hom (w : W) (m : M) : (b.unitIso w m).hom =
    (λ_ (Φ.obj w)).inv ⊵ₗ m ≫ (b.iso (𝟙_ V) w m).hom ≫ (λₗ (w ⊙ₗ m)).hom :=
  rfl

/-- A balancing is determined by its isomorphisms `Φ w ⊙ₗ m ≅ w ⊙ₗ m`. -/
theorem iso_hom (v : V) (w : W) (m : M) :
    (b.iso v w m).hom = (αₗ v (Φ.obj w) m).hom ≫ v ⊴ₗ (b.unitIso w m).hom := by
  have h₁ : ((ρ_ v).inv ▷ Φ.obj w) ⊵ₗ m ≫ (b.iso (v ⊗ 𝟙_ V) w m).hom =
      (b.iso v w m).hom ≫ (ρ_ v).inv ⊵ₗ (w ⊙ₗ m) := by
    simpa using b.naturality (ρ_ v).inv (𝟙 w) (𝟙 m)
  have h₂ : (αₗ v (Φ.obj w) m).hom ≫ v ⊴ₗ ((λ_ (Φ.obj w)).inv ⊵ₗ m) =
      ((ρ_ v).inv ▷ Φ.obj w) ⊵ₗ m ≫ (α_ v (𝟙_ V) (Φ.obj w)).hom ⊵ₗ m ≫
        (αₗ v (𝟙_ V ⊗ Φ.obj w) m).hom := by
    have h : (ρ_ v).inv ▷ Φ.obj w ≫ (α_ v (𝟙_ V) (Φ.obj w)).hom = v ◁ (λ_ (Φ.obj w)).inv := by
      simp
    rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, h,
      MonoidalLeftAction.whiskerLeft_actionHomLeft]
    simp
  rw [unitIso_hom, MonoidalLeftAction.actionHomRight_comp, MonoidalLeftAction.actionHomRight_comp,
    reassoc_of% h₂, ← reassoc_of% b.assoc_left v (𝟙_ V) w m,
    ← MonoidalLeftAction.rightUnitor_actionHom, reassoc_of% h₁,
    ← MonoidalLeftAction.comp_actionHomLeft]
  simp

/-- The isomorphism `Φ w ⊙ₗ m ≅ w ⊙ₗ m` is natural. -/
theorem unitIso_naturality {w w' : W} {m m' : M} (g : w ⟶ w') (h : m ⟶ m') :
    (Φ.map g ⊙ₗₘ h) ≫ (b.unitIso w' m').hom = (b.unitIso w m).hom ≫ (g ⊙ₗₘ h) := by
  refine eq_of_actionHomRight_eq (V := V) fun v => (cancel_epi (αₗ v (Φ.obj w) m).hom).1 ?_
  have e := b.naturality (𝟙 v) g h
  rw [iso_hom, iso_hom] at e
  simpa [MonoidalLeftAction.actionHom_def] using e

/-- The isomorphism `Φ w ⊙ₗ m ≅ w ⊙ₗ m` is compatible with the associators. -/
theorem unitIso_assoc (w w' : W) (m : M) :
    (b.unitIso (w ⊗ w') m).hom ≫ (αₗ w w' m).hom =
      δ Φ w w' ⊵ₗ m ≫ (αₗ (Φ.obj w) (Φ.obj w') m).hom ≫ Φ.obj w ⊴ₗ (b.unitIso w' m).hom ≫
        (b.unitIso w (w' ⊙ₗ m)).hom := by
  refine eq_of_actionHomRight_eq (V := V) fun v =>
    (cancel_epi (αₗ v (Φ.obj (w ⊗ w')) m).hom).1 ?_
  have e := b.assoc_right v w w' m
  rw [iso_hom, iso_hom, iso_hom] at e
  simpa [reassoc_of% associator_inv_comp_actionAssoc v (Φ.obj w) (Φ.obj w') m] using e

/-- The isomorphism `Φ w ⊙ₗ m ≅ w ⊙ₗ m` is compatible with the unitors. -/
theorem unitIso_unit (m : M) :
    (b.unitIso (𝟙_ W) m).hom ≫ (λₗ m).hom = η Φ ⊵ₗ m ≫ (λₗ m).hom := by
  refine eq_of_actionHomRight_eq (V := V) fun v => (cancel_epi (αₗ v (Φ.obj (𝟙_ W)) m).hom).1 ?_
  have e := b.unit v m
  rw [iso_hom] at e
  simpa using e

/-- The two actions of `W` are isomorphic: the identity functor of `M` is a functor of left module
categories from the action along `Φ` to the given action, by the isomorphisms
`Φ w ⊙ₗ m ≅ w ⊙ₗ m`. -/
@[instance_reducible]
noncomputable def leftLinear : @Functor.LeftLinear M M _ _ (𝟭 M) W _ _ (actionAlong Φ M) act := by
  have hl {w w' : W} (f : w ⟶ w') (m : M) :
      Φ.map f ⊵ₗ m ≫ (b.unitIso w' m).hom = (b.unitIso w m).hom ≫ f ⊵ₗ m := by
    simpa [MonoidalLeftAction.actionHom_def] using b.unitIso_naturality f (𝟙 m)
  have hr (w : W) {m m' : M} (g : m ⟶ m') :
      Φ.obj w ⊴ₗ g ≫ (b.unitIso w m').hom = (b.unitIso w m).hom ≫ w ⊴ₗ g := by
    simpa [MonoidalLeftAction.actionHom_def] using b.unitIso_naturality (𝟙 w) g
  refine @TensorCat.leftLinearOfLineator W _ _ M M _ _ (actionAlong Φ M) act (𝟭 M)
    (fun w m => b.unitIso w m) hl hr (fun w w' m => ?_) b.unitIso_unit
  refine (b.unitIso_assoc w w' m).trans ?_
  rw [hr]
  exact (Category.assoc _ _ _).symm

end ActionBalancing

end PrTensorLemmas
