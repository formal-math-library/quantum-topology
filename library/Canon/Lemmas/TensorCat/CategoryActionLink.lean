/-
Monoidal functors to autoequivalences give group actions on categories.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Equivariantization
import Canon.Lemmas.TensorCat.CategoryGroupAction
import Canon.TensorCat.CategoryGroupAction

/-!
# Actions as monoidal functors to autoequivalences

`CategoryTheory.CategoryAction G C` is a monoidal functor from the discrete monoidal category
of `G` to the monoidal groupoid of autoequivalences of `C`. Its functors `T.act g` and its
isomorphisms `T.mulIso g h` satisfy the associativity law of `TensorCat.CategoryGroupAction`,
so that they form such an action, `TensorCat.CategoryGroupAction.ofCategoryAction T`.
Conversely the functors, the composition isomorphisms and the unit isomorphism of an action `S`
form such a monoidal functor, `S.toCategoryAction`, and it gives `S` back.
-/

universe w v u

namespace CategoryTheory.CategoryAction

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C]

/-- The functor of an action sends the morphism of the discrete category given by an equality
of group elements to the natural transformation with components `eqToHom`. -/
theorem map_eqToHom_app (T : CategoryAction G C) {a b : G} (p : a = b) (X : C) :
    (MonoidalOpposite.unmop
      (T.functor.map (eqToHom (congrArg Discrete.mk p))).iso.hom.hom).app X =
      eqToHom (congrArg (fun m => (T.act m).obj X) p) := by
  subst p
  simp
  rfl

/-- The isomorphisms `mulIso` of an action are associative. -/
theorem mulIso_assoc (T : CategoryAction G C) (g h k : G) (X : C) :
    (T.mulIso g h).hom.app ((T.act k).obj X) ≫ (T.mulIso (g * h) k).hom.app X =
      (T.act g).map ((T.mulIso h k).hom.app X) ≫ (T.mulIso g (h * k)).hom.app X ≫
        eqToHom (congrArg (fun m => (T.act m).obj X) (mul_assoc g h k).symm) := by
  have h1 := Functor.LaxMonoidal.associativity T.functor ⟨g⟩ ⟨h⟩ ⟨k⟩
  have h2 := congrArg (fun f => f.iso.hom) h1
  have h3 := congrArg (fun f => (MonoidalOpposite.unmop f.hom).app X) h2
  have h4 : (T.mulIso g h).hom.app ((T.act k).obj X) ≫ (T.mulIso (g * h) k).hom.app X ≫
      (MonoidalOpposite.unmop (T.functor.map (eqToHom (congrArg Discrete.mk
        (mul_assoc g h k)))).iso.hom.hom).app X =
      𝟙 _ ≫ (T.act g).map ((T.mulIso h k).hom.app X) ≫ (T.mulIso g (h * k)).hom.app X := h3
  rw [map_eqToHom_app T (mul_assoc g h k) X, Category.id_comp] at h4
  rw [← Category.assoc ((T.act g).map _), ← h4]
  simp

end CategoryTheory.CategoryAction

namespace TensorCat.CategoryGroupAction

open CategoryTheory MonoidalCategory

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C]

/-- The action given by a monoidal functor from the discrete monoidal category of `G` to the
autoequivalences of `C`: the element `g` acts by the functor `T.act g`, and the composition
isomorphisms are the isomorphisms `T.mulIso g h` of the monoidal structure. -/
def ofCategoryAction (T : CategoryAction G C) : CategoryGroupAction G C where
  F g := T.act g
  isEquivalence g := (T.functor.obj ⟨g⟩).of.property
  γ g h := T.mulIso g h
  assoc g h k X := T.mulIso_assoc g h k X

variable (S : CategoryGroupAction G C)

/-- The autoequivalence by which `g` acts. -/
def autoequivalence (g : G) : Autoequivalences C :=
  ⟨⟨MonoidalOpposite.mop (S.F g), S.isEquivalence g⟩⟩

/-- An isomorphism of autoequivalences from a natural isomorphism of the functors. -/
def autoequivalenceIsoMk {F F' : Autoequivalences C}
    (e : MonoidalOpposite.unmop F.of.obj ≅ MonoidalOpposite.unmop F'.of.obj) : F ≅ F' :=
  Core.isoMk (ObjectProperty.isoMk _ ((mopFunctor _).mapIso e))

/-- Two morphisms of autoequivalences with the same components are equal. -/
theorem autoequivalence_hom_ext {F F' : Autoequivalences C} {f f' : F ⟶ F'}
    (h : ∀ X : C, (MonoidalOpposite.unmop f.iso.hom.hom).app X =
      (MonoidalOpposite.unmop f'.iso.hom.hom).app X) : f = f' :=
  Core.hom_ext (ObjectProperty.hom_ext _ (MonoidalOpposite.hom_ext (NatTrans.ext (funext h))))

/-- The functor `g ↦ S.autoequivalence g` sends the morphism of the discrete category given by
an equality of group elements to the natural transformation with components `eqToHom`. -/
theorem autoequivalence_map_eqToHom_app {a b : G} (p : a = b) (X : C) :
    (MonoidalOpposite.unmop ((Discrete.functor S.autoequivalence).map
      (eqToHom (congrArg Discrete.mk p))).iso.hom.hom).app X =
      eqToHom (congrArg (fun m => (S.F m).obj X) p) := by
  subst p
  simp
  rfl

/-- The monoidal structure of the functor `g ↦ S.autoequivalence g`: the tensorator at `g, h`
is `S.γ g h` and the unit isomorphism is the inverse of `S.unitIso`; its laws are the
associativity law and the two unit laws of the action. -/
noncomputable def coreMonoidal : (Discrete.functor S.autoequivalence).CoreMonoidal where
  εIso := autoequivalenceIsoMk S.unitIso.symm
  μIso g h := autoequivalenceIsoMk (S.γ g.as h.as)
  μIso_hom_natural_left := by
    rintro ⟨g⟩ ⟨h⟩ ⟨⟨p⟩⟩ ⟨k⟩
    cases p
    rw [Discrete.functor_map_id, Discrete.functor_map_id, id_whiskerRight, Category.id_comp,
      Category.comp_id]
  μIso_hom_natural_right := by
    rintro ⟨g⟩ ⟨h⟩ ⟨k⟩ ⟨⟨p⟩⟩
    cases p
    rw [Discrete.functor_map_id, Discrete.functor_map_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, Category.comp_id]
  associativity := by
    rintro ⟨g⟩ ⟨h⟩ ⟨k⟩
    apply autoequivalence_hom_ext
    intro X
    have key : (S.γ g h).hom.app ((S.F k).obj X) ≫ (S.γ (g * h) k).hom.app X ≫
        eqToHom (congrArg (fun m => (S.F m).obj X) (mul_assoc g h k)) =
        𝟙 _ ≫ (S.F g).map ((S.γ h k).hom.app X) ≫ (S.γ g (h * k)).hom.app X := by
      rw [Category.id_comp, ← Category.assoc, S.assoc]
      simp
    exact (congrArg (fun t => (S.γ g h).hom.app ((S.F k).obj X) ≫ (S.γ (g * h) k).hom.app X ≫ t)
      (autoequivalence_map_eqToHom_app S (mul_assoc g h k) X)).trans key
  left_unitality := by
    rintro ⟨g⟩
    apply autoequivalence_hom_ext
    intro X
    have key : 𝟙 ((S.F g).obj X) = S.unitIso.inv.app ((S.F g).obj X) ≫ (S.γ 1 g).hom.app X ≫
        eqToHom (congrArg (fun m => (S.F m).obj X) (one_mul g)) := by
      rw [← S.unitIso_hom_app_F, Iso.inv_hom_id_app]
      rfl
    exact key.trans (congrArg (fun t => S.unitIso.inv.app ((S.F g).obj X) ≫
      (S.γ 1 g).hom.app X ≫ t) (autoequivalence_map_eqToHom_app S (one_mul g) X)).symm
  right_unitality := by
    rintro ⟨g⟩
    apply autoequivalence_hom_ext
    intro X
    have key : 𝟙 ((S.F g).obj X) = (S.F g).map (S.unitIso.inv.app X) ≫ (S.γ g 1).hom.app X ≫
        eqToHom (congrArg (fun m => (S.F m).obj X) (mul_one g)) := by
      rw [S.γ_app_one, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
        ← Functor.map_comp, Iso.inv_hom_id_app]
      exact ((S.F g).map_id _).symm
    exact key.trans (congrArg (fun t => (S.F g).map (S.unitIso.inv.app X) ≫
      (S.γ g 1).hom.app X ≫ t) (autoequivalence_map_eqToHom_app S (mul_one g) X)).symm

/-- The monoidal functor from the discrete monoidal category of `G` to the monoidal groupoid of
autoequivalences of `C` given by an action: its unit isomorphism is the inverse of the unit
isomorphism of the action. -/
noncomputable def toCategoryAction : CategoryAction G C where
  functor := Discrete.functor S.autoequivalence
  monoidal := S.coreMonoidal.toMonoidal

/-- The monoidal functor of an action gives the action back. -/
theorem ofCategoryAction_toCategoryAction : ofCategoryAction S.toCategoryAction = S :=
  rfl

end TensorCat.CategoryGroupAction
