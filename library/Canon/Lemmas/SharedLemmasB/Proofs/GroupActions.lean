import Canon.CategoryTheory.Monoidal.CategoricalGroup.Extension
import Canon.CategoryTheory.Monoidal.Fusion.Autoequivalence.Widening.CheckUnitIffEquivalence
import Canon.CategoryTheory.Monoidal.TensorCategory.GrCategory
import Canon.Lemmas.TensorCat.CategoryGroupAction
import Canon.Lemmas.TensorCat.GroupAction
import Canon.TensorCat.BraidedGroupAction

/-!
# Group actions are monoidal functors from the discrete category of the group

An action of a group `G` on a category is written in two ways: by functors `F g` with
isomorphisms `F g ∘ F h ≅ F (g h)`, and as a monoidal functor from the discrete category of `G`
to the autoequivalences. The two are the same, on a category, on a monoidal category and on a
braided one.

* `bijective_toCategoryGroupAction`: `CategoryAction` and `TensorCat.CategoryGroupAction`.
* `bijective_toGroupAction`: `MonoidalCategoryAction` and `TensorCat.GroupAction`.
* `bijective_toBraided`: `BraidedAction` and the actions with `TensorCat.GroupAction.IsBraided`.
* `existsUnique_categoryAction`: an action on a monoidal category is one on the category alone;
  `exists_toCategoryGroupAction_iff` says which actions on the category arise, and
  `not_exists_translate` gives one that does not.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat Functor.LaxMonoidal

namespace SharedLemmasB.GroupActions

section General

variable {G : Type w} [Group G] {X : Type u} [Category.{v} X] [MonoidalCategory X]

omit [Group G] [MonoidalCategory X] in
/-- A functor from the discrete category of a group sends every morphism to the identity between
equal values. -/
theorem map_eq_eqToHom (F : Discrete G ⥤ X) {a b : Discrete G} (f : a ⟶ b) :
    F.map f = eqToHom (congrArg F.obj (Discrete.ext (Discrete.eq_of_hom f))) := by
  obtain rfl : a = b := Discrete.ext (Discrete.eq_of_hom f)
  obtain rfl : f = 𝟙 a := Subsingleton.elim _ _
  exact F.map_id a

omit [Group G] [MonoidalCategory X] in
/-- Functors from the discrete category of a group are equal if they have the same values on
objects. -/
theorem functor_eq {F F' : Discrete G ⥤ X} (h : ∀ g : G, F.obj ⟨g⟩ = F'.obj ⟨g⟩) : F = F' :=
  CategoryTheory.Functor.ext (fun a => h a.as) fun a b f => by
    rw [map_eq_eqToHom, map_eq_eqToHom, eqToHom_trans, eqToHom_trans]

/-- A monoidal functor from the discrete category of a group, given by its values `f g`, the
isomorphisms `f g ⊗ f h ≅ f (g h)` and that of the units. -/
def coreMonoidal (f : G → X) (e : 𝟙_ X ≅ f 1) (m : ∀ g h, f g ⊗ f h ≅ f (g * h))
    (assoc : ∀ g h l, (m g h).hom ▷ f l ≫ (m (g * h) l).hom ≫
      eqToHom (congrArg f (mul_assoc g h l)) =
        (α_ _ _ _).hom ≫ f g ◁ (m h l).hom ≫ (m g (h * l)).hom)
    (left : ∀ g, (λ_ (f g)).hom = e.hom ▷ f g ≫ (m 1 g).hom ≫ eqToHom (congrArg f (one_mul g)))
    (right : ∀ g, (ρ_ (f g)).hom = f g ◁ e.hom ≫ (m g 1).hom ≫ eqToHom (congrArg f (mul_one g))) :
    (Discrete.functor f).CoreMonoidal where
  εIso := e
  μIso a b := m a.as b.as
  μIso_hom_natural_left {a b} h c := by
    obtain rfl : a = b := Discrete.ext (Discrete.eq_of_hom h)
    obtain rfl : h = 𝟙 a := Subsingleton.elim _ _
    simp
  μIso_hom_natural_right {a b} c h := by
    obtain rfl : a = b := Discrete.ext (Discrete.eq_of_hom h)
    obtain rfl : h = 𝟙 a := Subsingleton.elim _ _
    simp
  associativity a b c := by
    simpa [eqToHom_map] using assoc a.as b.as c.as
  left_unitality a := by
    simpa [eqToHom_map] using left a.as
  right_unitality a := by
    simpa [eqToHom_map] using right a.as

/-- The monoidal structure of a functor from the discrete category of a group is determined by its
isomorphisms `F g ⊗ F h ≅ F (g h)`, if tensoring with `F 1` is faithful. -/
theorem monoidal_eq {F : Discrete G ⥤ X} (m m' : F.Monoidal) (h : ∀ a b, m.μ a b = m'.μ a b)
    (hF : ∀ f f' : 𝟙_ X ⟶ F.obj (𝟙_ _), F.obj (𝟙_ _) ◁ f = F.obj (𝟙_ _) ◁ f' → f = f') :
    m = m' := by
  have hε : m.ε = m'.ε := hF _ _ (by
    have h1 := m.right_unitality (𝟙_ _)
    have h2 := m'.right_unitality (𝟙_ _)
    have : IsIso (m.μ (𝟙_ _) (𝟙_ _)) := ⟨m.δ _ _, m.μ_δ _ _, m.δ_μ _ _⟩
    rw [← h, h1] at h2
    exact (cancel_mono _).1 h2)
  refine Functor.Monoidal.ext hε (funext fun a => funext fun b => h a b) ?_
    (funext fun a => funext fun b => ?_)
  · have := m.η_ε
    rw [hε] at this
    rw [← Category.comp_id m.η, ← m'.ε_η, reassoc_of% this]
  · have := m.δ_μ a b
    rw [h] at this
    rw [← Category.comp_id (m.δ a b), ← m'.μ_δ, reassoc_of% this]

end General

section Categories

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C]

/-- The functor that an autoequivalence is. -/
abbrev autFunctor (A : Autoequivalences C) : C ⥤ C := MonoidalOpposite.unmop A.of.obj

/-- The isomorphism of functors that a morphism of autoequivalences is. -/
def autIso {A B : Autoequivalences C} (f : A ⟶ B) : autFunctor A ≅ autFunctor B where
  hom := f.iso.hom.hom.unmop
  inv := f.iso.inv.hom.unmop
  hom_inv_id := congrArg (fun t => t.hom.unmop) f.iso.hom_inv_id
  inv_hom_id := congrArg (fun t => t.hom.unmop) f.iso.inv_hom_id

/-- The isomorphism of functors of an equality of autoequivalences consists of identities. -/
theorem autIso_eqToHom {A B : Autoequivalences C} (h : A = B) (X : C) :
    (autIso (eqToHom h)).hom.app X = eqToHom (congrArg (fun D => (autFunctor D).obj X) h) := by
  subst h
  rfl

/-- **The action of a group on a category**, from a monoidal functor to its autoequivalences. -/
def toCategoryGroupAction (a : CategoryAction G C) : CategoryGroupAction G C where
  F g := autFunctor (a.functor.obj ⟨g⟩)
  isEquivalence g := (a.functor.obj ⟨g⟩).of.property
  γ g h := autIso (μ a.functor ⟨g⟩ ⟨h⟩)
  assoc g h l X := by
    have h1 := congrArg (fun f => (autIso f).hom.app X)
      (Functor.LaxMonoidal.associativity a.functor ⟨g⟩ ⟨h⟩ ⟨l⟩)
    rw [map_eq_eqToHom] at h1
    change (autIso (μ a.functor ⟨g⟩ ⟨h⟩)).hom.app _ ≫
      (autIso (μ a.functor ⟨g * h⟩ ⟨l⟩)).hom.app X ≫ (autIso (eqToHom _)).hom.app X =
        𝟙 _ ≫ (autFunctor _).map ((autIso (μ a.functor ⟨h⟩ ⟨l⟩)).hom.app X) ≫
          (autIso (μ a.functor ⟨g⟩ ⟨h * l⟩)).hom.app X at h1
    rw [autIso_eqToHom, Category.id_comp] at h1
    rw [← Category.assoc]
    exact (comp_eqToHom_iff _ _ _).1 ((Category.assoc _ _ _).trans h1)

/-- Morphisms of autoequivalences with the same components are equal. -/
theorem autHom_ext {A B : Autoequivalences C} {f f' : A ⟶ B}
    (h : ∀ X, (autIso f).hom.app X = (autIso f').hom.app X) : f = f' := by
  have h1 : (autIso f).hom = (autIso f').hom := NatTrans.ext (funext h)
  refine CoreHom.ext (Iso.ext (ObjectProperty.hom_ext _ ?_))
  exact congrArg (fun t => Quiver.Hom.mop t) h1

/-- The isomorphism of autoequivalences that an isomorphism of functors is. -/
def autMk {A B : Autoequivalences C} (e : autFunctor A ≅ autFunctor B) : A ≅ B :=
  Core.isoMk (ObjectProperty.isoMk _
    { hom := Quiver.Hom.mop e.hom
      inv := Quiver.Hom.mop e.inv
      hom_inv_id := congrArg Quiver.Hom.mop e.hom_inv_id
      inv_hom_id := congrArg Quiver.Hom.mop e.inv_hom_id })

/-- The autoequivalence by which an element of the group acts. -/
def autObj (T : CategoryGroupAction G C) (g : G) : Autoequivalences C :=
  ⟨⟨MonoidalOpposite.mop (T.F g), T.isEquivalence g⟩⟩

/-- For equal elements of the group the isomorphism between the autoequivalences consists of
identities. -/
theorem autObj_eqToHom (T : CategoryGroupAction G C) {g h : G} (e : g = h) (X : C) :
    (autIso (eqToHom (congrArg (autObj T) e))).hom.app X =
      eqToHom (congrArg (fun m => (T.F m).obj X) e) := by
  subst e
  rfl

/-- The isomorphisms of composition of an action are associative. -/
theorem assoc_eq (T : CategoryGroupAction G C) (g h l : G) (X : C) :
    (T.γ g h).hom.app ((T.F l).obj X) ≫ (T.γ (g * h) l).hom.app X ≫
      eqToHom (congrArg (fun m => (T.F m).obj X) (mul_assoc g h l)) =
        (T.F g).map ((T.γ h l).hom.app X) ≫ (T.γ g (h * l)).hom.app X := by
  rw [reassoc_of% T.assoc g h l X]
  simp

/-- The isomorphism of the unit, followed by that of the composition of `1` and `g`, is the
identity. -/
theorem left_eq (T : CategoryGroupAction G C) (g : G) (X : C) :
    T.unitIso.inv.app ((T.F g).obj X) ≫ (T.γ 1 g).hom.app X ≫
      eqToHom (congrArg (fun m => (T.F m).obj X) (one_mul g)) = 𝟙 _ := by
  rw [← T.unitIso_hom_app_F, Iso.inv_hom_id_app]

/-- The isomorphism of the unit, followed by that of the composition of `g` and `1`, is the
identity. -/
theorem right_eq (T : CategoryGroupAction G C) (g : G) (X : C) :
    (T.F g).map (T.unitIso.inv.app X) ≫ (T.γ g 1).hom.app X ≫
      eqToHom (congrArg (fun m => (T.F m).obj X) (mul_one g)) = 𝟙 _ := by
  rw [T.γ_app_one, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
    ← Functor.map_comp, Iso.inv_hom_id_app]
  exact (T.F g).map_id X

/-- The monoidal functor to the autoequivalences that belongs to an action of a group. -/
noncomputable def ofCategoryGroupAction (T : CategoryGroupAction G C) : CategoryAction G C where
  functor := Discrete.functor (autObj T)
  monoidal := (coreMonoidal (autObj T)
    (autMk (A := 𝟙_ _) (B := autObj T 1) T.unitIso.symm)
    (fun g h => autMk (A := autObj T g ⊗ autObj T h) (B := autObj T (g * h)) (T.γ g h))
    (fun g h l => autHom_ext fun X => (congrArg (fun t => (T.γ g h).hom.app ((T.F l).obj X) ≫
      (T.γ (g * h) l).hom.app X ≫ t) (autObj_eqToHom T (mul_assoc g h l) X)).trans
        ((assoc_eq T g h l X).trans (Category.id_comp _).symm))
    (fun g => autHom_ext fun X => (left_eq T g X).symm.trans
      (congrArg (fun t => T.unitIso.inv.app ((T.F g).obj X) ≫ (T.γ 1 g).hom.app X ≫ t)
        (autObj_eqToHom T (one_mul g) X).symm))
    fun g => autHom_ext fun X => (right_eq T g X).symm.trans
      (congrArg (fun t => (T.F g).map (T.unitIso.inv.app X) ≫ (T.γ g 1).hom.app X ≫ t)
        (autObj_eqToHom T (mul_one g) X).symm)).toMonoidal

/-- **Actions of a group on a category are the monoidal functors to its autoequivalences.** -/
theorem bijective_toCategoryGroupAction :
    Function.Bijective (toCategoryGroupAction (G := G) (C := C)) := by
  refine ⟨fun a b h => ?_, fun T => ⟨ofCategoryGroupAction T, rfl⟩⟩
  obtain @⟨F, m⟩ := a
  obtain @⟨F', m'⟩ := b
  obtain rfl : F = F' := functor_eq fun g => congrArg (autObj · g) h
  congr 1
  refine monoidal_eq m m' (fun a b => autHom_ext fun X => ?_) fun f f' hf => autHom_ext fun X => ?_
  · exact congr(($(eq_of_heq (CategoryGroupAction.mk.inj h).2) a.as b.as).hom.app X)
  · have : (autFunctor (F.obj (𝟙_ _))).IsEquivalence := (F.obj (𝟙_ _)).of.property
    exact (autFunctor (F.obj (𝟙_ _))).map_injective (congrArg (fun t => (autIso t).hom.app X) hf)

end Categories

section Monoidal

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]

open MonoidalAutGroupoid

/-- The isomorphism of functors of an equality of monoidal autoequivalences consists of
identities. -/
theorem natIso_eqToHom {A B : MonoidalAutGroupoid C} (h : A = B) (X : C) :
    (natIso (eqToHom h)).hom.app X = eqToHom (congrArg (fun D => D.of.obj.obj X) h) := by
  subst h
  rfl

/-- Morphisms of monoidal autoequivalences with the same components are equal. -/
theorem natIso_ext {A B : MonoidalAutGroupoid C} {f f' : A ⟶ B}
    (h : ∀ X, (natIso f).hom.app X = (natIso f').hom.app X) : f = f' :=
  CoreHom.ext (Iso.ext (ObjectProperty.hom_ext _ (LaxMonoidalFunctor.hom_ext
    (NatTrans.ext (funext h)))))

/-- The structure isomorphisms of a monoidal autoequivalence. -/
theorem isStrong (A : MonoidalAutGroupoid C) : LaxMonoidalFunctor.isStrong C A.of.obj :=
  A.of.property.1

instance (A : MonoidalAutGroupoid C) : IsIso (ε A.of.obj.toFunctor) := (isStrong A).1

instance (A : MonoidalAutGroupoid C) (X Y : C) : IsIso (μ A.of.obj.toFunctor X Y) :=
  (isStrong A).2 X Y

instance (A : MonoidalAutGroupoid C) : A.of.obj.toFunctor.IsEquivalence :=
  ((AutoequivalenceUnitIff.isTensorAutoequivalence_iff _).1 A.of.property).2

/-- **The action of a group on a monoidal category**, from a monoidal functor to its monoidal
autoequivalences. -/
noncomputable def toGroupAction (a : MonoidalCategoryAction G C) : GroupAction G C where
  F g := (a.act g).toFunctor
  monoidal g := Functor.Monoidal.ofLaxMonoidal _
  isEquivalence g := inferInstance
  γ g h := natIso (μ a.functor ⟨g⟩ ⟨h⟩)
  γ_monoidal g h := (μ a.functor ⟨g⟩ ⟨h⟩).iso.hom.hom.isMonoidal
  assoc g h l X := by
    have h1 := congrArg (fun f => (natIso f).hom.app X)
      (Functor.LaxMonoidal.associativity a.functor ⟨g⟩ ⟨h⟩ ⟨l⟩)
    rw [map_eq_eqToHom] at h1
    change (natIso (μ a.functor ⟨g⟩ ⟨h⟩)).hom.app _ ≫
      (natIso (μ a.functor ⟨g * h⟩ ⟨l⟩)).hom.app X ≫ (natIso (eqToHom _)).hom.app X =
        𝟙 _ ≫ (a.act g).map ((natIso (μ a.functor ⟨h⟩ ⟨l⟩)).hom.app X) ≫
          (natIso (μ a.functor ⟨g⟩ ⟨h * l⟩)).hom.app X at h1
    rw [natIso_eqToHom, Category.id_comp] at h1
    rw [← Category.assoc]
    exact (comp_eqToHom_iff _ _ _).1 ((Category.assoc _ _ _).trans h1)

/-- The isomorphism of monoidal autoequivalences that a monoidal isomorphism of functors is. -/
def natMk {A B : MonoidalAutGroupoid C} (e : A.of.obj.toFunctor ≅ B.of.obj.toFunctor)
    [NatTrans.IsMonoidal e.hom] : A ≅ B :=
  Core.isoMk (ObjectProperty.isoMk _ (LaxMonoidalFunctor.isoMk e))

/-- The monoidal autoequivalence by which an element of the group acts. -/
def natObj (T : GroupAction G C) (g : G) : MonoidalAutGroupoid C :=
  ⟨⟨LaxMonoidalFunctor.of (T.F g), (AutoequivalenceUnitIff.isTensorAutoequivalence_iff _).2
    ⟨⟨inferInstanceAs (IsIso (ε (T.F g))), fun X Y => inferInstanceAs (IsIso (μ (T.F g) X Y))⟩,
      T.isEquivalence g⟩⟩⟩

/-- For equal elements of the group the isomorphism between the monoidal autoequivalences consists
of identities. -/
theorem natObj_eqToHom (T : GroupAction G C) {g h : G} (e : g = h) (X : C) :
    (natIso (eqToHom (congrArg (natObj T) e))).hom.app X =
      eqToHom (congrArg (fun m => (T.F m).obj X) e) := by
  subst e
  rfl

/-- The monoidal functor to the monoidal autoequivalences that belongs to an action. -/
noncomputable def ofGroupAction (T : GroupAction G C) : MonoidalCategoryAction G C where
  functor := Discrete.functor (natObj T)
  monoidal :=
    have h1 : NatTrans.IsMonoidal T.unitIso.symm.hom :=
      inferInstanceAs (NatTrans.IsMonoidal T.unitIso.inv)
    (coreMonoidal (natObj T)
    (@natMk _ _ _ (𝟙_ _) (natObj T 1) T.unitIso.symm h1)
    (fun g h => @natMk _ _ _ (natObj T g ⊗ natObj T h) (natObj T (g * h)) (T.γ g h)
      (T.γ_monoidal g h))
    (fun g h l => natIso_ext fun X => (congrArg (fun t => (T.γ g h).hom.app ((T.F l).obj X) ≫
      (T.γ (g * h) l).hom.app X ≫ t) (natObj_eqToHom T (mul_assoc g h l) X)).trans
        ((assoc_eq T.toCategoryGroupAction g h l X).trans (Category.id_comp _).symm))
    (fun g => natIso_ext fun X => (left_eq T.toCategoryGroupAction g X).symm.trans
      (congrArg (fun t => T.unitIso.inv.app ((T.F g).obj X) ≫ (T.γ 1 g).hom.app X ≫ t)
        (natObj_eqToHom T (one_mul g) X).symm))
    fun g => natIso_ext fun X => (right_eq T.toCategoryGroupAction g X).symm.trans
      (congrArg (fun t => (T.F g).map (T.unitIso.inv.app X) ≫ (T.γ g 1).hom.app X ≫ t)
        (natObj_eqToHom T (mul_one g) X).symm)).toMonoidal

/-- A monoidal structure is determined by its lax part. -/
theorem ofLaxMonoidal_eq (F : C ⥤ C) [m : F.Monoidal] : Functor.Monoidal.ofLaxMonoidal F = m :=
  Functor.Monoidal.ext rfl rfl (IsIso.inv_eq_of_hom_inv_id m.ε_η)
    (funext fun X => funext fun Y => IsIso.inv_eq_of_hom_inv_id (m.μ_δ X Y))

/-- **Actions of a group on a monoidal category are the monoidal functors to its monoidal
autoequivalences.** -/
theorem bijective_toGroupAction : Function.Bijective (toGroupAction (G := G) (C := C)) := by
  refine ⟨fun a b h => ?_, fun T => ⟨ofGroupAction T, ?_⟩⟩
  · obtain @⟨F, m⟩ := a
    obtain @⟨F', m'⟩ := b
    obtain rfl : F = F' := functor_eq fun g => congrArg (natObj · g) h
    congr 1
    refine monoidal_eq m m' (fun a b => natIso_ext fun X => ?_)
      fun f f' hf => natIso_ext fun X => ?_
    · exact congr(($(eq_of_heq (GroupAction.mk.inj h).2.2) a.as b.as).hom.app X)
    · exact (F.obj (𝟙_ _)).of.obj.map_injective (congrArg (fun t => (natIso t).hom.app X) hf)
  · obtain ⟨F, m, hF, γ, hγ, hT⟩ := T
    have : (fun g => Functor.Monoidal.ofLaxMonoidal (F g)) = m := funext fun g => ofLaxMonoidal_eq _
    exact (GroupAction.mk.injEq ..).mpr ⟨rfl, heq_of_eq this, HEq.rfl⟩

/-- An action on a monoidal category is exactly one action on the category alone. -/
theorem existsUnique_categoryAction (T : GroupAction G C) :
    ∃! a : CategoryAction G C, toCategoryGroupAction a = T.toCategoryGroupAction :=
  bijective_toCategoryGroupAction.existsUnique _

/-- An action on the category comes from an action on the monoidal category when its functors
have monoidal structures that the isomorphisms of composition preserve. -/
theorem exists_toCategoryGroupAction_iff (a : CategoryAction G C) :
    (∃ T : GroupAction G C, T.toCategoryGroupAction = toCategoryGroupAction a) ↔
      ∃ _ : ∀ g, ((toCategoryGroupAction a).F g).Monoidal,
        ∀ g h, NatTrans.IsMonoidal ((toCategoryGroupAction a).γ g h).hom :=
  ⟨fun ⟨T, h⟩ => h ▸ ⟨T.monoidal, T.γ_monoidal⟩, fun ⟨m, h⟩ =>
    ⟨{ toCategoryGroupAction a with monoidal := m, γ_monoidal := h }, rfl⟩⟩

/-- A group acts on its discrete category by translations. -/
def translate (G : Type w) [Group G] : CategoryGroupAction G (Discrete G) where
  F g := Discrete.functor fun x => ⟨g * x⟩
  isEquivalence g := (CategoryTheory.Equivalence.mk
    (Discrete.functor fun x => ⟨g * x⟩) (Discrete.functor fun x => ⟨g⁻¹ * x⟩)
    (Discrete.natIso fun x => eqToIso (Discrete.ext (inv_mul_cancel_left g x.as).symm))
    (Discrete.natIso fun x => eqToIso (Discrete.ext
      (mul_inv_cancel_left g x.as)))).isEquivalence_functor
  γ g h := Discrete.natIso fun x => eqToIso (Discrete.ext (mul_assoc g h x.as).symm)
  assoc _ _ _ _ := Subsingleton.elim _ _

/-- Translations are not monoidal: an action on the category alone. -/
theorem not_exists_translate (G : Type w) [Group G] [Nontrivial G] :
    ¬ ∃ T : GroupAction G (Discrete G), T.toCategoryGroupAction = translate G := by
  rintro ⟨T, h⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have h1 : (T.F g).obj (𝟙_ _) = ⟨g * 1⟩ := congrArg (fun S => (S.F g).obj (𝟙_ _)) h
  exact hg ((mul_one g).symm.trans
    ((congrArg Discrete.as h1).symm.trans (Discrete.eq_of_hom (ε (T.F g))).symm))

end Monoidal

section Braided

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C]

/-- The condition on a braided action, in the two forms. -/
theorem isBraided_toGroupAction_iff (a : MonoidalCategoryAction G C) :
    (toGroupAction a).IsBraided ↔ ∀ (g : G) (X Y : C),
      μ (a.act g).toFunctor X Y ≫ (a.act g).map (β_ X Y).hom =
        (β_ _ _).hom ≫ μ (a.act g).toFunctor Y X :=
  forall_congr' fun g => forall₂_congr fun X Y =>
    (Iso.eq_inv_comp (Functor.Monoidal.μIso ((toGroupAction a).F g) X Y))

/-- The action on the monoidal category that a braided action is. -/
noncomputable def toBraided (a : BraidedAction G C) : {T : GroupAction G C // T.IsBraided} :=
  ⟨toGroupAction a.toMonoidalCategoryAction, (isBraided_toGroupAction_iff _).2 a.braided⟩

/-- **Braided actions are the actions by braided functors.** -/
theorem bijective_toBraided : Function.Bijective (toBraided (G := G) (C := C)) := by
  refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ h => ?_, fun ⟨T, hT⟩ => ?_⟩
  · obtain rfl : a = b := bijective_toGroupAction.1 (congrArg Subtype.val h)
    rfl
  · obtain ⟨a, rfl⟩ := bijective_toGroupAction.2 T
    exact ⟨⟨a, (isBraided_toGroupAction_iff a).1 hT⟩, rfl⟩

end Braided

end SharedLemmasB.GroupActions
