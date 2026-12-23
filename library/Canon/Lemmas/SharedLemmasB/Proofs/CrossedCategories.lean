import Canon.CategoryTheory.Monoidal.Fusion.CrossedBraided.Equivalence
import Canon.Lemmas.SharedLemmasB.Proofs.GroupActions
import Canon.Lemmas.TensorCat.GroupGradingBridge
import Canon.Lemmas.TensorCat.PointedSkelDiscrete
import Canon.TensorCat.GCrossed

/-!
# Braided crossed categories in two forms

A braided `G`-crossed category is written in two ways: over an action by functors `F g` with
isomorphisms `F g ∘ F h ≅ F (g h)` (`TensorCat.BraidedGCrossed`), and over a monoidal functor from
the discrete category of `G` (`CategoryTheory.MonoidalCategory.BraidedGCrossedCategory`). On a
`k`-linear monoidal category with finite direct sums the two are the same: the same homogeneous
objects, the same functors with their tensor structures, and the same crossed braiding.

* `exists_toGroupAction_eq_iff`, `toGroupAction_injective`: a monoidal functor to the linear
  monoidal endofunctors is an action by linear functors.
* `bijective_toBraidedGCrossed`: the two forms of a braided crossed category.
-/

noncomputable section

namespace SharedLemmasB.CrossedCategories

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal TensorCat
  GroupActions

universe w w' v u

section Components

variable {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The isomorphism of functors under an isomorphism of lax monoidal endofunctors. -/
def laxIso {F F' : LaxMonoidalFunctor C C} (i : F ≅ F') : F.toFunctor ≅ F'.toFunctor where
  hom := i.hom.hom
  inv := i.inv.hom
  hom_inv_id := congrArg LaxMonoidalFunctor.Hom.hom i.hom_inv_id
  inv_hom_id := congrArg LaxMonoidalFunctor.Hom.hom i.inv_hom_id

/-- The components of the transformation between two equal endofunctors. -/
theorem eqToHom_app {F F' : LaxMonoidalFunctor C C} (h : F = F') (X : C) :
    (eqToHom h).hom.app X = eqToHom (congrArg (fun H => H.obj X) h) := by
  subst h
  rfl

/-- Monoidal transformations with the same components are equal. -/
theorem laxHom_ext {F F' : LaxMonoidalFunctor C C} {f f' : F ⟶ F'}
    (h : ∀ X, f.hom.app X = f'.hom.app X) : f = f' :=
  LaxMonoidalFunctor.hom_ext (NatTrans.ext (funext h))

/-- The components of the transformation between the functors of two equal elements. -/
theorem of_eqToHom (T : GroupAction G C) {g h : G} (e : g = h) (X : C) :
    (eqToHom (congrArg (fun m => LaxMonoidalFunctor.of (T.F m)) e)).hom.app X =
      eqToHom (congrArg (fun m => (T.F m).obj X) e) := by
  subst e
  rfl

omit [Group G] in
/-- A functor on a discrete category sends a morphism to the transformation between two equal
endofunctors. -/
theorem map_app (A : Discrete G ⥤ LaxMonoidalFunctor C C) {a b : Discrete G} (f : a ⟶ b)
    (X : C) : (A.map f).hom.app X =
      eqToHom (congrArg (fun m => (A.obj m).obj X) (Discrete.ext (Discrete.eq_of_hom f))) := by
  rw [map_eq_eqToHom, eqToHom_app]

end Components

section Action

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C]

/-- The action by functors and composition isomorphisms of a monoidal functor to the linear
monoidal endofunctors. -/
def toGroupAction (T : TensorAction k G C) : GroupAction G C where
  F g := (T.action.obj ⟨g⟩).toFunctor
  monoidal g := Functor.Monoidal.ofLaxMonoidal _
  isEquivalence g := T.isEquivalence_action g
  γ g h := laxIso (Functor.Monoidal.μIso T.action ⟨g⟩ ⟨h⟩)
  γ_monoidal g h := (μ T.action ⟨g⟩ ⟨h⟩).isMonoidal
  assoc g h l X := by
    have h1 := congrArg (fun f => f.hom.app X)
      (Functor.LaxMonoidal.associativity T.action ⟨g⟩ ⟨h⟩ ⟨l⟩)
    simp only [LaxMonoidalFunctor.comp_hom, NatTrans.comp_app,
      LaxMonoidalFunctor.endWhiskerRight_hom_app, LaxMonoidalFunctor.endWhiskerLeft_hom_app,
      LaxMonoidalFunctor.endAssociator_hom_hom_app, Category.id_comp, map_app] at h1
    rw [← Category.assoc] at h1 ⊢
    exact (comp_eqToHom_iff _ _ _).1 h1

/-- The monoidal functor to the linear monoidal endofunctors that belongs to an action by linear
functors. -/
def ofGroupAction (T : GroupAction G C)
    (hT : ∀ g, LaxMonoidalFunctor.isLinear k C (LaxMonoidalFunctor.of (T.F g))) :
    TensorAction k G C where
  action := Discrete.functor fun g => LaxMonoidalFunctor.of (T.F g)
  actionMonoidal :=
    have h1 : NatTrans.IsMonoidal T.unitIso.symm.hom :=
      inferInstanceAs (NatTrans.IsMonoidal T.unitIso.inv)
    (coreMonoidal (fun g => LaxMonoidalFunctor.of (T.F g))
    (@LaxMonoidalFunctor.isoMk _ _ _ _ _ _ (𝟙_ _) (LaxMonoidalFunctor.of (T.F 1))
      T.unitIso.symm h1)
    (fun g h => @LaxMonoidalFunctor.isoMk _ _ _ _ _ _
      (LaxMonoidalFunctor.of (T.F g) ⊗ LaxMonoidalFunctor.of (T.F h))
      (LaxMonoidalFunctor.of (T.F (g * h))) (T.γ g h) (T.γ_monoidal g h))
    (fun g h l => laxHom_ext fun X => (congrArg (fun t => (T.γ g h).hom.app ((T.F l).obj X) ≫
      (T.γ (g * h) l).hom.app X ≫ t) (of_eqToHom T (mul_assoc g h l) X)).trans
        ((assoc_eq T.toCategoryGroupAction g h l X).trans (Category.id_comp _).symm))
    (fun g => laxHom_ext fun X => (left_eq T.toCategoryGroupAction g X).symm.trans
      (congrArg (fun t => T.unitIso.inv.app ((T.F g).obj X) ≫ (T.γ 1 g).hom.app X ≫ t)
        (of_eqToHom T (one_mul g) X).symm))
    fun g => laxHom_ext fun X => (right_eq T.toCategoryGroupAction g X).symm.trans
      (congrArg (fun t => (T.F g).map (T.unitIso.inv.app X) ≫ (T.γ g 1).hom.app X ≫ t)
        (of_eqToHom T (mul_one g) X).symm)).toMonoidal
  isStrong g := ⟨inferInstanceAs (IsIso (ε (T.F g))),
    fun X Y => inferInstanceAs (IsIso (μ (T.F g) X Y))⟩
  isLinear := hT

/-- The action of the monoidal functor that belongs to an action is the action itself. -/
theorem toGroupAction_ofGroupAction (T : GroupAction G C)
    (hT : ∀ g, LaxMonoidalFunctor.isLinear k C (LaxMonoidalFunctor.of (T.F g))) :
    toGroupAction (ofGroupAction T hT) = T := by
  obtain ⟨F, m, hF, γ, hγ, h⟩ := T
  have : (fun g => Functor.Monoidal.ofLaxMonoidal (F g)) = m := funext fun g => ofLaxMonoidal_eq _
  exact (GroupAction.mk.injEq ..).mpr ⟨rfl, heq_of_eq this, HEq.rfl⟩

/-- The actions that are monoidal functors to the linear monoidal endofunctors are those by linear
functors. -/
theorem exists_toGroupAction_eq_iff (T : GroupAction G C) :
    (∃ a : TensorAction k G C, toGroupAction a = T) ↔
      ∀ g, LaxMonoidalFunctor.isLinear k C (LaxMonoidalFunctor.of (T.F g)) :=
  ⟨fun ⟨a, h⟩ => h ▸ a.isLinear, fun hT => ⟨_, toGroupAction_ofGroupAction T hT⟩⟩

/-- A monoidal functor to the linear monoidal endofunctors is determined by its action. -/
theorem toGroupAction_injective :
    Function.Injective (toGroupAction (k := k) (G := G) (C := C)) := by
  rintro @⟨F, m, h₁, h₂⟩ @⟨F', m', h₁', h₂'⟩ h
  obtain rfl : F = F' := functor_eq fun g => congrArg (fun T : GroupAction G C =>
    ({ toFunctor := T.F g, laxMonoidal := (T.monoidal g).toLaxMonoidal } :
      LaxMonoidalFunctor C C)) h
  congr 1
  refine monoidal_eq m m' (fun a b => laxHom_ext fun X => ?_) fun f f' hf => laxHom_ext fun X => ?_
  · exact congr(($(eq_of_heq (GroupAction.mk.inj h).2.2) a.as b.as).hom.app X)
  · have : (F.obj (𝟙_ _)).toFunctor.IsEquivalence :=
      TensorAction.isEquivalence_action ⟨F, h₁, h₂⟩ 1
    exact (F.obj (𝟙_ _)).toFunctor.map_injective (congrArg (fun t => t.hom.app X) hf)

end Action

section Laws

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The law for a product in the second argument, in its two forms. -/
theorem hexagon_right_iff (F : C ⥤ C) [F.Monoidal] {X Y Z : C} (c : X ⊗ Y ⊗ Z ⟶ F.obj (Y ⊗ Z) ⊗ X)
    (a : X ⊗ Y ⟶ F.obj Y ⊗ X) (b : X ⊗ Z ⟶ F.obj Z ⊗ X) :
    (c = (α_ X Y Z).inv ≫ a ▷ Z ≫ (α_ _ X Z).hom ≫ F.obj Y ◁ b ≫ (α_ _ _ X).inv ≫ μ F Y Z ▷ X) ↔
      (α_ X Y Z).hom ≫ c ≫ δ F Y Z ▷ X ≫ (α_ (F.obj Y) (F.obj Z) X).hom =
        a ▷ Z ≫ (α_ (F.obj Y) X Z).hom ≫ F.obj Y ◁ b := by
  constructor
  · rintro rfl
    simp
  · intro h
    rw [← cancel_epi (α_ X Y Z).hom, ← cancel_mono (δ F Y Z ▷ X),
      ← cancel_mono (α_ (F.obj Y) (F.obj Z) X).hom]
    simp only [Category.assoc]
    rw [h]
    simp

/-- The law for a product in the first argument, in its two forms. -/
theorem hexagon_left_iff {X Y Z A B D : C} (e : A ≅ B) (c : (X ⊗ Y) ⊗ Z ⟶ B ⊗ X ⊗ Y)
    (a : Y ⊗ Z ⟶ D ⊗ Y) (b : X ⊗ D ⟶ A ⊗ X) :
    (c = (α_ X Y Z).hom ≫ X ◁ a ≫ (α_ X D Y).inv ≫ b ▷ Y ≫ (α_ A X Y).hom ≫ e.hom ▷ (X ⊗ Y)) ↔
      (α_ X Y Z).inv ≫ c ≫ e.inv ▷ (X ⊗ Y) ≫ (α_ A X Y).inv = X ◁ a ≫ (α_ X D Y).inv ≫ b ▷ Y := by
  constructor
  · rintro rfl
    simp
  · intro h
    rw [← cancel_epi (α_ X Y Z).inv, ← cancel_mono (e.inv ▷ (X ⊗ Y)),
      ← cancel_mono (α_ A X Y).inv]
    simp only [Category.assoc]
    rw [h]
    simp

/-- The compatibility with the action, in its two forms. -/
theorem braiding_act_iff (F : C ⥤ C) [F.Monoidal] {X Y P Q R : C} (p : F.obj P ≅ Q) (r : R ⟶ Q)
    (c : X ⊗ Y ⟶ P ⊗ X) (c' : F.obj X ⊗ F.obj Y ⟶ R ⊗ F.obj X) :
    μ F X Y ≫ F.map c = c' ≫ (r ≫ p.inv) ▷ F.obj X ≫ μ F P X ↔
      F.map c ≫ δ F P X ≫ p.hom ▷ F.obj X = δ F X Y ≫ c' ≫ r ▷ F.obj X := by
  rw [← cancel_epi (μ F X Y) (g := F.map c ≫ _), ← cancel_mono (δ F P X ≫ p.hom ▷ F.obj X)]
  simp

end Laws

section Crossed

open Limits

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [HasFiniteBiproducts C]

/-- The braided crossed category with the homogeneous objects, the functors, their composition
isomorphisms and the crossed braiding of `E`. -/
def toBraidedGCrossed (E : BraidedGCrossedCategory k G C) : BraidedGCrossed k G C where
  grading := E.toGroupGrading.toGrading
  action := toGroupAction E.toTensorAction
  braiding _ _ hX Y := E.braiding hX Y
  map_add g _ _ f f' := by
    obtain ⟨_, _⟩ := E.isLinear g
    exact (E.action.obj ⟨g⟩).toFunctor.map_add (f := f) (g := f')
  map_smul g a _ _ f := by
    obtain ⟨_, _⟩ := E.isLinear g
    exact (E.action.obj ⟨g⟩).toFunctor.map_smul a f
  map_component _ _ _ hX := E.component_act hX
  braiding_naturality_left _ _ _ hX hX' f Y := E.braiding_naturality_left hX hX' f Y
  braiding_naturality_right _ _ hX _ _ f := E.braiding_naturality_right hX f
  hexagon_forward g _ hX Y Z :=
    (hexagon_right_iff ((toGroupAction E.toTensorAction).F g) _ _ _).1 (E.hexagon_right hX Y Z)
  hexagon_reverse g h _ _ hX hY Z :=
    (hexagon_left_iff (((toGroupAction E.toTensorAction).γ g h).app Z) _ _ _).1
      (E.hexagon_left hX hY Z)
  braiding_action g h X hX Y := by
    refine (braiding_act_iff ((toGroupAction E.toTensorAction).F g)
      (((toGroupAction E.toTensorAction).γ g h).app Y) _ _ _).1 ?_
    refine (E.braiding_act g hX Y).trans ?_
    simp only [LaxMonoidalFunctor.comp_hom, NatTrans.comp_app, map_app, Category.assoc]
    rfl

omit [MonoidalPreadditive C] in
/-- In a graded category every object is a direct sum of homogeneous objects of different
degrees. -/
theorem exists_iso_biproduct (γ : TensorCat.Grading G C) (X : C) :
    ∃ (s : Finset G) (Y : s → C), (∀ i : s, γ.component i (Y i)) ∧ Nonempty (X ≅ ⨁ Y) := by
  classical
  obtain ⟨n, g, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X
  let s : Finset G := Finset.univ.image g
  let f : s → Type := fun i => {j : Fin n // g j = i}
  let t : Fin n ≃ Σ i : s, f i :=
    { toFun := fun j => ⟨⟨g j, Finset.mem_image_of_mem g (Finset.mem_univ j)⟩, ⟨j, rfl⟩⟩
      invFun := fun p => p.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ => by
        obtain rfl : g j = i := hj
        rfl }
  refine ⟨s, fun i => ⨁ fun j : f i => Y j.1, fun i => ?_, ⟨e ≪≫ biproduct.uniqueUpToIso _ hb ≪≫
    biproduct.whiskerEquiv (g := fun p : Σ i : s, f i => Y p.2.1) t (fun _ => Iso.refl _) ≪≫
      (biproductBiproductIso (fun i : s => f i) fun _ j => Y j.1).symm⟩⟩
  have h := γ.biproduct_mem (i : G) ((biproduct.bicone fun j : f i => Y j.1).whisker
    (Fintype.equivFin (f i)).symm) ((Bicone.whiskerIsBilimitIff _ _).symm (biproduct.isBilimit _))
    fun j => by
      have := hY ((Fintype.equivFin (f i)).symm j).1
      rwa [((Fintype.equivFin (f i)).symm j).2] at this
  exact h

/-- The grading with the homogeneous objects of `γ`, one summand for each degree. -/
def toGroupGrading (γ : TensorCat.Grading G C) : GroupGrading G C where
  component := γ.component
  isClosedUnderIsomorphisms := γ.isClosedUnderIsomorphisms
  containsZero g :=
    haveI : HasZeroObject C := hasZeroObject_of_hasFiniteBiproducts C
    ⟨⟨_, isZero_zero C, γ.of_isZero g (isZero_zero C)⟩⟩
  hom_eq_zero hgh _ _ hX hY f := γ.eq_zero_of_ne hgh hX hY f
  exists_iso_biproduct := exists_iso_biproduct γ
  tensor_mem := γ.tensor_mem

/-- Homogeneous objects, action and crossed braiding determine a braided crossed category. -/
theorem toBraidedGCrossed_injective :
    Function.Injective (toBraidedGCrossed : BraidedGCrossedCategory k G C → _) := by
  rintro ⟨γ, T, h₁, c, h₂, h₃, h₄, h₅, h₆⟩ ⟨γ', T', h₁', c', h₂', h₃', h₄', h₅', h₆'⟩ h
  obtain rfl : γ = γ' := by
    have h₇ := congrArg (fun S => S.grading.component) h
    obtain ⟨p, _, _, _, _, _⟩ := γ
    obtain ⟨p', _, _, _, _, _⟩ := γ'
    obtain rfl : p = p' := h₇
    rfl
  obtain rfl : T = T' := toGroupAction_injective (congrArg BraidedGCrossed.action h)
  have h₇ := congr_arg_heq (fun S : BraidedGCrossed k G C => S.braiding) h
  obtain rfl : @c = @c' := by
    funext g X hX Y
    exact congrFun (congrFun (congrFun (congrFun (eq_of_heq h₇) g) X) hX) Y
  rfl

/-- The braided crossed category over the monoidal functor that belongs to the action of `S`. -/
def ofBraidedGCrossed (S : BraidedGCrossed k G C) : BraidedGCrossedCategory k G C where
  toGroupGrading := toGroupGrading S.grading
  toTensorAction := ofGroupAction S.action fun g =>
    have : (S.action.F g).Additive := ⟨fun {_ _ f f'} => S.map_add g f f'⟩
    ⟨this, { map_smul := fun f a => S.map_smul g a f }⟩
  component_act := S.map_component _ _ _
  braiding hX Y := S.braiding _ _ hX Y
  braiding_naturality_left hX hX' f Y := S.braiding_naturality_left _ hX hX' f Y
  braiding_naturality_right hX _ _ f := S.braiding_naturality_right _ _ hX f
  hexagon_right {g _} hX Y Z := (hexagon_right_iff (S.action.F g) _ _ _).2
    (S.hexagon_forward _ _ hX Y Z)
  hexagon_left {g h _ _} hX hY Z := (hexagon_left_iff ((S.action.γ g h).app Z) _ _ _).2
    (S.hexagon_reverse _ _ _ _ hX hY Z)
  braiding_act a {g X} hX Y := by
    have h := (braiding_act_iff (S.action.F a) ((S.action.γ a g).app Y) _ _ _).2
      (S.braiding_action a g X hX Y)
    refine h.trans ?_
    simp only [LaxMonoidalFunctor.comp_hom, NatTrans.comp_app, map_app, Category.assoc]
    rfl

omit [MonoidalPreadditive C] [HasFiniteBiproducts C] in
/-- Braided crossed categories with the same grading, action and crossed braiding are equal. -/
theorem braidedGCrossed_ext {S S' : BraidedGCrossed k G C} (h₁ : S.grading = S'.grading)
    (h₂ : S.action = S'.action) (h₃ : S.braiding ≍ S'.braiding) : S = S' := by
  cases S
  cases S'
  cases h₁
  cases h₂
  cases h₃
  rfl

/-- From `S` to the other form and back is `S`. -/
theorem toBraidedGCrossed_ofBraidedGCrossed (S : BraidedGCrossed k G C) :
    toBraidedGCrossed (ofBraidedGCrossed S) = S :=
  braidedGCrossed_ext rfl (toGroupAction_ofGroupAction S.action _) HEq.rfl

/-- **The two forms of a braided crossed category are the same.** -/
theorem bijective_toBraidedGCrossed :
    Function.Bijective
      (toBraidedGCrossed : BraidedGCrossedCategory k G C → BraidedGCrossed k G C) :=
  ⟨toBraidedGCrossed_injective, fun S => ⟨_, toBraidedGCrossed_ofBraidedGCrossed S⟩⟩

end Crossed

end SharedLemmasB.CrossedCategories
