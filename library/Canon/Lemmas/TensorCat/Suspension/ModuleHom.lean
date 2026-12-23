/-
Module functors given by lineators, and the action of a braided category as module functors.
-/
import Canon.CategoryTheory.Monoidal.Module.SemisimpleCat
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.TensorCat.BimoduleBalanced
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Module functors between semisimple module categories

A 1-morphism of `Mod(A)` is built from a linear functor and its lineators, a 2-morphism from a
natural transformation commuting with them. For a braided `A` the action of each object is itself
a 1-morphism, two actions being exchanged by the inverse braiding.

## Main definitions

* `CategoryTheory.SemisimpleModuleCat.lineator`: the lineator of a 1-morphism, as an isomorphism.
* `CategoryTheory.SemisimpleModuleCat.homMk`, `CategoryTheory.SemisimpleModuleCat.hom₂Mk`:
  the constructors.
* `CategoryTheory.SemisimpleModuleCat.swap`, `CategoryTheory.SemisimpleModuleCat.actHom`:
  the exchange of two actions and the module functor `t ↦ t ⊙ᵣ c`.
-/

universe w v u v₁ u₁

namespace CategoryTheory.SemisimpleModuleCat

open MonoidalCategory MonoidalRightAction Functor.LaxRightLinear Functor.OplaxRightLinear

open scoped MonoidalRightAction

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  {M N : SemisimpleModuleCat.{v, u} k A}

/-- The lineator `F (m ⊙ᵣ c) ≅ F m ⊙ᵣ c` of a 1-morphism of `Mod(A)`. -/
@[simps]
def lineator (F : M ⟶ N) (m : M.carrier) (c : A) :
    F.functor.obj (m ⊙ᵣ c) ≅ F.functor.obj m ⊙ᵣ c where
  hom := δᵣ F.functor m c
  inv := μᵣ F.functor m c

/-- A functor between semisimple categories that is linear on morphisms is right exact linear. -/
theorem isRightExactLinear_of_map (F : M.carrier ⥤ N.carrier)
    (hF : ∀ {x y : M.carrier} (f g : x ⟶ y) (r : k),
      F.map (f + r • g) = F.map f + r • F.map g) : F.IsRightExactLinear k := by
  have : F.Additive := ⟨fun {_ _ f g} => by simpa using hF f g 1⟩
  exact ⟨this, ⟨fun f r => by simpa using hF 0 f r⟩,
    TensorCat.preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k F⟩

/-- A 1-morphism of `Mod(A)` is linear on morphisms. -/
theorem hom_map_add_smul (F : M ⟶ N) {x y : M.carrier} (f g : x ⟶ y) (r : k) :
    F.functor.map (f + r • g) = F.functor.map f + r • F.functor.map g := by
  obtain ⟨_, _, _⟩ := F.isRightExactLinear
  rw [F.functor.map_add, F.functor.map_smul]

/-- A 1-morphism of `Mod(A)` from a functor, linear on morphisms, and its lineators. -/
def homMk (F : M.carrier ⥤ N.carrier) (e : ∀ (m : M.carrier) (c : A), F.obj (m ⊙ᵣ c) ≅ F.obj m ⊙ᵣ c)
    (naturality_right : ∀ (m : M.carrier) {c c' : A} (f : c ⟶ c'),
      F.map (m ⊴ᵣ f) ≫ (e m c').hom = (e m c).hom ≫ F.obj m ⊴ᵣ f)
    (naturality_left : ∀ {m m' : M.carrier} (f : m ⟶ m') (c : A),
      F.map (f ⊵ᵣ c) ≫ (e m' c).hom = (e m c).hom ≫ F.map f ⊵ᵣ c)
    (associativity : ∀ (m : M.carrier) (c c' : A),
      (e m (c ⊗ c')).hom ≫ (αᵣ (F.obj m) c c').hom =
        F.map (αᵣ m c c').hom ≫ (e (m ⊙ᵣ c) c').hom ≫ (e m c).hom ⊵ᵣ c')
    (unitality : ∀ m : M.carrier, (e m (𝟙_ A)).hom ≫ (ρᵣ (F.obj m)).hom = F.map (ρᵣ m).hom)
    (linearity : ∀ {x y : M.carrier} (f g : x ⟶ y) (r : k),
      F.map (f + r • g) = F.map f + r • F.map g) : M ⟶ N :=
  { functor := F
    rightLinear := TensorCat.rightLinearOfLineator F e naturality_right naturality_left
      associativity unitality
    isRightExactLinear := isRightExactLinear_of_map F linearity }

/-- A module transformation, in terms of the lineators. -/
theorem app_act {F G : M ⟶ N} (η : F ⟶ G) (m : M.carrier) (c : A) :
    η.1.app (m ⊙ᵣ c) ≫ δᵣ G.functor m c = δᵣ F.functor m c ≫ η.1.app m ⊵ᵣ c := by
  rw [← cancel_epi (μᵣ F.functor m c), ← reassoc_of% (η.2 m c)]
  simp

/-- A natural transformation commuting with the lineators is a module transformation. -/
theorem isRightLinear_of_app_act {F G : M ⟶ N} {η : F.functor ⟶ G.functor}
    (h : ∀ (m : M.carrier) (c : A),
      η.app (m ⊙ᵣ c) ≫ δᵣ G.functor m c = δᵣ F.functor m c ≫ η.app m ⊵ᵣ c) :
    NatTrans.IsRightLinear A η := fun m c => by
  have := μᵣ F.functor m c ≫= h m c =≫ μᵣ G.functor m c
  simpa using this.symm

/-- A 2-morphism of `Mod(A)` from a natural transformation commuting with the lineators. -/
def hom₂Mk {F G : M ⟶ N} (η : F.functor ⟶ G.functor) (h : ∀ (m : M.carrier) (c : A),
    η.app (m ⊙ᵣ c) ≫ δᵣ G.functor m c = δᵣ F.functor m c ≫ η.app m ⊵ᵣ c) : F ⟶ G :=
  ⟨η, isRightLinear_of_app_act h⟩

section Braided

variable [BraidedCategory A]

/-- The exchange `(t ⊙ᵣ c) ⊙ᵣ d ≅ (t ⊙ᵣ d) ⊙ᵣ c` of two actions, by the inverse braiding. -/
def swap {D : Type u} [Category.{v} D] [MonoidalRightAction A D] (t : D) (c d : A) :
    (t ⊙ᵣ c) ⊙ᵣ d ≅ (t ⊙ᵣ d) ⊙ᵣ c :=
  (αᵣ t c d).symm ≪≫ ((curriedAction A D).flip.obj t).mapIso (β_ d c).symm ≪≫ αᵣ t d c

section Action

variable {D : Type u} [Category.{v} D] [MonoidalRightAction A D]

omit [Preadditive A] [MonoidalPreadditive A]

theorem swap_hom (t : D) (c d : A) :
    (swap t c d).hom = (αᵣ t c d).inv ≫ t ⊴ᵣ (β_ d c).inv ≫ (αᵣ t d c).hom := rfl

theorem swap_inv (t : D) (c d : A) :
    (swap t c d).inv = (αᵣ t d c).inv ≫ t ⊴ᵣ (β_ d c).hom ≫ (αᵣ t c d).hom :=
  Category.assoc _ _ _

/-- The exchange is natural in the object acted on. -/
@[reassoc]
theorem swap_naturality {t t' : D} (f : t ⟶ t') (c d : A) :
    (f ⊵ᵣ c) ⊵ᵣ d ≫ (swap t' c d).hom = (swap t c d).hom ≫ (f ⊵ᵣ d) ⊵ᵣ c := by
  rw [← cancel_epi (αᵣ t c d).hom, swap_hom, swap_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have h₁ := actionHomLeft_tensor f c d
  have h₂ := actionHomLeft_tensor f d c
  rw [← reassoc_of% h₁, ← action_exchange_assoc, h₂]
  simp

/-- The exchange is natural in the first acting object. -/
@[reassoc]
theorem swap_naturality_left (t : D) {c c' : A} (f : c ⟶ c') (d : A) :
    (t ⊴ᵣ f) ⊵ᵣ d ≫ (swap t c' d).hom = (swap t c d).hom ≫ (t ⊙ᵣ d) ⊴ᵣ f := by
  rw [← cancel_epi (αᵣ t c d).hom]
  simp only [swap_hom, Category.assoc, action_actionHomRight, Iso.hom_inv_id_assoc]
  have h := congrArg (fun g => t ⊴ᵣ g) (BraidedCategory.braiding_inv_naturality_left f d)
  simp only [actionHomRight_comp, actionHomRight_whiskerRight, Category.assoc] at h
  rw [← reassoc_of% h]

/-- The exchange is natural in the second acting object. -/
@[reassoc]
theorem swap_naturality_right (t : D) (c : A) {d d' : A} (f : d ⟶ d') :
    (t ⊙ᵣ c) ⊴ᵣ f ≫ (swap t c d').hom = (swap t c d).hom ≫ (t ⊴ᵣ f) ⊵ᵣ c := by
  simp only [swap_hom, Category.assoc, action_actionHomRight, Iso.hom_inv_id_assoc]
  have h := congrArg (fun g => t ⊴ᵣ g) (BraidedCategory.braiding_inv_naturality_right c f)
  simp only [actionHomRight_comp, actionHomRight_whiskerRight] at h
  rw [reassoc_of% h]
  simp

/-- The exchange and the associator of the first acting object. -/
theorem swap_assoc_left (t : D) (c c' d : A) :
    (αᵣ t c c').hom ⊵ᵣ d ≫ (swap (t ⊙ᵣ c) c' d).hom ≫ (swap t c d).hom ⊵ᵣ c' =
      (swap t (c ⊗ c') d).hom ≫ (αᵣ (t ⊙ᵣ d) c c').hom := by
  simp only [swap_hom, Category.assoc, BraidedCategory.braiding_tensor_right_inv,
    action_actionHomRight, actionHomRight_comp, actionHomRight_whiskerRight,
    comp_actionHomLeft]
  have h₁ : (αᵣ t c c').hom ⊵ᵣ d ≫ (αᵣ (t ⊙ᵣ c) c' d).inv ≫ (αᵣ t c (c' ⊗ d)).inv =
      (αᵣ t (c ⊗ c') d).inv ≫ t ⊴ᵣ (α_ c c' d).hom := by
    rw [← cancel_epi (αᵣ t (c ⊗ c') d).hom, ← actionHom_associator_assoc]
    simp
  have h₂ : (αᵣ t c (d ⊗ c')).hom ≫ (αᵣ (t ⊙ᵣ c) d c').hom ≫ (αᵣ t c d).inv ⊵ᵣ c' =
      t ⊴ᵣ (α_ c d c').inv ≫ (αᵣ t (c ⊗ d) c').hom := by
    rw [← cancel_epi (t ⊴ᵣ (α_ c d c').hom), actionHom_associator_assoc]
    simp
  rw [reassoc_of% h₁, reassoc_of% h₂, actionHom_associator, Iso.inv_hom_id_assoc]

/-- The exchange and the unit. -/
theorem swap_unit_left (t : D) (d : A) :
    (swap t (𝟙_ A) d).hom ≫ (ρᵣ (t ⊙ᵣ d)).hom = (ρᵣ t).hom ⊵ᵣ d := by
  rw [← cancel_epi (αᵣ t (𝟙_ A) d).hom, swap_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← actionHom_rightUnitor,
    ← actionHom_leftUnitor, ← actionHomRight_comp]
  congr 1
  rw [Iso.inv_comp_eq, braiding_leftUnitor]

/-- The exchange for the reversed braiding is the inverse exchange. -/
theorem swap_reverseBraiding (t : D) (c d : A) :
    @swap _ _ _ (reverseBraiding A) D _ _ t c d = (swap t d c).symm :=
  Iso.ext (swap_inv t d c).symm

/-- The exchange and the associator of the second acting object. -/
theorem swap_assoc_right (t : D) (c d d' : A) :
    (αᵣ (t ⊙ᵣ c) d d').hom ≫ (swap t c d).hom ⊵ᵣ d' ≫ (swap (t ⊙ᵣ d) c d').hom =
      (swap t c (d ⊗ d')).hom ≫ (αᵣ t d d').hom ⊵ᵣ c := by
  have h := @swap_assoc_left _ _ _ (reverseBraiding A) D _ _ t d d' c
  simp only [swap_reverseBraiding, Iso.symm_hom] at h
  rw [← cancel_epi (swap t c (d ⊗ d')).inv, ← reassoc_of% h]
  simp

/-- The exchange and the unit acting second. -/
theorem swap_unit_right (t : D) (c : A) :
    (swap t c (𝟙_ A)).hom ≫ (ρᵣ t).hom ⊵ᵣ c = (ρᵣ (t ⊙ᵣ c)).hom := by
  have h := @swap_unit_left _ _ _ (reverseBraiding A) D _ _ t c
  simp only [swap_reverseBraiding, Iso.symm_hom] at h
  rw [← h, Iso.hom_inv_id_assoc]

end Action

/-- A 1-morphism commutes with the exchange. -/
theorem map_swap (F : M ⟶ N) (m : M.carrier) (c d : A) :
    F.functor.map (swap m c d).hom ≫ δᵣ F.functor (m ⊙ᵣ d) c ≫ δᵣ F.functor m d ⊵ᵣ c =
      δᵣ F.functor (m ⊙ᵣ c) d ≫ δᵣ F.functor m c ⊵ᵣ d ≫ (swap (F.functor.obj m) c d).hom := by
  simp only [swap_hom, Functor.map_comp, Category.assoc]
  rw [← δᵣ_associativity F.functor m d c, δᵣ_naturality_right_assoc,
    ← δᵣ_associativity_inv_assoc F.functor m c d]

/-- The action `t ↦ t ⊙ᵣ c` of an object of a braided category, as a module functor. -/
def actHom (T : SemisimpleModuleCat.{v, u} k A) (c : A) : T ⟶ T :=
  homMk (actionRight T.carrier c) (fun t d => swap t d c)
    (fun t _ _ f => swap_naturality_left t f c)
    (fun f d => swap_naturality f d c)
    (fun t d d' => (swap_assoc_left t d d' c).symm)
    (fun t => swap_unit_left t c)
    fun f g r => by
      change (f + r • g) ⊵ᵣ c = f ⊵ᵣ c + r • g ⊵ᵣ c
      rw [IsLinearRightAction.add_actionHomLeft (k := k),
        IsLinearRightAction.smul_actionHomLeft (k := k)]

/-- A morphism of `A` acting, as a module transformation. -/
def actMap (T : SemisimpleModuleCat.{v, u} k A) {c c' : A} (g : c ⟶ c') :
    actHom T c ⟶ actHom T c' :=
  hom₂Mk ((curriedAction A T.carrier).map g) fun t d => swap_naturality_right t d g

/-- The action of a tensor product is the composite of the actions, as module functors. -/
def actAssoc (T : SemisimpleModuleCat.{v, u} k A) (c c' : A) :
    actHom T (c ⊗ c') ⟶ actHom T c ≫ actHom T c' :=
  hom₂Mk
    { app := fun t => (αᵣ t c c').hom
      naturality := fun t t' f => by
        change f ⊵ᵣ (c ⊗ c') ≫ (αᵣ t' c c').hom = (αᵣ t c c').hom ≫ (f ⊵ᵣ c) ⊵ᵣ c'
        simp }
    fun t d => swap_assoc_right t d c c'

/-- The action of the unit is the identity, as module functors. -/
def actUnit (T : SemisimpleModuleCat.{v, u} k A) : actHom T (𝟙_ A) ⟶ 𝟙 T :=
  hom₂Mk
    { app := fun t => (ρᵣ t).hom
      naturality := fun _ _ f => (actionUnitIso_hom_naturality f).symm }
    fun t d => (Category.comp_id _).trans (swap_unit_right t d).symm

end Braided

end CategoryTheory.SemisimpleModuleCat
