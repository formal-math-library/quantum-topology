/-
The dual category does not change when an action is restricted along a dense monoidal functor.
-/
import Canon.Lemmas.TensorCat.Dual.DenseLeftLinear
import Canon.TensorCat.BimoduleBalanced
import Canon.TensorCat.ModuleEnd

/-!
# Dual categories and restriction along a dense monoidal functor

Let a linear monoidal category `A` act on a linear category `P` and let `U : X ⥤ A` be a
monoidal functor such that the action of a monoidal category `X` on `P` is the restriction of
that of `A` along `U`: the identity functor of `P` is linear over `U`.

* `TensorCat.LeftLinearOver.restrictLeftLinear`: an `A`-linear functor is `X`-linear.
* `TensorCat.LeftLinearOver.restrictModuleEnd`: restriction, from the dual category of `A` to
  that of `X`, is a monoidal functor.
* `TensorCat.LeftLinearOver.isEquivalence_restrictModuleEnd`: when `U` is dense for right exact
  functors and the action of `A` is right exact linear in each variable, it is an equivalence.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.LaxLeftLinear Functor.OplaxLeftLinear

universe w v u

variable {k : Type w} [Field k] {X A P : Type u} [Category.{v} X] [MonoidalCategory X]
  [Category.{v} A] [MonoidalCategory A] [Category.{v} P] [MonoidalLeftAction X P]
  [MonoidalLeftAction A P] {U : X ⥤ A} [U.Monoidal] (l : LeftLinearOver U (𝟭 P))

namespace LeftLinearOver

/-- The action of `U x` is that of `x`. -/
def compareIso (x : X) (p : P) : x ⊙ₗ p ≅ U.obj x ⊙ₗ p := l.iso x p

/-- The comparison of the two actions is natural in the acting object. -/
@[reassoc]
theorem compareIso_natural_left {x x' : X} (f : x ⟶ x') (p : P) :
    f ⊵ₗ p ≫ (l.compareIso x' p).hom = (l.compareIso x p).hom ≫ U.map f ⊵ₗ p :=
  l.naturality_left f p

/-- The comparison of the two actions is natural in the object acted on. -/
@[reassoc]
theorem compareIso_natural_right (x : X) {p p' : P} (g : p ⟶ p') :
    x ⊴ₗ g ≫ (l.compareIso x p').hom = (l.compareIso x p).hom ≫ U.obj x ⊴ₗ g :=
  l.naturality_right x g

/-- The comparison of the two actions is compatible with their associators. -/
@[reassoc]
theorem compareIso_associativity (x x' : X) (p : P) :
    (l.compareIso (x ⊗ x') p).hom ≫ δ U x x' ⊵ₗ p ≫ (αₗ (U.obj x) (U.obj x') p).hom =
      (αₗ x x' p).hom ≫ (l.compareIso x (x' ⊙ₗ p)).hom ≫ U.obj x ⊴ₗ (l.compareIso x' p).hom :=
  l.associativity x x' p

/-- The comparison of the two actions is compatible with their unit isomorphisms. -/
@[reassoc]
theorem compareIso_unitality (p : P) :
    (l.compareIso (𝟙_ X) p).hom ≫ η U ⊵ₗ p ≫ (λₗ p).hom = (λₗ p).hom :=
  l.unitality p

/-- The inverse comparison of the two actions is natural in the acting object. -/
@[reassoc]
theorem compareIso_inv_natural_left {x x' : X} (f : x ⟶ x') (p : P) :
    U.map f ⊵ₗ p ≫ (l.compareIso x' p).inv = (l.compareIso x p).inv ≫ f ⊵ₗ p := by
  rw [Iso.comp_inv_eq, Category.assoc, compareIso_natural_left, Iso.inv_hom_id_assoc]

/-- The inverse comparison of the two actions is natural in the object acted on. -/
@[reassoc]
theorem compareIso_inv_natural_right (x : X) {p p' : P} (g : p ⟶ p') :
    U.obj x ⊴ₗ g ≫ (l.compareIso x p').inv = (l.compareIso x p).inv ≫ x ⊴ₗ g := by
  rw [Iso.comp_inv_eq, Category.assoc, compareIso_natural_right, Iso.inv_hom_id_assoc]

/-- The inverse comparison of the two actions is compatible with their associators. -/
@[reassoc]
theorem compareIso_inv_associativity (x x' : X) (p : P) :
    (l.compareIso (x ⊗ x') p).inv ≫ (αₗ x x' p).hom =
      δ U x x' ⊵ₗ p ≫ (αₗ (U.obj x) (U.obj x') p).hom ≫
        U.obj x ⊴ₗ (l.compareIso x' p).inv ≫ (l.compareIso x (x' ⊙ₗ p)).inv := by
  rw [Iso.inv_comp_eq, compareIso_associativity_assoc]
  simp

section Restrict

variable {Q : Type u} [Category.{v} Q] [MonoidalLeftAction X Q] [MonoidalLeftAction A Q]
  (l' : LeftLinearOver U (𝟭 Q))

/-- The lineator over `X` of a functor that is linear over `A`. -/
def restrictIso (F : P ⥤ Q) [F.LeftLinear A] (x : X) (p : P) :
    F.obj (x ⊙ₗ p) ≅ x ⊙ₗ F.obj p :=
  F.mapIso (l.compareIso x p) ≪≫
    { hom := δₗ F (U.obj x) p, inv := μₗ F (U.obj x) p } ≪≫ (l'.compareIso x (F.obj p)).symm

/-- The restricted lineator is the given one between the comparisons of the two actions. -/
theorem restrictIso_hom (F : P ⥤ Q) [F.LeftLinear A] (x : X) (p : P) :
    (l.restrictIso l' F x p).hom = F.map (l.compareIso x p).hom ≫ δₗ F (U.obj x) p ≫
      (l'.compareIso x (F.obj p)).inv :=
  rfl

/-- A functor that is linear over `A` is linear over `X`. -/
@[reducible]
def restrictLeftLinear (F : P ⥤ Q) [F.LeftLinear A] : F.LeftLinear X :=
  leftLinearOfLineator F (l.restrictIso l' F)
    (fun f p => by
      simp only [restrictIso_hom, Category.assoc]
      rw [← F.map_comp_assoc, compareIso_natural_left, F.map_comp_assoc,
        δₗ_naturality_left_assoc, compareIso_inv_natural_left])
    (fun x _ _ g => by
      simp only [restrictIso_hom, Category.assoc]
      rw [← F.map_comp_assoc, compareIso_natural_right, F.map_comp_assoc,
        δₗ_naturality_right_assoc, compareIso_inv_natural_right])
    (fun x x' p => by
      simp only [restrictIso_hom, Category.assoc]
      rw [compareIso_inv_associativity, ← δₗ_naturality_left_assoc, δₗ_associativity_assoc,
        ← F.map_comp_assoc, ← F.map_comp_assoc, Category.assoc, compareIso_associativity]
      simp only [Functor.map_comp, Category.assoc, MonoidalLeftAction.actionHomRight_comp,
        δₗ_naturality_right_assoc]
      rw [← compareIso_inv_natural_right_assoc, ← compareIso_inv_natural_right_assoc,
        ← compareIso_inv_natural_right])
    (fun p => by
      simp only [restrictIso_hom, Category.assoc]
      have h : (l'.compareIso (𝟙_ X) (F.obj p)).inv ≫ (λₗ (F.obj p)).hom =
          η U ⊵ₗ F.obj p ≫ (λₗ (F.obj p)).hom := by
        rw [Iso.inv_comp_eq, compareIso_unitality]
      rw [h, ← δₗ_naturality_left_assoc, δₗ_unitality_hom, ← F.map_comp, ← F.map_comp,
        compareIso_unitality])

/-- The restricted structure of a module functor, as a formula. -/
theorem δₗ_restrictLeftLinear (F : P ⥤ Q) [F.LeftLinear A] (x : X) (p : P) :
    letI := l.restrictLeftLinear l' F
    δₗ F x p = F.map (l.compareIso x p).hom ≫ δₗ F (U.obj x) p ≫
      (l'.compareIso x (F.obj p)).inv :=
  rfl

end Restrict

variable [Preadditive P] [Linear k P]

/-- A module endofunctor over `A` as a module endofunctor over `X`. -/
def restrictObj (F : ModuleEnd k A P) : ModuleEnd k X P where
  toFunctor := F.toFunctor
  additive := F.additive
  linear := F.linear
  preservesFiniteColimits := F.preservesFiniteColimits
  leftLinear := l.restrictLeftLinear l F.toFunctor

/-- Restriction keeps the objects of an endofunctor. -/
@[simp]
theorem restrictObj_obj (F : ModuleEnd k A P) (p : P) :
    (l.restrictObj F).toFunctor.obj p = F.toFunctor.obj p :=
  rfl

/-- Restriction keeps the morphisms of an endofunctor. -/
@[simp]
theorem restrictObj_map (F : ModuleEnd k A P) {p q : P} (g : p ⟶ q) :
    (l.restrictObj F).toFunctor.map g = F.toFunctor.map g :=
  rfl

/-- The lineator of a restricted endofunctor, as a formula. -/
theorem δₗ_restrictObj (F : ModuleEnd k A P) (x : X) (p : P) :
    δₗ (l.restrictObj F).toFunctor x p = F.toFunctor.map (l.compareIso x p).hom ≫
      δₗ F.toFunctor (U.obj x) p ≫ (l.compareIso x (F.toFunctor.obj p)).inv :=
  rfl

/-- Restriction of module endofunctors along `U`. -/
def restrictModuleEnd : ModuleEnd k A P ⥤ ModuleEnd k X P where
  obj F := l.restrictObj F
  map {F G} η := ⟨ModuleEnd.natTrans (F := F) (G := G) η, fun x p => by
    change (F.toFunctor.map (l.compareIso x p).hom ≫ δₗ F.toFunctor (U.obj x) p ≫
        (l.compareIso x (F.toFunctor.obj p)).inv) ≫ x ⊴ₗ (ModuleEnd.natTrans η).app p =
      (ModuleEnd.natTrans η).app (x ⊙ₗ p) ≫ G.toFunctor.map (l.compareIso x p).hom ≫
        δₗ G.toFunctor (U.obj x) p ≫ (l.compareIso x (G.toFunctor.obj p)).inv
    simp only [Category.assoc]
    rw [← compareIso_inv_natural_right, ModuleEnd.δₗ_natTrans_assoc]
    exact (ModuleEnd.natTrans η).naturality_assoc _ _⟩

/-- The restriction functor keeps the underlying objects. -/
@[simp]
theorem restrictModuleEnd_obj_obj (F : ModuleEnd k A P) (p : P) :
    ((l.restrictModuleEnd (k := k)).obj F).toFunctor.obj p = F.toFunctor.obj p :=
  rfl

/-- The restriction functor keeps the underlying morphisms. -/
@[simp]
theorem restrictModuleEnd_obj_map (F : ModuleEnd k A P) {p q : P} (g : p ⟶ q) :
    ((l.restrictModuleEnd (k := k)).obj F).toFunctor.map g = F.toFunctor.map g :=
  rfl

/-- The restriction functor keeps the components of a transformation. -/
@[simp]
theorem natTrans_restrictModuleEnd_map_app {F G : ModuleEnd k A P} (η : F ⟶ G) (p : P) :
    (ModuleEnd.natTrans ((l.restrictModuleEnd (k := k)).map η)).app p =
      (ModuleEnd.natTrans η).app p :=
  rfl

instance : (l.restrictModuleEnd (k := k)).Faithful where
  map_injective {F G} a b h := by
    have h' := congrArg ModuleEnd.natTrans h
    exact ModuleEnd.natTrans_injective F G h'

/-- Restriction carries the identity endofunctor to the identity endofunctor. -/
def restrictUnitIso : 𝟙_ (ModuleEnd k X P) ≅ (l.restrictModuleEnd (k := k)).obj (𝟙_ _) :=
  ModuleEnd.isoMk (Iso.refl _) fun x p => by
    change 𝟙 _ ≫ x ⊴ₗ 𝟙 _ = 𝟙 _ ≫ δₗ (l.restrictObj (𝟙_ (ModuleEnd k A P))).toFunctor x p
    rw [δₗ_restrictObj, ModuleEnd.δₗ_tensorUnit]
    simp

/-- Restriction carries composites to composites. -/
def restrictTensorIso (F G : ModuleEnd k A P) :
    (l.restrictModuleEnd (k := k)).obj F ⊗ (l.restrictModuleEnd (k := k)).obj G ≅
      (l.restrictModuleEnd (k := k)).obj (F ⊗ G) :=
  ModuleEnd.isoMk (Iso.refl _) fun x p => by
    change δₗ (l.restrictObj F ⊗ l.restrictObj G).toFunctor x p ≫ x ⊴ₗ 𝟙 _ =
      𝟙 _ ≫ δₗ (l.restrictObj (F ⊗ G)).toFunctor x p
    rw [ModuleEnd.δₗ_tensorObj, δₗ_restrictObj, δₗ_restrictObj, δₗ_restrictObj,
      ModuleEnd.δₗ_tensorObj]
    simp

/-- The tensorator of the restriction has identity components. -/
@[simp]
theorem natTrans_restrictTensorIso_hom_app (F G : ModuleEnd k A P) (p : P) :
    (ModuleEnd.natTrans (l.restrictTensorIso F G).hom).app p =
      𝟙 (F.toFunctor.obj (G.toFunctor.obj p)) :=
  rfl

/-- The unit constraint of the restriction has identity components. -/
@[simp]
theorem natTrans_restrictUnitIso_hom_app (p : P) :
    (ModuleEnd.natTrans (l.restrictUnitIso (k := k)).hom).app p = 𝟙 p :=
  rfl

/-- Restriction of module endofunctors is monoidal. -/
instance restrictModuleEndMonoidal : (l.restrictModuleEnd (k := k)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := l.restrictUnitIso
      μIso := l.restrictTensorIso
      μIso_hom_natural_left := by intros; ext p; simp
      μIso_hom_natural_right := by intros; ext p; simp
      associativity := by intros; ext p; simp
      left_unitality := by intros; ext p; simp
      right_unitality := by intros; ext p; simp }

variable [Preadditive A] [Linear k A]

/-- Restriction along a dense functor is full. -/
theorem full_restrictModuleEnd (hU : IsRexDense k U)
    (hP : IsRightExactBilinear k (MonoidalLeftAction.curriedAction A P)) :
    (l.restrictModuleEnd (k := k)).Full where
  map_surjective {F G} ν := by
    let N : F.toFunctor ⟶ G.toFunctor := ν.1
    let F₁ : A ⥤ P ⥤ P :=
      MonoidalLeftAction.curriedAction A P ⋙ (Functor.whiskeringRight P P P).obj F.toFunctor
    let G₁ : A ⥤ P ⥤ P :=
      MonoidalLeftAction.curriedAction A P ⋙ (Functor.whiskeringLeft P P P).obj G.toFunctor
    let a₁ : F₁ ⟶ G₁ :=
      { app := fun a =>
          { app := fun p => δₗ F.toFunctor a p ≫ a ⊴ₗ N.app p
            naturality := fun p q g => by
              change F.toFunctor.map (a ⊴ₗ g) ≫ δₗ F.toFunctor a q ≫ a ⊴ₗ N.app q =
                (δₗ F.toFunctor a p ≫ a ⊴ₗ N.app p) ≫ a ⊴ₗ G.toFunctor.map g
              rw [δₗ_naturality_right_assoc, ← MonoidalLeftAction.actionHomRight_comp,
                N.naturality, MonoidalLeftAction.actionHomRight_comp, Category.assoc] }
        naturality := fun a b f => by
          ext p
          change F.toFunctor.map (f ⊵ₗ p) ≫ δₗ F.toFunctor b p ≫ b ⊴ₗ N.app p =
            (δₗ F.toFunctor a p ≫ a ⊴ₗ N.app p) ≫ f ⊵ₗ G.toFunctor.obj p
          rw [δₗ_naturality_left_assoc, Category.assoc, MonoidalLeftAction.action_exchange] }
    let a₂ : F₁ ⟶ G₁ :=
      { app := fun a =>
          { app := fun p => N.app (a ⊙ₗ p) ≫ δₗ G.toFunctor a p
            naturality := fun p q g => by
              change F.toFunctor.map (a ⊴ₗ g) ≫ N.app (a ⊙ₗ q) ≫ δₗ G.toFunctor a q =
                (N.app (a ⊙ₗ p) ≫ δₗ G.toFunctor a p) ≫ a ⊴ₗ G.toFunctor.map g
              rw [N.naturality_assoc, δₗ_naturality_right, Category.assoc] }
        naturality := fun a b f => by
          ext p
          change F.toFunctor.map (f ⊵ₗ p) ≫ N.app (b ⊙ₗ p) ≫ δₗ G.toFunctor b p =
            (N.app (a ⊙ₗ p) ≫ δₗ G.toFunctor a p) ≫ f ⊵ₗ G.toFunctor.obj p
          rw [N.naturality_assoc, δₗ_naturality_left, Category.assoc] }
    have hF₁ : IsRightExactBilinear k F₁ :=
      hP.postcomp ⟨F.additive, F.linear, F.preservesFiniteColimits⟩
    have key : a₁ = a₂ := hU.natTrans_ext₂ (isRexDense_id k) hF₁ fun x p => by
      change δₗ F.toFunctor (U.obj x) p ≫ U.obj x ⊴ₗ N.app p =
        N.app (U.obj x ⊙ₗ p) ≫ δₗ G.toFunctor (U.obj x) p
      have h : (F.toFunctor.map (l.compareIso x p).hom ≫ δₗ F.toFunctor (U.obj x) p ≫
            (l.compareIso x (F.toFunctor.obj p)).inv) ≫ x ⊴ₗ N.app p =
          N.app (x ⊙ₗ p) ≫ G.toFunctor.map (l.compareIso x p).hom ≫
            δₗ G.toFunctor (U.obj x) p ≫ (l.compareIso x (G.toFunctor.obj p)).inv :=
        ν.2 x p
      rw [Category.assoc, Category.assoc, ← compareIso_inv_natural_right,
        ← N.naturality_assoc] at h
      exact (cancel_epi (F.toFunctor.map (l.compareIso x p).hom)).1
        ((cancel_mono (l.compareIso x (G.toFunctor.obj p)).inv).1
          (by simpa only [Category.assoc] using h))
    exact ⟨⟨N, fun a p => congrArg (fun t => (t.app a).app p) key⟩, rfl⟩

/-- Restriction along a dense functor is essentially surjective. -/
theorem essSurj_restrictModuleEnd (hU : IsRexDense k U)
    (hP : IsRightExactBilinear k (MonoidalLeftAction.curriedAction A P))
    (hab : ∃ a : Abelian P, a.toPreadditive = ‹Preadditive P›) :
    (l.restrictModuleEnd (k := k)).EssSurj where
  mem_essImage F := by
    let g : LeftLinearOver U (𝟭 P ⋙ F.toFunctor) :=
      { iso := fun x p =>
          { hom := δₗ F.toFunctor x p
            inv := μₗ F.toFunctor x p } ≪≫ l.compareIso x (F.toFunctor.obj p)
        naturality_left := fun f p => by
          simp only [Functor.comp_obj, Functor.id_obj, Functor.comp_map, Functor.id_map,
            Iso.trans_hom, Category.assoc]
          rw [δₗ_naturality_left_assoc, compareIso_natural_left]
        naturality_right := fun x _ _ h => by
          simp only [Functor.comp_obj, Functor.id_obj, Functor.comp_map, Functor.id_map,
            Iso.trans_hom, Category.assoc]
          rw [δₗ_naturality_right_assoc, compareIso_natural_right]
        associativity := fun x x' p => by
          simp only [Functor.comp_obj, Functor.id_obj, Functor.comp_map, Functor.id_map,
            Iso.trans_hom, Category.assoc, MonoidalLeftAction.actionHomRight_comp]
          rw [compareIso_associativity, δₗ_associativity_assoc,
            compareIso_natural_right_assoc]
        unitality := fun p => by
          simp only [Functor.comp_obj, Functor.id_obj, Functor.comp_map, Functor.id_map,
            Iso.trans_hom, Category.assoc]
          rw [compareIso_unitality, δₗ_unitality_hom] }
    obtain ⟨inst, hinst⟩ := hU.exists_leftLinear (isRexDense_id k) hab hP hP
      ⟨F.additive, F.linear, F.preservesFiniteColimits⟩ l g
    let G : ModuleEnd k A P :=
      { toFunctor := F.toFunctor
        additive := F.additive
        linear := F.linear
        preservesFiniteColimits := F.preservesFiniteColimits
        leftLinear := inst }
    refine ⟨G, ⟨ModuleEnd.isoMk (Iso.refl _) fun x p => ?_⟩⟩
    have h : F.toFunctor.map (l.compareIso x p).hom ≫ δₗ (self := inst.toOplaxLeftLinear)
        F.toFunctor (U.obj x) p =
        δₗ F.toFunctor x p ≫ (l.compareIso x (F.toFunctor.obj p)).hom := hinst x p
    change (F.toFunctor.map (l.compareIso x p).hom ≫ δₗ (self := inst.toOplaxLeftLinear)
        F.toFunctor (U.obj x) p ≫ (l.compareIso x (F.toFunctor.obj p)).inv) ≫ x ⊴ₗ 𝟙 _ =
      𝟙 _ ≫ δₗ F.toFunctor x p
    simp [reassoc_of% h]

/-- Restriction along a dense functor is an equivalence of dual categories. -/
theorem isEquivalence_restrictModuleEnd (hU : IsRexDense k U)
    (hP : IsRightExactBilinear k (MonoidalLeftAction.curriedAction A P))
    (hab : ∃ a : Abelian P, a.toPreadditive = ‹Preadditive P›) :
    (l.restrictModuleEnd (k := k)).IsEquivalence :=
  { faithful := inferInstance
    full := l.full_restrictModuleEnd hU hP
    essSurj := l.essSurj_restrictModuleEnd hU hP hab }

end LeftLinearOver

end TensorCat
