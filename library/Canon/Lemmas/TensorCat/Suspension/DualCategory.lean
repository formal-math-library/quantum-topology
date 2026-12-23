/-
Module functors into a module category, with their transformations read at a generator.
-/
import Canon.CategoryTheory.Monoidal.Module.SemisimpleCat.Linear
import Canon.Lemmas.CategoryTheory.Bicategory.HomModule.Carrier
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.Suspension.Box
import Canon.Lemmas.TensorCat.Suspension.Extension

/-!
# Categories of module functors as module categories

A generator `x₀` of `X` determines module transformations out of `X` by their component at `x₀`.
So module functors `X ⟶ T`, with these components as morphisms, form a category in the universes
of `T`; a braided `A` acts on it through `T`, and evaluation is a crossed pairing.

## Main definitions

* `TensorCat.Suspension.IsGenerator`: every object is a retract of some `x₀ ⊙ c`.
* `TensorCat.Suspension.HomAt`: the category, `HomAt.module` as a module category.
* `TensorCat.Suspension.HomAt.eval`: evaluation as a pairing, with `HomAt.eval_crossed`.
-/

universe w v u

open CategoryTheory MonoidalCategory MonoidalRightAction Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalRightAction

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace TensorCat.Suspension

open SemisimpleModuleCat

variable {k : Type w} [Field k] {A : Type (max u v)} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  {X T : SemisimpleModuleCat.{v, max u v} k A} {x₀ : X.carrier}

/-- Every object is a retract of `x₀` with some object acting. -/
def IsGenerator (x₀ : X.carrier) : Prop :=
  ∀ x : X.carrier, ∃ (c : A) (i : x ⟶ x₀ ⊙ᵣ c) (r : x₀ ⊙ᵣ c ⟶ x), i ≫ r = 𝟙 x

/-- Module transformations agree once they agree at a generator. -/
theorem IsGenerator.hom_ext (h : IsGenerator x₀) {F G : X ⟶ T} {η θ : F ⟶ G}
    (e : η.1.app x₀ = θ.1.app x₀) : η = θ := by
  refine Subtype.ext (NatTrans.ext (funext fun x => ?_))
  obtain ⟨c, i, r, hir⟩ := h x
  have hc : ∀ ζ : F ⟶ G, ζ.1.app (x₀ ⊙ᵣ c) =
      δᵣ F.functor x₀ c ≫ ζ.1.app x₀ ⊵ᵣ c ≫ μᵣ G.functor x₀ c := fun ζ => by
    rw [← reassoc_of% (app_act ζ x₀ c)]
    simp
  have hx : ∀ ζ : F ⟶ G, ζ.1.app x = F.functor.map i ≫ ζ.1.app (x₀ ⊙ᵣ c) ≫ G.functor.map r :=
    fun ζ => by
      rw [← ζ.1.naturality, ← Functor.map_comp_assoc, hir, CategoryTheory.Functor.map_id,
        Category.id_comp]
  rw [hx, hx, hc, hc, e]

/-- The inverse of a module transformation with invertible components. -/
def invHom {F G : X ⟶ T} (η : F ⟶ G) [∀ x, IsIso (η.1.app x)] : G ⟶ F :=
  hom₂Mk
    { app := fun x => inv (η.1.app x)
      naturality := fun x y f => by simp }
    fun m c => by
      rw [IsIso.inv_comp_eq, ← Category.assoc, app_act η m c, Category.assoc, ← comp_actionHomLeft,
        IsIso.hom_inv_id, id_actionHomLeft, Category.comp_id]

variable (X T) in
set_option linter.checkUnivs false in
/-- A module functor `X ⟶ T`, as an object of the category of their values at `x₀`. -/
structure HomAt (x₀ : X.carrier) : Type (max u v) where
  /-- The object of a module functor. -/
  of ::
  /-- The module functor. -/
  hom : X ⟶ T

namespace HomAt

/-- The morphisms: components at `x₀` of module transformations. -/
instance category : Category.{v} (HomAt X T x₀) where
  Hom F G := {φ : F.hom.functor.obj x₀ ⟶ G.hom.functor.obj x₀ //
    ∃ η : F.hom ⟶ G.hom, η.1.app x₀ = φ}
  id F := ⟨𝟙 _, 𝟙 F.hom, rfl⟩
  comp φ ψ := ⟨φ.1 ≫ ψ.1, φ.2.choose ≫ ψ.2.choose,
    congrArg₂ (· ≫ ·) φ.2.choose_spec ψ.2.choose_spec⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

@[simp]
theorem comp_val {F G H : HomAt X T x₀} (φ : F ⟶ G) (ψ : G ⟶ H) : (φ ≫ ψ).1 = φ.1 ≫ ψ.1 := rfl

@[simp]
theorem id_val (F : HomAt X T x₀) : Subtype.val (𝟙 F : F ⟶ F) = 𝟙 (F.hom.functor.obj x₀) := rfl

@[ext]
theorem hom_ext {F G : HomAt X T x₀} {φ ψ : F ⟶ G} (h : φ.1 = ψ.1) : φ = ψ := Subtype.ext h

/-- A module transformation as a morphism. -/
abbrev mk {F G : HomAt X T x₀} (η : F.hom ⟶ G.hom) : F ⟶ G := ⟨η.1.app x₀, η, rfl⟩

/-- The module transformation of a morphism. -/
def lift {F G : HomAt X T x₀} (φ : F ⟶ G) : F.hom ⟶ G.hom := φ.2.choose

@[simp]
theorem lift_app {F G : HomAt X T x₀} (φ : F ⟶ G) : (lift φ).1.app x₀ = φ.1 := φ.2.choose_spec

/-- An isomorphism of module functors as one of objects. -/
@[simps]
def isoMk {F G : HomAt X T x₀} (e : F.hom ≅ G.hom) : F ≅ G where
  hom := mk e.hom
  inv := mk e.inv
  hom_inv_id := Subtype.ext (congrArg (fun η : F.hom ⟶ F.hom => η.1.app x₀) e.hom_inv_id)
  inv_hom_id := Subtype.ext (congrArg (fun η : G.hom ⟶ G.hom => η.1.app x₀) e.inv_hom_id)

instance preadditive : Preadditive (HomAt X T x₀) where
  homGroup F G := ({
    carrier := {φ | ∃ η : F.hom ⟶ G.hom, η.1.app x₀ = φ}
    zero_mem' := ⟨0, rfl⟩
    add_mem' := fun ⟨η, hη⟩ ⟨θ, hθ⟩ => ⟨η + θ, congrArg₂ (· + ·) hη hθ⟩
    smul_mem' := fun r _ ⟨η, hη⟩ => ⟨r • η, congrArg (r • ·) hη⟩ } :
      Submodule k (F.hom.functor.obj x₀ ⟶ G.hom.functor.obj x₀)).addCommGroup
  add_comp _ _ _ _ _ _ := Subtype.ext (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := Subtype.ext (Preadditive.comp_add _ _ _ _ _ _)

instance linear : Linear k (HomAt X T x₀) where
  homModule F G := ({
    carrier := {φ | ∃ η : F.hom ⟶ G.hom, η.1.app x₀ = φ}
    zero_mem' := ⟨0, rfl⟩
    add_mem' := fun ⟨η, hη⟩ ⟨θ, hθ⟩ => ⟨η + θ, congrArg₂ (· + ·) hη hθ⟩
    smul_mem' := fun r _ ⟨η, hη⟩ => ⟨r • η, congrArg (r • ·) hη⟩ } :
      Submodule k (F.hom.functor.obj x₀ ⟶ G.hom.functor.obj x₀)).module
  smul_comp _ _ _ _ _ _ := Subtype.ext (Linear.smul_comp _ _ _ _ _ _)
  comp_smul _ _ _ _ _ _ := Subtype.ext (Linear.comp_smul _ _ _ _ _ _)

variable (X T x₀) in
/-- The comparison with the category of module functors. -/
@[simps]
def ofHomCat : Bicategory.HomCat X T ⥤ HomAt X T x₀ where
  obj F := of F.hom
  map η := mk η
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

theorem isEquivalence_ofHomCat (hx : IsGenerator x₀) : (ofHomCat X T x₀).IsEquivalence where
  faithful := ⟨fun {_ _ _ _} e => hx.hom_ext (congrArg Subtype.val e)⟩
  full := ⟨fun φ => ⟨lift φ, Subtype.ext (lift_app φ)⟩⟩
  essSurj := ⟨fun G => ⟨⟨G.hom⟩, ⟨Iso.refl _⟩⟩⟩

variable (X T x₀) in
instance : (ofHomCat X T x₀).Additive where
  map_add := Subtype.ext rfl

variable (X T x₀) in
instance : (ofHomCat X T x₀).Linear k where
  map_smul _ _ := Subtype.ext rfl

variable (hx : IsGenerator x₀) (hs : Linear.IsFiniteSemisimple k (X ⟶ T))
include hx hs

theorem isFiniteAbelian : IsFiniteAbelian k (HomAt X T x₀) :=
  have := isEquivalence_ofHomCat (T := T) hx
  have := Bicategory.HomCat.isFiniteAbelian hs
  haveI : (ofHomCat X T x₀).asEquivalence.functor.Additive :=
    inferInstanceAs (ofHomCat X T x₀).Additive
  haveI : (ofHomCat X T x₀).asEquivalence.functor.Linear k :=
    inferInstanceAs ((ofHomCat X T x₀).Linear k)
  IsFiniteAbelian.of_equivalence k (ofHomCat X T x₀).asEquivalence

theorem isSemisimple : IsSemisimple (HomAt X T x₀) :=
  have := isEquivalence_ofHomCat (T := T) hx
  have := Bicategory.HomCat.isSemisimple hs
  IsSemisimple.of_isEquivalence (ofHomCat X T x₀)

omit hx hs

variable [BraidedCategory A]

open Bicategory in
/-- The action through the target. -/
@[instance_reducible]
def action : MonoidalRightAction A (HomAt X T x₀) where
  actionObj F c := of (F.hom ≫ actHom T c)
  actionHomLeft {F G} φ c := ⟨φ.1 ⊵ᵣ c, lift φ ▷ actHom T c, by
    change (lift φ).1.app x₀ ⊵ᵣ c = _
    rw [lift_app]⟩
  actionHomRight F {c c'} g := ⟨F.hom.functor.obj x₀ ⊴ᵣ g, F.hom ◁ actMap T g, rfl⟩
  actionHom {c c' F G} φ g := ⟨φ.1 ⊙ᵣₘ g, F.hom ◁ actMap T g ≫ lift φ ▷ actHom T c', by
    change F.hom.functor.obj x₀ ⊴ᵣ g ≫ (lift φ).1.app x₀ ⊵ᵣ c' = _
    rw [lift_app, actionHom_def']⟩
  actionAssocIso F c c' :=
    haveI : ∀ t : T.carrier, IsIso ((actAssoc T c c').1.app t) := fun t =>
      inferInstanceAs (IsIso (αᵣ t c c').hom)
    { hom := ⟨(αᵣ (F.hom.functor.obj x₀) c c').hom,
        F.hom ◁ actAssoc T c c' ≫ (Bicategory.associator _ _ _).inv, by
          exact Category.comp_id _⟩
      inv := ⟨(αᵣ (F.hom.functor.obj x₀) c c').inv,
        (Bicategory.associator _ _ _).hom ≫ F.hom ◁ invHom (actAssoc T c c'), by
          refine (Category.id_comp _).trans ?_
          exact IsIso.Iso.inv_hom _⟩
      hom_inv_id := Subtype.ext (Iso.hom_inv_id _)
      inv_hom_id := Subtype.ext (Iso.inv_hom_id _) }
  actionUnitIso F :=
    haveI : ∀ t : T.carrier, IsIso ((actUnit T).1.app t) := fun t =>
      inferInstanceAs (IsIso (ρᵣ t).hom)
    { hom := ⟨(ρᵣ (F.hom.functor.obj x₀)).hom,
        F.hom ◁ actUnit T ≫ (Bicategory.rightUnitor _).hom, by
          exact Category.comp_id _⟩
      inv := ⟨(ρᵣ (F.hom.functor.obj x₀)).inv,
        (Bicategory.rightUnitor _).inv ≫ F.hom ◁ invHom (actUnit T), by
          refine (Category.id_comp _).trans ?_
          exact IsIso.Iso.inv_hom _⟩
      hom_inv_id := Subtype.ext (Iso.hom_inv_id _)
      inv_hom_id := Subtype.ext (Iso.inv_hom_id _) }
  actionHom_def φ g := Subtype.ext (actionHom_def φ.1 g)
  id_actionHomLeft c F := Subtype.ext (id_actionHomLeft c _)
  actionHomRight_id c F := Subtype.ext (actionHomRight_id c _)
  actionAssocIso_hom_naturality f g h := Subtype.ext (actionAssocIso_hom_naturality f.1 g h)
  actionUnitIso_hom_naturality f := Subtype.ext (actionUnitIso_hom_naturality f.1)
  actionHom_comp f₁ f₂ g₁ g₂ := Subtype.ext (actionHom_comp f₁.1 f₂.1 g₁ g₂)
  actionHomRight_whiskerRight g c F := Subtype.ext (actionHomRight_whiskerRight g c _)
  whiskerRight_actionHomLeft c _ _ g F := Subtype.ext (whiskerRight_actionHomLeft c g _)
  actionHom_associator c c' c'' F := Subtype.ext (actionHom_associator c c' c'' _)
  actionHom_leftUnitor c F := Subtype.ext (actionHom_leftUnitor c _)
  actionHom_rightUnitor c F := Subtype.ext (actionHom_rightUnitor c _)

theorem isLinearRightAction :
    letI := action (X := X) (T := T) (x₀ := x₀)
    IsLinearRightAction k A (HomAt X T x₀) :=
  letI := action (X := X) (T := T) (x₀ := x₀)
  { add_actionHomLeft := fun f g c =>
      Subtype.ext (IsLinearRightAction.add_actionHomLeft (k := k) f.1 g.1 c)
    smul_actionHomLeft := fun r {_ _} f c =>
      Subtype.ext (IsLinearRightAction.smul_actionHomLeft (k := k) r f.1 c)
    actionHomRight_add := fun F {_ _} f g =>
      Subtype.ext (IsLinearRightAction.actionHomRight_add (k := k)
        (F.hom.functor.obj x₀) f g)
    actionHomRight_smul := fun r F {_ _} f =>
      Subtype.ext (IsLinearRightAction.actionHomRight_smul (k := k) r
        (F.hom.functor.obj x₀) f) }

variable (X T) in
/-- The module category of module functors `X ⟶ T`. -/
def module (x₀ : X.carrier) (hx : IsGenerator x₀) (hs : Linear.IsFiniteSemisimple k (X ⟶ T)) :
    SemisimpleModuleCat.{v, max u v} k A where
  carrier := HomAt X T x₀
  action := action
  isFiniteAbelian := isFiniteAbelian hx hs
  isSemisimple := isSemisimple hx hs
  isLinearRightAction := isLinearRightAction

variable (hx : IsGenerator x₀) (hs : Linear.IsFiniteSemisimple k (X ⟶ T))

/-- An object as a module functor. -/
abbrev fn (F : (module X T x₀ hx hs).carrier) : X ⟶ T := HomAt.hom F

/-- Evaluation, as module functors indexed by the category of module functors. -/
def evalData : Multi.SliceData (ActionShape.leaf (module X T x₀ hx hs)) X T where
  F := fn hx hs
  map φ := lift φ
  map_id F := hx.hom_ext (lift_app _)
  map_comp φ ψ := hx.hom_ext ((lift_app _).trans
    (congrArg₂ (· ≫ ·) (lift_app φ) (lift_app ψ)).symm)
  slot _ _ _ := Iso.refl _
  slot_natural _ {F G} φ c := hx.hom_ext <|
    (Category.comp_id _).trans ((lift_app _).trans
      ((congrArg (fun t => t ⊵ᵣ c) (lift_app φ)).symm.trans (Category.id_comp _).symm))
  slot_naturalA _ F {c c'} g := hx.hom_ext <|
    (Category.comp_id _).trans ((lift_app _).trans (Category.id_comp _).symm)
  slot_assoc _ F c c' := hx.hom_ext <| by
    have h := lift_app ((module X T x₀ hx hs).action.actionAssocIso F c c').hom
    refine Eq.trans ?_ (congrArg (· ≫ _) h).symm
    refine (Category.id_comp _).trans ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) ?_))
    exact (((congrArg (𝟙 _ ≫ ·) ((congrArg (· ≫ 𝟙 _) (id_actionHomLeft _ _)).trans
      (Category.id_comp _))).trans (Category.id_comp _))).symm
  slot_unit _ F := hx.hom_ext <|
    (Category.id_comp _).trans ((Category.comp_id _).trans
      (lift_app ((module X T x₀ hx hs).action.actionUnitIso F).hom).symm)
  map_rel {F G f g h r} hr := hx.hom_ext <|
    (lift_app h).trans ((congrArg Subtype.val hr).trans
      (congrArg₂ (fun a b => a + r • b) (lift_app f) (lift_app g)).symm)

/-- Evaluation `(x, F) ↦ F x`. -/
def eval : Pairing X (module X T x₀ hx hs) T := (evalData hx hs).toMulti

theorem eval_crossed : (eval hx hs).Crossed := (evalData hx hs).toMulti_crossed

theorem eval_obj (x : X.carrier) (F : (module X T x₀ hx hs).carrier) :
    (eval hx hs).functor.obj (x, F) = (fn hx hs F).functor.obj x := by
  change (evalData hx hs).functor.obj (x, F) = _
  rfl

end HomAt

end TensorCat.Suspension

end
