/-
Functors of several variables commuting with the actions of a monoidal category.
-/
import Canon.Lemmas.TensorCat.Suspension.ModuleHom

/-!
# Multilinear functors into module categories

An action shape is a category with a family of actions of `A` and a linearity relation on parallel
morphisms, such as a product of module categories with its actions on the factors. A multilinear
functor from a shape into a module category is linear for the relation and carries each action to
the action of the target. A module functor transports them, and so a multilinear functor `Φ` into
`P` gives for each `T` the functor from module functors `P ⟶ T` to multilinear functors into `T`.

## Main definitions

* `TensorCat.Suspension.ActionShape`, `TensorCat.Suspension.Multi`: shapes and multilinear
  functors, the latter forming a category.
* `TensorCat.Suspension.Multi.push`, `TensorCat.Suspension.Multi.restrict`: transport along module
  functors.
* `TensorCat.Suspension.Multi.IsDense`, `TensorCat.Suspension.Multi.Lifts`: restriction is fully
  faithful, and a multilinear functor is a restriction.
* `TensorCat.Suspension.ActionShape.leaf`, `TensorCat.Suspension.Multi.ofHom`: one variable.
-/

universe w v u v₁ u₁

open CategoryTheory MonoidalCategory MonoidalRightAction Functor.OplaxRightLinear

open scoped MonoidalRightAction

namespace TensorCat.Suspension

open SemisimpleModuleCat

variable (k : Type w) [Field k] (A : Type u₁) [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]

set_option linter.checkUnivs false in
/-- A category with a family of actions of `A` and a relation singling out the equations
`h = f + c • g` that are linear in one variable. -/
structure ActionShape where
  /-- The category of arguments. -/
  I : Type u
  /-- The category structure. -/
  [category : Category.{v} I]
  /-- The names of the variables. -/
  S : Type
  /-- The action in each variable. -/
  act : S → MonoidalRightAction A I
  /-- The equations `h = f + c • g` in one variable. -/
  rel : ∀ {i j : I}, (i ⟶ j) → (i ⟶ j) → k → (i ⟶ j) → Prop

variable {k A}

namespace ActionShape

/-- The category structure of a shape. -/
instance (Sh : ActionShape.{w, v, u} k A) : Category.{v} Sh.I := Sh.category

variable (Sh : ActionShape.{w, v, u} k A) (s : Sh.S)

/-- The argument `i` with `c` acting in the variable `s`. -/
abbrev obj (i : Sh.I) (c : A) : Sh.I := (Sh.act s).actionObj i c

/-- A morphism of arguments with `c` acting in the variable `s`. -/
abbrev map {i i' : Sh.I} (f : i ⟶ i') (c : A) : Sh.obj s i c ⟶ Sh.obj s i' c :=
  (Sh.act s).actionHomLeft f c

/-- A morphism of `A` acting in the variable `s`. -/
abbrev mapA (i : Sh.I) {c c' : A} (g : c ⟶ c') : Sh.obj s i c ⟶ Sh.obj s i c' :=
  (Sh.act s).actionHomRight i g

/-- The associator of the action in the variable `s`. -/
abbrev assoc (i : Sh.I) (c c' : A) : Sh.obj s i (c ⊗ c') ≅ Sh.obj s (Sh.obj s i c) c' :=
  (Sh.act s).actionAssocIso i c c'

/-- The unitor of the action in the variable `s`. -/
abbrev unit (i : Sh.I) : Sh.obj s i (𝟙_ A) ≅ i := (Sh.act s).actionUnitIso i

end ActionShape

/-- A functor from a shape into a module category, linear and commuting with the actions in each
variable. -/
structure Multi (Sh : ActionShape.{w, v, u} k A) (T : SemisimpleModuleCat.{v, u} k A) where
  /-- The underlying functor. -/
  functor : Sh.I ⥤ T.carrier
  /-- The lineator of each variable. -/
  lin (s : Sh.S) (i : Sh.I) (c : A) : functor.obj (Sh.obj s i c) ≅ functor.obj i ⊙ᵣ c
  lin_natural (s : Sh.S) {i i' : Sh.I} (f : i ⟶ i') (c : A) :
    functor.map (Sh.map s f c) ≫ (lin s i' c).hom = (lin s i c).hom ≫ functor.map f ⊵ᵣ c
  lin_naturalA (s : Sh.S) (i : Sh.I) {c c' : A} (g : c ⟶ c') :
    functor.map (Sh.mapA s i g) ≫ (lin s i c').hom = (lin s i c).hom ≫ functor.obj i ⊴ᵣ g
  lin_assoc (s : Sh.S) (i : Sh.I) (c c' : A) :
    (lin s i (c ⊗ c')).hom ≫ (αᵣ (functor.obj i) c c').hom =
      functor.map (Sh.assoc s i c c').hom ≫ (lin s (Sh.obj s i c) c').hom ≫
        (lin s i c).hom ⊵ᵣ c'
  lin_unit (s : Sh.S) (i : Sh.I) :
    (lin s i (𝟙_ A)).hom ≫ (ρᵣ (functor.obj i)).hom = functor.map (Sh.unit s i).hom
  map_rel {i j : Sh.I} {f g h : i ⟶ j} {r : k} (hr : Sh.rel f g r h) :
    functor.map h = functor.map f + r • functor.map g

namespace Multi

attribute [reassoc] lin_natural lin_naturalA

variable {Sh : ActionShape.{w, v, u} k A} {P T T' : SemisimpleModuleCat.{v, u} k A}

/-- A transformation of multilinear functors commuting with the lineators. -/
@[ext]
structure Hom (Φ Ψ : Multi Sh T) where
  /-- The underlying transformation. -/
  nat : Φ.functor ⟶ Ψ.functor
  comm (s : Sh.S) (i : Sh.I) (c : A) :
    nat.app (Sh.obj s i c) ≫ (Ψ.lin s i c).hom = (Φ.lin s i c).hom ≫ nat.app i ⊵ᵣ c

attribute [reassoc] Hom.comm

/-- Multilinear functors form a category. -/
instance : Category (Multi Sh T) where
  Hom := Hom
  id Φ := { nat := 𝟙 _, comm := fun s i c => by simp }
  comp η θ :=
    { nat := η.nat ≫ θ.nat
      comm := fun s i c => by simp [θ.comm, η.comm_assoc] }

@[simp]
theorem id_nat (Φ : Multi Sh T) : Hom.nat (𝟙 Φ) = 𝟙 Φ.functor := rfl

@[simp]
theorem comp_nat {Φ Ψ Ω : Multi Sh T} (η : Φ ⟶ Ψ) (θ : Ψ ⟶ Ω) :
    Hom.nat (η ≫ θ) = η.nat ≫ θ.nat := rfl

@[ext]
theorem hom_ext {Φ Ψ : Multi Sh T} {η θ : Φ ⟶ Ψ} (h : ∀ i, η.nat.app i = θ.nat.app i) : η = θ :=
  Hom.ext (NatTrans.ext (funext h))

/-- An isomorphism of multilinear functors from one of the underlying functors. -/
@[simps]
def isoMk {Φ Ψ : Multi Sh T} (e : Φ.functor ≅ Ψ.functor) (comm : ∀ (s : Sh.S) (i : Sh.I) (c : A),
    e.hom.app (Sh.obj s i c) ≫ (Ψ.lin s i c).hom = (Φ.lin s i c).hom ≫ e.hom.app i ⊵ᵣ c) :
    Φ ≅ Ψ where
  hom := { nat := e.hom, comm := comm }
  inv :=
    { nat := e.inv
      comm := fun s i c => by
        rw [← cancel_epi (e.hom.app (Sh.obj s i c)), reassoc_of% (comm s i c)]
        simp [← comp_actionHomLeft] }
  hom_inv_id := by ext i; exact e.hom_inv_id_app i
  inv_hom_id := by ext i; exact e.inv_hom_id_app i

@[reassoc]
theorem hom_inv_app {Φ Ψ : Multi Sh T} (e : Φ ≅ Ψ) (i : Sh.I) :
    e.hom.nat.app i ≫ e.inv.nat.app i = 𝟙 _ := by
  rw [← NatTrans.comp_app, ← comp_nat, e.hom_inv_id]; rfl

@[reassoc]
theorem inv_hom_app {Φ Ψ : Multi Sh T} (e : Φ ≅ Ψ) (i : Sh.I) :
    e.inv.nat.app i ≫ e.hom.nat.app i = 𝟙 _ := by
  rw [← NatTrans.comp_app, ← comp_nat, e.inv_hom_id]; rfl

/-- A multilinear functor followed by a module functor. -/
@[simps]
def pushObj (F : T ⟶ T') (Φ : Multi Sh T) : Multi Sh T' where
  functor := Φ.functor ⋙ F.functor
  lin s i c := F.functor.mapIso (Φ.lin s i c) ≪≫ lineator F (Φ.functor.obj i) c
  lin_natural s _ _ f c := by
    simp [← Functor.map_comp_assoc, Φ.lin_natural, δᵣ_naturality_left]
  lin_naturalA s i _ _ g := by
    simp [← Functor.map_comp_assoc, Φ.lin_naturalA, δᵣ_naturality_right]
  lin_assoc s i c c' := by
    have h := congrArg F.functor.map (Φ.lin_assoc s i c c')
    simp only [Functor.map_comp] at h
    simp only [Iso.trans_hom, Functor.mapIso_hom, lineator_hom, Category.assoc, Functor.comp_obj,
      Functor.comp_map, comp_actionHomLeft, δᵣ_associativity, reassoc_of% h,
      δᵣ_naturality_left_assoc]
  lin_unit s i := by
    simp [← Functor.map_comp, Φ.lin_unit]
  map_rel hr := by
    simp only [Functor.comp_map, Φ.map_rel hr, hom_map_add_smul]

/-- Transport of multilinear functors along a module functor. -/
@[simps]
def push (F : T ⟶ T') : Multi Sh T ⥤ Multi Sh T' where
  obj := pushObj F
  map η :=
    { nat := Functor.whiskerRight η.nat F.functor
      comm := fun s i c => by
        change F.functor.map (η.nat.app (Sh.obj s i c)) ≫ F.functor.map (_ : _ ⟶ _) ≫
            δᵣ F.functor _ c = (F.functor.map (_ : _ ⟶ _) ≫ δᵣ F.functor _ c) ≫
          F.functor.map (η.nat.app i) ⊵ᵣ c
        rw [← Functor.map_comp_assoc, η.comm, Functor.map_comp, Category.assoc, Category.assoc,
          δᵣ_naturality_left] }

/-- A module transformation transports to multilinear functors. -/
@[simps]
def pushMap {F G : T ⟶ T'} (η : F ⟶ G) (Φ : Multi Sh T) : pushObj F Φ ⟶ pushObj G Φ where
  nat := Functor.whiskerLeft Φ.functor η.1
  comm s i c := by
    change η.1.app _ ≫ G.functor.map (Φ.lin s i c).hom ≫ δᵣ G.functor _ c =
      (F.functor.map (Φ.lin s i c).hom ≫ δᵣ F.functor _ c) ≫ η.1.app _ ⊵ᵣ c
    rw [← reassoc_of% (η.1.naturality (Φ.lin s i c).hom), app_act η, Category.assoc]

/-- Transport along a composite is the composite of the transports. -/
def pushComp {T'' : SemisimpleModuleCat.{v, u} k A} (F : T ⟶ T') (G : T' ⟶ T'')
    (Φ : Multi Sh T) : pushObj (F ≫ G) Φ ≅ pushObj G (pushObj F Φ) :=
  isoMk (Iso.refl _) fun s i c => by
    change 𝟙 _ ≫ G.functor.map (F.functor.map (Φ.lin s i c).hom ≫ δᵣ F.functor _ c) ≫
        δᵣ G.functor _ c = (G.functor.map (F.functor.map (Φ.lin s i c).hom) ≫
          G.functor.map (δᵣ F.functor _ c) ≫ δᵣ G.functor _ c) ≫ 𝟙 _ ⊵ᵣ c
    simp

/-- Transport along the identity does nothing. -/
def pushId (Φ : Multi Sh T) : pushObj (𝟙 T) Φ ≅ Φ :=
  isoMk (Iso.refl _) fun s i c => by
    change 𝟙 _ ≫ (Φ.lin s i c).hom = ((Φ.lin s i c).hom ≫ 𝟙 _) ≫ 𝟙 _ ⊵ᵣ c
    simp

/-- Restriction of the module functors out of `P` along a multilinear functor into `P`. -/
@[simps]
def restrict (Φ : Multi Sh P) (T : SemisimpleModuleCat.{v, u} k A) : (P ⟶ T) ⥤ Multi Sh T where
  obj F := pushObj F Φ
  map η := pushMap η Φ

/-- Restriction along `Φ` is fully faithful, for every target. -/
structure IsDense (Φ : Multi Sh P) : Prop where
  faithful (T : SemisimpleModuleCat.{v, u} k A) : (Φ.restrict T).Faithful
  full (T : SemisimpleModuleCat.{v, u} k A) : (Φ.restrict T).Full

/-- A multilinear functor into `T` is a restriction along `Φ`. -/
def Lifts (Φ : Multi Sh P) (Θ : Multi Sh T) : Prop := ∃ F : P ⟶ T, Nonempty (pushObj F Φ ≅ Θ)

/-- A module transformation out of a dense `Φ` is determined on it. -/
theorem IsDense.hom_ext {Φ : Multi Sh P} (h : Φ.IsDense) {F G : P ⟶ T} {η θ : F ⟶ G}
    (he : ∀ i, η.1.app (Φ.functor.obj i) = θ.1.app (Φ.functor.obj i)) : η = θ :=
  (h.faithful T).map_injective (Multi.hom_ext he)

/-- The module transformation with given restriction along a dense `Φ`. -/
noncomputable def IsDense.lift {Φ : Multi Sh P} (h : Φ.IsDense) {F G : P ⟶ T}
    (t : pushObj F Φ ⟶ pushObj G Φ) : F ⟶ G :=
  have := h.full T
  (Φ.restrict T).preimage t

@[simp]
theorem IsDense.lift_app {Φ : Multi Sh P} (h : Φ.IsDense) {F G : P ⟶ T}
    (t : pushObj F Φ ⟶ pushObj G Φ) (i : Sh.I) :
    (h.lift t).1.app (Φ.functor.obj i) = t.nat.app i :=
  have := h.full T
  congrArg (fun s : pushObj F Φ ⟶ pushObj G Φ => s.nat.app i) ((Φ.restrict T).map_preimage t)

/-- The module isomorphism with given restriction along a dense `Φ`. -/
@[simps]
noncomputable def IsDense.liftIso {Φ : Multi Sh P} (h : Φ.IsDense) {F G : P ⟶ T}
    (t : pushObj F Φ ≅ pushObj G Φ) : F ≅ G where
  hom := h.lift t.hom
  inv := h.lift t.inv
  hom_inv_id := h.hom_ext fun i => by
    change (h.lift t.hom).1.app _ ≫ (h.lift t.inv).1.app _ = 𝟙 _
    rw [lift_app, lift_app]
    exact hom_inv_app t i
  inv_hom_id := h.hom_ext fun i => by
    change (h.lift t.inv).1.app _ ≫ (h.lift t.hom).1.app _ = 𝟙 _
    rw [lift_app, lift_app]
    exact inv_hom_app t i

end Multi

/-- The shape of one module category. -/
@[reducible]
def ActionShape.leaf (X : SemisimpleModuleCat.{v, u} k A) : ActionShape.{w, v, u} k A where
  I := X.carrier
  S := Unit
  act _ := X.action
  rel f g r h := h = f + r • g

namespace Multi

variable {X T : SemisimpleModuleCat.{v, u} k A}

/-- A module functor as a multilinear functor of one variable. -/
def ofHom (F : X ⟶ T) : Multi (ActionShape.leaf X) T where
  functor := F.functor
  lin _ x c := lineator F x c
  lin_natural _ _ _ f c := δᵣ_naturality_left F.functor f c
  lin_naturalA _ x _ _ g := δᵣ_naturality_right F.functor x g
  lin_assoc _ x c c' := δᵣ_associativity F.functor x c c'
  lin_unit _ x := δᵣ_unitality_hom F.functor x
  map_rel hr := by
    obtain rfl := hr
    exact hom_map_add_smul F _ _ _

/-- A multilinear functor of one variable as a module functor. -/
def toHom (Θ : Multi (ActionShape.leaf X) T) : X ⟶ T :=
  homMk Θ.functor (fun x c => Θ.lin () x c) (fun x _ _ g => Θ.lin_naturalA () x g)
    (fun f c => Θ.lin_natural () f c) (fun x c c' => Θ.lin_assoc () x c c')
    (fun x => Θ.lin_unit () x) (fun _ _ _ => Θ.map_rel rfl)

variable (X) in
/-- The identity as a multilinear functor of one variable. -/
def leafProbe : Multi (ActionShape.leaf X) X := ofHom (𝟙 X)

theorem isDense_leafProbe : (leafProbe X).IsDense where
  faithful T := ⟨fun {F G η θ} h => Subtype.ext (NatTrans.ext (funext fun x =>
    congrArg (fun t : pushObj F (leafProbe X) ⟶ pushObj G (leafProbe X) => t.nat.app x) h))⟩
  full T := ⟨fun {F G} t => ⟨hom₂Mk
      { app := fun x => t.nat.app x, naturality := fun _ _ f => t.nat.naturality f }
      fun (x : X.carrier) c => by
        have h : t.nat.app (x ⊙ᵣ c) ≫ G.functor.map (𝟙 _) ≫ δᵣ G.functor x c =
            (F.functor.map (𝟙 _) ≫ δᵣ F.functor x c) ≫ t.nat.app x ⊵ᵣ c := t.comm () x c
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at h
        exact (congrArg (_ ≫ ·) (Category.id_comp _).symm).trans
          (h.trans (congrArg (· ≫ _) (Category.id_comp _))),
    Multi.hom_ext fun x => rfl⟩⟩

theorem lifts_leafProbe (Θ : Multi (ActionShape.leaf X) T) : (leafProbe X).Lifts Θ :=
  ⟨toHom Θ, ⟨isoMk (Iso.refl _) fun _ x c => by
    change 𝟙 _ ≫ (Θ.lin () x c).hom =
      (Θ.functor.map (𝟙 _) ≫ (Θ.lin () x c).hom) ≫ 𝟙 _ ⊵ᵣ c
    rw [CategoryTheory.Functor.map_id, id_actionHomLeft, Category.id_comp]
    exact (Category.comp_id _).symm⟩⟩

end Multi

end TensorCat.Suspension
