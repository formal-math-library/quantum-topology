/-
Profunctors with strip actions are module endofunctors.
-/
import Canon.Lemmas.TensorCat.BoundaryStrip.LaxLineator
import Canon.Lemmas.TensorCat.BoundaryStrip.Representable
import Canon.Lemmas.TensorCat.ModuleCategory
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.TensorCat.ModuleEnd

/-!
# Modules over boundary strips

Let `C` act on `M`. A strip action on a profunctor `P : M ⥤ Mᵒᵖ ⥤ ModuleCat k` is a family of
linear maps `P a b ⟶ P (X ⊙ₗ a) (X ⊙ₗ b)`, one for every object `X` of `C`, natural in `a` and
`b`, dinatural in `X` and coherent with the constraints of the action: what a module over the
algebra of strips along a boundary with labels in `M` is.

* `TensorCat.BoundaryStrip.StripAction`: the data.
* `TensorCat.BoundaryStrip.StripAction.congr`: transport along an isomorphism of profunctors.
* `TensorCat.BoundaryStrip.homAction`: the action on `(b, a) ↦ Hom(b, F a)` of a lax module
  functor `F`.
* `TensorCat.BoundaryStrip.StripAction.toLax`: conversely, such an action makes `F` a lax module
  functor, and `toLax_σ` says that it is the action of that structure.
* `TensorCat.BoundaryStrip.exists_iso_comp_linearYoneda`: linear profunctors with
  finite-dimensional values on a finite semisimple category are `(b, a) ↦ Hom(b, F a)`.
* `TensorCat.BoundaryStrip.StripAction.exists_moduleEnd`: every linear finite-dimensional
  profunctor with a strip action is that of a module endofunctor.
* `TensorCat.BoundaryStrip.homOfNat`: natural transformations that commute with the strip actions
  are the morphisms of module endofunctors.
-/

universe w v u v' u'

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction Opposite
open Functor.LaxLeftLinear

noncomputable section

namespace TensorCat.BoundaryStrip

variable (k : Type w) [Field k] (C : Type u') [Category.{v'} C] [MonoidalCategory C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]

/-- The data of an action of the boundary strips on a profunctor. -/
structure StripAction (P : M ⥤ Mᵒᵖ ⥤ ModuleCat.{v} k) where
  /-- The map of a strip with the object `X` across it. -/
  σ (X : C) (a b : M) : (P.obj a).obj (op b) →ₗ[k] (P.obj (X ⊙ₗ a)).obj (op (X ⊙ₗ b))
  σ_left (X : C) {a a' : M} (f : a ⟶ a') (b : M) (y : (P.obj a).obj (op b)) :
    σ X a' b ((P.map f).app (op b) y) = (P.map (X ⊴ₗ f)).app _ (σ X a b y)
  σ_right (X : C) (a : M) {b b' : M} (f : b ⟶ b') (y : (P.obj a).obj (op b')) :
    σ X a b ((P.obj a).map f.op y) = (P.obj (X ⊙ₗ a)).map (X ⊴ₗ f).op (σ X a b' y)
  σ_slide {X Y : C} (φ : X ⟶ Y) (a b : M) (y : (P.obj a).obj (op b)) :
    (P.map (φ ⊵ₗ a)).app _ (σ X a b y) = (P.obj (Y ⊙ₗ a)).map (φ ⊵ₗ b).op (σ Y a b y)
  σ_tensor (X Y : C) (a b : M) (y : (P.obj a).obj (op b)) :
    (P.map (αₗ X Y a).hom).app _ (σ (X ⊗ Y) a b y) =
      (P.obj (X ⊙ₗ Y ⊙ₗ a)).map (αₗ X Y b).hom.op (σ X _ _ (σ Y a b y))
  σ_unit (a b : M) (y : (P.obj a).obj (op b)) :
    (P.map (λₗ[C] a).hom).app _ (σ (𝟙_ C) a b y) = (P.obj a).map (λₗ[C] b).hom.op y

variable {k C}

section Transport

variable {P Q : M ⥤ Mᵒᵖ ⥤ ModuleCat.{v} k}

omit [Preadditive M] [Linear k M] [MonoidalLeftAction C M] in
/-- An isomorphism of profunctors cancels on elements. -/
theorem hom_inv_apply (e : P ≅ Q) (a : M) (b : Mᵒᵖ)
    (y : (P.obj a).obj b) : (e.inv.app a).app b ((e.hom.app a).app b y) = y :=
  ((e.app a).app b).hom_inv_id_apply y

omit [Preadditive M] [Linear k M] [MonoidalLeftAction C M] in
/-- A morphism of profunctors commutes with the maps in the first variable. -/
theorem map_apply (τ : P ⟶ Q) {a a' : M} (f : a ⟶ a') (b : Mᵒᵖ) (y : (P.obj a).obj b) :
    (τ.app a').app b ((P.map f).app b y) = (Q.map f).app b ((τ.app a).app b y) :=
  congrArg (fun t => t y) (congrArg (fun t => ModuleCat.Hom.hom (NatTrans.app t b))
    (τ.naturality f))

omit [Preadditive M] [Linear k M] [MonoidalLeftAction C M] in
/-- A morphism of profunctors commutes with the maps in the second variable. -/
theorem obj_map_apply (τ : P ⟶ Q) (a : M) {b b' : Mᵒᵖ} (f : b ⟶ b') (y : (P.obj a).obj b) :
    (τ.app a).app b' ((P.obj a).map f y) = (Q.obj a).map f ((τ.app a).app b y) :=
  congrArg (fun t => t y) (congrArg ModuleCat.Hom.hom ((τ.app a).naturality f))

/-- A strip action transported along an isomorphism of profunctors. -/
def StripAction.congr (S : StripAction k C Q) (e : P ≅ Q) :
    StripAction k C P where
  σ X a b := ((e.inv.app _).app _).hom ∘ₗ S.σ X a b ∘ₗ ((e.hom.app a).app (op b)).hom
  σ_left X {a a'} f b y := by
    change (e.inv.app _).app _ (S.σ X a' b ((e.hom.app a').app _ ((P.map f).app _ y))) =
      (P.map (X ⊴ₗ f)).app _ ((e.inv.app _).app _ (S.σ X a b ((e.hom.app a).app _ y)))
    rw [map_apply e.hom f, ← map_apply e.inv, ← S.σ_left]
  σ_right X a {b b'} f y := by
    change (e.inv.app _).app _ (S.σ X a b ((e.hom.app a).app _ ((P.obj a).map f.op y))) =
      (P.obj _).map (X ⊴ₗ f).op ((e.inv.app _).app _ (S.σ X a b' ((e.hom.app a).app _ y)))
    rw [obj_map_apply e.hom, ← obj_map_apply e.inv, ← S.σ_right]
  σ_slide {X Y} φ a b y := by
    change (P.map (φ ⊵ₗ a)).app _ ((e.inv.app _).app _ (S.σ X a b ((e.hom.app a).app _ y))) =
      (P.obj _).map (φ ⊵ₗ b).op ((e.inv.app _).app _ (S.σ Y a b ((e.hom.app a).app _ y)))
    rw [← map_apply e.inv, ← obj_map_apply e.inv, S.σ_slide]
  σ_tensor X Y a b y := by
    change (P.map (αₗ X Y a).hom).app _
        ((e.inv.app _).app _ (S.σ (X ⊗ Y) a b ((e.hom.app a).app _ y))) =
      (P.obj _).map (αₗ X Y b).hom.op ((e.inv.app _).app _ (S.σ X _ _
        ((e.hom.app _).app _ ((e.inv.app _).app _ (S.σ Y a b ((e.hom.app a).app _ y))))))
    have h : ∀ (a : M) (b : Mᵒᵖ) (z : (Q.obj a).obj b),
        (e.hom.app a).app b ((e.inv.app a).app b z) = z := fun a b z => hom_inv_apply e.symm a b z
    rw [h, ← map_apply e.inv, ← obj_map_apply e.inv, S.σ_tensor]
  σ_unit a b y := by
    change (P.map (λₗ a).hom).app _
        ((e.inv.app _).app _ (S.σ (𝟙_ C) a b ((e.hom.app a).app _ y))) = _
    rw [← map_apply e.inv, S.σ_unit, obj_map_apply e.inv]
    exact congrArg _ (hom_inv_apply e a _ y)

end Transport

section Hom

variable [Preadditive C] [Linear k C] [ActionLinear k C M] (F : M ⥤ M)

/-- Acting on a morphism and composing with the lineator, as a linear map. -/
def lineatorMap [F.LaxLeftLinear C] (X : C) (a b : M) :
    (b ⟶ F.obj a) →ₗ[k] (X ⊙ₗ b ⟶ F.obj (X ⊙ₗ a)) where
  toFun g := X ⊴ₗ g ≫ μₗ F X a
  map_add' g g' := by rw [ActionLinear.actionHomRight_add (k := k), Preadditive.add_comp]
  map_smul' r g := by rw [ActionLinear.actionHomRight_smul, Linear.smul_comp]; rfl

/-- The strip action on `(b, a) ↦ Hom(b, F a)` of a lax module structure on `F`. -/
def homAction [F.LaxLeftLinear C] : StripAction k C (F ⋙ linearYoneda k M) where
  σ X a b := lineatorMap F X a b
  σ_left X {a a'} f b := fun (g : b ⟶ F.obj a) => by
    change X ⊴ₗ (g ≫ F.map f) ≫ μₗ F X a' = (X ⊴ₗ g ≫ μₗ F X a) ≫ F.map (X ⊴ₗ f)
    simp
  σ_right X a {b b'} f := fun (g : b' ⟶ F.obj a) => by
    change X ⊴ₗ (f ≫ g) ≫ μₗ F X a = X ⊴ₗ f ≫ X ⊴ₗ g ≫ μₗ F X a
    simp
  σ_slide {X Y} φ a b := fun (g : b ⟶ F.obj a) => by
    change (X ⊴ₗ g ≫ μₗ F X a) ≫ F.map (φ ⊵ₗ a) = φ ⊵ₗ b ≫ Y ⊴ₗ g ≫ μₗ F Y a
    rw [Category.assoc, ← μₗ_naturality_left, action_exchange_assoc]
  σ_tensor X Y a b := fun (g : b ⟶ F.obj a) => by
    change ((X ⊗ Y) ⊴ₗ g ≫ μₗ F (X ⊗ Y) a) ≫ F.map (αₗ X Y a).hom =
      (αₗ X Y b).hom ≫ X ⊴ₗ (Y ⊴ₗ g ≫ μₗ F Y a) ≫ μₗ F X (Y ⊙ₗ a)
    simp
  σ_unit a b := fun (g : b ⟶ F.obj a) => by
    change ((𝟙_ C) ⊴ₗ g ≫ μₗ F (𝟙_ C) a) ≫ F.map (λₗ[C] a).hom = (λₗ[C] b).hom ≫ g
    rw [Category.assoc, ← μₗ_unitality, ← actionUnitIso_hom_naturality]

omit [Preadditive C] [Linear k C] [ActionLinear k C M] in
/-- A strip action on a hom profunctor is fixed by its values at the identities. -/
theorem StripAction.σ_eq {F : M ⥤ M} (S : StripAction k C (F ⋙ linearYoneda k M)) (X : C)
    (a : M) {b : M} (g : b ⟶ F.obj a) :
    S.σ X a b g = X ⊴ₗ g ≫ S.σ X a (F.obj a) (𝟙 (F.obj a)) := by
  have h := S.σ_right X a g (𝟙 (F.obj a))
  change S.σ X a b (g ≫ 𝟙 _) = _ at h
  rwa [Category.comp_id] at h

omit [Preadditive C] [Linear k C] [ActionLinear k C M] in
/-- A strip action on a hom profunctor is a lax module structure. -/
@[instance_reducible]
def StripAction.toLax {F : M ⥤ M} (S : StripAction k C (F ⋙ linearYoneda k M)) :
    F.LaxLeftLinear C where
  μₗ X a := S.σ X a (F.obj a) (𝟙 (F.obj a))
  μₗ_naturality_left {X Y} f a := (S.σ_slide f a (F.obj a) (𝟙 _)).symm
  μₗ_naturality_right X {a a'} f := by
    have h := S.σ_left X f (F.obj a) (𝟙 _)
    change S.σ X a' (F.obj a) (𝟙 _ ≫ F.map f) = _ at h
    rw [Category.id_comp, S.σ_eq] at h
    exact h
  μₗ_associativity X Y a := by
    have h := S.σ_tensor X Y a (F.obj a) (𝟙 _)
    rw [S.σ_eq X _ (S.σ Y a (F.obj a) (𝟙 _))] at h
    exact h
  μₗ_unitality a := by
    have h := S.σ_unit a (F.obj a) (𝟙 _)
    change _ = (λₗ _).hom ≫ 𝟙 _ at h
    rw [Category.comp_id] at h
    exact h.symm

/-- The strip action of the lax structure of a strip action is the strip action. -/
theorem StripAction.toLax_σ {F : M ⥤ M} (S : StripAction k C (F ⋙ linearYoneda k M)) (X : C)
    (a : M) {b : M} (g : b ⟶ F.obj a) :
    letI := S.toLax; (homAction F).σ X a b g = S.σ X a b g :=
  (S.σ_eq X a g).symm

end Hom

section Representing

variable [IsAlgClosed k] [IsFiniteAbelian k M] [IsSemisimple M]
  (P : M ⥤ Mᵒᵖ ⥤ ModuleCat.{v} k) [∀ a, (P.obj a).Additive]
  [∀ (a : M) (b : Mᵒᵖ), Module.Finite k ((P.obj a).obj b)]
  (hP : ∀ (a : M) {b b' : M} (r : k) (f : b ⟶ b'),
    (P.obj a).map (r • f).op = r • (P.obj a).map f.op)

include hP in
/-- **Linear profunctors with finite-dimensional values are hom profunctors.** -/
theorem exists_iso_comp_linearYoneda :
    ∃ F : M ⥤ M, Nonempty (F ⋙ linearYoneda k M ≅ P) := by
  choose R x hx using fun a => exists_representing k (P.obj a) (hP a)
  have hR : ∀ a, (linearYoneda k M).essImage (P.obj a) := fun a => by
    refine ⟨R a, ⟨NatIso.ofComponents (fun b => (LinearEquiv.ofBijective
      (pullLinear k (P.obj a) (hP a) (x a) b.unop) (hx a b.unop)).toModuleIso) ?_⟩⟩
    intro b b' f
    refine ModuleCat.hom_ext (LinearMap.ext fun (g : b.unop ⟶ R a) => ?_)
    change (P.obj a).map (f.unop ≫ g).op (x a) = (P.obj a).map f ((P.obj a).map g.op (x a))
    rw [op_comp, Functor.map_comp]
    rfl
  let F : M ⥤ M :=
    { obj := fun a => (hR a).witness
      map := fun {a a'} f => (linearYoneda k M).preimage
        ((hR a).getIso.hom ≫ P.map f ≫ (hR a').getIso.inv)
      map_id := fun a => (linearYoneda k M).map_injective (by simp)
      map_comp := fun f g => (linearYoneda k M).map_injective (by simp) }
  exact ⟨F, ⟨NatIso.ofComponents (fun a => (hR a).getIso) fun {a a'} f => by simp [F]⟩⟩

end Representing

section ModuleEnd

variable [Preadditive C] [Linear k C] [ActionLinear k C M]

/-- A module endofunctor whose hom profunctor, with the strip action of its module structure, is
given. -/
theorem StripAction.exists_moduleEnd [RightRigidCategory C] [IsAlgClosed k] [IsFiniteAbelian k M]
    [IsSemisimple M] {P : M ⥤ Mᵒᵖ ⥤ ModuleCat.{v} k} (S : StripAction k C P) [P.Additive]
    [∀ a, (P.obj a).Additive] [∀ (a : M) (b : Mᵒᵖ), Module.Finite k ((P.obj a).obj b)]
    (hP : ∀ (a : M) {b b' : M} (r : k) (f : b ⟶ b'),
      (P.obj a).map (r • f).op = r • (P.obj a).map f.op)
    (hP' : ∀ {a a' : M} (r : k) (f : a ⟶ a') (b : Mᵒᵖ),
      (P.map (r • f)).app b = r • (P.map f).app b) :
    ∃ (F : ModuleEnd k C M) (e : F.toFunctor ⋙ linearYoneda k M ≅ P),
      ∀ (X : C) (a b : M) (g : b ⟶ F.toFunctor.obj a),
        (e.hom.app _).app _ (X ⊴ₗ g ≫ μₗ F.toFunctor X a) =
          S.σ X a b ((e.hom.app a).app (op b) g) := by
  obtain ⟨F, ⟨e⟩⟩ := exists_iso_comp_linearYoneda P hP
  have hadd : F.Additive := ⟨fun {a a' f g} => (linearYoneda k M).map_injective (by
    rw [← cancel_mono (e.hom.app a')]
    change (F ⋙ linearYoneda k M).map (f + g) ≫ _ = _
    rw [e.hom.naturality, P.map_add, Preadditive.comp_add, ← e.hom.naturality,
      ← e.hom.naturality, ← Preadditive.add_comp]
    refine congrArg (· ≫ e.hom.app a') ?_
    refine NatTrans.ext (funext fun b => ModuleCat.hom_ext (LinearMap.ext fun
      (x : b.unop ⟶ F.obj a) => ?_))
    exact (Preadditive.comp_add _ _ _ x (F.map f) (F.map g)).symm)⟩
  have hlin : F.Linear k := ⟨fun {a a'} f r => (linearYoneda k M).map_injective (by
    refine NatTrans.ext (funext fun b => ModuleCat.hom_ext (LinearMap.ext fun
      (x : b.unop ⟶ F.obj a) => ?_))
    apply ((e.app a').app b).toLinearEquiv.injective
    change (e.hom.app a').app b (x ≫ F.map (r • f)) = (e.hom.app a').app b (x ≫ (r • F.map f))
    have h1 : (e.hom.app a').app b (x ≫ F.map (r • f)) =
        (P.map (r • f)).app b ((e.hom.app a).app b x) := map_apply e.hom (r • f) b x
    have h2 : (e.hom.app a').app b (x ≫ F.map f) =
        (P.map f).app b ((e.hom.app a).app b x) := map_apply e.hom f b x
    rw [h1, hP', Linear.comp_smul]
    exact (congrArg (r • ·) h2.symm).trans (((e.hom.app a').app b).hom.map_smul r _).symm)⟩
  let S' := S.congr e
  let _ := S'.toLax
  let _ := leftLinearOfLax C F
  refine ⟨⟨F, hadd, hlin,
    preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k F, inferInstance⟩, e,
    fun X a b g => ?_⟩
  change (e.hom.app _).app _ ((homAction F).σ X a b g) = _
  rw [S'.toLax_σ]
  exact hom_inv_apply e.symm _ _ _

/-- A natural transformation that commutes with the strip actions of two module endofunctors is a
morphism of module endofunctors. -/
def homOfNat {F G : ModuleEnd k C M}
    (η : F.toFunctor ⋙ linearYoneda k M ⟶ G.toFunctor ⋙ linearYoneda k M)
    (hη : ∀ (X : C) (a b : M) (g : b ⟶ F.toFunctor.obj a),
      (η.app _).app _ (X ⊴ₗ g ≫ μₗ F.toFunctor X a) =
        X ⊴ₗ ((η.app a).app (op b) g : b ⟶ G.toFunctor.obj a) ≫ μₗ G.toFunctor X a) :
    F ⟶ G :=
  let ν : F.toFunctor ⟶ G.toFunctor := ((Functor.FullyFaithful.ofFullyFaithful
    (linearYoneda k M)).whiskeringRight M).preimage η
  have hν : ∀ (a b : M) (g : b ⟶ F.toFunctor.obj a),
      (η.app a).app (op b) g = g ≫ ν.app a := fun a b g => by
    have h : (linearYoneda k M).map (ν.app a) = η.app a :=
      congrArg (fun t : F.toFunctor ⋙ linearYoneda k M ⟶ _ => t.app a)
        (((Functor.FullyFaithful.ofFullyFaithful
          (linearYoneda k M)).whiskeringRight M).map_preimage η)
    rw [← h]
    rfl
  ⟨ν, fun c m => by
    have h := hη c m (F.toFunctor.obj m) (𝟙 _)
    rw [hν, hν, Category.id_comp, actionHomRight_id, Category.id_comp] at h
    rw [← cancel_epi (μₗ F.toFunctor c m), reassoc_of% h]
    simp⟩

end ModuleEnd

end TensorCat.BoundaryStrip
