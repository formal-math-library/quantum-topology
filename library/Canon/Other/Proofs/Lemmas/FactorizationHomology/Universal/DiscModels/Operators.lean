import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.NormalForm

/-!
# Cocones of modules as objects with operators

In normal form the transports, renumberings, splittings and forgettings of a cocone with values in
opposite modules become automorphisms of the functors `X ↦ Hom(X₁ ⊗ ⋯ ⊗ Xᵣ, N)` of its
representing object `N`. The cocones with their transformations embed contravariantly, fully
faithfully, into the objects equipped with such automorphisms.

## Main definitions

* `Canon.ModuleCocone.Operator`: the names of the operators;
* `Canon.ModuleCocone.operation`: the operators of a cocone;
* `Canon.ModuleCocone.OperatorObject`: objects with operators, and their category;
* `Canon.ModuleCocone.toOperatorObject`: the operators of the representing object.

## Main results

* `Canon.ModuleCocone.operation_eq_refl`: operators on no entries are trivial.
-/

open CategoryTheory Limits MonoidalCategory Opposite

noncomputable section

namespace Canon.ModuleCocone

universe w v u uM

attribute [local instance] ModuleActions.linearOpposite

variable {M : Type uM} [TopologicalSpace M]

/-- The names of the operators: transports, renumberings, splittings and forgettings. -/
inductive Operator (o : SurfaceOrientation M) : Type uM
  | transport {r : ℕ} {x y : FundamentalGroupoid (DiscEmbeddings o r)} (p : x ⟶ y)
  | relabel {r : ℕ} (τ : Equiv.Perm (Fin r)) (x : FundamentalGroupoid (DiscEmbeddings o r))
  | fuse (r : ℕ) (x : FundamentalGroupoid (DiscEmbeddings o (r + 1)))
  | unit (r : ℕ) (x : FundamentalGroupoid (DiscEmbeddings o (r + 1)))

/-- The number of entries an operator acts on. -/
def Operator.arity {o : SurfaceOrientation M} : Operator o → ℕ
  | .transport (r := r) _ => r
  | .relabel (r := r) _ _ => r
  | .fuse r _ => r + 2
  | .unit r _ => r

variable (k : Type w) [CommRing k] (A : Type u) [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [Preadditive A] [Linear k A] {o : SurfaceOrientation M}

/-- An object with operators on the maps into it from tensor products of tuples. -/
structure OperatorObject (o : SurfaceOrientation M) where
  /-- The object. -/
  obj : A
  /-- The operators. -/
  operation : ∀ i : Operator o, (DiscTuple.tensorYoneda k A i.arity).obj (op obj) ≅
    (DiscTuple.tensorYoneda k A i.arity).obj (op obj)

variable {k A} in
/-- A map commutes with the operators. -/
def OperatorObject.Commutes {X Y : OperatorObject k A o} (f : X.obj ⟶ Y.obj) : Prop :=
  ∀ i : Operator o, (DiscTuple.tensorYoneda k A i.arity).map f.op ≫ (X.operation i).hom =
    (Y.operation i).hom ≫ (DiscTuple.tensorYoneda k A i.arity).map f.op

instance : Category (OperatorObject k A o) where
  Hom X Y := { f : X.obj ⟶ Y.obj // OperatorObject.Commutes f }
  id X := ⟨𝟙 _, fun i => by simp⟩
  comp f g := ⟨f.1 ≫ g.1, fun i => by
    rw [op_comp, Functor.map_comp, Category.assoc, f.2 i, ← Category.assoc, g.2 i, Category.assoc]⟩
  id_comp f := Subtype.ext (Category.id_comp _)
  comp_id f := Subtype.ext (Category.comp_id _)
  assoc f g h := Subtype.ext (Category.assoc _ _ _)

/-- Forgetting the operators. -/
@[simps]
def OperatorObject.forget : OperatorObject k A o ⥤ A where
  obj X := X.obj
  map f := f.1

instance : (OperatorObject.forget k A (o := o)).Faithful where
  map_injective h := Subtype.ext h

instance : (OperatorObject.forget k A (o := o)).ReflectsIsomorphisms where
  reflects {X Y} f hf := by
    have : IsIso f.1 := hf
    refine ⟨⟨inv f.1, fun i => ?_⟩, Subtype.ext (IsIso.hom_inv_id f.1),
      Subtype.ext (IsIso.inv_hom_id f.1)⟩
    have h : IsIso f.1.op := inferInstance
    rw [show (inv f.1).op = inv f.1.op from op_inv _, Functor.map_inv, IsIso.inv_comp_eq,
      ← Category.assoc, f.2 i, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- Renumbering the entries of maps out of tensor products. -/
abbrev relabelCanonical {r : ℕ} (τ : Equiv.Perm (Fin r)) :
    DiscTuple.tensorYoneda k A r ⋙
        (Functor.whiskeringLeft _ _ _).obj (DiscTuple.relabel A τ) ≅ DiscTuple.tensorYoneda k A r :=
  DiscTuple.tensorYonedaCompIso _ (DiscTuple.tensorRelabelIso r τ)

/-- Merging two entries of maps out of tensor products. -/
abbrev mergeCanonical (r : ℕ) :
    DiscTuple.tensorYoneda k A (r + 1) ⋙ (Functor.whiskeringLeft _ _ _).obj (DiscTuple.merge A r) ≅
      DiscTuple.tensorYoneda k A (r + 2) :=
  DiscTuple.tensorYonedaCompIso _ (DiscTuple.tensorMergeIso r)

/-- The unit among the entries of maps out of tensor products. -/
abbrev unitCanonical (r : ℕ) :
    DiscTuple.tensorYoneda k A (r + 1) ⋙
        (Functor.whiskeringLeft _ _ _).obj (DiscTuple.addUnit A r) ≅ DiscTuple.tensorYoneda k A r :=
  DiscTuple.tensorYonedaCompIso _ (DiscTuple.tensorAddUnitIso r)

variable [BalancedBraided A] [IsLocallyPresentable.{v} A] (e₁ : DiscEmbeddings o 1)
  [∀ r, PathConnectedSpace (DiscEmbeddings o r)]

/-- The normal form after a change of variables which keeps tensor products. -/
def movedNormalForm {r n : ℕ} (Q : (Fin r → A) ⥤ (Fin n → A))
    (c : DiscTuple.tensorYoneda k A n ⋙ (Functor.whiskeringLeft _ _ _).obj Q ≅
      DiscTuple.tensorYoneda k A r) (x : FundamentalGroupoid (DiscEmbeddings o n)) :
    valueAt k A x ⋙ (Functor.whiskeringLeft _ _ _).obj Q ≅
      object k A e₁ ⋙ DiscTuple.tensorYoneda k A r :=
  Functor.isoWhiskerRight (normalForm k A e₁ x) ((Functor.whiskeringLeft _ _ _).obj Q) ≪≫
    Functor.isoWhiskerLeft (object k A e₁) c

/-- The operators of a cocone, in normal form and naturally in the cocone. -/
def operation : ∀ i : Operator o, object k A e₁ ⋙ DiscTuple.tensorYoneda k A i.arity ≅
    object k A e₁ ⋙ DiscTuple.tensorYoneda k A i.arity
  | .transport (x := x) (y := y) p =>
    (normalForm k A e₁ x).symm ≪≫ transportNatIso k A p ≪≫ normalForm k A e₁ y
  | .relabel τ x =>
    (normalForm k A e₁ x).symm ≪≫ (relabelNatIso k A τ x).symm ≪≫
      movedNormalForm k A e₁ _ (relabelCanonical k A τ) _
  | .fuse r x =>
    (normalForm k A e₁ _).symm ≪≫ fuseNatIso k A r x ≪≫
      movedNormalForm k A e₁ _ (mergeCanonical k A r) x
  | .unit r x =>
    (normalForm k A e₁ _).symm ≪≫ unitNatIso k A r x ≪≫
      movedNormalForm k A e₁ _ (unitCanonical k A r) x

/-- The representing object with the operators, contravariantly in the cocone. -/
def toOperatorObject :
    (DiscCoconeCat k A (ModuleCat.{v} k)ᵒᵖ o)ᵒᵖ ⥤ OperatorObject k A o where
  obj σ :=
    { obj := ((object k A e₁).obj σ.unop).unop
      operation := fun i => (operation k A e₁ i).app σ.unop }
  map t := ⟨((object k A e₁).map t.unop).unop, fun i =>
    (operation k A e₁ i).hom.naturality t.unop⟩
  map_id σ := Subtype.ext (congrArg Quiver.Hom.unop ((object k A e₁).map_id σ.unop))
  map_comp s t := Subtype.ext (congrArg Quiver.Hom.unop ((object k A e₁).map_comp t.unop s.unop))

instance : (DiscTuple.tensorYoneda k A 1).Faithful := by
  have e : entry A ⋙ DiscTuple.tensor A 1 ≅ 𝟭 A :=
    Functor.isoWhiskerLeft (entry A) (tensorOneIso A) ≪≫
      NatIso.ofComponents (fun a => eqToIso (entry_obj_zero A a)) fun f => by
        simp [entry, DiscTuple.update]
        erw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
        · rfl
        · simp
  exact Functor.Faithful.of_comp_iso (F := DiscTuple.tensorYoneda k A 1)
    (G := (Functor.whiskeringLeft _ _ _).obj (entry A)) (H := linearYonedaOp k A)
    (Functor.isoWhiskerLeft (linearYonedaOp k A) ((Functor.whiskeringLeft _ _ _).mapIso e ≪≫
      Functor.whiskeringLeftObjIdIso) ≪≫ Functor.rightUnitor _)

variable {k A} in
/-- A transformation in normal form. -/
theorem app_eq_normalForm {σ σ' : DiscCoconeCat k A (ModuleCat.{v} k)ᵒᵖ o} (t : σ ⟶ σ') {r : ℕ}
    (x : FundamentalGroupoid (DiscEmbeddings o r)) :
    (t.app r).app x = (normalForm k A e₁ x).hom.app σ ≫
      (DiscTuple.tensorYoneda k A r).map ((object k A e₁).map t) ≫
        (normalForm k A e₁ x).inv.app σ' := by
  have h := (normalForm k A e₁ x).hom.naturality t
  exact (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·)
    ((normalForm k A e₁ x).hom_inv_id_app σ').symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h).trans (Category.assoc _ _ _))))

instance : (toOperatorObject k A e₁).Faithful where
  map_injective {σ σ' s t} h := Quiver.Hom.unop_inj (DiscCocone.Transformation.ext (funext fun r =>
    NatTrans.ext (funext fun x => by
      rw [app_eq_normalForm e₁ s.unop, app_eq_normalForm e₁ t.unop]
      exact congrArg (fun g => _ ≫ (DiscTuple.tensorYoneda k A r).map g ≫ _)
        (Quiver.Hom.unop_inj (congrArg Subtype.val h)))))

omit [IsLocallyPresentable.{v} A] [BalancedBraided A] [BraidedCategory A] [MonoidalCategory A]
  [Preadditive A] [Linear k A] [∀ r, PathConnectedSpace (DiscEmbeddings o r)] in
/-- Conjugate operators which commute with a map give a square of the operations. -/
theorem conjugate_square {E : Type*} [Category* E] {a b a' b' Va Vb Va' Vb' : E}
    (na : Va ≅ a) (nb : Vb ≅ b) (na' : Va' ≅ a') (nb' : Vb' ≅ b') {φ : Va ⟶ Vb} {φ' : Va' ⟶ Vb'}
    {g : a ⟶ a'} {h : b ⟶ b'}
    (w : g ≫ (na'.inv ≫ φ' ≫ nb'.hom) = (na.inv ≫ φ ≫ nb.hom) ≫ h) :
    (na.hom ≫ g ≫ na'.inv) ≫ φ' = φ ≫ nb.hom ≫ h ≫ nb'.inv := by
  have := congrArg (fun z => na.hom ≫ z ≫ nb'.inv) w
  simpa using this

variable {k A} in
theorem movedNormalForm_square {r n : ℕ} (Q : (Fin r → A) ⥤ (Fin n → A))
    (c : DiscTuple.tensorYoneda k A n ⋙ (Functor.whiskeringLeft _ _ _).obj Q ≅
      DiscTuple.tensorYoneda k A r) (x : FundamentalGroupoid (DiscEmbeddings o n))
    {σ σ' : DiscCoconeCat k A (ModuleCat.{v} k)ᵒᵖ o}
    (g : (object k A e₁).obj σ ⟶ (object k A e₁).obj σ') :
    Functor.whiskerLeft Q ((normalForm k A e₁ x).hom.app σ ≫
        (DiscTuple.tensorYoneda k A n).map g ≫ (normalForm k A e₁ x).inv.app σ') =
      (movedNormalForm k A e₁ Q c x).hom.app σ ≫ (DiscTuple.tensorYoneda k A r).map g ≫
        (movedNormalForm k A e₁ Q c x).inv.app σ' := by
  have h : (DiscTuple.tensorYoneda k A r).map g ≫ c.inv.app _ =
      c.inv.app _ ≫ Functor.whiskerLeft Q ((DiscTuple.tensorYoneda k A n).map g) :=
    c.inv.naturality g
  show _ = (Functor.whiskerLeft Q ((normalForm k A e₁ x).hom.app σ) ≫ c.hom.app _) ≫ _ ≫
    c.inv.app _ ≫ Functor.whiskerLeft Q ((normalForm k A e₁ x).inv.app σ')
  rw [Category.assoc, reassoc_of% h, Iso.hom_inv_id_app_assoc, ← Functor.whiskerLeft_comp,
    ← Functor.whiskerLeft_comp]

variable {k A} in
/-- A map which commutes with the operators, as a transformation of cocones. -/
def transformationOfCommutes {σ σ' : DiscCoconeCat k A (ModuleCat.{v} k)ᵒᵖ o}
    (g : (object k A e₁).obj σ ⟶ (object k A e₁).obj σ')
    (hg : ∀ i : Operator o,
      (DiscTuple.tensorYoneda k A i.arity).map g ≫ (operation k A e₁ i).hom.app σ' =
        (operation k A e₁ i).hom.app σ ≫ (DiscTuple.tensorYoneda k A i.arity).map g) :
    σ ⟶ σ' where
  app r :=
    { app := fun x => (normalForm k A e₁ x).hom.app σ ≫ (DiscTuple.tensorYoneda k A r).map g ≫
        (normalForm k A e₁ x).inv.app σ'
      naturality := fun x y p => (conjugate_square ((normalForm k A e₁ x).app σ)
        ((normalForm k A e₁ y).app σ) ((normalForm k A e₁ x).app σ')
        ((normalForm k A e₁ y).app σ') (φ := (σ.cocone.value r).map p)
        (φ' := (σ'.cocone.value r).map p) (hg (.transport p))).symm }
  relabel_comm {r} τ := NatTrans.ext (funext fun x => by
    have h : ((normalForm k A e₁ x).hom.app σ ≫ (DiscTuple.tensorYoneda k A r).map g ≫
        (normalForm k A e₁ x).inv.app σ') ≫ ((σ'.cocone.relabel τ).app x).inv =
      ((σ.cocone.relabel τ).app x).inv ≫ Functor.whiskerLeft (DiscTuple.relabel A τ)
        ((normalForm k A e₁ _).hom.app σ ≫ (DiscTuple.tensorYoneda k A r).map g ≫
          (normalForm k A e₁ _).inv.app σ') := by
      erw [movedNormalForm_square e₁ _ (relabelCanonical k A τ)]
      exact conjugate_square ((normalForm k A e₁ x).app σ)
        ((movedNormalForm k A e₁ _ (relabelCanonical k A τ) _).app σ)
        ((normalForm k A e₁ x).app σ')
        ((movedNormalForm k A e₁ _ (relabelCanonical k A τ) _).app σ')
        (hg (.relabel τ x))
    exact (((σ.cocone.relabel τ).app x).eq_inv_comp.1
      ((((σ'.cocone.relabel τ).app x).comp_inv_eq.1 h).trans (Category.assoc _ _ _))).symm.symm)
  fuse_comm r := NatTrans.ext (funext fun x => by
    show _ ≫ Functor.whiskerLeft (DiscTuple.merge A r) _ = _
    erw [movedNormalForm_square e₁ _ (mergeCanonical k A r)]
    exact (conjugate_square ((normalForm k A e₁ _).app σ)
      ((movedNormalForm k A e₁ _ (mergeCanonical k A r) x).app σ)
      ((normalForm k A e₁ _).app σ') ((movedNormalForm k A e₁ _ (mergeCanonical k A r) x).app σ')
      (hg (.fuse r x))).symm)
  unit_comm r := NatTrans.ext (funext fun x => by
    show _ ≫ Functor.whiskerLeft (DiscTuple.addUnit A r) _ = _
    erw [movedNormalForm_square e₁ _ (unitCanonical k A r)]
    exact (conjugate_square ((normalForm k A e₁ _).app σ)
      ((movedNormalForm k A e₁ _ (unitCanonical k A r) x).app σ)
      ((normalForm k A e₁ _).app σ') ((movedNormalForm k A e₁ _ (unitCanonical k A r) x).app σ')
      (hg (.unit r x))).symm)

instance : (toOperatorObject k A e₁).Full where
  map_surjective {σ σ'} f := by
    refine ⟨(transformationOfCommutes e₁ f.1.op f.2).op,
      Subtype.ext (Quiver.Hom.op_inj ((DiscTuple.tensorYoneda k A 1).map_injective ?_))⟩
    have h1 := app_eq_normalForm e₁ (transformationOfCommutes e₁ f.1.op f.2) ⟨e₁⟩
    exact ((cancel_mono (((normalForm k A e₁ ⟨e₁⟩).app σ.unop).inv)).1
      ((cancel_epi (((normalForm k A e₁ ⟨e₁⟩).app σ'.unop).hom)).1 h1)).symm

theorem normalForm_eqToHom {r : ℕ} {x y : FundamentalGroupoid (DiscEmbeddings o r)} (h : x = y)
    (σ : DiscCoconeCat k A (ModuleCat.{v} k)ᵒᵖ o) (X : Fin r → A) :
    ((normalForm k A e₁ x).hom.app σ).app X =
      eqToHom (by rw [h]) ≫ ((normalForm k A e₁ y).hom.app σ).app X := by
  subst h
  simp

theorem relabel_one_normalForm (x : FundamentalGroupoid (DiscEmbeddings o 0))
    (σ : DiscCoconeCat k A (ModuleCat.{v} k)ᵒᵖ o) (X : Fin 0 → A) :
    ((operation k A e₁ (.relabel 1 x)).hom.app σ).app X = 𝟙 _ := by
  have h := congrArg Iso.inv (σ.cocone.relabel_one x.as X)
  have hc : ((relabelCanonical k A (1 : Equiv.Perm (Fin 0))).hom.app
      ((object k A e₁).obj σ)).app X = 𝟙 _ :=
    ((linearYonedaOp k A).obj _).map_id _
  show ((normalForm k A e₁ x).inv.app σ).app X ≫
    ((σ.cocone.relabel (1 : Equiv.Perm (Fin 0))).inv.app x).app X ≫
    ((normalForm k A e₁ _).hom.app σ).app ((DiscTuple.relabel A 1).obj X) ≫
    ((relabelCanonical k A (1 : Equiv.Perm (Fin 0))).hom.app _).app X = _
  rw [show ((σ.cocone.relabel (1 : Equiv.Perm (Fin 0))).inv.app x).app X = _ from h]
  erw [hc]
  simp only [DiscValue.cast, eqToIso.inv]
  erw [normalForm_eqToHom k A e₁ (y := x)
    (congrArg FundamentalGroupoid.mk (DiscConfiguration.relabel_one_precomp x.as)) σ X]
  erw [Category.comp_id, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Iso.inv_hom_id_app_app]
  rfl

/-- Operators on no entries are trivial. -/
theorem operation_eq_refl : ∀ (i : Operator o), i.arity = 0 →
    operation k A e₁ i = Iso.refl _
  | .transport (x := x) (y := y) p, h => by
    obtain rfl := h
    have hp : pathToStandard e₁ x = p ≫ pathToStandard e₁ y := hom_eq_of_empty _ _
    have hx : normalForm k A e₁ x = transportNatIso k A p ≪≫ normalForm k A e₁ y := by
      rw [normalForm, hp, transportNatIso_comp, Iso.trans_assoc]
      rfl
    exact (congrArg (fun e => e.symm ≪≫ transportNatIso k A p ≪≫ normalForm k A e₁ y) hx).trans
      (Iso.symm_self_id _)
  | .relabel τ x, h => by
    obtain rfl := h
    obtain rfl : τ = 1 := Subsingleton.elim _ _
    refine Iso.ext (NatTrans.ext (funext fun σ => NatTrans.ext (funext fun X => ?_)))
    exact relabel_one_normalForm k A e₁ x σ X
  | .fuse r x, h => absurd h (Nat.succ_ne_zero _)
  | .unit r x, h => by
    obtain rfl := h
    exact (congrArg (fun e => (normalForm k A e₁ _).symm ≪≫ e)
      (unit_normalForm k A e₁ x)).trans (Iso.symm_self_id _)

end Canon.ModuleCocone

end
