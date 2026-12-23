import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.Assemble
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.TensorColimit
import Mathlib.CategoryTheory.Limits.Creates

/-!
# Colimits of cocones of modules

When the compact objects of the coefficients have duals, the objects with the operators of a
cocone are closed under colimits, which are those of the underlying objects.

## Main definitions

* `Canon.ModuleCocone.Models`: the objects with the operators of some cocone;
* `Canon.ModuleCocone.Models.forget`: the underlying object.

## Main results

* `Canon.ModuleCocone.Models.createsColimit`: colimits are created by the underlying object.
-/

open CategoryTheory Limits MonoidalCategory Opposite

noncomputable section

namespace Canon.ModuleCocone

universe w v u uM v' u'

attribute [local instance] ModuleActions.linearOpposite

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [Preadditive A] [Linear k A] [BraidedCategory A] [BalancedBraided A]
  [IsLocallyPresentable.{v} A] {M : Type uM} [TopologicalSpace M] {o : SurfaceOrientation M}
  (e₁ : DiscEmbeddings o 1) [∀ r, PathConnectedSpace (DiscEmbeddings o r)]

/-- The objects with the operators of a cocone. -/
abbrev Models (k : Type w) [CommRing k] (A : Type u) [Category.{v} A] [MonoidalCategory A]
    [Preadditive A] [Linear k A] [BraidedCategory A] [BalancedBraided A]
    [IsLocallyPresentable.{v} A] {M : Type uM} [TopologicalSpace M] {o : SurfaceOrientation M}
    (e₁ : DiscEmbeddings o 1) [∀ r, PathConnectedSpace (DiscEmbeddings o r)] :=
  (toOperatorObject k A e₁).EssImageSubcategory

/-- The underlying object. -/
abbrev Models.forget : Models k A e₁ ⥤ A :=
  (toOperatorObject k A e₁).essImage.ι ⋙ OperatorObject.forget k A

variable {e₁}

/-- Operators on no entries of a model are trivial. -/
theorem operation_eq_refl_of_mem {X : OperatorObject k A o}
    (hX : (toOperatorObject k A e₁).essImage X) (i : Operator o) (hi : i.arity = 0) :
    X.operation i = Iso.refl _ := by
  obtain ⟨σ, ⟨φ⟩⟩ := hX
  have h := φ.hom.2 i
  rw [show ((toOperatorObject k A e₁).obj σ).operation i = Iso.refl _ from
    (congrArg (fun t => t.app σ.unop) (operation_eq_refl k A e₁ i hi))] at h
  have : IsIso φ.hom.1 := Functor.map_isIso (OperatorObject.forget k A) φ.hom
  refine Iso.ext ((cancel_mono ((DiscTuple.tensorYoneda k A i.arity).map φ.hom.1.op)).1 ?_)
  rw [Iso.refl_hom, Category.id_comp, ← h, Iso.refl_hom, Category.comp_id]

theorem isNatural_of_mem {X : OperatorObject k A o}
    (hX : (toOperatorObject k A e₁).essImage X) : X.IsNatural := by
  obtain ⟨σ, ⟨φ⟩⟩ := hX
  have : IsIso φ.hom.1 := Functor.map_isIso (OperatorObject.forget k A) φ.hom
  refine isNatural_of_detect X (fun _ : Unit => (toOperatorObject k A e₁).obj σ)
    (fun _ r φ' ψ => (DiscTuple.tensorYoneda k A r).map φ.hom.1.op ≫ ψ =
      φ' ≫ (DiscTuple.tensorYoneda k A r).map φ.hom.1.op)
    (fun _ => isNatural_toOperatorObject e₁ σ) (fun _ r => by simp)
    (fun _ r a a' b b' h h' => by rw [reassoc_of% h, h', Category.assoc])
    (fun _ {r n} Q c a a' h => conjugate_naturality Q c _ h) (fun _ i => φ.hom.2 i)
    (fun r a a' ψ h h' => (cancel_mono _).1 ((h ()).symm.trans (h' ())))
    (operation_eq_refl_of_mem ⟨σ, ⟨φ⟩⟩) fun _ _ _ _ {x y} p => ?_
  have h := conjugate_naturality _ (unitCanonical k A 0) φ.hom.1.op (φ.hom.2 (.transport p))
  refine (cancel_mono ((DiscTuple.tensorYoneda k A 0).map φ.hom.1.op)).1 (h.symm.trans ?_)
  have h' := (isNatural_toOperatorObject e₁ σ).unit_natural 0 p
  have hx : ∀ i : Operator o, i.arity = 0 → ((toOperatorObject k A e₁).obj σ).operation i =
      Iso.refl _ := fun i hi => congrArg (fun t => t.app σ.unop) (operation_eq_refl k A e₁ i hi)
  rw [show OperatorObject.transport _ _ = 𝟙 _ from congrArg Iso.hom (hx (.transport
      ((FundamentalGroupoid.map (DiscConfiguration.drop 0).precomp).map p)) rfl),
    show OperatorObject.unit _ 0 x = Iso.refl _ from hx _ rfl,
    show OperatorObject.unit _ 0 y = Iso.refl _ from hx _ rfl] at h'
  erw [Category.id_comp, Category.id_comp] at h'
  exact (congrArg (_ ≫ ·) h'.symm).trans ((Category.comp_id _).trans (Category.id_comp _).symm)

instance : (DiscTuple.tensorYoneda k A 1).Full := by
  have : ((Functor.whiskeringLeft A (Fin 1 → A) (ModuleCat.{v} k)ᵒᵖ).obj (entry A)).Faithful :=
    ⟨fun {G H a b} h => NatTrans.ext (funext fun X =>
      (cancel_epi (G.map ((entryEvalIso A).hom.app X))).1
        ((a.naturality ((entryEvalIso A).hom.app X)).trans
          ((congrArg (· ≫ _) (congr_app h (X 0))).trans
            (b.naturality ((entryEvalIso A).hom.app X)).symm)))⟩
  have e : entry A ⋙ DiscTuple.tensor A 1 ≅ 𝟭 A :=
    Functor.isoWhiskerLeft (entry A) (tensorOneIso A) ≪≫
      NatIso.ofComponents (fun a => eqToIso (entry_obj_zero A a)) fun f => by
        simp [entry, DiscTuple.update]
        erw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
        · rfl
        · simp
  exact Functor.Full.of_comp_faithful_iso (G := (Functor.whiskeringLeft _ _ _).obj (entry A))
    (H := linearYonedaOp k A)
    (Functor.isoWhiskerLeft (linearYonedaOp k A) ((Functor.whiskeringLeft _ _ _).mapIso e ≪≫
      Functor.whiskeringLeftObjIdIso) ≪≫ Functor.rightUnitor _)

variable [MonoidalPreadditive A] [MonoidalLinear k A] [IsFinitelyAccessibleCategory.{v} A]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)]
  (hunit : IsFinitelyPresentable.{v} (𝟙_ A))
  (hcompact : ∀ X Y : A, IsFinitelyPresentable.{v} X → IsFinitelyPresentable.{v} Y →
    IsFinitelyPresentable.{v} (X ⊗ Y))
  (hrigid : ∀ X : A, IsFinitelyPresentable.{v} X → Nonempty (HasRightDual X))
  (P : PushOffDisc o) {J : Type u'} [Category.{v'} J]

include hunit hcompact hrigid

omit [BalancedBraided A] [IsLocallyPresentable.{v} A]
  [∀ r, PathConnectedSpace (DiscEmbeddings o r)] in
/-- Compatible automorphisms of a diagram lift to its colimit. -/
theorem exists_iso_lift {K : J ⥤ A} [∀ X : A, PreservesColimit K (tensorRight X)] {c : Cocone K}
    (hc : IsColimit c) (r : ℕ)
    (θ : ∀ j, (DiscTuple.tensorYoneda k A r).obj (op (K.obj j)) ≅
      (DiscTuple.tensorYoneda k A r).obj (op (K.obj j)))
    (hθ : ∀ {j j'} (f : j ⟶ j'), (DiscTuple.tensorYoneda k A r).map (K.map f).op ≫ (θ j).hom =
      (θ j').hom ≫ (DiscTuple.tensorYoneda k A r).map (K.map f).op)
    (h0 : r = 0 → ∀ j, θ j = Iso.refl _) :
    ∃ φ : (DiscTuple.tensorYoneda k A r).obj (op c.pt) ≅
        (DiscTuple.tensorYoneda k A r).obj (op c.pt),
      (r = 0 → φ = Iso.refl _) ∧ ∀ j,
        (DiscTuple.tensorYoneda k A r).map (c.ι.app j).op ≫ (θ j).hom =
        φ.hom ≫ (DiscTuple.tensorYoneda k A r).map (c.ι.app j).op := by
  cases r with
  | zero => exact ⟨Iso.refl _, fun _ => rfl, fun j => by simp [h0 rfl j]⟩
  | succ r =>
    let T := DiscTuple.tensorYoneda k A (r + 1)
    have hθ' : ∀ {j j'} (f : j ⟶ j'), T.map (K.map f).op ≫ (θ j).inv =
        (θ j').inv ≫ T.map (K.map f).op := fun f => by
      rw [Iso.comp_inv_eq, Category.assoc, hθ f, Iso.inv_hom_id_assoc]
    have hw : ∀ {j j'} (f : j ⟶ j'), T.map (c.ι.app j').op ≫ T.map (K.map f).op =
        T.map (c.ι.app j).op := fun f => by rw [← T.map_comp, ← op_comp, c.w]
    obtain ⟨φ, hφ, -⟩ := DiscTuple.existsUnique_tensorYoneda_lift hunit hcompact hrigid hc
      (fun j => T.map (c.ι.app j).op ≫ (θ j).hom) fun {j j'} f => by
        rw [Category.assoc, ← hθ f, ← Category.assoc, hw]
    obtain ⟨ψ, hψ, -⟩ := DiscTuple.existsUnique_tensorYoneda_lift hunit hcompact hrigid hc
      (fun j => T.map (c.ι.app j).op ≫ (θ j).inv) fun {j j'} f => by
        rw [Category.assoc, ← hθ' f, ← Category.assoc, hw]
    refine ⟨⟨φ, ψ, ?_, ?_⟩, fun h => absurd h (Nat.succ_ne_zero r), fun j => (hφ j).symm⟩ <;>
      refine DiscTuple.tensorYoneda_hom_ext hunit hcompact hrigid hc fun j => ?_
    · rw [Category.assoc, hψ j, reassoc_of% hφ j, Iso.hom_inv_id, Category.comp_id,
        Category.id_comp]
    · rw [Category.assoc, hφ j, reassoc_of% hψ j, Iso.inv_hom_id, Category.comp_id,
        Category.id_comp]

omit hunit hcompact hrigid [MonoidalPreadditive A] [MonoidalLinear k A]
  [IsFinitelyAccessibleCategory.{v} A] [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)] in
/-- A map out of a colimit of models which commutes on the diagram commutes with the operators. -/
theorem commutes_desc {K : J ⥤ Models k A e₁}
    {X Y : Models k A e₁}
    {ι : ∀ j, (K.obj j).obj.obj ⟶ X.obj.obj} (hι : ∀ j, OperatorObject.Commutes (ι j))
    {s : ∀ j, (K.obj j).obj.obj ⟶ Y.obj.obj} (hs : ∀ j, OperatorObject.Commutes (s j))
    (d : X.obj.obj ⟶ Y.obj.obj) (hd : ∀ j, ι j ≫ d = s j)
    (hdet : ∀ (r : ℕ) {N : Aᵒᵖ}
      {u u' : (DiscTuple.tensorYoneda k A (r + 1)).obj N ⟶
        (DiscTuple.tensorYoneda k A (r + 1)).obj (op X.obj.obj)},
      (∀ j, u ≫ (DiscTuple.tensorYoneda k A (r + 1)).map (ι j).op =
        u' ≫ (DiscTuple.tensorYoneda k A (r + 1)).map (ι j).op) → u = u') :
    OperatorObject.Commutes d := fun i => by
  by_cases hi : i.arity = 0
  · rw [operation_eq_refl_of_mem X.property i hi, operation_eq_refl_of_mem Y.property i hi]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · have key : ∀ (n : ℕ), n ≠ 0 → ∀ {N : Aᵒᵖ}
        {u u' : (DiscTuple.tensorYoneda k A n).obj N ⟶
          (DiscTuple.tensorYoneda k A n).obj (op X.obj.obj)},
        (∀ j, u ≫ (DiscTuple.tensorYoneda k A n).map (ι j).op =
          u' ≫ (DiscTuple.tensorYoneda k A n).map (ι j).op) → u = u' := fun n hn => by
      cases n with
      | zero => exact absurd rfl hn
      | succ r => exact fun h => hdet r h
    refine key _ hi fun j => ?_
    rw [Category.assoc, Category.assoc, ← hι j i, ← Functor.map_comp_assoc, ← Functor.map_comp,
      ← op_comp, hd j, hs j i]

include P in
/-- The colimit of models has the operators of a cocone. -/
theorem exists_colimit {K : J ⥤ Models k A e₁}
    [∀ X : A, PreservesColimit (K ⋙ Models.forget e₁) (tensorRight X)]
    {c : Cocone (K ⋙ Models.forget e₁)} (hc : IsColimit c) :
    ∃ (θ : ∀ i : Operator o, (DiscTuple.tensorYoneda k A i.arity).obj (op c.pt) ≅
        (DiscTuple.tensorYoneda k A i.arity).obj (op c.pt)),
      (toOperatorObject k A e₁).essImage ⟨c.pt, θ⟩ ∧
      ∀ j, OperatorObject.Commutes (X := (K.obj j).obj) (Y := ⟨c.pt, θ⟩) (c.ι.app j) := by
  let Y := fun j => (K.obj j).obj
  choose op' hzero' hop' using fun i : Operator o =>
    exists_iso_lift (k := k) hunit hcompact hrigid hc i.arity (fun j => (Y j).operation i)
      (fun f => (K.map f).hom.2 i) fun h j => operation_eq_refl_of_mem (K.obj j).property i h
  let X : OperatorObject k A o := ⟨c.pt, op'⟩
  let q : ∀ j, Y j ⟶ X := fun j => ⟨c.ι.app j, fun i => hop' i j⟩
  let π : ∀ (r : ℕ) j, (DiscTuple.tensorYoneda k A r).obj (op X.obj) ⟶
      (DiscTuple.tensorYoneda k A r).obj (op (Y j).obj) :=
    fun r j => (DiscTuple.tensorYoneda k A r).map (q j).1.op
  have hdet : ∀ (r : ℕ) {N : Aᵒᵖ}
      {u u' : (DiscTuple.tensorYoneda k A (r + 1)).obj N ⟶
        (DiscTuple.tensorYoneda k A (r + 1)).obj (op X.obj)},
      (∀ j, u ≫ π (r + 1) j = u' ≫ π (r + 1) j) → u = u' :=
    fun r _ _ _ h => DiscTuple.tensorYoneda_hom_ext hunit hcompact hrigid hc h
  have hX : X.IsNatural := isNatural_of_detect X Y
    (fun j r φ ψ => π r j ≫ ψ = φ ≫ π r j)
    (fun j => isNatural_of_mem (K.obj j).property) (fun j r => by simp)
    (fun j r a a' b b' h h' => by
      rw [← Category.assoc, h, Category.assoc, h', ← Category.assoc])
    (fun j {r n} Q c' a a' h => conjugate_naturality Q c' _ h) (fun j i => (q j).2 i)
    (fun r a a' ψ h h' => hdet r fun j => (h j).symm.trans (h' j)) hzero'
    fun hid hcomp hrelabel hunit' => conjugate_unit_transport e₁ X hid hcomp hrelabel hunit' P
      fun x => hdet 0 fun j => by
        refine ((q j).2 (.transport (pathToStandard e₁ x))).symm.trans ?_
        obtain ⟨σ, ⟨φ⟩⟩ := (K.obj j).property
        have : IsIso φ.hom.1 := Functor.map_isIso (OperatorObject.forget k A) φ.hom
        have h := φ.hom.2 (.transport (pathToStandard e₁ x))
        rw [show (((toOperatorObject k A e₁).obj σ).operation
            (.transport (pathToStandard e₁ x))).hom = 𝟙 _ from
          transport_pathToStandard e₁ σ x] at h
        have h' : (Y j).transport (pathToStandard e₁ x) = 𝟙 _ :=
          (cancel_mono ((DiscTuple.tensorYoneda k A 1).map φ.hom.1.op)).1
            (h.symm.trans ((Category.comp_id _).trans (Category.id_comp _).symm))
        exact (congrArg (_ ≫ ·) h').trans ((Category.comp_id _).trans (Category.id_comp _).symm)
  choose σ hσ using fun j => (K.obj j).property
  let φ : ∀ j, (toOperatorObject k A e₁).obj (σ j) ≅ Y j := fun j => (hσ j).some
  let m : ∀ j, (toOperatorObject k A e₁).obj (σ j) ⟶ X := fun j => (φ j).hom ≫ q j
  have hdet' : ∀ (r : ℕ) {N : Aᵒᵖ}
      {u u' : (DiscTuple.tensorYoneda k A (r + 1)).obj N ⟶
        (DiscTuple.tensorYoneda k A (r + 1)).obj (op X.obj)},
      (∀ j, u ≫ (DiscTuple.tensorYoneda k A (r + 1)).map (m j).1.op =
        u' ≫ (DiscTuple.tensorYoneda k A (r + 1)).map (m j).1.op) → u = u' :=
    fun r _ _ _ h => hdet r fun j => by
      have : IsIso (φ j).hom.1 := Functor.map_isIso (OperatorObject.forget k A) (φ j).hom
      have h' := h j
      rw [show (m j).1.op = (q j).1.op ≫ (φ j).hom.1.op from rfl, Functor.map_comp,
        ← Category.assoc, ← Category.assoc] at h'
      exact (cancel_mono _).1 h'
  let W := OperatorObject.operations hX
  let f := fun j => OperatorObject.homToCocone hX e₁ (m j)
  have H : ∀ r (e : DiscEmbeddings o (r + 1))
      (u : (W.value (r + 1)).obj ⟨e⟩ ⟶ (W.value (r + 1)).obj ⟨e⟩),
      (∀ j, u ≫ ((f j).app (r + 1)).app ⟨e⟩ = ((f j).app (r + 1)).app ⟨e⟩) → u = 𝟙 _ :=
    fun r e u hu => hdet' r fun j =>
      (cancel_mono ((normalForm k A e₁ ⟨e⟩).app (σ j).unop).inv).1
        ((Category.assoc _ _ _).trans ((hu j).trans (congrArg (· ≫ _) (Category.id_comp _).symm)))
  let s := fun j => (σ j).unop.cocone
  let τ : DiscCocone k A (ModuleCat.{v} k)ᵒᵖ o := DiscCocone.ofJointlyMonic W s
    (OperatorObject.preservesColimits_operations hX) (OperatorObject.additive_operations hX)
    (OperatorObject.linear_operations hX) f H (OperatorObject.relabelAt_zero hX hzero')
    (OperatorObject.unit_unit_zero hX hzero'
      (fun e => DiscCocone.fuse_unit_left_of_jointlyMonic W s f H e)
      (fun e => DiscCocone.fuse_unit_right_of_jointlyMonic W s f H e))
  let T : (DiscCoconeCat k A (ModuleCat.{v} k)ᵒᵖ o)ᵒᵖ := op ⟨τ⟩
  let g : op X.obj ≅ (object k A e₁).obj T.unop :=
    (DiscTuple.tensorYoneda k A 1).preimageIso ((normalForm k A e₁ ⟨e₁⟩).app T.unop)
  have hg : ∀ j, ∃ t : T.unop ⟶ (σ j).unop,
      (m j).1.op = g.hom ≫ (object k A e₁).map t := fun j => by
    let F := OperatorObject.homToCocone hX e₁ (m j)
    let t : T.unop ⟶ (σ j).unop := ⟨F.app, F.relabel_comm, F.fuse_comm, F.unit_comm⟩
    refine ⟨t, (DiscTuple.tensorYoneda k A 1).map_injective ?_⟩
    have h := app_eq_normalForm e₁ t ⟨e₁⟩
    show _ = (DiscTuple.tensorYoneda k A 1).map (((DiscTuple.tensorYoneda k A 1).preimage
      ((normalForm k A e₁ ⟨e₁⟩).hom.app T.unop)) ≫ _)
    erw [Functor.map_comp, Functor.map_preimage]
    refine (cancel_mono ((normalForm k A e₁ ⟨e₁⟩).app (σ j).unop).inv).1 ?_
    exact h.trans (Category.assoc _ _ _).symm
  choose t ht using hg
  have key : ∀ (n : ℕ), n ≠ 0 → ∀ {N : Aᵒᵖ}
      {u u' : (DiscTuple.tensorYoneda k A n).obj N ⟶
        (DiscTuple.tensorYoneda k A n).obj (op X.obj)},
      (∀ j, u ≫ (DiscTuple.tensorYoneda k A n).map (m j).1.op =
        u' ≫ (DiscTuple.tensorYoneda k A n).map (m j).1.op) → u = u' := fun n hn => by
    cases n with
    | zero => exact absurd rfl hn
    | succ r => exact fun h => hdet' r h
  have hcomm : OperatorObject.Commutes (X := X) (Y := (toOperatorObject k A e₁).obj T)
      g.inv.unop := fun i => by
    by_cases hi : i.arity = 0
    · rw [show X.operation i = Iso.refl _ from hzero' i hi,
        show ((toOperatorObject k A e₁).obj T).operation i = Iso.refl _ from
        congrArg (fun t => t.app T.unop) (operation_eq_refl k A e₁ i hi)]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    · refine key _ hi fun j => ?_
      have hfac : g.inv ≫ (m j).1.op = (object k A e₁).map (t j) :=
        (congrArg (g.inv ≫ ·) (ht j)).trans (Iso.inv_hom_id_assoc _ _)
      have h1 := (m j).2 i
      have h2 := (operation k A e₁ i).hom.naturality (t j)
      rw [Category.assoc, Category.assoc, ← h1, ← Functor.map_comp_assoc, ← Functor.map_comp]
      erw [hfac]
      exact h2
  refine ⟨op', ⟨T, ⟨(@asIso _ _ _ _ (⟨g.inv.unop, hcomm⟩ :
    X ⟶ (toOperatorObject k A e₁).obj T) ?_).symm⟩⟩, fun j i => hop' i j⟩
  have : IsIso ((OperatorObject.forget k A).map
        (⟨g.inv.unop, hcomm⟩ : X ⟶ (toOperatorObject k A e₁).obj T)) :=
    g.symm.unop.isIso_hom
  exact isIso_of_reflects_iso _ (OperatorObject.forget k A)

instance : (Models.forget (k := k) (A := A) e₁).ReflectsIsomorphisms :=
  inferInstanceAs ((toOperatorObject k A e₁).essImage.ι ⋙
    OperatorObject.forget k A).ReflectsIsomorphisms

include P in
/-- Colimits of models are created by the underlying object. -/
@[instance_reducible]
def Models.createsColimit (K : J ⥤ Models k A e₁)
    [∀ X : A, PreservesColimit (K ⋙ Models.forget e₁) (tensorRight X)] :
    CreatesColimit K (Models.forget e₁) :=
  createsColimitOfReflectsIso fun c hc =>
    let h := exists_colimit hunit hcompact hrigid P hc
    let X : Models k A e₁ := ⟨⟨c.pt, h.choose⟩, h.choose_spec.1⟩
    let lift : Cocone K :=
      { pt := X
        ι :=
          { app := fun j => ObjectProperty.homMk ⟨c.ι.app j, h.choose_spec.2 j⟩
            naturality := fun _ _ f => (Models.forget e₁).map_injective (c.ι.naturality f) } }
    { liftedCocone := lift
      validLift := Cocone.ext (Iso.refl _) fun _ => Category.comp_id _
      makesColimit :=
        { desc := fun s => ObjectProperty.homMk
            ⟨hc.desc ((Models.forget e₁).mapCocone s), commutes_desc
              (X := X) (Y := s.pt) (fun j => h.choose_spec.2 j) (fun j => (s.ι.app j).hom.2) _
              (fun j => hc.fac ((Models.forget e₁).mapCocone s) j)
              fun _ _ _ _ h => DiscTuple.tensorYoneda_hom_ext hunit hcompact hrigid hc h⟩
          fac := fun s j => (Models.forget e₁).map_injective
            (hc.fac ((Models.forget e₁).mapCocone s) j)
          uniq := fun s _ w => (Models.forget e₁).map_injective
            (hc.uniq ((Models.forget e₁).mapCocone s) _ fun j =>
              congrArg (Models.forget e₁).map (w j)) } }

end Canon.ModuleCocone

end
