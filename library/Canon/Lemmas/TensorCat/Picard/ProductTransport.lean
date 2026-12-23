/-
The transport of a product of module categories over a braided category.
-/
import Canon.Lemmas.TensorCat.DeligneGenerators
import Canon.Lemmas.TensorCat.RightExactLinear
import Canon.Lemmas.TensorCat.Picard.ProductTransportApp

/-!
# Transports of products

Transports of `L` on `M` and of `L'` on `N` make one of `productFunctor L L'` on a product
`P = M ⊠ N`, the functor `L' ⋙ monodromyTwist ⋙ L`.

* `TensorCat.SemisimpleModuleCat.productFunctor`: the functor.
* `TensorCat.SemisimpleModuleCat.TransportIso.IsProduct`: a transport on `P` is the one of
  transports on `M` and `N`.
* `TensorCat.SemisimpleModuleCat.TransportIso.exists_isProduct`: there is one.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction

open Functor.LaxMonoidal

universe w v u

namespace SemisimpleModuleCat

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]

/-- The functor of the transport of a product: `L'`, the monodromy twist and `L`, in turn. -/
abbrev productFunctor (L L' : C.carrier ⥤ C.carrier) : C.carrier ⥤ C.carrier :=
  L' ⋙ monodromyTwist C.carrier ⋙ L

variable {M N P : SemisimpleModuleCat k C}

omit [BraidedCategory C.carrier] in
/-- The left action of an object is a right exact linear functor. -/
theorem isRightExactLinear_actionLeft (M : SemisimpleModuleCat k C) (x : C.carrier) :
    IsRightExactLinear k (MonoidalLeftAction.actionLeft M.carrier x) :=
  M.leftAction_bilinear.1 x

/-- The tensorator of the functor of a product. -/
theorem productFunctor_μ {L L' : C.carrier ⥤ C.carrier} [L.LaxMonoidal] [L'.LaxMonoidal]
    (x y : C.carrier) : μ (productFunctor L L') x y = μ L (L'.obj x) (L'.obj y) ≫
      L.map ((β_ (L'.obj y) (L'.obj x)).inv ≫ (β_ (L'.obj x) (L'.obj y)).inv ≫ μ L' x y) := by
  change (μ L _ _ ≫ L.map ((β_ (L'.obj y) (L'.obj x)).inv ≫ (β_ (L'.obj x) (L'.obj y)).inv)) ≫
    L.map (μ L' x y) = _
  rw [Category.assoc, ← L.map_comp, Category.assoc]

/-- The unit morphism of the functor of a product. -/
theorem productFunctor_ε {L L' : C.carrier ⥤ C.carrier} [L.LaxMonoidal] [L'.LaxMonoidal] :
    ε (productFunctor L L') = ε L ≫ L.map (ε L') := by
  change (ε L ≫ L.map (𝟙 _)) ≫ L.map (ε L') = _
  simp

variable (c : FinBimodCat.Composite M.toBimod N.toBimod P.toBimod)
  {L L' : C.carrier ⥤ C.carrier} [L.LaxMonoidal] [L'.LaxMonoidal] (eM : M.TransportIso L)
  (eN : N.TransportIso L')

/-- Transformations out of a product are detected on the objects `m ⊠ n`. -/
theorem natTrans_ext_pure {H H' : P.carrier ⥤ P.carrier} (hH : IsRightExactLinear k H)
    (hH' : IsRightExactLinear k H') {γ γ' : H ⟶ H'}
    (h : ∀ (m : M.carrier) (n : N.carrier),
      γ.app (((pureFunctor c.pre).obj m).obj n) = γ'.app (((pureFunctor c.pre).obj m).obj n)) : γ = γ' :=
  c.isRelativeDeligneProduct.natTrans_ext (L := P.carrier) P.isFiniteAbelian.abelian hH hH' h

/-- The transports on the objects `m ⊠ n` extend to the product. -/
theorem exists_actionIso (x : C.carrier) :
    ∃ t : ∀ p : P.carrier, x ⊙ₗ p ≅ L.obj (L'.obj x) ⊙ₗ p,
      (∀ {p q : P.carrier} (f : p ⟶ q),
        x ⊴ₗ f ≫ (t q).hom = (t p).hom ≫ L.obj (L'.obj x) ⊴ₗ f) ∧
      ∀ (m : M.carrier) (n : N.carrier),
        (linIso c.pre x m n).hom ≫ (t (((pureFunctor c.pre).obj m).obj n)).hom =
          (pureθ c.pre eM eN x m n).hom ≫ (linIso c.pre (L.obj (L'.obj x)) m n).hom := by
  let Θ (m : M.carrier) (n : N.carrier) := (linIso c.pre x m n).symm ≪≫ pureθ c.pre eM eN x m n ≪≫
    linIso c.pre (L.obj (L'.obj x)) m n
  let F (y : C.carrier) := MonoidalLeftAction.actionLeft P.carrier y
  have hnat {m m' : M.carrier} {n n' : N.carrier} (f : m ⟶ m') (g : n ⟶ n') :
      x ⊴ₗ (((pureFunctor c.pre).map f).app n ≫ ((pureFunctor c.pre).obj m').map g) ≫ (Θ m' n').hom =
      (Θ m n).hom ≫ L.obj (L'.obj x) ⊴ₗ
        (((pureFunctor c.pre).map f).app n ≫ ((pureFunctor c.pre).obj m').map g) := by
    rw [← cancel_epi (linIso c.pre x m n).hom]
    simp only [Θ, MonoidalLeftAction.actionHomRight_comp, Category.assoc, Iso.trans_hom,
      Iso.symm_hom, Iso.hom_inv_id_assoc]
    rw [← linIso_naturality_left_assoc, ← linIso_naturality_right_assoc, Iso.hom_inv_id_assoc,
      pureθ_naturality_right_assoc, pureθ_naturality_left_assoc, linIso_naturality_right,
      linIso_naturality_left_assoc]
  have hbal (m : M.carrier) (a : C.carrier) (n : N.carrier) :
      x ⊴ₗ (balIso c.pre m a n).hom ≫ (Θ m (a ⊙ₗ n)).hom =
      (Θ (a ⊙ₗ m) n).hom ≫ L.obj (L'.obj x) ⊴ₗ (balIso c.pre m a n).hom := by
    rw [← cancel_epi (linIso c.pre x (a ⊙ₗ m) n).hom]
    simp only [Θ, Category.assoc, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]
    rw [linIso_balIso_assoc, Iso.hom_inv_id_assoc, linIso_balIso, ← reassoc_of% pureθ_balIso]
  obtain ⟨φ, hφ⟩ := c.isRelativeDeligneProduct.exists_iso (L := P.carrier)
    P.isFiniteAbelian.abelian (H := F x) (H' := F (L.obj (L'.obj x)))
    (isRightExactLinear_actionLeft P x) (isRightExactLinear_actionLeft P (L.obj (L'.obj x)))
    Θ hnat hbal
  refine ⟨fun p => φ.app p, fun f => φ.hom.naturality f, fun m n => ?_⟩
  rw [show (φ.app (((pureFunctor c.pre).obj m).obj n)).hom = (Θ m n).hom from hφ m n]
  simp [Θ]

/-- A natural family of isomorphisms `x ⊙ₗ p ≅ L (L' x) ⊙ₗ p` that restricts to the transports
on the objects `m ⊠ n`. -/
structure IsProductFamily
    (t : ∀ (x : C.carrier) (p : P.carrier), x ⊙ₗ p ≅ L.obj (L'.obj x) ⊙ₗ p) : Prop where
  /-- It is natural in the object of the product. -/
  natural : ∀ (x : C.carrier) {p q : P.carrier} (f : p ⟶ q),
    x ⊴ₗ f ≫ (t x q).hom = (t x p).hom ≫ L.obj (L'.obj x) ⊴ₗ f
  /-- It restricts to the transports. -/
  pure : ∀ (x : C.carrier) (m : M.carrier) (n : N.carrier),
    (linIso c.pre x m n).hom ≫ (t x (((pureFunctor c.pre).obj m).obj n)).hom =
      (pureθ c.pre eM eN x m n).hom ≫ (linIso c.pre (L.obj (L'.obj x)) m n).hom

section Family

variable {c eM eN} {t : ∀ (x : C.carrier) (p : P.carrier), x ⊙ₗ p ≅ L.obj (L'.obj x) ⊙ₗ p}
  (ht : IsProductFamily c eM eN t)

include ht

/-- The family as a transformation of the functors of the left action. -/
def IsProductFamily.trans (x : C.carrier) : MonoidalLeftAction.actionLeft P.carrier x ⟶
    MonoidalLeftAction.actionLeft P.carrier (L.obj (L'.obj x)) where
  app p := (t x p).hom
  naturality _ _ f := ht.natural x f

/-- The family is natural in the acting object. -/
theorem IsProductFamily.naturality {x y : C.carrier} (g : x ⟶ y) (p : P.carrier) :
    g ⊵ₗ p ≫ (t y p).hom = (t x p).hom ≫ L.map (L'.map g) ⊵ₗ p := by
  refine congrArg (fun s => s.app p) (natTrans_ext_pure c (isRightExactLinear_actionLeft P x)
    (isRightExactLinear_actionLeft P (L.obj (L'.obj y)))
    (γ := (MonoidalLeftAction.curriedAction C.carrier P.carrier).map g ≫ (ht.trans y))
    (γ' := (ht.trans x) ≫
      (MonoidalLeftAction.curriedAction C.carrier P.carrier).map (L.map (L'.map g)))
    fun m n => ?_)
  change g ⊵ₗ _ ≫ (t y _).hom = (t x _).hom ≫ L.map (L'.map g) ⊵ₗ _
  rw [← cancel_epi (linIso c.pre x m n).hom, ← linIso_naturality_middle_assoc, ht.pure y,
    reassoc_of% ht.pure x, pureθ_naturality_middle_assoc, linIso_naturality_middle]

/-- The family is one of module transformations between the two alpha-inductions. -/
theorem IsProductFamily.braidAction (x a : C.carrier) (p : P.carrier) :
    (TensorCat.braidAction a x p).inv ≫ a ⊴ₗ (t x p).hom =
      (t x (a ⊙ₗ p)).hom ≫
        (TensorCat.braidAction (L.obj (L'.obj x)) a p).hom := by
  let A (y : C.carrier) := MonoidalLeftAction.actionLeft P.carrier y
  let βx : A a ⋙ A x ⟶ A x ⋙ A a :=
    { app := fun q => (TensorCat.braidAction a x q).inv
      naturality := fun q q' f => by
        change x ⊴ₗ a ⊴ₗ f ≫ _ = _ ≫ a ⊴ₗ x ⊴ₗ f
        rw [Iso.comp_inv_eq, Category.assoc, braidAction_naturality_right,
          Iso.inv_hom_id_assoc] }
  let βz : A a ⋙ A (L.obj (L'.obj x)) ⟶ A (L.obj (L'.obj x)) ⋙ A a :=
    { app := fun q => (TensorCat.braidAction (L.obj (L'.obj x)) a q).hom
      naturality := fun q q' f => braidAction_naturality_right _ a f }
  refine congrArg (fun s => s.app p) (natTrans_ext_pure c
    ((isRightExactLinear_actionLeft P a).comp (isRightExactLinear_actionLeft P x))
    ((isRightExactLinear_actionLeft P (L.obj (L'.obj x))).comp
      (isRightExactLinear_actionLeft P a))
    (γ := βx ≫ Functor.whiskerRight (ht.trans x) (A a))
    (γ' := Functor.whiskerLeft (A a) (ht.trans x) ≫ βz) fun m n => ?_)
  change (TensorCat.braidAction a x (((pureFunctor c.pre).obj m).obj n)).inv ≫
      a ⊴ₗ (t x (((pureFunctor c.pre).obj m).obj n)).hom =
    (t x (a ⊙ₗ ((pureFunctor c.pre).obj m).obj n)).hom ≫
      (TensorCat.braidAction (L.obj (L'.obj x)) a (((pureFunctor c.pre).obj m).obj n)).hom
  have hn : x ⊴ₗ (linIso c.pre a m n).hom ≫ (t x (a ⊙ₗ ((pureFunctor c.pre).obj m).obj n)).hom =
      (t x (((pureFunctor c.pre).obj (a ⊙ₗ m)).obj n)).hom ≫
        L.obj (L'.obj x) ⊴ₗ (linIso c.pre a m n).hom := (ht.natural x _)
  rw [← cancel_epi ((linIso c.pre x (a ⊙ₗ m) n).hom ≫ x ⊴ₗ (linIso c.pre a m n).hom)]
  conv_rhs => rw [Category.assoc, reassoc_of% hn, reassoc_of% ht.pure x, linIso_braidAction]
  have h : ((pureFunctor c.pre).map (TensorCat.braidAction a x m).inv).app n ≫
      (linIso c.pre a (x ⊙ₗ m) n).hom ≫ a ⊴ₗ (linIso c.pre x m n).hom =
      (linIso c.pre x (a ⊙ₗ m) n).hom ≫ x ⊴ₗ (linIso c.pre a m n).hom ≫
        (TensorCat.braidAction a x (((pureFunctor c.pre).obj m).obj n)).inv := by
    rw [← cancel_mono (TensorCat.braidAction a x (((pureFunctor c.pre).obj m).obj n)).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [linIso_braidAction, ← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.inv_hom_id]
    simp
  rw [Category.assoc, ← reassoc_of% h, ← MonoidalLeftAction.actionHomRight_comp, ht.pure x,
    MonoidalLeftAction.actionHomRight_comp, reassoc_of% linIso_pureθ,
    ← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.inv_hom_id]
  simp

/-- The family at a tensor product. -/
theorem IsProductFamily.tensor (x y : C.carrier) (p : P.carrier) :
    (αₗ x y p).inv ≫ (t (x ⊗ y) p).hom =
      (t x (y ⊙ₗ p)).hom ≫ L.obj (L'.obj x) ⊴ₗ (t y p).hom ≫
        (αₗ (L.obj (L'.obj x)) (L.obj (L'.obj y)) p).inv ≫
          (μ L (L'.obj x) (L'.obj y) ≫ L.map ((β_ (L'.obj y) (L'.obj x)).inv ≫
            (β_ (L'.obj x) (L'.obj y)).inv ≫ μ L' x y)) ⊵ₗ p := by
  let A (z : C.carrier) := MonoidalLeftAction.actionLeft P.carrier z
  let α (a b : C.carrier) : A b ⋙ A a ⟶ A (a ⊗ b) :=
    { app := fun q => (αₗ a b q).inv
      naturality := fun q q' f => by
        change a ⊴ₗ b ⊴ₗ f ≫ (αₗ a b q').inv = (αₗ a b q).inv ≫ (a ⊗ b) ⊴ₗ f
        simp }
  refine congrArg (fun s => s.app p) (natTrans_ext_pure c
    ((isRightExactLinear_actionLeft P y).comp (isRightExactLinear_actionLeft P x))
    (isRightExactLinear_actionLeft P (L.obj (L'.obj (x ⊗ y))))
    (γ := α x y ≫ (ht.trans (x ⊗ y)))
    (γ' := Functor.whiskerLeft (A y) (ht.trans x) ≫
      Functor.whiskerRight (ht.trans y) (A (L.obj (L'.obj x))) ≫ α _ _ ≫
        (MonoidalLeftAction.curriedAction C.carrier P.carrier).map ((μ L (L'.obj x) (L'.obj y) ≫ L.map ((β_ (L'.obj y) (L'.obj x)).inv ≫
            (β_ (L'.obj x) (L'.obj y)).inv ≫ μ L' x y))))
    fun m n => ?_)
  change (αₗ x y (((pureFunctor c.pre).obj m).obj n)).inv ≫
      (t (x ⊗ y) (((pureFunctor c.pre).obj m).obj n)).hom =
    (t x (y ⊙ₗ ((pureFunctor c.pre).obj m).obj n)).hom ≫
      L.obj (L'.obj x) ⊴ₗ (t y (((pureFunctor c.pre).obj m).obj n)).hom ≫
        (αₗ (L.obj (L'.obj x)) (L.obj (L'.obj y)) (((pureFunctor c.pre).obj m).obj n)).inv ≫
          (μ L (L'.obj x) (L'.obj y) ≫ L.map ((β_ (L'.obj y) (L'.obj x)).inv ≫
            (β_ (L'.obj x) (L'.obj y)).inv ≫ μ L' x y)) ⊵ₗ ((pureFunctor c.pre).obj m).obj n
  have hn : x ⊴ₗ (linIso c.pre y m n).hom ≫ (t x (y ⊙ₗ ((pureFunctor c.pre).obj m).obj n)).hom =
      (t x (((pureFunctor c.pre).obj (y ⊙ₗ m)).obj n)).hom ≫
        L.obj (L'.obj x) ⊴ₗ (linIso c.pre y m n).hom := (ht.natural x _)
  have hα (a b : C.carrier) : (linIso c.pre a (b ⊙ₗ m) n).hom ≫ a ⊴ₗ (linIso c.pre b m n).hom ≫
      (αₗ a b (((pureFunctor c.pre).obj m).obj n)).inv =
      ((pureFunctor c.pre).map (αₗ a b m).inv).app n ≫ (linIso c.pre (a ⊗ b) m n).hom := by
    rw [← cancel_mono (αₗ a b (((pureFunctor c.pre).obj m).obj n)).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [linIso_assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.inv_hom_id]
    simp
  rw [← cancel_epi ((linIso c.pre x (y ⊙ₗ m) n).hom ≫ x ⊴ₗ (linIso c.pre y m n).hom)]
  simp only [Category.assoc]
  rw [reassoc_of% hα, ht.pure (x ⊗ y), reassoc_of% hn, reassoc_of% ht.pure x,
    ← MonoidalLeftAction.actionHomRight_comp_assoc (L.obj (L'.obj x)) (linIso c.pre y m n).hom, ht.pure y,
    MonoidalLeftAction.actionHomRight_comp, Category.assoc, reassoc_of% linIso_pureθ,
    reassoc_of% hα, ← linIso_naturality_middle, reassoc_of% pureθ_tensor]

/-- The family at the unit. -/
theorem IsProductFamily.unit (p : P.carrier) :
    (λₗ p).inv ≫ (t (𝟙_ C.carrier) p).hom =
      (λₗ p).inv ≫ (ε L ≫ L.map (ε L')) ⊵ₗ p := by
  let A (z : C.carrier) := MonoidalLeftAction.actionLeft P.carrier z
  let l : 𝟭 P.carrier ⟶ A (𝟙_ C.carrier) :=
    { app := fun q => (λₗ q).inv
      naturality := fun q q' f => by
        change f ≫ (λₗ q').inv = (λₗ q).inv ≫ 𝟙_ C.carrier ⊴ₗ f
        exact (MonoidalLeftAction.actionUnitIso_inv_naturality f).symm }
  refine congrArg (fun s => s.app p) (natTrans_ext_pure c isRightExactLinear_id
    (isRightExactLinear_actionLeft P (L.obj (L'.obj (𝟙_ C.carrier))))
    (γ := l ≫ (ht.trans (𝟙_ C.carrier)))
    (γ' := l ≫ (MonoidalLeftAction.curriedAction C.carrier P.carrier).map
      ((ε L ≫ L.map (ε L')))) fun m n => ?_)
  change (λₗ (((pureFunctor c.pre).obj m).obj n)).inv ≫
      (t (𝟙_ C.carrier) (((pureFunctor c.pre).obj m).obj n)).hom =
    (λₗ (((pureFunctor c.pre).obj m).obj n)).inv ≫
      (ε L ≫ L.map (ε L')) ⊵ₗ ((pureFunctor c.pre).obj m).obj n
  have hl : (λₗ (((pureFunctor c.pre).obj m).obj n)).inv =
      ((pureFunctor c.pre).map (λₗ m).inv).app n ≫ (linIso c.pre (𝟙_ C.carrier) m n).hom := by
    rw [← cancel_mono (λₗ (((pureFunctor c.pre).obj m).obj n)).hom, Category.assoc, linIso_unit,
      ← NatTrans.comp_app, ← Functor.map_comp, Iso.inv_hom_id, Iso.inv_hom_id]
    simp
  rw [hl, Category.assoc, Category.assoc, ht.pure, reassoc_of% pureθ_unit,
    ← linIso_naturality_middle, ← NatTrans.comp_app_assoc, ← Functor.map_comp]

end Family

namespace TransportIso

/-- A transport on a product is the transport of transports on the factors. -/
def IsProduct (e : P.TransportIso (productFunctor L L')) : Prop :=
  ∀ (x : C.carrier) (m : M.carrier) (n : N.carrier),
    (linIso c.pre x m n).hom ≫ (e.θ x (((pureFunctor c.pre).obj m).obj n)).hom =
      (pureθ c.pre eM eN x m n).hom ≫ (linIso c.pre (L.obj (L'.obj x)) m n).hom

/-- **Transports on the factors make one on the product.** -/
theorem exists_isProduct : ∃ e : P.TransportIso (productFunctor L L'),
    IsProduct c eM eN e := by
  choose t ht₁ ht₂ using exists_actionIso c eM eN
  have h : IsProductFamily c eM eN t := ⟨fun x => ht₁ x, ht₂⟩
  let i : P.alphaPlus ≅ productFunctor L L' ⋙ P.alphaMinus :=
    NatIso.ofComponents
      (fun x => ModuleEnd.isoMk (NatIso.ofComponents (t x) fun f => h.natural x f)
        fun a p => h.braidAction x a p)
      fun g => ModuleEnd.hom_ext fun p => h.naturality g p
  refine ⟨⟨i, ⟨ModuleEnd.hom_ext fun p => ?_, fun x y => ModuleEnd.hom_ext fun p => ?_⟩⟩, ht₂⟩
  · change (𝟙 _ ≫ (λₗ p).inv) ≫ (t (𝟙_ C.carrier) p).hom =
      (𝟙 _ ≫ (λₗ p).inv) ≫ ε (productFunctor L L') ⊵ₗ p
    rw [productFunctor_ε, Category.id_comp]
    exact h.unit p
  · have e := h.tensor x y p
    change (𝟙 (x ⊙ₗ y ⊙ₗ p) ≫ (αₗ x y p).inv) ≫ (t (x ⊗ y) p).hom =
      ((t x (y ⊙ₗ p)).hom ≫ L.obj (L'.obj x) ⊴ₗ (t y p).hom) ≫
        (𝟙 (L.obj (L'.obj x) ⊙ₗ L.obj (L'.obj y) ⊙ₗ p) ≫
            (αₗ (L.obj (L'.obj x)) (L.obj (L'.obj y)) p).inv) ≫
          μ (productFunctor L L') x y ⊵ₗ p
    rw [Category.id_comp, Category.id_comp, Category.assoc, productFunctor_μ]
    exact e

variable {eM eN} in
/-- The transport of a product is unique. -/
theorem IsProduct.θ_eq {e e' : P.TransportIso (productFunctor L L')} (h : IsProduct c eM eN e)
    (h' : IsProduct c eM eN e') (x : C.carrier) (p : P.carrier) :
    (e.θ x p).hom = (e'.θ x p).hom := by
  let τ (e : P.TransportIso (productFunctor L L')) : MonoidalLeftAction.actionLeft P.carrier x ⟶
      MonoidalLeftAction.actionLeft P.carrier (L.obj (L'.obj x)) :=
    { app := fun q => (e.θ x q).hom
      naturality := fun _ _ f => e.θ_naturality_right x f }
  refine congrArg (fun s => s.app p) (natTrans_ext_pure c (isRightExactLinear_actionLeft P x)
    (isRightExactLinear_actionLeft P (L.obj (L'.obj x))) (γ := τ e) (γ' := τ e') fun m n => ?_)
  exact (cancel_epi (linIso c.pre x m n).hom).1 ((h x m n).trans (h' x m n).symm)

end TransportIso

end SemisimpleModuleCat

end TensorCat

end
