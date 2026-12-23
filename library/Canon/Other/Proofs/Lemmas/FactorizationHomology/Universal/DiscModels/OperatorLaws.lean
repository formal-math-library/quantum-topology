import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.Operators

/-!
# The identities between operators

The operators of a cocone are functorial in isotopies and natural in them for renumbering,
splitting and forgetting. These identities between automorphisms of `X ↦ Hom(X₁ ⊗ ⋯ ⊗ Xᵣ, N)`
pass to objects whose operators are compatible with enough maps to or from cocones.

## Main definitions

* `Canon.ModuleCocone.conjugate`: an endomorphism after a change of variables;
* `Canon.ModuleCocone.OperatorObject.IsNatural`: the identities.

## Main results

* `Canon.ModuleCocone.isNatural_toOperatorObject`: cocones satisfy the identities;
* `Canon.ModuleCocone.isNatural_of_detect`: so do objects compatible with enough of them.
-/

open CategoryTheory Limits MonoidalCategory Opposite

noncomputable section

namespace Canon.ModuleCocone

universe w v u uM

attribute [local instance] ModuleActions.linearOpposite

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [Preadditive A] [Linear k A] {M : Type uM} [TopologicalSpace M] {o : SurfaceOrientation M}

/-- An endomorphism after a change of variables which keeps tensor products. -/
def conjugate {r n : ℕ} (Q : (Fin r → A) ⥤ (Fin n → A))
    (c : DiscTuple.tensorYoneda k A n ⋙ (Functor.whiskeringLeft _ _ _).obj Q ≅
      DiscTuple.tensorYoneda k A r) {N : Aᵒᵖ}
    (φ : (DiscTuple.tensorYoneda k A n).obj N ⟶ (DiscTuple.tensorYoneda k A n).obj N) :
    (DiscTuple.tensorYoneda k A r).obj N ⟶ (DiscTuple.tensorYoneda k A r).obj N :=
  c.inv.app N ≫ Functor.whiskerLeft Q φ ≫ c.hom.app N

section

variable {r n : ℕ} (Q : (Fin r → A) ⥤ (Fin n → A))
  (c : DiscTuple.tensorYoneda k A n ⋙ (Functor.whiskeringLeft _ _ _).obj Q ≅
    DiscTuple.tensorYoneda k A r) {N : Aᵒᵖ}

@[simp]
theorem conjugate_id : conjugate Q c (𝟙 ((DiscTuple.tensorYoneda k A n).obj N)) = 𝟙 _ := by
  show c.inv.app N ≫ Functor.whiskerLeft Q (𝟙 _) ≫ c.hom.app N = _
  rw [Functor.whiskerLeft_id']
  exact (congrArg (c.inv.app N ≫ ·) (Category.id_comp _)).trans (c.inv_hom_id_app N)

theorem conjugate_naturality {N' : Aᵒᵖ} (g : N ⟶ N')
    {φ : (DiscTuple.tensorYoneda k A n).obj N ⟶ (DiscTuple.tensorYoneda k A n).obj N}
    {φ' : (DiscTuple.tensorYoneda k A n).obj N' ⟶ (DiscTuple.tensorYoneda k A n).obj N'}
    (h : (DiscTuple.tensorYoneda k A n).map g ≫ φ' = φ ≫ (DiscTuple.tensorYoneda k A n).map g) :
    (DiscTuple.tensorYoneda k A r).map g ≫ conjugate Q c φ' =
      conjugate Q c φ ≫ (DiscTuple.tensorYoneda k A r).map g := by
  have h1 : (DiscTuple.tensorYoneda k A r).map g ≫ c.inv.app N' =
      c.inv.app N ≫ Functor.whiskerLeft Q ((DiscTuple.tensorYoneda k A n).map g) :=
    c.inv.naturality g
  have h2 : Functor.whiskerLeft Q ((DiscTuple.tensorYoneda k A n).map g) ≫ c.hom.app N' =
      c.hom.app N ≫ (DiscTuple.tensorYoneda k A r).map g :=
    c.hom.naturality g
  have h3 : Functor.whiskerLeft Q ((DiscTuple.tensorYoneda k A n).map g) ≫
      Functor.whiskerLeft Q φ' = Functor.whiskerLeft Q φ ≫
        Functor.whiskerLeft Q ((DiscTuple.tensorYoneda k A n).map g) := by
    rw [← Functor.whiskerLeft_comp, h, Functor.whiskerLeft_comp]
  simp only [conjugate, Category.assoc]
  rw [reassoc_of% h1]
  erw [reassoc_of% h3, h2]

end

variable [BraidedCategory A]

namespace OperatorObject

variable (X : OperatorObject k A o)

/-- The operator of an isotopy. -/
abbrev transport {r : ℕ} {x y : FundamentalGroupoid (DiscEmbeddings o r)} (p : x ⟶ y) :
    (DiscTuple.tensorYoneda k A r).obj (op X.obj) ⟶ (DiscTuple.tensorYoneda k A r).obj (op X.obj) :=
  (X.operation (.transport p)).hom

/-- The operator of a renumbering. -/
abbrev relabel {r : ℕ} (τ : Equiv.Perm (Fin r)) (x : FundamentalGroupoid (DiscEmbeddings o r)) :
    (DiscTuple.tensorYoneda k A r).obj (op X.obj) ≅ (DiscTuple.tensorYoneda k A r).obj (op X.obj) :=
  X.operation (.relabel τ x)

/-- The operator of a splitting. -/
abbrev fuse (r : ℕ) (x : FundamentalGroupoid (DiscEmbeddings o (r + 1))) :
    (DiscTuple.tensorYoneda k A (r + 2)).obj (op X.obj) ≅
      (DiscTuple.tensorYoneda k A (r + 2)).obj (op X.obj) :=
  X.operation (.fuse r x)

/-- The operator of a forgetting. -/
abbrev unit (r : ℕ) (x : FundamentalGroupoid (DiscEmbeddings o (r + 1))) :
    (DiscTuple.tensorYoneda k A r).obj (op X.obj) ≅ (DiscTuple.tensorYoneda k A r).obj (op X.obj) :=
  X.operation (.unit r x)

/-- The operators are functorial in isotopies, and natural in them. -/
structure IsNatural : Prop where
  transport_id : ∀ {r : ℕ} (x : FundamentalGroupoid (DiscEmbeddings o r)),
    X.transport (𝟙 x) = 𝟙 _
  transport_comp : ∀ {r : ℕ} {x y z : FundamentalGroupoid (DiscEmbeddings o r)} (p : x ⟶ y)
    (q : y ⟶ z), X.transport (p ≫ q) = X.transport p ≫ X.transport q
  relabel_natural : ∀ {r : ℕ} (τ : Equiv.Perm (Fin r))
    {x y : FundamentalGroupoid (DiscEmbeddings o r)} (p : x ⟶ y),
    (X.relabel τ x).hom ≫ conjugate _ (relabelCanonical k A τ)
        (X.transport ((FundamentalGroupoid.map (DiscConfiguration.relabel τ).precomp).map p)) =
      X.transport p ≫ (X.relabel τ y).hom
  fuse_natural : ∀ (r : ℕ) {x y : FundamentalGroupoid (DiscEmbeddings o (r + 1))} (p : x ⟶ y),
    X.transport ((FundamentalGroupoid.map (DiscConfiguration.pair r).precomp).map p) ≫
        (X.fuse r y).hom =
      (X.fuse r x).hom ≫ conjugate _ (mergeCanonical k A r) (X.transport p)
  unit_natural : ∀ (r : ℕ) {x y : FundamentalGroupoid (DiscEmbeddings o (r + 1))} (p : x ⟶ y),
    X.transport ((FundamentalGroupoid.map (DiscConfiguration.drop r).precomp).map p) ≫
        (X.unit r y).hom =
      (X.unit r x).hom ≫ conjugate _ (unitCanonical k A r) (X.transport p)

end OperatorObject

section Model

variable [BalancedBraided A] [IsLocallyPresentable.{v} A] (e₁ : DiscEmbeddings o 1)
  [∀ r, PathConnectedSpace (DiscEmbeddings o r)]
  (σ : (DiscCoconeCat k A (ModuleCat.{v} k)ᵒᵖ o)ᵒᵖ)

theorem conjugate_transport {r n : ℕ} (Q : (Fin r → A) ⥤ (Fin n → A))
    (c : DiscTuple.tensorYoneda k A n ⋙ (Functor.whiskeringLeft _ _ _).obj Q ≅
      DiscTuple.tensorYoneda k A r) {x y : FundamentalGroupoid (DiscEmbeddings o n)} (p : x ⟶ y) :
    conjugate Q c (((toOperatorObject k A e₁).obj σ).transport p) =
      (movedNormalForm k A e₁ Q c x).inv.app σ.unop ≫
        Functor.whiskerLeft Q ((σ.unop.cocone.value n).map p) ≫
        (movedNormalForm k A e₁ Q c y).hom.app σ.unop := by
  show c.inv.app _ ≫ Functor.whiskerLeft Q ((normalForm k A e₁ x).inv.app σ.unop ≫
      (σ.unop.cocone.value n).map p ≫ (normalForm k A e₁ y).hom.app σ.unop) ≫ c.hom.app _ = _
  show _ = (c.inv.app _ ≫ Functor.whiskerLeft Q ((normalForm k A e₁ x).inv.app σ.unop)) ≫ _ ≫
    Functor.whiskerLeft Q ((normalForm k A e₁ y).hom.app σ.unop) ≫ c.hom.app _
  simp only [Functor.whiskerLeft_comp, Category.assoc]
  rfl

/-- Two conjugates composed. -/
theorem comp_conjugate_aux {E : Type*} [Category* E] {a b c x y z : E} (i : y ≅ b) (u : a ⟶ x)
    (f : x ⟶ y) (g : y ⟶ z) (w : z ⟶ c) :
    (u ≫ f ≫ i.hom) ≫ i.inv ≫ g ≫ w = u ≫ (f ≫ g) ≫ w := by
  simp

/-- The operators of a cocone are natural. -/
theorem isNatural_toOperatorObject : ((toOperatorObject k A e₁).obj σ).IsNatural where
  transport_id x := by
    show (normalForm k A e₁ x).inv.app σ.unop ≫ (σ.unop.cocone.value _).map (𝟙 x) ≫ _ = _
    rw [CategoryTheory.Functor.map_id]
    erw [Category.id_comp]
    exact (normalForm k A e₁ x).inv_hom_id_app σ.unop
  transport_comp {r x y z} p q :=
    (congrArg (fun t => (normalForm k A e₁ x).inv.app σ.unop ≫ t ≫
      (normalForm k A e₁ z).hom.app σ.unop) ((σ.unop.cocone.value r).map_comp p q)).trans
      (comp_conjugate_aux ((normalForm k A e₁ y).app σ.unop) _ _ _ _).symm
  relabel_natural {r} τ {x y} p :=
    (congrArg (_ ≫ ·) (conjugate_transport e₁ σ _ (relabelCanonical k A τ) _)).trans
      ((comp_conjugate_aux ((movedNormalForm k A e₁ _ (relabelCanonical k A τ) _).app σ.unop)
        _ _ _ _).trans
      ((congrArg (fun t => _ ≫ t ≫ _) ((σ.unop.cocone.relabel τ).inv.naturality p).symm).trans
        (comp_conjugate_aux ((normalForm k A e₁ y).app σ.unop) _ _ _ _).symm))
  fuse_natural r {x y} p :=
    (comp_conjugate_aux ((normalForm k A e₁ _).app σ.unop) _ _ _ _).trans
      ((congrArg (fun t => _ ≫ t ≫ _) ((σ.unop.cocone.fuse r).hom.naturality p)).trans
        ((comp_conjugate_aux ((movedNormalForm k A e₁ _ (mergeCanonical k A r) x).app σ.unop)
          _ _ _ _).symm.trans
        (congrArg (_ ≫ ·) (conjugate_transport e₁ σ _ (mergeCanonical k A r) p).symm)))
  unit_natural r {x y} p :=
    (comp_conjugate_aux ((normalForm k A e₁ _).app σ.unop) _ _ _ _).trans
      ((congrArg (fun t => _ ≫ t ≫ _) ((σ.unop.cocone.unit r).hom.naturality p)).trans
        ((comp_conjugate_aux ((movedNormalForm k A e₁ _ (unitCanonical k A r) x).app σ.unop)
          _ _ _ _).symm.trans
        (congrArg (_ ≫ ·) (conjugate_transport e₁ σ _ (unitCanonical k A r) p).symm)))

/-- The operator of the chosen isotopy to the standard family is trivial. -/
theorem transport_pathToStandard {r : ℕ} (x : FundamentalGroupoid (DiscEmbeddings o r)) :
    ((toOperatorObject k A e₁).obj σ).transport (pathToStandard e₁ x) = 𝟙 _ := by
  show (normalForm k A e₁ x).inv.app σ.unop ≫ _ ≫ (normalForm k A e₁ _).hom.app σ.unop = _
  have h : (normalForm k A e₁ (standard e₁ r)) = normalFormStandard k A e₁ r := by
    rw [normalForm, pathToStandard_standard, transportNatIso_id, Iso.refl_trans]
  rw [h]
  exact (normalForm k A e₁ x).inv_hom_id_app σ.unop

end Model

section Detect

variable {ι : Type*} (X : OperatorObject k A o) (Y : ι → OperatorObject k A o)
  (R : ∀ (j : ι) (r : ℕ),
    ((DiscTuple.tensorYoneda k A r).obj (op X.obj) ⟶
      (DiscTuple.tensorYoneda k A r).obj (op X.obj)) →
    ((DiscTuple.tensorYoneda k A r).obj (op (Y j).obj) ⟶
      (DiscTuple.tensorYoneda k A r).obj (op (Y j).obj)) → Prop)

/-- An object is natural when endomorphisms on a positive number of entries are detected by a
relation to natural objects which contains the operators and is closed under composition and
changes of variables, and the operators on no entries are trivial. -/
theorem isNatural_of_detect (hY : ∀ j, (Y j).IsNatural)
    (hid : ∀ j r, R j r (𝟙 _) (𝟙 _))
    (hcomp : ∀ j r φ φ' ψ ψ', R j r φ φ' → R j r ψ ψ' → R j r (φ ≫ ψ) (φ' ≫ ψ'))
    (hconj : ∀ j {r n : ℕ} (Q : (Fin r → A) ⥤ (Fin n → A))
      (c : DiscTuple.tensorYoneda k A n ⋙ (Functor.whiskeringLeft _ _ _).obj Q ≅
        DiscTuple.tensorYoneda k A r) φ φ',
      R j n φ φ' → R j r (conjugate Q c φ) (conjugate Q c φ'))
    (hop : ∀ j (i : Operator o), R j i.arity (X.operation i).hom ((Y j).operation i).hom)
    (hdet : ∀ (r : ℕ) φ φ' (ψ : ∀ _, _), (∀ j, R j (r + 1) φ (ψ j)) →
      (∀ j, R j (r + 1) φ' (ψ j)) → φ = φ')
    (hzero : ∀ i : Operator o, i.arity = 0 → X.operation i = Iso.refl _)
    (hunit : (∀ {r : ℕ} (x : FundamentalGroupoid (DiscEmbeddings o (r + 1))),
        X.transport (𝟙 x) = 𝟙 _) →
      (∀ {r : ℕ} {x y z : FundamentalGroupoid (DiscEmbeddings o (r + 1))} (p : x ⟶ y) (q : y ⟶ z),
        X.transport (p ≫ q) = X.transport p ≫ X.transport q) →
      (∀ {r : ℕ} (τ : Equiv.Perm (Fin (r + 1)))
        {x y : FundamentalGroupoid (DiscEmbeddings o (r + 1))} (p : x ⟶ y),
        (X.relabel τ x).hom ≫ conjugate _ (relabelCanonical k A τ)
            (X.transport ((FundamentalGroupoid.map (DiscConfiguration.relabel τ).precomp).map p)) =
          X.transport p ≫ (X.relabel τ y).hom) →
      (∀ (r : ℕ) {x y : FundamentalGroupoid (DiscEmbeddings o (r + 2))} (p : x ⟶ y),
        X.transport ((FundamentalGroupoid.map (DiscConfiguration.drop (r + 1)).precomp).map p) ≫
            (X.unit (r + 1) y).hom =
          (X.unit (r + 1) x).hom ≫ conjugate _ (unitCanonical k A (r + 1)) (X.transport p)) →
      ∀ {x y : FundamentalGroupoid (DiscEmbeddings o 1)} (p : x ⟶ y),
        conjugate _ (unitCanonical k A 0) (X.transport p) = 𝟙 _) :
    X.IsNatural := by
  have ht : ∀ j {r} {x y : FundamentalGroupoid (DiscEmbeddings o r)} (p : x ⟶ y),
      R j r (X.transport p) ((Y j).transport p) := fun j r x y p => hop j (.transport p)
  have h0 : ∀ {x y : FundamentalGroupoid (DiscEmbeddings o 0)} (p : x ⟶ y),
      X.transport p = 𝟙 _ := fun p => congrArg Iso.hom (hzero (.transport p) rfl)
  have hid' : ∀ {r : ℕ} (x : FundamentalGroupoid (DiscEmbeddings o (r + 1))),
      X.transport (𝟙 x) = 𝟙 _ := fun {r} x => by
    refine hdet r _ _ (fun j => (Y j).transport (𝟙 x)) (fun j => ht j _) fun j => ?_
    rw [(hY j).transport_id x]
    exact hid j _
  have hcomp' : ∀ {r : ℕ} {x y z : FundamentalGroupoid (DiscEmbeddings o (r + 1))} (p : x ⟶ y)
      (q : y ⟶ z), X.transport (p ≫ q) = X.transport p ≫ X.transport q := fun {r x y z} p q => by
    refine hdet r _ _ (fun j => (Y j).transport (p ≫ q)) (fun j => ht j _) fun j => ?_
    rw [(hY j).transport_comp p q]
    exact hcomp j _ _ _ _ _ (ht j p) (ht j q)
  have hrelabel' : ∀ {r : ℕ} (τ : Equiv.Perm (Fin (r + 1)))
      {x y : FundamentalGroupoid (DiscEmbeddings o (r + 1))} (p : x ⟶ y),
      (X.relabel τ x).hom ≫ conjugate _ (relabelCanonical k A τ)
          (X.transport ((FundamentalGroupoid.map (DiscConfiguration.relabel τ).precomp).map p)) =
        X.transport p ≫ (X.relabel τ y).hom := fun {r} τ {x y} p =>
    hdet r _ _ (fun j => (Y j).transport p ≫ ((Y j).relabel τ y).hom)
      (fun j => (hY j).relabel_natural τ p ▸
        hcomp j _ _ _ _ _ (hop j (.relabel τ x)) (hconj j _ _ _ _ (ht j _)))
      fun j => hcomp j _ _ _ _ _ (ht j p) (hop j (.relabel τ y))
  have hunit' : ∀ (r : ℕ) {x y : FundamentalGroupoid (DiscEmbeddings o (r + 2))} (p : x ⟶ y),
      X.transport ((FundamentalGroupoid.map (DiscConfiguration.drop (r + 1)).precomp).map p) ≫
          (X.unit (r + 1) y).hom =
        (X.unit (r + 1) x).hom ≫ conjugate _ (unitCanonical k A (r + 1)) (X.transport p) :=
    fun r {x y} p => hdet r _ _ (fun j => ((Y j).unit (r + 1) x).hom ≫
        conjugate _ (unitCanonical k A (r + 1)) ((Y j).transport p))
      (fun j => (hY j).unit_natural (r + 1) p ▸
        hcomp j _ _ _ _ _ (ht j _) (hop j (.unit (r + 1) y)))
      fun j => hcomp j _ _ _ _ _ (hop j (.unit (r + 1) x)) (hconj j _ _ _ _ (ht j p))
  refine ⟨fun {r} x => ?_, fun {r x y z} p q => ?_, fun {r} τ {x y} p => ?_,
    fun r {x y} p => ?_, fun r {x y} p => ?_⟩
  · cases r with
    | zero => exact h0 _
    | succ r => exact hid' x
  · cases r with
    | zero => simp [h0]
    | succ r => exact hcomp' p q
  · cases r with
    | zero =>
      rw [h0, h0, conjugate_id]
      simp [OperatorObject.relabel, hzero (.relabel τ x) rfl, hzero (.relabel τ y) rfl]
      rfl
    | succ r => exact hrelabel' τ p
  · exact hdet (r + 1) _ _ (fun j => ((Y j).fuse r x).hom ≫
        conjugate _ (mergeCanonical k A r) ((Y j).transport p))
      (fun j => (hY j).fuse_natural r p ▸ hcomp j _ _ _ _ _ (ht j _) (hop j (.fuse r y)))
      fun j => hcomp j _ _ _ _ _ (hop j (.fuse r x)) (hconj j _ _ _ _ (ht j p))
  · cases r with
    | zero =>
      rw [hunit hid' hcomp' hrelabel' hunit', h0]
      simp [OperatorObject.unit, hzero (.unit 0 x) rfl, hzero (.unit 0 y) rfl]
      rfl
    | succ r => exact hunit' r p

end Detect

end Canon.ModuleCocone

end
