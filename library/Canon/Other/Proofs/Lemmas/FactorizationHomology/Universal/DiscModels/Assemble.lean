import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.Squares
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.UnitLoops

/-!
# The cocone of an object with natural operators

An object with natural operators has values, renumberings, splittings and forgettings, and maps
which commute with the operators of a cocone compare them with those of the cocone.

## Main definitions

* `Canon.ModuleCocone.OperatorObject.operations`: the values and comparisons;
* `Canon.ModuleCocone.OperatorObject.homToCocone`,
  `Canon.ModuleCocone.OperatorObject.homFromCocone`.

## Main results

* `Canon.ModuleCocone.OperatorObject.unit_unit_zero`: the unit law with no other discs.
-/

open CategoryTheory Limits MonoidalCategory Opposite

noncomputable section

namespace Canon.ModuleCocone

universe w v u uM

attribute [local instance] ModuleActions.linearOpposite

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [Preadditive A] [Linear k A] [BraidedCategory A] {M : Type uM} [TopologicalSpace M]
  {o : SurfaceOrientation M}

namespace OperatorObject

variable {X : OperatorObject k A o} (hX : X.IsNatural)

/-- The values: maps from tensor products into the object, moved by the operators. -/
@[simps]
def value : DiscValue A (ModuleCat.{v} k)ᵒᵖ o := fun r =>
  { obj := fun _ => (DiscTuple.tensorYoneda k A r).obj (op X.obj)
    map := fun p => X.transport p
    map_id := fun x => hX.transport_id x
    map_comp := fun p q => hX.transport_comp p q }

/-- The values with their renumbering, splitting and forgetting. -/
def operations : DiscCocone.Operations A (ModuleCat.{v} k)ᵒᵖ o where
  value := value hX
  relabel {r} τ := NatIso.ofComponents
    (fun x => (relabelCanonical k A τ).app (op X.obj) ≪≫ (X.relabel τ x).symm) fun {x y} p => by
      show Functor.whiskerLeft (DiscTuple.relabel A τ) (X.transport _) ≫
          (relabelCanonical k A τ).hom.app _ ≫ (X.relabel τ y).inv =
        ((relabelCanonical k A τ).hom.app _ ≫ (X.relabel τ x).inv) ≫ X.transport p
      have h := hX.relabel_natural τ p
      rw [← Iso.eq_inv_comp] at h
      simp only [conjugate] at h
      have h' := congrArg (fun t => (relabelCanonical k A τ).hom.app (op X.obj) ≫ t ≫
        (X.relabel τ y).inv) h
      simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id, Category.comp_id] at h'
      rw [Category.assoc]
      exact h'
  fuse r := NatIso.ofComponents
    (fun x => X.fuse r x ≪≫ ((mergeCanonical k A r).app (op X.obj)).symm) fun {x y} p => by
      show X.transport _ ≫ (X.fuse r y).hom ≫ (mergeCanonical k A r).inv.app _ =
        ((X.fuse r x).hom ≫ (mergeCanonical k A r).inv.app _) ≫
          Functor.whiskerLeft (DiscTuple.merge A r) (X.transport p)
      rw [reassoc_of% (hX.fuse_natural r p)]
      simp [conjugate]
  unit r := NatIso.ofComponents
    (fun x => X.unit r x ≪≫ ((unitCanonical k A r).app (op X.obj)).symm) fun {x y} p => by
      show X.transport _ ≫ (X.unit r y).hom ≫ (unitCanonical k A r).inv.app _ =
        ((X.unit r x).hom ≫ (unitCanonical k A r).inv.app _) ≫
          Functor.whiskerLeft (DiscTuple.addUnit A r) (X.transport p)
      rw [reassoc_of% (hX.unit_natural r p)]
      simp [conjugate]

section Values

variable [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)]

theorem preservesColimits_operations {r : ℕ} (e : DiscEmbeddings o r) (Z : Fin r → A) (i : Fin r) :
    PreservesColimitsOfSize.{v, v}
      (DiscTuple.update Z i ⋙ ((operations hX).value r).obj ⟨e⟩) :=
  DiscTuple.isMulticocontinuous_tensorYoneda _ Z i

variable [MonoidalPreadditive A]

omit [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)] in
theorem additive_operations {r : ℕ} (e : DiscEmbeddings o r) (Z : Fin r → A) (i : Fin r) :
    (DiscTuple.update Z i ⋙ ((operations hX).value r).obj ⟨e⟩).Additive :=
  DiscTuple.additive_tensorYoneda (k := k) _ Z i

variable [MonoidalLinear k A]

omit [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)] in
theorem linear_operations {r : ℕ} (e : DiscEmbeddings o r) (Z : Fin r → A) (i : Fin r) :
    haveI := additive_operations hX e Z i
    (DiscTuple.update Z i ⋙ ((operations hX).value r).obj ⟨e⟩).Linear k :=
  DiscTuple.linear_tensorYoneda (k := k) _ Z i

end Values

/-- With no discs renumbering is trivial. -/
theorem relabelAt_zero (hzero : ∀ i : Operator o, i.arity = 0 → X.operation i = Iso.refl _)
    (e : DiscEmbeddings o 0) (Z : Fin 0 → A) :
    DiscValue.relabelAt ((operations hX).relabel 1) e Z =
      (operations hX).value.cast (DiscConfiguration.relabel_one_precomp e) rfl := by
  refine Iso.ext ?_
  show ((relabelCanonical k A (1 : Equiv.Perm (Fin 0))).hom.app _).app Z ≫
    (X.relabel 1 ⟨e⟩).inv.app Z = _
  rw [show X.relabel 1 ⟨e⟩ = Iso.refl _ from hzero _ rfl,
    show ((relabelCanonical k A (1 : Equiv.Perm (Fin 0))).hom.app (op X.obj)).app Z = 𝟙 _ from
      ((linearYonedaOp k A).obj _).map_id _]
  erw [Category.comp_id]
  simp [DiscValue.cast]
  exact (eqToHom_refl _ rfl).symm

omit [BraidedCategory A] in
theorem app_comp_eqToHom {B : Type*} [Category* B] {E : Type*} [Category* E] {F G : B ⥤ E}
    (t : F ⟶ G) {W W' : B} (h : W = W') :
    t.app W ≫ eqToHom (congrArg G.obj h) = eqToHom (congrArg F.obj h) ≫ t.app W' := by
  subst h
  simp

theorem move_through {E : Type*} [Category* E] {a b c d b' c' d' : E} {l : a ⟶ b} {t : b ⟶ b'}
    {u : b' ⟶ c'} {r' : c' ⟶ d'} {u' : b ⟶ c} {t' : c ⟶ c'} {r : c ⟶ d} {t'' : d ⟶ d'}
    (h : t ≫ u = u' ≫ t') (h' : t' ≫ r' = r ≫ t'') :
    (l ≫ t) ≫ u ≫ r' = (l ≫ u' ≫ r) ≫ t'' := by
  simp only [Category.assoc]
  rw [reassoc_of% h, h']

/-- The unit law with no other discs follows from the laws of one disc, as isotopies of one disc
act trivially on the unit. -/
theorem unit_unit_zero [∀ r, PathConnectedSpace (DiscEmbeddings o r)]
    (hzero : ∀ i : Operator o, i.arity = 0 → X.operation i = Iso.refl _)
    (hleft : ∀ (e : DiscEmbeddings o 1) (a : A) (T : Fin 0 → A),
      DiscValue.unitAt (operations hX).unit _ (Fin.cons a T) ≪≫
          DiscValue.fuseAt (operations hX).fuse e (Fin.cons (𝟙_ A) (Fin.cons a T)) ≪≫
          (operations hX).value.mapIso e (DiscTuple.consIso (λ_ a) T) =
        (operations hX).value.transportMotion (DiscMotion.grow 0 1 norm_one) e
          (DiscMotion.grow_one_zero e) (DiscMotion.grow_one 1 norm_one e) _)
    (hright : ∀ (e : DiscEmbeddings o 1) (a : A) (T : Fin 0 → A),
      DiscValue.unitAt (operations hX).unit _ (Fin.cons a T) ≪≫
          (operations hX).value.cast rfl
            (X' := Fin.cons a (Fin.cons (𝟙_ A) T) ∘ swapFirst 0)
            (DiscTuple.cons_swapFirst _ _ _) ≪≫
          DiscValue.relabelAt ((operations hX).relabel (swapFirst 0)) _ _ ≪≫
          DiscValue.fuseAt (operations hX).fuse e (Fin.cons a (Fin.cons (𝟙_ A) T)) ≪≫
          (operations hX).value.mapIso e (DiscTuple.consIso (ρ_ a) T) =
        (operations hX).value.transportMotion (DiscMotion.grow 0 (-1) (by simp)) e
          (DiscMotion.grow_neg_one_zero e) (DiscMotion.grow_one (-1) (by simp) e) _)
    (e : DiscEmbeddings o 2) (T : Fin 0 → A) :
    DiscValue.unitAt (operations hX).unit _ T ≪≫ DiscValue.unitAt (operations hX).unit e _ =
      (operations hX).value.cast (DiscConfiguration.drop_drop e) rfl ≪≫
        DiscValue.unitAt (operations hX).unit _ T ≪≫ DiscValue.unitAt (operations hX).unit _ _ ≪≫
        (operations hX).value.cast rfl
          (X' := Fin.cons (𝟙_ A) (Fin.cons (𝟙_ A) T) ∘ swapFirst 0)
          (DiscTuple.cons_swapFirst _ _ _) ≪≫
        DiscValue.relabelAt ((operations hX).relabel (swapFirst 0)) e _ := by
  have hid : ∀ {x y : FundamentalGroupoid (DiscEmbeddings o 1)} (p : x ⟶ y),
      (X.transport p).app (Fin.cons (𝟙_ A) T) = 𝟙 _ := fun {x y} p => by
    have h := hX.unit_natural 0 p
    rw [show X.unit 0 x = Iso.refl _ from hzero _ rfl,
      show X.unit 0 y = Iso.refl _ from hzero _ rfl,
      show X.transport _ = 𝟙 _ from congrArg Iso.hom (hzero (.transport
        ((FundamentalGroupoid.map (DiscConfiguration.drop 0).precomp).map p)) rfl)] at h
    simp only [Iso.refl_hom] at h
    exact (app_conjugate_eq_id_iff _ _ _ _).1
      (congr_app ((Category.id_comp _).symm.trans (h.symm.trans (Category.id_comp _))) T)
  let L (e : DiscEmbeddings o 2) :=
    (DiscValue.unitAt (operations hX).unit e (Fin.cons (𝟙_ A) T)).hom
  let R (e : DiscEmbeddings o 2) :=
    (DiscValue.unitAt (operations hX).unit _ (Fin.cons (𝟙_ A) T) ≪≫
      (operations hX).value.cast rfl
        (X' := Fin.cons (𝟙_ A) (Fin.cons (𝟙_ A) T) ∘ swapFirst 0)
        (DiscTuple.cons_swapFirst _ _ _) ≪≫
      DiscValue.relabelAt ((operations hX).relabel (swapFirst 0)) e _).hom
  have hL : ∀ {x y : FundamentalGroupoid (DiscEmbeddings o 2)} (p : x ⟶ y),
      L y.as = L x.as ≫ (X.transport p).app _ := fun {x y} p => by
    have h := congr_app (((operations hX).unit 1).hom.naturality p) (Fin.cons (𝟙_ A) T)
    refine (((Category.id_comp _).symm.trans (congrArg (· ≫ L y.as)
      (hid ((FundamentalGroupoid.map (DiscConfiguration.drop 1).precomp).map p)).symm))).trans ?_
    exact h
  have hR : ∀ {x y : FundamentalGroupoid (DiscEmbeddings o 2)} (p : x ⟶ y),
      R y.as = R x.as ≫ (X.transport p).app _ := fun {x y} p => by
    have h1 := hL
      ((FundamentalGroupoid.map (DiscConfiguration.relabel (swapFirst 0)).precomp).map p)
    have h2 := congr_app (((operations hX).relabel (swapFirst 0)).hom.naturality p)
      (Fin.cons (𝟙_ A) (Fin.cons (𝟙_ A) T))
    simp only [R, Iso.trans_hom, DiscValue.cast, eqToIso.hom]
    refine (congrArg (· ≫ _) h1).trans ?_
    exact move_through (app_comp_eqToHom _ (DiscTuple.cons_swapFirst _ _ _)) h2
  have hmain : ∀ e₀ : DiscEmbeddings o 1,
      L ((DiscConfiguration.pair 0).precomp e₀) = R ((DiscConfiguration.pair 0).precomp e₀) := by
    intro e₀
    have hl := congrArg Iso.hom (hleft e₀ (𝟙_ A) T)
    have hr := congrArg Iso.hom (hright e₀ (𝟙_ A) T)
    have htr := hl.trans ((hid _).trans ((hid _).symm.trans hr.symm))
    have hρ : DiscTuple.consIso (ρ_ (𝟙_ A)) T = DiscTuple.consIso (λ_ (𝟙_ A)) T :=
      congrArg (DiscTuple.consIso · T) (Iso.ext unitors_equal.symm)
    refine (cancel_mono ((DiscValue.fuseAt (operations hX).fuse e₀
      (Fin.cons (𝟙_ A) (Fin.cons (𝟙_ A) T)) ≪≫
      (operations hX).value.mapIso e₀ (DiscTuple.consIso (λ_ (𝟙_ A)) T)).hom)).1 ?_
    refine htr.trans ?_
    simp only [R, Iso.trans_hom, hρ]
    rfl
  have hLR : L e = R e := by
    obtain ⟨e₀⟩ : Nonempty (DiscEmbeddings o 1) := inferInstance
    let p : (⟨e⟩ : FundamentalGroupoid (DiscEmbeddings o 2)) ⟶
        ⟨(DiscConfiguration.pair 0).precomp e₀⟩ :=
      Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath _ _)
    have : IsIso ((X.transport p).app (Fin.cons (𝟙_ A) (Fin.cons (𝟙_ A) T))) :=
      ((X.operation (.transport p)).app _).isIso_hom
    exact (cancel_mono ((X.transport p).app (Fin.cons (𝟙_ A) (Fin.cons (𝟙_ A) T)))).1
      ((hL p).symm.trans ((hmain e₀).trans (hR p)))
  have h0 : ∀ e₁ : DiscEmbeddings o 1, (DiscValue.unitAt (operations hX).unit e₁ T).hom =
      ((unitCanonical k A 0).inv.app (op X.obj)).app T := fun e₁ => by
    show (X.unit 0 ⟨e₁⟩).hom.app T ≫ _ = _
    rw [show X.unit 0 ⟨e₁⟩ = Iso.refl _ from hzero _ rfl]
    exact Category.id_comp _
  refine Iso.ext ?_
  simp only [Iso.trans_hom]
  erw [h0, h0]
  refine (congrArg (_ ≫ ·) hLR).trans ?_
  simp only [R, DiscValue.cast, Iso.trans_hom, eqToIso.hom]
  erw [Category.id_comp]
  rfl

section Comparison

/-- A square with a conjugated side, moved. -/
theorem square_out {E : Type*} [Category* E] {a b a' b' V V' : E} (n : V ≅ a') (n' : V' ≅ b')
    {φ : a ⟶ b} {φ' : V ⟶ V'} {g : a ⟶ a'} {h : b ⟶ b'}
    (w : g ≫ (n.inv ≫ φ' ≫ n'.hom) = φ ≫ h) : φ ≫ h ≫ n'.inv = (g ≫ n.inv) ≫ φ' := by
  have := congrArg (fun z => z ≫ n'.inv) w
  simpa using this.symm

/-- A square with a conjugated side, moved. -/
theorem square_in {E : Type*} [Category* E] {a b a' b' V V' : E} (n : V ≅ a) (n' : V' ≅ b)
    {φ : V ⟶ V'} {φ' : a' ⟶ b'} {g : a ⟶ a'} {h : b ⟶ b'}
    (w : g ≫ φ' = (n.inv ≫ φ ≫ n'.hom) ≫ h) : (n.hom ≫ g) ≫ φ' = φ ≫ n'.hom ≫ h := by
  rw [Category.assoc, w]
  simp

section Abstract

variable {E : Type*} [Category* E] {a b a' b' P V V' W : E} {c : P ≅ b} {m : W ≅ b'}

theorem out_hom (F : a ≅ b) {h : b ⟶ b'} {gn : a ⟶ V} {φ : V ⟶ W} {H : P ⟶ W}
    (hH : H = c.hom ≫ h ≫ m.inv) (w : F.hom ≫ h ≫ m.inv = gn ≫ φ) :
    (F.hom ≫ c.inv) ≫ H = gn ≫ φ := by
  simp [hH, ← w]

theorem out_inv (R : a ≅ b) {h : b ⟶ b'} {gn : a ⟶ V} (ψ : W ≅ V) {H : P ⟶ W}
    (hH : H = c.hom ≫ h ≫ m.inv) (w : R.hom ≫ h ≫ m.inv = gn ≫ ψ.inv) :
    (c.hom ≫ R.inv) ≫ gn = H ≫ ψ.hom := by
  have h' : gn = R.hom ≫ h ≫ m.inv ≫ ψ.hom := by
    rw [← Category.assoc h, ← Category.assoc R.hom, w]
    simp
  simp [hH, h']

variable {h : b' ⟶ b} {ng : V ⟶ a} {H : W ⟶ P}

theorem in_hom (F : a ≅ b) {φ : V ⟶ W} (hH : H = m.hom ≫ h ≫ c.inv)
    (w : ng ≫ F.hom = φ ≫ m.hom ≫ h) : φ ≫ H = ng ≫ F.hom ≫ c.inv := by
  rw [← Category.assoc ng, w, hH]
  simp

theorem in_inv (R : a ≅ b) (ψ : W ≅ V) (hH : H = m.hom ≫ h ≫ c.inv)
    (w : ng ≫ R.hom = ψ.inv ≫ m.hom ≫ h) : ψ.hom ≫ ng = H ≫ c.hom ≫ R.inv := by
  have h' : ng = ψ.inv ≫ m.hom ≫ h ≫ R.inv := by
    rw [← Category.assoc m.hom, ← Category.assoc ψ.inv, ← w]
    simp
  simp [hH, h']

end Abstract

variable [BalancedBraided A] [IsLocallyPresentable.{v} A] (e₁ : DiscEmbeddings o 1)
  [∀ r, PathConnectedSpace (DiscEmbeddings o r)]
  {σ : (DiscCoconeCat k A (ModuleCat.{v} k)ᵒᵖ o)ᵒᵖ}

omit X hX in
theorem whiskerLeft_map_normalForm_inv {r n : ℕ} (Q : (Fin r → A) ⥤ (Fin n → A))
    (c : DiscTuple.tensorYoneda k A n ⋙ (Functor.whiskeringLeft _ _ _).obj Q ≅
      DiscTuple.tensorYoneda k A r) (x : FundamentalGroupoid (DiscEmbeddings o n)) {N : Aᵒᵖ}
    {τ : DiscCoconeCat k A (ModuleCat.{v} k)ᵒᵖ o} (g : N ⟶ (object k A e₁).obj τ) :
    Functor.whiskerLeft Q ((DiscTuple.tensorYoneda k A n).map g ≫
        (normalForm k A e₁ x).inv.app τ) =
      (c.app N).hom ≫ (DiscTuple.tensorYoneda k A r).map g ≫
        ((movedNormalForm k A e₁ Q c x).app τ).inv := by
  have h : Functor.whiskerLeft Q ((DiscTuple.tensorYoneda k A n).map g) ≫ c.hom.app _ =
      c.hom.app N ≫ (DiscTuple.tensorYoneda k A r).map g :=
    c.hom.naturality g
  show _ = c.hom.app N ≫ (DiscTuple.tensorYoneda k A r).map g ≫
    c.inv.app _ ≫ Functor.whiskerLeft Q ((normalForm k A e₁ x).inv.app τ)
  rw [← reassoc_of% h, Iso.hom_inv_id_app_assoc, ← Functor.whiskerLeft_comp]

omit X hX in
theorem whiskerLeft_normalForm_map {r n : ℕ} (Q : (Fin r → A) ⥤ (Fin n → A))
    (c : DiscTuple.tensorYoneda k A n ⋙ (Functor.whiskeringLeft _ _ _).obj Q ≅
      DiscTuple.tensorYoneda k A r) (x : FundamentalGroupoid (DiscEmbeddings o n)) {N : Aᵒᵖ}
    {τ : DiscCoconeCat k A (ModuleCat.{v} k)ᵒᵖ o} (g : (object k A e₁).obj τ ⟶ N) :
    Functor.whiskerLeft Q ((normalForm k A e₁ x).hom.app τ ≫
        (DiscTuple.tensorYoneda k A n).map g) =
      ((movedNormalForm k A e₁ Q c x).app τ).hom ≫ (DiscTuple.tensorYoneda k A r).map g ≫
        (c.app N).inv := by
  have h : (DiscTuple.tensorYoneda k A r).map g ≫ c.inv.app N =
      c.inv.app _ ≫ Functor.whiskerLeft Q ((DiscTuple.tensorYoneda k A n).map g) :=
    c.inv.naturality g
  show _ = (Functor.whiskerLeft Q ((normalForm k A e₁ x).hom.app τ) ≫ c.hom.app _) ≫
    (DiscTuple.tensorYoneda k A r).map g ≫ c.inv.app N
  rw [Category.assoc, h, Iso.hom_inv_id_app_assoc, ← Functor.whiskerLeft_comp]

/-- A map from the operators of a cocone compares the values with the cocone's. -/
def homToCocone (f : (toOperatorObject k A e₁).obj σ ⟶ X) :
    (operations hX).Hom σ.unop.cocone.operations where
  app r :=
    { app := fun x => (DiscTuple.tensorYoneda k A r).map f.1.op ≫
        (normalForm k A e₁ x).inv.app σ.unop
      naturality := fun x y p => square_out ((normalForm k A e₁ x).app σ.unop)
        ((normalForm k A e₁ y).app σ.unop) (φ' := (σ.unop.cocone.value r).map p)
        (f.2 (.transport p)) }
  relabel_comm τ := NatTrans.ext (funext fun x =>
    out_inv (X.relabel τ x) ((σ.unop.cocone.relabel τ).app x)
      (whiskerLeft_map_normalForm_inv e₁ _ (relabelCanonical k A τ) _ f.1.op)
      (square_out ((normalForm k A e₁ x).app σ.unop)
        ((movedNormalForm k A e₁ _ (relabelCanonical k A τ) _).app σ.unop)
        (φ' := ((σ.unop.cocone.relabel τ).app x).inv) (f.2 (.relabel τ x))))
  fuse_comm r := NatTrans.ext (funext fun x =>
    out_hom (X.fuse r x) (whiskerLeft_map_normalForm_inv e₁ _ (mergeCanonical k A r) x f.1.op)
      (square_out ((normalForm k A e₁ _).app σ.unop)
        ((movedNormalForm k A e₁ _ (mergeCanonical k A r) x).app σ.unop)
        (φ' := ((σ.unop.cocone.fuse r).app x).hom) (f.2 (.fuse r x))))
  unit_comm r := NatTrans.ext (funext fun x =>
    out_hom (X.unit r x) (whiskerLeft_map_normalForm_inv e₁ _ (unitCanonical k A r) x f.1.op)
      (square_out ((normalForm k A e₁ _).app σ.unop)
        ((movedNormalForm k A e₁ _ (unitCanonical k A r) x).app σ.unop)
        (φ' := ((σ.unop.cocone.unit r).app x).hom) (f.2 (.unit r x))))

/-- A map to the operators of a cocone compares the cocone's values with the values. -/
def homFromCocone (g : X ⟶ (toOperatorObject k A e₁).obj σ) :
    σ.unop.cocone.operations.Hom (operations hX) where
  app r :=
    { app := fun x => (normalForm k A e₁ x).hom.app σ.unop ≫
        (DiscTuple.tensorYoneda k A r).map g.1.op
      naturality := fun x y p => (square_in ((normalForm k A e₁ x).app σ.unop)
        ((normalForm k A e₁ y).app σ.unop) (φ := (σ.unop.cocone.value r).map p)
        (g.2 (.transport p))).symm }
  relabel_comm τ := NatTrans.ext (funext fun x =>
    in_inv (X.relabel τ x) ((σ.unop.cocone.relabel τ).app x)
      (whiskerLeft_normalForm_map e₁ _ (relabelCanonical k A τ) _ g.1.op)
      (square_in ((normalForm k A e₁ x).app σ.unop)
        ((movedNormalForm k A e₁ _ (relabelCanonical k A τ) _).app σ.unop)
        (φ := ((σ.unop.cocone.relabel τ).app x).inv) (g.2 (.relabel τ x))))
  fuse_comm r := NatTrans.ext (funext fun x =>
    in_hom (X.fuse r x) (whiskerLeft_normalForm_map e₁ _ (mergeCanonical k A r) x g.1.op)
      (square_in ((normalForm k A e₁ _).app σ.unop)
        ((movedNormalForm k A e₁ _ (mergeCanonical k A r) x).app σ.unop)
        (φ := ((σ.unop.cocone.fuse r).app x).hom) (g.2 (.fuse r x))))
  unit_comm r := NatTrans.ext (funext fun x =>
    in_hom (X.unit r x) (whiskerLeft_normalForm_map e₁ _ (unitCanonical k A r) x g.1.op)
      (square_in ((normalForm k A e₁ _).app σ.unop)
        ((movedNormalForm k A e₁ _ (unitCanonical k A r) x).app σ.unop)
        (φ := ((σ.unop.cocone.unit r).app x).hom) (g.2 (.unit r x))))

end Comparison

end OperatorObject

end Canon.ModuleCocone

end
