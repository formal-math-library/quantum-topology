import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.ComponentwiseAction
import Canon.Other.Proofs.Lemmas.Category.Action.Cocontinuous
import Canon.Other.Proofs.Lemmas.Category.Monoidal.UnitCompatible
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BimoduleActions
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.CompositeAction
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Horizontal.Translations

/-!
# The action of a composite of the sources on a balanced product

For centred bimodules `M` and `N`, pairs in the sources translate a balanced Deligne–Kelly product
over the middle braided category componentwise, the two images of that category agreeing by the
centred structure of `M` and the balancing; so a composite of the sources acts on it.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 4.2.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u

attribute [local instance] endofunctorMonoidalCategory
attribute [local instance] CenteredBimodule.outerRightAction CenteredBimodule.outerLeftAction
  fstLeftAction sndLeftAction fstRightAction sndRightAction
  MonoidalLeftAction.monoidalOppositeLeftAction

private theorem middle_tensor_aux {Q : Type*} [Category Q] {F G : Q ⥤ Q} (t : F ⟶ G)
    {x₁ x₂ u v u' u'' v' zl zl' wl wl' zr zr' wr wr' : Q} {e₁ : x₁ ⟶ u} {e₂ : x₂ ⟶ v}
    {m : u ⟶ v} {θb : x₁ ⟶ x₂} (hb : θb ≫ e₂ = e₁ ≫ m) {iu : F.obj u ⟶ u'} {iv : F.obj v ⟶ u''}
    {m' : u' ⟶ u''} (hm : F.map m ≫ iv = iu ≫ m') {iG : G.obj v ⟶ v'} {m'' : u'' ⟶ v'}
    (ht : t.app v ≫ iG = iv ≫ m'') {μl : F.obj x₁ ⟶ zl} {el : zl ⟶ wl} {al : u' ⟶ wl}
    (hμl : μl ≫ el = F.map e₁ ≫ iu ≫ al) {φl : zl ⟶ zl'} {el' : zl' ⟶ wl'} {ψl : wl ⟶ wl'}
    (hφl : φl ≫ el' = el ≫ ψl) {μr : G.obj x₂ ⟶ zr} {er : zr ⟶ wr} {ar : v' ⟶ wr}
    (hμr : μr ≫ er = G.map e₂ ≫ iG ≫ ar) {φr : zr ⟶ zr'} {er' : zr' ⟶ wr'}
    {ψr : wr ⟶ wr'} (hφr : φr ≫ er' = er ≫ ψr) {θab : zl' ⟶ zr'} {mab : wl' ⟶ wr'}
    (hab : θab ≫ er' = el' ≫ mab) (hr : IsIso er') (H : al ≫ ψl ≫ mab = m' ≫ m'' ≫ ar ≫ ψr) :
    (μl ≫ φl) ≫ θab = (t.app x₁ ≫ G.map θb) ≫ μr ≫ φr := by
  rw [← cancel_mono er']
  simp only [Category.assoc]
  rw [hab, hφr, reassoc_of% hφl, reassoc_of% hμl, reassoc_of% hμr, H, ← G.map_comp_assoc, hb,
    G.map_comp, Category.assoc, ← t.naturality_assoc, ← t.naturality_assoc, reassoc_of% ht,
    reassoc_of% hm]

private theorem middle_crossing_aux {Q : Type*} [Category Q] {F G H : Q ⥤ Q} (t : F ⟶ G)
    {x z u v u' u'' u₁ u₂ s w s₁ w₁ o o₁ zr wr : Q} {ep : x ⟶ u} {iu : F.obj u ⟶ u'}
    {iG : G.obj u ⟶ u''} {m : u' ⟶ u''} (ht : t.app u ≫ iG = iu ≫ m) {d : s ⟶ F.obj x} {es : s ⟶ w}
    {a : w ⟶ u'} (hd : d ≫ F.map ep ≫ iu = es ≫ a) {μ : G.obj x ⟶ zr} {er : zr ⟶ wr}
    {a' : u'' ⟶ wr} (hμ : μ ≫ er = G.map ep ≫ iG ≫ a') {c : s ⟶ s₁} {es₁ : s₁ ⟶ w₁}
    {ψ : w ⟶ w₁} (hc : c ≫ es₁ = es ≫ ψ) {d₁ : s₁ ⟶ H.obj z} {el : z ⟶ v} {iv : H.obj v ⟶ u₁}
    {a₁ : w₁ ⟶ u₁} (hd₁ : d₁ ≫ H.map el ≫ iv = es₁ ≫ a₁) {z' v' : Q} {θ : z ⟶ z'}
    {er' : z' ⟶ v'} {mid : v ⟶ v'} (hθ : θ ≫ er' = el ≫ mid) {iv' : H.obj v' ⟶ u₂}
    {mid' : u₁ ⟶ u₂} (hm : H.map mid ≫ iv' = iv ≫ mid') {μ₁ : H.obj z' ⟶ o} {eo : o ⟶ o₁}
    {a₁' : u₂ ⟶ o₁} (hμ₁ : μ₁ ≫ eo = H.map er' ≫ iv' ≫ a₁') {c' : o ⟶ zr} {ψ' : o₁ ⟶ wr}
    (hc' : c' ≫ er = eo ≫ ψ') (hr : IsIso er)
    (E : a ≫ m ≫ a' = ψ ≫ a₁ ≫ mid' ≫ a₁' ≫ ψ') :
    d ≫ t.app x ≫ μ = c ≫ (d₁ ≫ H.map θ ≫ μ₁) ≫ c' := by
  rw [← cancel_mono er]
  simp only [Category.assoc]
  rw [hμ, ← t.naturality_assoc, reassoc_of% ht, reassoc_of% hd, E, hc', reassoc_of% hμ₁,
    ← H.map_comp_assoc, hθ, H.map_comp, Category.assoc, reassoc_of% hm, reassoc_of% hd₁,
    reassoc_of% hc]

namespace CenteredBimodule

variable {k : Type w} [CommRing k] {A₁ A₂ A₃ : BraidedTensorCat.{w, v, u} k}
  {C₁ D₁ : CentralAlgebra A₁ A₂} {C₂ D₂ : CentralAlgebra A₂ A₃} {X : CentralAlgebra A₁ A₃}
  {M : CenteredBimodule C₁ D₁} {N : CenteredBimodule C₂ D₂}
  [∀ b : A₂.carrier, (MonoidalRightAction.actionRight M.carrier b).Additive]
  [∀ b : A₂.carrier, (MonoidalRightAction.actionRight M.carrier b).Linear k]
  [∀ b : A₂.carrier, (MonoidalLeftAction.actionLeft N.carrier b).Additive]
  [∀ b : A₂.carrier, (MonoidalLeftAction.actionLeft N.carrier b).Linear k]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft M.carrier p).Additive]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft M.carrier p).Linear k]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft N.carrier p).Additive]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft N.carrier p).Linear k]
  {P : PresentableLinearCategory.{w, v, u} k}
  {B : BalancedFunctor k A₂.carrier M.carrier N.carrier P.carrier}
  (hB : B.IsBalancedDeligneKellyProduct)
  (L : @ActionExtension _ _ _ _ (BalancedPair.extend B)
    (cocontinuousLinearFunctors k P.carrier P.carrier) (C₁.carrier × C₂.carrier) _ _
    ((sourcePairData M N).action k))

theorem isCocontinuousLinear_sourceTranslation (p : C₁.carrier × C₂.carrier) :
    letI := (sourcePairData M N).action k
    letI := L.toAction hB.restrictsUniquely
    IsCocontinuousLinear k (MonoidalLeftAction.actionLeft P.carrier p) :=
  letI := (sourcePairData M N).action k
  L.mem p

/-- The extended translations by pairs in the sources, as a monoidal functor. -/
noncomputable def sourceTranslationsFunctor :
    C₁.carrier × C₂.carrier ⥤ (CocontinuousLinearFunctor k P.carrier P.carrier)ᴹᵒᵖ :=
  letI := (sourcePairData M N).action k
  letI := L.toAction hB.restrictsUniquely
  leftTranslations (isCocontinuousLinear_sourceTranslation hB L)

noncomputable instance : (sourceTranslationsFunctor hB L).Monoidal :=
  letI := (sourcePairData M N).action k
  letI := L.toAction hB.restrictsUniquely
  inferInstanceAs (leftTranslations (isCocontinuousLinear_sourceTranslation hB L)).Monoidal

theorem sourceTranslationsFunctor_map_app {p q : C₁.carrier × C₂.carrier} (φ : p ⟶ q)
    (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    letI := (sourcePairData M N).action k
    ((sourceTranslationsFunctor hB L).map φ).unmop.hom.app ((BalancedPair.extend B).obj y) ≫
        (L.iso q y).hom =
      (L.iso p y).hom ≫ (BalancedPair.extend B).map (φ ⊵ₗ y) :=
  letI := (sourcePairData M N).action k
  L.actMap_app_comp hB.restrictsUniquely φ y

theorem sourceTranslationsFunctor_μ_app (p q : C₁.carrier × C₂.carrier)
    (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    letI := (sourcePairData M N).action k
    (μ (sourceTranslationsFunctor hB L) p q).unmop.hom.app ((BalancedPair.extend B).obj y) ≫
        (L.iso (p ⊗ q) y).hom =
      (L.functor p).map (L.iso q y).hom ≫ (L.iso p (q ⊙ₗ y)).hom ≫
        (BalancedPair.extend B).map (αₗ p q y).inv := by
  let _ := (sourcePairData M N).action k
  refine (congrArg (· ≫ _) (L.actAssoc_inv_app hB.restrictsUniquely p q y)).trans ?_
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem sourceTranslationsFunctor_δ_app (p q : C₁.carrier × C₂.carrier)
    (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    letI := (sourcePairData M N).action k
    (δ (sourceTranslationsFunctor hB L) p q).unmop.hom.app ((BalancedPair.extend B).obj y) ≫
        (L.functor p).map (L.iso q y).hom ≫ (L.iso p (q ⊙ₗ y)).hom =
      (L.iso (p ⊗ q) y).hom ≫ (BalancedPair.extend B).map (αₗ p q y).hom :=
  letI := (sourcePairData M N).action k
  L.actAssoc_hom_app_comp hB.restrictsUniquely p q y

omit [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft M.carrier p).Additive]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft M.carrier p).Linear k]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft N.carrier p).Additive]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft N.carrier p).Linear k] in
theorem isIso_extend_sourceMiddle (a : A₂.carrier)
    (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    IsIso ((BalancedPair.extend B).map (sourceMiddle M N a y)) := by
  change IsIso (BalancedPair.extendMap B _ _ (sourceMiddle M N a y))
  rw [sourceMiddle]
  erw [BalancedPair.extendMap_homMk]
  have : IsIso ((M.centeredRight.iso a y.fst).hom ≫
      (MonoidalLeftAction.actionUnitIso (C := C₁.carrier) y.fst).inv ⊵ᵣ a) :=
    IsIso.comp_isIso' (Iso.isIso_hom _)
      ((MonoidalRightAction.actionRight M.carrier a).map_isIso _)
  have : IsIso ((C₂.central.left.obj a).1 ⊴ₗ
      (MonoidalLeftAction.actionUnitIso (C := C₂.carrier) y.snd).hom) :=
    (MonoidalLeftAction.actionLeft N.carrier (C₂.central.left.obj a).1).map_isIso _
  exact IsIso.comp_isIso' inferInstance
    (IsIso.comp_isIso' (Iso.isIso_hom _) (@Functor.map_isIso _ _ _ _ _ _ _ _ this))

/-- The middle isomorphism between the extended translations by the two images of an object of
the middle category. -/
noncomputable def sourceMiddleIso (a : A₂.carrier) :
    (sourceTranslationsFunctor hB L).obj (((C₁.central.right.obj a).1, 𝟙_ C₂.carrier)) ≅
      (sourceTranslationsFunctor hB L).obj ((𝟙_ C₁.carrier, (C₂.central.left.obj a).1)) :=
  letI := (sourcePairData M N).action k
  (ObjectProperty.isoMk (cocontinuousLinearFunctors k P.carrier P.carrier)
    (X := ⟨_, L.mem _⟩) (Y := ⟨_, L.mem _⟩)
    (hB.restrictsUniquely.liftIso (L.mem _) (L.mem _)
      (fun y ↦ L.iso _ y ≪≫
        @asIso _ _ _ _ _ (isIso_extend_sourceMiddle (B := B) a y) ≪≫ (L.iso _ y).symm)
      fun y z f ↦ by
        simp only [Iso.trans_hom, asIso_hom, Iso.symm_hom, Category.assoc]
        rw [L.iso_naturality_assoc, ← Functor.map_comp_assoc]
        refine congrArg (_ ≫ ·) ?_
        refine (congrArg ((BalancedPair.extend B).map · ≫ _)
          (sourceMiddle_natural M N a f)).trans ?_
        rw [Functor.map_comp, Category.assoc]
        exact congrArg (_ ≫ ·) (L.inv_naturality _ f).symm)).mop

theorem sourceMiddleIso_app (a : A₂.carrier)
    (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    letI := (sourcePairData M N).action k
    (sourceMiddleIso hB L a).hom.unmop.hom.app ((BalancedPair.extend B).obj y) ≫
        (L.iso ((𝟙_ C₁.carrier, (C₂.central.left.obj a).1) : C₁.carrier × C₂.carrier) y).hom =
      (L.iso (((C₁.central.right.obj a).1, 𝟙_ C₂.carrier) : C₁.carrier × C₂.carrier) y).hom ≫
        (BalancedPair.extend B).map (sourceMiddle M N a y) := by
  let _ := (sourcePairData M N).action k
  refine (congrArg (· ≫ _)
    (hB.restrictsUniquely.liftIso_hom_app (L.mem _) (L.mem _) _ _ y)).trans ?_
  simp only [Iso.trans_hom, asIso_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- The middle isomorphism between the extended translations by the two images of the middle
category. -/
noncomputable def sourceMiddleNatIso :
    C₁.rightFunctor ⋙ inclLeft C₁.carrier C₂.carrier ⋙ sourceTranslationsFunctor hB L ≅
      C₂.leftFunctor ⋙ inclRight C₁.carrier C₂.carrier ⋙ sourceTranslationsFunctor hB L :=
  NatIso.ofComponents (fun a ↦ sourceMiddleIso hB L a) fun {a a'} f ↦ by
    let _ := (sourcePairData M N).action k
    apply MonoidalOpposite.hom_ext
    refine ObjectProperty.hom_ext _ (hB.restrictsUniquely.ext (L.mem _) (L.mem _) fun y ↦ ?_)
    refine (cancel_mono (L.iso ((𝟙_ C₁.carrier, (C₂.central.left.obj a').1) :
      C₁.carrier × C₂.carrier) y).hom).1 ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (sourceMiddleIso_app hB L a' y)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (sourceTranslationsFunctor_map_app hB L _ y)).trans ?_)
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (sourceTranslationsFunctor_map_app hB L _ y)).symm
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ _) (sourceMiddleIso_app hB L a y)).symm
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (_ ≫ ·) ?_
    refine ((BalancedPair.extend B).map_comp _ _).symm.trans
      (Eq.trans (congrArg _ ?_) ((BalancedPair.extend B).map_comp _ _))
    refine Eq.trans ?_ ((sourceMiddle_naturality_left M N f y).trans ?_)
    · exact congrArg (· ≫ _) (congrArg₂ (BalancedPair.pair (x := ⟨_, _⟩) (y := ⟨_, _⟩)) rfl
        (MonoidalLeftAction.id_actionHomLeft (𝟙_ C₂.carrier) y.snd))
    · exact congrArg (_ ≫ ·) (congrArg₂ (BalancedPair.pair (x := ⟨_, _⟩) (y := ⟨_, _⟩))
        (MonoidalLeftAction.id_actionHomLeft (𝟙_ C₁.carrier) y.fst).symm rfl)

/-- The middle isomorphism respects tensor products. -/
instance : NatTrans.IsMonoidal (sourceMiddleNatIso hB L).hom := by
  refine natTrans_isMonoidal_of_tensor _ fun a b ↦ MonoidalOpposite.hom_ext ?_
  rw [μ_comp_comp, μ_comp_comp]
  let _ := (sourcePairData M N).action k
  refine ObjectProperty.hom_ext _ (hB.restrictsUniquely.ext
    (hB.restrictsUniquely.comp_mem (L.mem _) (L.mem _)) (L.mem _) fun y ↦ ?_)
  let E := BalancedPair.extend B
  let Φ := sourceTranslationsFunctor hB L
  let l (a : A₂.carrier) : C₁.carrier × C₂.carrier := ((C₁.central.right.obj a).1, 𝟙_ C₂.carrier)
  let r (a : A₂.carrier) : C₁.carrier × C₂.carrier := (𝟙_ C₁.carrier, (C₂.central.left.obj a).1)
  let θ (a : A₂.carrier) (z : P.carrier) := (sourceMiddleIso hB L a).hom.unmop.hom.app z
  let μl : l a ⊗ l b ⟶ l (a ⊗ b) := μ (C₁.rightFunctor ⋙ inclLeft C₁.carrier C₂.carrier) a b
  let μr : r a ⊗ r b ⟶ r (a ⊗ b) := μ (C₂.leftFunctor ⋙ inclRight C₁.carrier C₂.carrier) a b
  change ((μ Φ (l a) (l b)).unmop.hom.app (E.obj y) ≫ (Φ.map μl).unmop.hom.app (E.obj y)) ≫
      θ (a ⊗ b) (E.obj y) =
    (θ a ((L.functor (l b)).obj (E.obj y)) ≫ (L.functor (r a)).map (θ b (E.obj y))) ≫
      ((μ Φ (r a) (r b)).unmop.hom.app (E.obj y) ≫ (Φ.map μr).unmop.hom.app (E.obj y))
  refine middle_tensor_aux (sourceMiddleIso hB L a).hom.unmop.hom
    (e₁ := (L.iso (l b) y).hom) (e₂ := (L.iso (r b) y).hom)
    (m := E.map (sourceMiddle M N b y))
    (sourceMiddleIso_app hB L b y) (L.iso_naturality (l a) (sourceMiddle M N b y))
    (sourceMiddleIso_app hB L a _) (sourceTranslationsFunctor_μ_app hB L (l a) (l b) y)
    (sourceTranslationsFunctor_map_app hB L μl y)
    (sourceTranslationsFunctor_μ_app hB L (r a) (r b) y)
    (sourceTranslationsFunctor_map_app hB L μr y) (sourceMiddleIso_app hB L (a ⊗ b) y)
    (Iso.isIso_hom _) ?_
  rw [← E.map_comp, ← E.map_comp, ← E.map_comp, ← E.map_comp, ← E.map_comp]
  refine congrArg E.map ?_
  have e₁ : μl = ((μ C₁.central.right a b).f ×ₘ (λ_ (𝟙_ C₂.carrier)).hom) :=
    Prod.ext
      (((congrArg₂ (· ≫ ·) (Functor.prod'_μ_fst (𝟭 _) (constUnit _ _) _ _) rfl).trans
        (Category.id_comp _)).trans (Category.id_comp _))
      ((congrArg₂ (· ≫ ·) (Functor.prod'_μ_snd (𝟭 _) (constUnit _ _) _ _) rfl).trans
        (Category.comp_id _))
  have e₂ : μr = ((λ_ (𝟙_ C₁.carrier)).hom ×ₘ (μ C₂.central.left a b).f) :=
    Prod.ext
      ((congrArg₂ (· ≫ ·) (Functor.prod'_μ_fst (constUnit _ _) (𝟭 _) _ _) rfl).trans
        (Category.comp_id _))
      (((congrArg₂ (· ≫ ·) (Functor.prod'_μ_snd (constUnit _ _) (𝟭 _) _ _) rfl).trans
        (Category.id_comp _)).trans (Category.id_comp _))
  rw [e₁, e₂]
  exact sourceMiddle_tensor M N a b y

/-- The middle isomorphism crosses translations by the half-braidings. -/
theorem sourceMiddleNatIso_crossing (b : A₂.carrier) (p : C₁.carrier × C₂.carrier) :
    δ (sourceTranslationsFunctor hB L) ((C₁.central.right.obj b).1, 𝟙_ C₂.carrier) p ≫
        (sourceMiddleNatIso hB L).hom.app b ▷ (sourceTranslationsFunctor hB L).obj p ≫
          μ (sourceTranslationsFunctor hB L) (𝟙_ C₁.carrier, (C₂.central.left.obj b).1) p =
      (sourceTranslationsFunctor hB L).map (CentralAlgebraComposition.crossLeft b p) ≫
        whiskeredMiddle (l := fun b ↦ ((C₁.central.right.obj b).1, 𝟙_ C₂.carrier))
          (r := fun b ↦ (𝟙_ C₁.carrier, (C₂.central.left.obj b).1))
          (sourceTranslationsFunctor hB L) (fun b ↦ (sourceMiddleNatIso hB L).hom.app b) p b ≫
            (sourceTranslationsFunctor hB L).map
              (CentralAlgebraComposition.crossRight b p) := by
  let _ := (sourcePairData M N).action k
  refine MonoidalOpposite.hom_ext (ObjectProperty.hom_ext _ (hB.restrictsUniquely.ext
    (L.mem _) (L.mem _) fun y ↦ ?_))
  let E := BalancedPair.extend B
  let Φ := sourceTranslationsFunctor hB L
  let l : C₁.carrier × C₂.carrier := ((C₁.central.right.obj b).1, 𝟙_ C₂.carrier)
  let r : C₁.carrier × C₂.carrier := (𝟙_ C₁.carrier, (C₂.central.left.obj b).1)
  let θ (z : P.carrier) := (sourceMiddleIso hB L b).hom.unmop.hom.app z
  change (δ Φ l p).unmop.hom.app (E.obj y) ≫ θ ((L.functor p).obj (E.obj y)) ≫
      (μ Φ r p).unmop.hom.app (E.obj y) =
    (Φ.map (CentralAlgebraComposition.crossLeft b p)).unmop.hom.app (E.obj y) ≫
      ((δ Φ p l).unmop.hom.app (E.obj y) ≫ (L.functor p).map (θ (E.obj y)) ≫
        (μ Φ p r).unmop.hom.app (E.obj y)) ≫
          (Φ.map (CentralAlgebraComposition.crossRight b p)).unmop.hom.app (E.obj y)
  refine middle_crossing_aux (sourceMiddleIso hB L b).hom.unmop.hom (ep := (L.iso p y).hom)
    (sourceMiddleIso_app hB L b _) (sourceTranslationsFunctor_δ_app hB L l p y)
    (sourceTranslationsFunctor_μ_app hB L r p y) (sourceTranslationsFunctor_map_app hB L _ y)
    (sourceTranslationsFunctor_δ_app hB L p l y) (sourceMiddleIso_app hB L b y)
    (L.iso_naturality p (sourceMiddle M N b y)) (sourceTranslationsFunctor_μ_app hB L p r y)
    (sourceTranslationsFunctor_map_app hB L _ y) (Iso.isIso_hom _) ?_
  rw [← E.map_comp, ← E.map_comp, ← E.map_comp, ← E.map_comp, ← E.map_comp, ← E.map_comp]
  exact congrArg E.map (sourceMiddle_crossing M N b p y)

/-- The extended translations are cocontinuous linear in each half of a pair. -/
theorem isCocontinuousBilinear_sourceTranslationsFunctor (z : P.carrier) :
    IsCocontinuousBilinear k (Functor.curry.obj (CentralAlgebraComposition.evalAt P
      (sourceTranslationsFunctor hB L ⋙ unmopFunctor _) z)) where
  cocontinuousLinear_left c := by
    let _ := (sourcePairData M N).action k
    let _ := L.toAction hB.restrictsUniquely
    let J : C₂.carrier ⥤ C₁.carrier × C₂.carrier := ((Functor.const _).obj c).prod' (𝟭 _)
    refine (hB.isCocontinuousLinear_componentwise_param (sourcePairData M N) L J
      (fun m n ↦ ?_) z).of_iso ?_
    · refine ((N.isCocontinuousLinear_left' n).comp
        (hB.isCocontinuousBilinear.cocontinuousLinear_left (c ⊙ₗ m))).of_iso ?_
      refine NatIso.ofComponents (fun _ ↦ Iso.refl _) fun g ↦ ?_
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact ((congrArg (fun t ↦ (B.toFunctor.map t).app _ ≫ _)
        (MonoidalLeftAction.id_actionHomLeft c m)).trans ((congrArg (fun t ↦ NatTrans.app t _ ≫ _)
          (B.toFunctor.map_id _)).trans (Category.id_comp _))).symm
    · exact NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
        (Category.comp_id _).trans (Category.id_comp _).symm
  cocontinuousLinear_right d := by
    let _ := (sourcePairData M N).action k
    let _ := L.toAction hB.restrictsUniquely
    let J : C₁.carrier ⥤ C₁.carrier × C₂.carrier := (𝟭 _).prod' ((Functor.const _).obj d)
    refine (hB.isCocontinuousLinear_componentwise_param (sourcePairData M N) L J
      (fun m n ↦ ?_) z).of_iso ?_
    · refine ((M.isCocontinuousLinear_left' m).comp
        (hB.isCocontinuousBilinear.cocontinuousLinear_right (d ⊙ₗ n))).of_iso ?_
      refine NatIso.ofComponents (fun _ ↦ Iso.refl _) fun g ↦ ?_
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact ((congrArg (fun t ↦ _ ≫ (B.toFunctor.obj _).map t)
        (MonoidalLeftAction.id_actionHomLeft d n)).trans ((congrArg (_ ≫ ·)
          ((B.toFunctor.obj _).map_id _)).trans (Category.comp_id _))).symm
    · exact NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
        (Category.comp_id _).trans (Category.id_comp _).symm

include hB in
/-- A composite of the sources acts on the product, translating pairs componentwise. -/
theorem exists_sourceTranslations (γ : CentralAlgebraComposition C₁ C₂ X) :
    ∃ _ : MonoidalLeftAction X.carrier P.carrier, Nonempty (SourceTranslations γ M N B) := by
  obtain ⟨L⟩ := hB.nonempty_componentwiseExtension (sourcePairData M N)
    (fun p ↦ M.isCocontinuousLinear_left p.1) (fun p ↦ N.isCocontinuousLinear_left p.2)
  obtain ⟨G, _, α, _, hc, hmid⟩ := γ.exists_endofunctorExtension_mop P
    (sourceTranslationsFunctor hB L) (sourceMiddleNatIso hB L)
    (isCocontinuousBilinear_sourceTranslationsFunctor hB L)
    (sourceMiddleNatIso_crossing hB L)
  refine ⟨leftActionOfCocontinuous G, ?_⟩
  let _ := leftActionOfCocontinuous G
  let _ := (sourcePairData M N).action k
  let E := BalancedPair.extend B
  let e (p : C₁.carrier × C₂.carrier) (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
      γ.proj.obj p ⊙ₗ E.obj y ≅ E.obj (p ⊙ₗ y) :=
    ((evaluation P.carrier P.carrier).obj (E.obj y)).mapIso
      ((ObjectProperty.ι _).mapIso (α.app p).unmop) ≪≫ L.iso p y
  refine ⟨{
    cocontinuous := fun x ↦ (G.obj x).unmop.property
    cocontinuous' := fun z ↦ hc z
    iso := e
    iso_naturality := fun p {y z} f ↦ ?_
    iso_naturality_left := fun {p q} φ y ↦ ?_
    iso_tensor := fun p q y ↦ ?_
    iso_unit := fun y ↦ ?_
    iso_middle := fun a y ↦ ?_ }⟩
  · refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) ((α.hom.app p).unmop.hom.naturality (E.map f))).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (L.iso_naturality p f)).trans
      (Category.assoc _ _ _).symm)
  · refine (Category.assoc _ _ _).symm.trans
      ((congrArg (fun t ↦ t.unmop.hom.app (E.obj y) ≫ _) (α.hom.naturality φ)).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (sourceTranslationsFunctor_map_app hB L φ y)).trans (Category.assoc _ _ _).symm)
  · have hδ : (δ (γ.proj ⋙ G) p q).unmop.hom.app (E.obj y) ≫
          (α.hom.app p).unmop.hom.app ((G.obj (γ.proj.obj q)).unmop.obj.obj (E.obj y)) ≫
            (L.functor p).map ((α.hom.app q).unmop.hom.app (E.obj y)) =
        (α.hom.app (p ⊗ q)).unmop.hom.app (E.obj y) ≫
          (δ (sourceTranslationsFunctor hB L) p q).unmop.hom.app (E.obj y) :=
      congrArg (fun t ↦ t.unmop.hom.app (E.obj y)) (natTrans_isMonoidal_δ α.hom p q)
    refine Eq.trans ?_ (comp_map_app_eq_of_comp_app_map (α.hom.app p).unmop.hom hδ
      (sourceTranslationsFunctor_δ_app hB L p q y))
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    exact congrArg (_ ≫ ·) (Category.comp_id _)
  · refine Eq.trans ?_ ((congrArg (_ ≫ ·) (L.actUnit_hom_app hB.restrictsUniquely y)).trans
      (Category.assoc _ _ _).symm)
    refine Eq.trans ?_
      (congrArg (fun t ↦ t.unmop.hom.app (E.obj y)) (natTrans_isMonoidal_η α.hom)).symm
    exact congrArg (_ ≫ ·) (Category.comp_id _)
  · refine (Category.assoc _ _ _).symm.trans
      ((congrArg (fun t ↦ t.unmop.hom.app (E.obj y) ≫ _) (hmid a)).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (sourceMiddleIso_app hB L a y)).trans (Category.assoc _ _ _).symm)

end CenteredBimodule

end Canon
