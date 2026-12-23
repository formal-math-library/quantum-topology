import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.ComponentwiseAction
import Canon.Other.Proofs.Lemmas.Category.Action.Cocontinuous
import Canon.Other.Proofs.Lemmas.Category.Monoidal.UnitCompatible
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BimoduleActions
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.CompositeAction
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Horizontal.Translations

/-!
# The action of a composite of the targets on a balanced product

For centred bimodules `M` and `N`, pairs in the targets translate a balanced Deligne–Kelly product
over the middle braided category componentwise, the two images of that category agreeing by the
balancing and the centred structure of `N`; so a composite of the targets acts on it.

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
    {x₁ x₂ u v u₁ v₁ v₂ zl zl' wl wl' zr zr' wr wr' : Q} {e₁ : x₁ ⟶ u} {e₂ : x₂ ⟶ v}
    {m : u ⟶ v} {θ : x₁ ⟶ x₂} (hθ : θ ≫ e₂ = e₁ ≫ m) {iu : F.obj u ⟶ u₁} {iu' : G.obj u ⟶ v₁}
    {m' : u₁ ⟶ v₁} (ht : t.app u ≫ iu' = iu ≫ m') {iv : G.obj v ⟶ v₂} {m'' : v₁ ⟶ v₂}
    (hm : G.map m ≫ iv = iu' ≫ m'') {μl : F.obj x₁ ⟶ zl} {el : zl ⟶ wl} {al : u₁ ⟶ wl}
    (hμl : μl ≫ el = F.map e₁ ≫ iu ≫ al) {φl : zl ⟶ zl'} {el' : zl' ⟶ wl'} {ψl : wl ⟶ wl'}
    (hφl : φl ≫ el' = el ≫ ψl) {μr : G.obj x₂ ⟶ zr} {er : zr ⟶ wr} {ar : v₂ ⟶ wr}
    (hμr : μr ≫ er = G.map e₂ ≫ iv ≫ ar) {φr : zr ⟶ zr'} {er' : zr' ⟶ wr'}
    {ψr : wr ⟶ wr'} (hφr : φr ≫ er' = er ≫ ψr) {θab : zl' ⟶ zr'} {mab : wl' ⟶ wr'}
    (hab : θab ≫ er' = el' ≫ mab) (hr : IsIso er') (H : al ≫ ψl ≫ mab = m' ≫ m'' ≫ ar ≫ ψr) :
    (μl ≫ φl) ≫ θab = (t.app x₁ ≫ G.map θ) ≫ μr ≫ φr := by
  rw [← cancel_mono er']
  simp only [Category.assoc]
  rw [hab, hφr, reassoc_of% hφl, reassoc_of% hμl, reassoc_of% hμr, H, ← G.map_comp_assoc, hθ,
    G.map_comp, Category.assoc, ← t.naturality_assoc, reassoc_of% hm, reassoc_of% ht]

private theorem middle_crossing_aux {Q : Type*} [Category Q] {F G H : Q ⥤ Q} (t : F ⟶ G)
    {x z z' u v v' u' u'' u₁ u₂ s w s₁ w₁ o o₁ zr wr : Q} {ep : x ⟶ u} {iu : F.obj u ⟶ u'}
    {iG : G.obj u ⟶ u''} {m : u' ⟶ u''} (ht : t.app u ≫ iG = iu ≫ m) {d : s ⟶ F.obj x}
    {es : s ⟶ w} {a : w ⟶ u'} (hd : d ≫ F.map ep ≫ iu = es ≫ a) {μ : G.obj x ⟶ zr}
    {er : zr ⟶ wr} {a' : u'' ⟶ wr} (hμ : μ ≫ er = G.map ep ≫ iG ≫ a') {c : s₁ ⟶ s}
    {es₁ : s₁ ⟶ w₁} {ψ : w₁ ⟶ w} (hc : c ≫ es = es₁ ≫ ψ) {d₁ : s₁ ⟶ H.obj z} {el : z ⟶ v}
    {iv : H.obj v ⟶ u₁} {a₁ : w₁ ⟶ u₁} (hd₁ : d₁ ≫ H.map el ≫ iv = es₁ ≫ a₁) {θ : z ⟶ z'}
    {er' : z' ⟶ v'} {mid : v ⟶ v'} (hθ : θ ≫ er' = el ≫ mid) {iv' : H.obj v' ⟶ u₂}
    {mid' : u₁ ⟶ u₂} (hm : H.map mid ≫ iv' = iv ≫ mid') {μ₁ : H.obj z' ⟶ o} {eo : o ⟶ o₁}
    {a₁' : u₂ ⟶ o₁} (hμ₁ : μ₁ ≫ eo = H.map er' ≫ iv' ≫ a₁') {c' : zr ⟶ o} {ψ' : wr ⟶ o₁}
    (hc' : c' ≫ eo = er ≫ ψ') (hr : IsIso eo)
    (E : a₁ ≫ mid' ≫ a₁' = ψ ≫ a ≫ m ≫ a' ≫ ψ') :
    d₁ ≫ H.map θ ≫ μ₁ = c ≫ (d ≫ t.app x ≫ μ) ≫ c' := by
  rw [← cancel_mono eo]
  simp only [Category.assoc]
  rw [hc', reassoc_of% hμ, ← t.naturality_assoc, reassoc_of% ht, reassoc_of% hd, reassoc_of% hc,
    hμ₁, ← H.map_comp_assoc, hθ, H.map_comp, Category.assoc, reassoc_of% hm, reassoc_of% hd₁, E]

namespace CenteredBimodule

variable {k : Type w} [CommRing k] {A₁ A₂ A₃ : BraidedTensorCat.{w, v, u} k}
  {C₁ D₁ : CentralAlgebra A₁ A₂} {C₂ D₂ : CentralAlgebra A₂ A₃} {Y : CentralAlgebra A₁ A₃}
  {M : CenteredBimodule C₁ D₁} {N : CenteredBimodule C₂ D₂}
  [∀ b : A₂.carrier, (MonoidalRightAction.actionRight M.carrier b).Additive]
  [∀ b : A₂.carrier, (MonoidalRightAction.actionRight M.carrier b).Linear k]
  [∀ b : A₂.carrier, (MonoidalLeftAction.actionLeft N.carrier b).Additive]
  [∀ b : A₂.carrier, (MonoidalLeftAction.actionLeft N.carrier b).Linear k]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft M.carrier q).Additive]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft M.carrier q).Linear k]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft N.carrier q).Additive]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft N.carrier q).Linear k]
  {P : PresentableLinearCategory.{w, v, u} k}
  {B : BalancedFunctor k A₂.carrier M.carrier N.carrier P.carrier}
  (hB : B.IsBalancedDeligneKellyProduct)
  (R : @ActionExtension _ _ _ _ (BalancedPair.extend B)
    (cocontinuousLinearFunctors k P.carrier P.carrier) (D₁.carrier × D₂.carrier)ᴹᵒᵖ _ _
    ((targetPairData M N).action k))

/-- The right action of pairs in the targets on the product. -/
@[instance_reducible]
noncomputable def targetPairsAction : MonoidalRightAction (D₁.carrier × D₂.carrier) P.carrier :=
  letI := (targetPairData M N).action k
  letI := R.toAction hB.restrictsUniquely
  MonoidalRightAction.rightActionOfMonoidalOppositeLeftAction _ _

theorem isCocontinuousLinear_targetTranslation (q : D₁.carrier × D₂.carrier) :
    letI := targetPairsAction hB R
    IsCocontinuousLinear k (MonoidalRightAction.actionRight P.carrier q) :=
  letI := (targetPairData M N).action k
  R.mem (mop q)

/-- The extended translations by pairs in the targets, as a monoidal functor. -/
noncomputable def targetTranslationsFunctor :
    D₁.carrier × D₂.carrier ⥤ CocontinuousLinearFunctor k P.carrier P.carrier :=
  letI := targetPairsAction hB R
  rightTranslations (isCocontinuousLinear_targetTranslation hB R)

noncomputable instance : (targetTranslationsFunctor hB R).Monoidal :=
  letI := targetPairsAction hB R
  inferInstanceAs (rightTranslations (isCocontinuousLinear_targetTranslation hB R)).Monoidal

theorem targetTranslationsFunctor_map_app {p q : D₁.carrier × D₂.carrier} (φ : p ⟶ q)
    (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    letI := (targetPairData M N).action k
    ((targetTranslationsFunctor hB R).map φ).hom.app ((BalancedPair.extend B).obj y) ≫
        (R.iso (mop q) y).hom =
      (R.iso (mop p) y).hom ≫ (BalancedPair.extend B).map (φ.mop ⊵ₗ y) :=
  letI := (targetPairData M N).action k
  R.actMap_app_comp hB.restrictsUniquely φ.mop y

theorem targetTranslationsFunctor_μ_app (p q : D₁.carrier × D₂.carrier)
    (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    letI := (targetPairData M N).action k
    (μ (targetTranslationsFunctor hB R) p q).hom.app ((BalancedPair.extend B).obj y) ≫
        (R.iso (mop q ⊗ mop p) y).hom =
      (R.functor (mop q)).map (R.iso (mop p) y).hom ≫ (R.iso (mop q) (mop p ⊙ₗ y)).hom ≫
        (BalancedPair.extend B).map (αₗ (mop q) (mop p) y).inv := by
  let _ := (targetPairData M N).action k
  refine (congrArg (· ≫ _)
    (R.actAssoc_inv_app hB.restrictsUniquely (mop q) (mop p) y)).trans ?_
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem targetTranslationsFunctor_δ_app (p q : D₁.carrier × D₂.carrier)
    (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    letI := (targetPairData M N).action k
    (δ (targetTranslationsFunctor hB R) p q).hom.app ((BalancedPair.extend B).obj y) ≫
        (R.functor (mop q)).map (R.iso (mop p) y).hom ≫ (R.iso (mop q) (mop p ⊙ₗ y)).hom =
      (R.iso (mop q ⊗ mop p) y).hom ≫
        (BalancedPair.extend B).map (αₗ (mop q) (mop p) y).hom :=
  letI := (targetPairData M N).action k
  R.actAssoc_hom_app_comp hB.restrictsUniquely (mop q) (mop p) y

omit [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft M.carrier q).Additive]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft M.carrier q).Linear k]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft N.carrier q).Additive]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft N.carrier q).Linear k] in
theorem isIso_extend_targetMiddle (a : A₂.carrier)
    (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    IsIso ((BalancedPair.extend B).map (targetMiddle M N a y)) := by
  change IsIso (BalancedPair.extendMap B _ _ (targetMiddle M N a y))
  rw [targetMiddle]
  erw [BalancedPair.extendMap_homMk]
  have : IsIso ((MonoidalRightAction.actionUnitIso (C := D₁.carrier) y.fst).inv ⊵ᵣ a) :=
    (MonoidalRightAction.actionRight M.carrier a).map_isIso _
  have h : IsIso ((C₂.central.left.obj a).1 ⊴ₗ
        (MonoidalRightAction.actionUnitIso (C := D₂.carrier) y.snd).hom ≫
          (N.centeredLeft.iso a y.snd).hom) :=
    IsIso.comp_isIso'
      ((MonoidalLeftAction.actionLeft N.carrier (C₂.central.left.obj a).1).map_isIso _)
      (Iso.isIso_hom _)
  have h' : IsIso (B.toFunctor.map
      ((MonoidalRightAction.actionUnitIso (C := D₁.carrier) y.fst).inv ⊵ᵣ a)) :=
    B.toFunctor.map_isIso _
  exact IsIso.comp_isIso' (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ h' _)
    (IsIso.comp_isIso' (Iso.isIso_hom _) (@Functor.map_isIso _ _ _ _ _ _ _ _ h))

/-- The middle isomorphism between the extended translations by the two images of an object of
the middle category. -/
noncomputable def targetMiddleIso (a : A₂.carrier) :
    (targetTranslationsFunctor hB R).obj (((D₁.central.right.obj a).1, 𝟙_ D₂.carrier)) ≅
      (targetTranslationsFunctor hB R).obj ((𝟙_ D₁.carrier, (D₂.central.left.obj a).1)) :=
  letI := (targetPairData M N).action k
  ObjectProperty.isoMk (cocontinuousLinearFunctors k P.carrier P.carrier)
    (X := ⟨_, R.mem _⟩) (Y := ⟨_, R.mem _⟩)
    (hB.restrictsUniquely.liftIso (R.mem _) (R.mem _)
      (fun y ↦ R.iso _ y ≪≫
        @asIso _ _ _ _ _ (isIso_extend_targetMiddle (B := B) a y) ≪≫ (R.iso _ y).symm)
      fun y z f ↦ by
        simp only [Iso.trans_hom, asIso_hom, Iso.symm_hom, Category.assoc]
        rw [R.iso_naturality_assoc, ← Functor.map_comp_assoc]
        refine congrArg (_ ≫ ·) ?_
        refine (congrArg ((BalancedPair.extend B).map · ≫ _)
          (targetMiddle_natural M N a f)).trans ?_
        rw [Functor.map_comp, Category.assoc]
        exact congrArg (_ ≫ ·) (R.inv_naturality _ f).symm)

theorem targetMiddleIso_app (a : A₂.carrier)
    (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    letI := (targetPairData M N).action k
    (targetMiddleIso hB R a).hom.hom.app ((BalancedPair.extend B).obj y) ≫
        (R.iso (mop ((𝟙_ D₁.carrier, (D₂.central.left.obj a).1) : D₁.carrier × D₂.carrier))
          y).hom =
      (R.iso (mop (((D₁.central.right.obj a).1, 𝟙_ D₂.carrier) : D₁.carrier × D₂.carrier))
          y).hom ≫
        (BalancedPair.extend B).map (targetMiddle M N a y) := by
  let _ := (targetPairData M N).action k
  refine (congrArg (· ≫ _)
    (hB.restrictsUniquely.liftIso_hom_app (R.mem _) (R.mem _) _ _ y)).trans ?_
  simp only [Iso.trans_hom, asIso_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- The middle isomorphism between the extended translations by the two images of the middle
category. -/
noncomputable def targetMiddleNatIso :
    D₁.rightFunctor ⋙ inclLeft D₁.carrier D₂.carrier ⋙ targetTranslationsFunctor hB R ≅
      D₂.leftFunctor ⋙ inclRight D₁.carrier D₂.carrier ⋙ targetTranslationsFunctor hB R :=
  NatIso.ofComponents (fun a ↦ targetMiddleIso hB R a) fun {a a'} f ↦ by
    let _ := (targetPairData M N).action k
    refine ObjectProperty.hom_ext _ (hB.restrictsUniquely.ext (R.mem _) (R.mem _) fun y ↦ ?_)
    refine (cancel_mono (R.iso (mop ((𝟙_ D₁.carrier, (D₂.central.left.obj a').1) :
      D₁.carrier × D₂.carrier)) y).hom).1 ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (targetMiddleIso_app hB R a' y)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (targetTranslationsFunctor_map_app hB R _ y)).trans ?_)
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (targetTranslationsFunctor_map_app hB R _ y)).symm
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ _) (targetMiddleIso_app hB R a y)).symm
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (_ ≫ ·) ?_
    refine ((BalancedPair.extend B).map_comp _ _).symm.trans
      (Eq.trans (congrArg _ ?_) ((BalancedPair.extend B).map_comp _ _))
    refine Eq.trans ?_ ((targetMiddle_naturality_left M N f y).trans ?_)
    · exact congrArg (· ≫ _) (congrArg₂ (BalancedPair.pair (x := ⟨_, _⟩) (y := ⟨_, _⟩)) rfl
        (MonoidalRightAction.actionHomRight_id (𝟙_ D₂.carrier) y.snd))
    · exact congrArg (_ ≫ ·) (congrArg₂ (BalancedPair.pair (x := ⟨_, _⟩) (y := ⟨_, _⟩))
        (MonoidalRightAction.actionHomRight_id (𝟙_ D₁.carrier) y.fst).symm rfl)

/-- The middle isomorphism respects tensor products. -/
instance : NatTrans.IsMonoidal (targetMiddleNatIso hB R).hom := by
  refine natTrans_isMonoidal_of_tensor _ fun a b ↦ ?_
  rw [μ_comp_comp, μ_comp_comp]
  let _ := (targetPairData M N).action k
  refine ObjectProperty.hom_ext _ (hB.restrictsUniquely.ext
    (hB.restrictsUniquely.comp_mem (R.mem _) (R.mem _)) (R.mem _) fun y ↦ ?_)
  let E := BalancedPair.extend B
  let Φ := targetTranslationsFunctor hB R
  let l (a : A₂.carrier) : D₁.carrier × D₂.carrier := ((D₁.central.right.obj a).1, 𝟙_ D₂.carrier)
  let r (a : A₂.carrier) : D₁.carrier × D₂.carrier := (𝟙_ D₁.carrier, (D₂.central.left.obj a).1)
  let θ (a : A₂.carrier) (z : P.carrier) := (targetMiddleIso hB R a).hom.hom.app z
  let μl : l a ⊗ l b ⟶ l (a ⊗ b) := μ (D₁.rightFunctor ⋙ inclLeft D₁.carrier D₂.carrier) a b
  let μr : r a ⊗ r b ⟶ r (a ⊗ b) := μ (D₂.leftFunctor ⋙ inclRight D₁.carrier D₂.carrier) a b
  change ((μ Φ (l a) (l b)).hom.app (E.obj y) ≫ (Φ.map μl).hom.app (E.obj y)) ≫
      θ (a ⊗ b) (E.obj y) =
    (θ b ((R.functor (mop (l a))).obj (E.obj y)) ≫
        (R.functor (mop (r b))).map (θ a (E.obj y))) ≫
      ((μ Φ (r a) (r b)).hom.app (E.obj y) ≫ (Φ.map μr).hom.app (E.obj y))
  refine middle_tensor_aux (targetMiddleIso hB R b).hom.hom
    (e₁ := (R.iso (mop (l a)) y).hom) (e₂ := (R.iso (mop (r a)) y).hom)
    (m := E.map (targetMiddle M N a y))
    (targetMiddleIso_app hB R a y) (targetMiddleIso_app hB R b _)
    (R.iso_naturality (mop (r b)) (targetMiddle M N a y))
    (targetTranslationsFunctor_μ_app hB R (l a) (l b) y)
    (targetTranslationsFunctor_map_app hB R μl y)
    (targetTranslationsFunctor_μ_app hB R (r a) (r b) y)
    (targetTranslationsFunctor_map_app hB R μr y) (targetMiddleIso_app hB R (a ⊗ b) y)
    (Iso.isIso_hom _) ?_
  rw [← E.map_comp, ← E.map_comp, ← E.map_comp, ← E.map_comp, ← E.map_comp]
  refine congrArg E.map ?_
  have e₁ : μl = ((μ D₁.central.right a b).f ×ₘ (λ_ (𝟙_ D₂.carrier)).hom) :=
    Prod.ext
      (((congrArg₂ (· ≫ ·) (Functor.prod'_μ_fst (𝟭 _) (constUnit _ _) _ _) rfl).trans
        (Category.id_comp _)).trans (Category.id_comp _))
      ((congrArg₂ (· ≫ ·) (Functor.prod'_μ_snd (𝟭 _) (constUnit _ _) _ _) rfl).trans
        (Category.comp_id _))
  have e₂ : μr = ((λ_ (𝟙_ D₁.carrier)).hom ×ₘ (μ D₂.central.left a b).f) :=
    Prod.ext
      ((congrArg₂ (· ≫ ·) (Functor.prod'_μ_fst (constUnit _ _) (𝟭 _) _ _) rfl).trans
        (Category.comp_id _))
      (((congrArg₂ (· ≫ ·) (Functor.prod'_μ_snd (constUnit _ _) (𝟭 _) _ _) rfl).trans
        (Category.id_comp _)).trans (Category.id_comp _))
  rw [e₁, e₂]
  exact targetMiddle_tensor M N a b y

/-- The middle isomorphism crosses translations by the half-braidings. -/
theorem targetMiddleNatIso_crossing (b : A₂.carrier) (p : D₁.carrier × D₂.carrier) :
    δ (targetTranslationsFunctor hB R) ((D₁.central.right.obj b).1, 𝟙_ D₂.carrier) p ≫
        (targetMiddleNatIso hB R).hom.app b ▷ (targetTranslationsFunctor hB R).obj p ≫
          μ (targetTranslationsFunctor hB R) (𝟙_ D₁.carrier, (D₂.central.left.obj b).1) p =
      (targetTranslationsFunctor hB R).map (CentralAlgebraComposition.crossLeft b p) ≫
        whiskeredMiddle (l := fun b ↦ ((D₁.central.right.obj b).1, 𝟙_ D₂.carrier))
          (r := fun b ↦ (𝟙_ D₁.carrier, (D₂.central.left.obj b).1))
          (targetTranslationsFunctor hB R) (fun b ↦ (targetMiddleNatIso hB R).hom.app b) p b ≫
            (targetTranslationsFunctor hB R).map
              (CentralAlgebraComposition.crossRight b p) := by
  let _ := (targetPairData M N).action k
  refine ObjectProperty.hom_ext _ (hB.restrictsUniquely.ext (R.mem _) (R.mem _) fun y ↦ ?_)
  let E := BalancedPair.extend B
  let Φ := targetTranslationsFunctor hB R
  let l : D₁.carrier × D₂.carrier := ((D₁.central.right.obj b).1, 𝟙_ D₂.carrier)
  let r : D₁.carrier × D₂.carrier := (𝟙_ D₁.carrier, (D₂.central.left.obj b).1)
  let θ (z : P.carrier) := (targetMiddleIso hB R b).hom.hom.app z
  change (δ Φ l p).hom.app (E.obj y) ≫ (R.functor (mop p)).map (θ (E.obj y)) ≫
      (μ Φ r p).hom.app (E.obj y) =
    (Φ.map (CentralAlgebraComposition.crossLeft b p)).hom.app (E.obj y) ≫
      ((δ Φ p l).hom.app (E.obj y) ≫ θ ((R.functor (mop p)).obj (E.obj y)) ≫
        (μ Φ p r).hom.app (E.obj y)) ≫
          (Φ.map (CentralAlgebraComposition.crossRight b p)).hom.app (E.obj y)
  refine middle_crossing_aux (targetMiddleIso hB R b).hom.hom (ep := (R.iso (mop p) y).hom)
    (targetMiddleIso_app hB R b _) (targetTranslationsFunctor_δ_app hB R p l y)
    (targetTranslationsFunctor_μ_app hB R p r y) (targetTranslationsFunctor_map_app hB R _ y)
    (targetTranslationsFunctor_δ_app hB R l p y) (targetMiddleIso_app hB R b y)
    (R.iso_naturality (mop p) (targetMiddle M N b y))
    (targetTranslationsFunctor_μ_app hB R r p y)
    (targetTranslationsFunctor_map_app hB R _ y) (Iso.isIso_hom _) ?_
  rw [← E.map_comp, ← E.map_comp, ← E.map_comp, ← E.map_comp, ← E.map_comp, ← E.map_comp]
  exact congrArg E.map (targetMiddle_crossing M N b p y)

/-- The extended translations are cocontinuous linear in each half of a pair. -/
theorem isCocontinuousBilinear_targetTranslationsFunctor (z : P.carrier) :
    IsCocontinuousBilinear k (Functor.curry.obj (CentralAlgebraComposition.evalAt P
      (targetTranslationsFunctor hB R) z)) where
  cocontinuousLinear_left c := by
    let _ := (targetPairData M N).action k
    let _ := R.toAction hB.restrictsUniquely
    let J : D₂.carrier ⥤ (D₁.carrier × D₂.carrier)ᴹᵒᵖ :=
      ((Functor.const _).obj c).prod' (𝟭 _) ⋙ CategoryTheory.mopFunctor _
    refine (hB.isCocontinuousLinear_componentwise_param (targetPairData M N) R J
      (fun m n ↦ ?_) z).of_iso ?_
    · refine ((N.isCocontinuousLinear_right' n).comp
        (hB.isCocontinuousBilinear.cocontinuousLinear_left (m ⊙ᵣ c))).of_iso ?_
      refine NatIso.ofComponents (fun _ ↦ Iso.refl _) fun g ↦ ?_
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact ((congrArg (fun t ↦ (B.toFunctor.map t).app _ ≫ _)
        (MonoidalRightAction.actionHomRight_id c m)).trans ((congrArg (fun t ↦ NatTrans.app t _ ≫ _)
          (B.toFunctor.map_id _)).trans (Category.id_comp _))).symm
    · exact NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
        (Category.comp_id _).trans (Category.id_comp _).symm
  cocontinuousLinear_right d := by
    let _ := (targetPairData M N).action k
    let _ := R.toAction hB.restrictsUniquely
    let J : D₁.carrier ⥤ (D₁.carrier × D₂.carrier)ᴹᵒᵖ :=
      (𝟭 _).prod' ((Functor.const _).obj d) ⋙ CategoryTheory.mopFunctor _
    refine (hB.isCocontinuousLinear_componentwise_param (targetPairData M N) R J
      (fun m n ↦ ?_) z).of_iso ?_
    · refine ((M.isCocontinuousLinear_right' m).comp
        (hB.isCocontinuousBilinear.cocontinuousLinear_right (n ⊙ᵣ d))).of_iso ?_
      refine NatIso.ofComponents (fun _ ↦ Iso.refl _) fun g ↦ ?_
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact ((congrArg (fun t ↦ _ ≫ (B.toFunctor.obj _).map t)
        (MonoidalRightAction.actionHomRight_id d n)).trans ((congrArg (_ ≫ ·)
          ((B.toFunctor.obj _).map_id _)).trans (Category.comp_id _))).symm
    · exact NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
        (Category.comp_id _).trans (Category.id_comp _).symm

include hB in
/-- A composite of the targets acts on the product, translating pairs componentwise. -/
theorem exists_targetTranslations (γ : CentralAlgebraComposition D₁ D₂ Y) :
    ∃ _ : MonoidalRightAction Y.carrier P.carrier, Nonempty (TargetTranslations γ M N B) := by
  obtain ⟨R⟩ := hB.nonempty_componentwiseExtension (targetPairData M N)
    (fun q ↦ M.isCocontinuousLinear_right q.unmop.1)
    (fun q ↦ N.isCocontinuousLinear_right q.unmop.2)
  obtain ⟨G, _, α, _, hc, hmid⟩ := γ.exists_endofunctorExtension P
    (targetTranslationsFunctor hB R) (targetMiddleNatIso hB R)
    (isCocontinuousBilinear_targetTranslationsFunctor hB R)
    (targetMiddleNatIso_crossing hB R)
  refine ⟨rightActionOfCocontinuous G, ?_⟩
  let _ := rightActionOfCocontinuous G
  let _ := (targetPairData M N).action k
  let E := BalancedPair.extend B
  let e (q : D₁.carrier × D₂.carrier) (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
      E.obj y ⊙ᵣ γ.proj.obj q ≅ E.obj (mop q ⊙ₗ y) :=
    ((evaluation P.carrier P.carrier).obj (E.obj y)).mapIso
      ((ObjectProperty.ι _).mapIso (α.app q)) ≪≫ R.iso (mop q) y
  refine ⟨{
    cocontinuous := fun x ↦ (G.obj x).property
    cocontinuous' := fun z ↦ hc z
    iso := e
    iso_naturality := fun q {y z} f ↦ ?_
    iso_naturality_right := fun {p q} φ y ↦ ?_
    iso_tensor := fun p q y ↦ ?_
    iso_unit := fun y ↦ ?_
    iso_middle := fun a y ↦ ?_ }⟩
  · refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) ((α.hom.app q).hom.naturality (E.map f))).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (R.iso_naturality (mop q) f)).trans
      (Category.assoc _ _ _).symm)
  · refine (Category.assoc _ _ _).symm.trans
      ((congrArg (fun t ↦ t.hom.app (E.obj y) ≫ _) (α.hom.naturality φ)).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (targetTranslationsFunctor_map_app hB R φ y)).trans (Category.assoc _ _ _).symm)
  · have hδ : (δ (γ.proj ⋙ G) p q).hom.app (E.obj y) ≫
          (α.hom.app q).hom.app ((G.obj (γ.proj.obj p)).obj.obj (E.obj y)) ≫
            (R.functor (mop q)).map ((α.hom.app p).hom.app (E.obj y)) =
        (α.hom.app (p ⊗ q)).hom.app (E.obj y) ≫
          (δ (targetTranslationsFunctor hB R) p q).hom.app (E.obj y) :=
      congrArg (fun t ↦ t.hom.app (E.obj y)) (natTrans_isMonoidal_δ α.hom p q)
    refine Eq.trans ?_ (comp_map_app_eq_of_comp_app_map (α.hom.app q).hom hδ
      (targetTranslationsFunctor_δ_app hB R p q y))
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    exact congrArg (_ ≫ ·) (Category.comp_id _)
  · refine Eq.trans ?_ ((congrArg (_ ≫ ·) (R.actUnit_hom_app hB.restrictsUniquely y)).trans
      (Category.assoc _ _ _).symm)
    refine Eq.trans ?_
      (congrArg (fun t ↦ t.hom.app (E.obj y)) (natTrans_isMonoidal_η α.hom)).symm
    exact congrArg (_ ≫ ·) (Category.comp_id _)
  · refine (Category.assoc _ _ _).symm.trans
      ((congrArg (fun t ↦ t.hom.app (E.obj y) ≫ _) (hmid a)).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (targetMiddleIso_app hB R a y)).trans (Category.assoc _ _ _).symm)

end CenteredBimodule

end Canon
