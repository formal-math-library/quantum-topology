import Canon.Other.Proofs.Lemmas.Category.Action.ExtensionCentering
import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.ComponentwiseAction
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Horizontal.PairCentering
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Horizontal.PairCommutation

/-!
# Centred structures on the balanced product of two centred bimodules

For centred bimodules `M : C₁ ⟶ D₁` and `N : C₂ ⟶ D₂`, the componentwise translations of their
balanced Deligne–Kelly product by pairs in the sources and by pairs in the targets commute, and
the outer centred structures of `M` and `N` compare those by central objects, naturally and
compatibly with half-braidings and tensor products.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 4.2.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u u'

namespace CenteredBimodule

open BalancedPair BalancedPair.ComponentwiseData

attribute [local instance] outerRightAction outerLeftAction fstLeftAction sndLeftAction
  fstRightAction sndRightAction MonoidalLeftAction.monoidalOppositeLeftAction

variable {k : Type w} [CommRing k] {A₁ A₂ A₃ : BraidedTensorCat.{w, v, u} k}
  {C₁ D₁ : CentralAlgebra A₁ A₂} {C₂ D₂ : CentralAlgebra A₂ A₃}
  (M : CenteredBimodule C₁ D₁) (N : CenteredBimodule C₂ D₂)
  [∀ c : A₂.carrier, (MonoidalRightAction.actionRight M.carrier c).Additive]
  [∀ c : A₂.carrier, (MonoidalRightAction.actionRight M.carrier c).Linear k]
  [∀ c : A₂.carrier, (MonoidalLeftAction.actionLeft N.carrier c).Additive]
  [∀ c : A₂.carrier, (MonoidalLeftAction.actionLeft N.carrier c).Linear k]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft M.carrier p).Additive]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft M.carrier p).Linear k]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft N.carrier p).Additive]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft N.carrier p).Linear k]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft M.carrier q).Additive]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft M.carrier q).Linear k]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft N.carrier q).Additive]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft N.carrier q).Linear k]

variable {P : Type u'} [Category.{v} P] [Preadditive P] [Linear k P]
  {B : BalancedFunctor k A₂.carrier M.carrier N.carrier P} (h : B.IsBalancedDeligneKellyProduct)
  (L : letI := (sourcePairData M N).action k
    ActionExtension (BalancedPair.extend B) (cocontinuousLinearFunctors k P P)
      (C₁.carrier × C₂.carrier))
  (R : letI := (targetPairData M N).action k
    ActionExtension (BalancedPair.extend B) (cocontinuousLinearFunctors k P P)
      (D₁.carrier × D₂.carrier)ᴹᵒᵖ)

/-- The commutation of the translations of the product. -/
noncomputable def productComm (p : C₁.carrier × C₂.carrier)
    (q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ) :
    letI := (sourcePairData M N).action k
    letI := (targetPairData M N).action k
    L.functor p ⋙ R.functor q ≅ R.functor q ⋙ L.functor p :=
  letI := (sourcePairData M N).action k
  letI := (targetPairData M N).action k
  L.commIso h.restrictsUniquely R (fun p q y ↦ pairComm M N p q y)
    (fun p q _ _ f ↦ pairComm_natural M N p q f) p q

/-- The centred structure for the first braided category, on the product. -/
noncomputable def centeringLeftLift (a : A₁.carrier) :
    letI := (sourcePairData M N).action k
    letI := (targetPairData M N).action k
    L.functor ((C₁.central.left.obj a).1, 𝟙_ C₂.carrier) ≅
      R.functor (MonoidalOpposite.mop ((D₁.central.left.obj a).1, 𝟙_ D₂.carrier)) :=
  letI := (sourcePairData M N).action k
  letI := (targetPairData M N).action k
  ActionExtension.centering h.restrictsUniquely L R (fun y ↦ centeringLeftPair M N a y)
    (fun _ _ f ↦ centeringLeftPair_natural M N a f)

/-- The centred structure for the last braided category, on the product. -/
noncomputable def centeringRightLift (a : A₃.carrier) :
    letI := (sourcePairData M N).action k
    letI := (targetPairData M N).action k
    L.functor (𝟙_ C₁.carrier, (C₂.central.right.obj a).1) ≅
      R.functor (MonoidalOpposite.mop (𝟙_ D₁.carrier, (D₂.central.right.obj a).1)) :=
  letI := (sourcePairData M N).action k
  letI := (targetPairData M N).action k
  ActionExtension.centering h.restrictsUniquely L R (fun y ↦ centeringRightPair M N a y)
    (fun _ _ f ↦ centeringRightPair_natural M N a f)

/-- The centred structure for the first braided category on the product is natural in the object. -/
theorem centeringLeftLift_naturality {a b : A₁.carrier} (φ : a ⟶ b) :
    letI := (sourcePairData M N).action k
    letI := (targetPairData M N).action k
    L.actMap h.restrictsUniquely ((C₁.central.left.map φ).f ×ₘ 𝟙 (𝟙_ C₂.carrier)) ≫
        (centeringLeftLift M N h L R b).hom =
      (centeringLeftLift M N h L R a).hom ≫
        R.actMap h.restrictsUniquely
          ((D₁.central.left.map φ).f ×ₘ 𝟙 (𝟙_ D₂.carrier) :
            ((D₁.central.left.obj a).1, 𝟙_ D₂.carrier) ⟶
              ((D₁.central.left.obj b).1, 𝟙_ D₂.carrier)).mop := by
  let _ := (sourcePairData M N).action k
  let _ := (targetPairData M N).action k
  refine ActionExtension.centering_naturality h.restrictsUniquely L R _ _ _ _ _ _ fun y ↦ ?_
  refine Eq.trans ?_ ((centeringLeftPair_naturality_left M N φ y).trans ?_)
  · exact congrArg (· ≫ _)
      (congrArg (BalancedPair.pair _) (MonoidalLeftAction.id_actionHomLeft _ y.snd))
  · exact congrArg (_ ≫ ·)
      (congrArg (BalancedPair.pair _) (MonoidalRightAction.actionHomRight_id _ y.snd).symm)

/-- The centred structure for the first braided category on the product crosses translations by
pairs in the sources by the half-braidings. -/
theorem centeringLeftLift_left_crossing (a : A₁.carrier) (p : C₁.carrier × C₂.carrier) :
    letI := (sourcePairData M N).action k
    letI := (targetPairData M N).action k
    Functor.whiskerLeft (L.functor p) (centeringLeftLift M N h L R a).hom =
      (L.actAssoc h.restrictsUniquely ((C₁.central.left.obj a).1, 𝟙_ C₂.carrier) p).inv ≫
        L.actMap h.restrictsUniquely
            (((C₁.central.left.obj a).2.β p.1).hom ×ₘ ((λ_ p.2).hom ≫ (ρ_ p.2).inv) :
              ((C₁.central.left.obj a).1, 𝟙_ C₂.carrier) ⊗ p ⟶
                p ⊗ ((C₁.central.left.obj a).1, 𝟙_ C₂.carrier)) ≫
          (L.actAssoc h.restrictsUniquely p ((C₁.central.left.obj a).1, 𝟙_ C₂.carrier)).hom ≫
            Functor.whiskerRight (centeringLeftLift M N h L R a).hom (L.functor p) ≫
              (productComm M N h L R p
                (MonoidalOpposite.mop ((D₁.central.left.obj a).1, 𝟙_ D₂.carrier))).inv := by
  let _ := (sourcePairData M N).action k
  let _ := (targetPairData M N).action k
  refine ActionExtension.centering_left_crossing h.restrictsUniquely L R _ _ _
    (fun p q _ _ f ↦ pairComm_natural M N p q f) p _ fun y ↦ ?_
  refine (centeringLeftPair_left_action M N a p y).trans ?_
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))
  refine congrArg (· ≫ _) ?_
  exact ((congrArg (_ ≫ ·) (BalancedPair.pair_comp_pair (x := ⟨_, _⟩)
    (y := ⟨_, _⟩) (z := ⟨_, _⟩) _ _ _ _)).trans
    (BalancedPair.pair_comp_pair (x := ⟨_, _⟩) (y := ⟨_, _⟩) (z := ⟨_, _⟩) _ _ _ _)).symm

/-- The centred structure for the first braided category on the product crosses translations by
pairs in the targets by the half-braidings. -/
theorem centeringLeftLift_right_crossing (a : A₁.carrier) (q : D₁.carrier × D₂.carrier) :
    letI := (sourcePairData M N).action k
    letI := (targetPairData M N).action k
    Functor.whiskerLeft (R.functor (MonoidalOpposite.mop q))
        (centeringLeftLift M N h L R a).hom =
      (productComm M N h L R ((C₁.central.left.obj a).1, 𝟙_ C₂.carrier)
          (MonoidalOpposite.mop q)).inv ≫
        Functor.whiskerRight (centeringLeftLift M N h L R a).hom
            (R.functor (MonoidalOpposite.mop q)) ≫
          (R.actAssoc h.restrictsUniquely (MonoidalOpposite.mop q)
              (MonoidalOpposite.mop ((D₁.central.left.obj a).1, 𝟙_ D₂.carrier))).inv ≫
            R.actMap h.restrictsUniquely
                (a := MonoidalOpposite.mop q ⊗
                  MonoidalOpposite.mop ((D₁.central.left.obj a).1, 𝟙_ D₂.carrier))
                (a' := MonoidalOpposite.mop ((D₁.central.left.obj a).1, 𝟙_ D₂.carrier) ⊗
                  MonoidalOpposite.mop q)
                (((D₁.central.left.obj a).2.β q.1).hom ×ₘ ((λ_ q.2).hom ≫ (ρ_ q.2).inv) :
                  ((D₁.central.left.obj a).1, 𝟙_ D₂.carrier) ⊗ q ⟶
                    q ⊗ ((D₁.central.left.obj a).1, 𝟙_ D₂.carrier)).mop ≫
              (R.actAssoc h.restrictsUniquely
                (MonoidalOpposite.mop ((D₁.central.left.obj a).1, 𝟙_ D₂.carrier))
                (MonoidalOpposite.mop q)).hom := by
  let _ := (sourcePairData M N).action k
  let _ := (targetPairData M N).action k
  refine ActionExtension.centering_right_crossing h.restrictsUniquely L R _ _ _
    (fun p q _ _ f ↦ pairComm_natural M N p q f) _ _ fun y ↦ ?_
  refine (centeringLeftPair_right_action M N a q y).trans ?_
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  exact ((congrArg (_ ≫ ·) (BalancedPair.pair_comp_pair (x := ⟨_, _⟩)
    (y := ⟨_, _⟩) (z := ⟨_, _⟩) _ _ _ _)).trans
    (BalancedPair.pair_comp_pair (x := ⟨_, _⟩) (y := ⟨_, _⟩) (z := ⟨_, _⟩) _ _ _ _)).symm

/-- The centred structure for the first braided category on the product is multiplicative. -/
theorem centeringLeftLift_tensor (a b : A₁.carrier) :
    letI := (sourcePairData M N).action k
    letI := (targetPairData M N).action k
    (centeringLeftLift M N h L R (a ⊗ b)).hom =
      L.actMap h.restrictsUniquely
          ((δ C₁.central.left a b).f ×ₘ (λ_ (𝟙_ C₂.carrier)).inv :
            ((C₁.central.left.obj (a ⊗ b)).1, 𝟙_ C₂.carrier) ⟶
              ((C₁.central.left.obj a).1, 𝟙_ C₂.carrier) ⊗
                ((C₁.central.left.obj b).1, 𝟙_ C₂.carrier)) ≫
        (L.actAssoc h.restrictsUniquely ((C₁.central.left.obj a).1, 𝟙_ C₂.carrier)
            ((C₁.central.left.obj b).1, 𝟙_ C₂.carrier)).hom ≫
          Functor.whiskerRight (centeringLeftLift M N h L R b).hom
              (L.functor ((C₁.central.left.obj a).1, 𝟙_ C₂.carrier)) ≫
            (productComm M N h L R ((C₁.central.left.obj a).1, 𝟙_ C₂.carrier)
                (MonoidalOpposite.mop ((D₁.central.left.obj b).1, 𝟙_ D₂.carrier))).inv ≫
              Functor.whiskerRight (centeringLeftLift M N h L R a).hom
                  (R.functor
                    (MonoidalOpposite.mop ((D₁.central.left.obj b).1, 𝟙_ D₂.carrier))) ≫
                (R.actAssoc h.restrictsUniquely
                    (MonoidalOpposite.mop ((D₁.central.left.obj b).1, 𝟙_ D₂.carrier))
                    (MonoidalOpposite.mop ((D₁.central.left.obj a).1, 𝟙_ D₂.carrier))).inv ≫
                  R.actMap h.restrictsUniquely
                    (a := MonoidalOpposite.mop ((D₁.central.left.obj b).1, 𝟙_ D₂.carrier) ⊗
                      MonoidalOpposite.mop ((D₁.central.left.obj a).1, 𝟙_ D₂.carrier))
                    ((μ D₁.central.left a b).f ×ₘ (λ_ (𝟙_ D₂.carrier)).hom :
                      ((D₁.central.left.obj a).1, 𝟙_ D₂.carrier) ⊗
                          ((D₁.central.left.obj b).1, 𝟙_ D₂.carrier) ⟶
                        ((D₁.central.left.obj (a ⊗ b)).1, 𝟙_ D₂.carrier)).mop := by
  let _ := (sourcePairData M N).action k
  let _ := (targetPairData M N).action k
  refine ActionExtension.centering_tensor h.restrictsUniquely L R _ _ _
    (fun p q _ _ f ↦ pairComm_natural M N p q f) _ _ _ _ _ _ fun y ↦ ?_
  refine (centeringLeftPair_tensor M N a b y).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congr (congrArg (· ≫ ·) (BalancedPair.pair_comp_pair (x := ⟨_, _⟩)
    (y := ⟨_, _⟩) (z := ⟨_, _⟩) _ _ _ _).symm)
    (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)))
  exact (BalancedPair.pair_comp_pair (x := ⟨_, _⟩) (y := ⟨_, _⟩) (z := ⟨_, _⟩) _ _ _ _).symm

/-- The centred structure for the last braided category on the product is natural in the object. -/
theorem centeringRightLift_naturality {a b : A₃.carrier} (φ : a ⟶ b) :
    letI := (sourcePairData M N).action k
    letI := (targetPairData M N).action k
    L.actMap h.restrictsUniquely (𝟙 (𝟙_ C₁.carrier) ×ₘ (C₂.central.right.map φ).f) ≫
        (centeringRightLift M N h L R b).hom =
      (centeringRightLift M N h L R a).hom ≫
        R.actMap h.restrictsUniquely
          (𝟙 (𝟙_ D₁.carrier) ×ₘ (D₂.central.right.map φ).f :
            (𝟙_ D₁.carrier, (D₂.central.right.obj a).1) ⟶
              (𝟙_ D₁.carrier, (D₂.central.right.obj b).1)).mop := by
  let _ := (sourcePairData M N).action k
  let _ := (targetPairData M N).action k
  refine ActionExtension.centering_naturality h.restrictsUniquely L R _ _ _ _ _ _ fun y ↦ ?_
  refine Eq.trans ?_ ((centeringRightPair_naturality_left M N φ y).trans ?_)
  · exact congrArg (· ≫ _)
      (congrArg (BalancedPair.pair · _) (MonoidalLeftAction.id_actionHomLeft _ y.fst))
  · exact congrArg (_ ≫ ·)
      (congrArg (BalancedPair.pair · _) (MonoidalRightAction.actionHomRight_id _ y.fst).symm)

/-- The centred structure for the last braided category on the product crosses translations by
pairs in the sources by the half-braidings. -/
theorem centeringRightLift_left_crossing (a : A₃.carrier) (p : C₁.carrier × C₂.carrier) :
    letI := (sourcePairData M N).action k
    letI := (targetPairData M N).action k
    Functor.whiskerLeft (L.functor p) (centeringRightLift M N h L R a).hom =
      (L.actAssoc h.restrictsUniquely (𝟙_ C₁.carrier, (C₂.central.right.obj a).1) p).inv ≫
        L.actMap h.restrictsUniquely
            (((λ_ p.1).hom ≫ (ρ_ p.1).inv) ×ₘ ((C₂.central.right.obj a).2.β p.2).hom :
              (𝟙_ C₁.carrier, (C₂.central.right.obj a).1) ⊗ p ⟶
                p ⊗ (𝟙_ C₁.carrier, (C₂.central.right.obj a).1)) ≫
          (L.actAssoc h.restrictsUniquely p (𝟙_ C₁.carrier, (C₂.central.right.obj a).1)).hom ≫
            Functor.whiskerRight (centeringRightLift M N h L R a).hom (L.functor p) ≫
              (productComm M N h L R p
                (MonoidalOpposite.mop (𝟙_ D₁.carrier, (D₂.central.right.obj a).1))).inv := by
  let _ := (sourcePairData M N).action k
  let _ := (targetPairData M N).action k
  refine ActionExtension.centering_left_crossing h.restrictsUniquely L R _ _ _
    (fun p q _ _ f ↦ pairComm_natural M N p q f) p _ fun y ↦ ?_
  refine (centeringRightPair_left_action M N a p y).trans ?_
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))
  refine congrArg (· ≫ _) ?_
  exact ((congrArg (_ ≫ ·) (BalancedPair.pair_comp_pair (x := ⟨_, _⟩)
    (y := ⟨_, _⟩) (z := ⟨_, _⟩) _ _ _ _)).trans
    (BalancedPair.pair_comp_pair (x := ⟨_, _⟩) (y := ⟨_, _⟩) (z := ⟨_, _⟩) _ _ _ _)).symm

/-- The centred structure for the last braided category on the product crosses translations by
pairs in the targets by the half-braidings. -/
theorem centeringRightLift_right_crossing (a : A₃.carrier) (q : D₁.carrier × D₂.carrier) :
    letI := (sourcePairData M N).action k
    letI := (targetPairData M N).action k
    Functor.whiskerLeft (R.functor (MonoidalOpposite.mop q))
        (centeringRightLift M N h L R a).hom =
      (productComm M N h L R (𝟙_ C₁.carrier, (C₂.central.right.obj a).1)
          (MonoidalOpposite.mop q)).inv ≫
        Functor.whiskerRight (centeringRightLift M N h L R a).hom
            (R.functor (MonoidalOpposite.mop q)) ≫
          (R.actAssoc h.restrictsUniquely (MonoidalOpposite.mop q)
              (MonoidalOpposite.mop (𝟙_ D₁.carrier, (D₂.central.right.obj a).1))).inv ≫
            R.actMap h.restrictsUniquely
                (a := MonoidalOpposite.mop q ⊗
                  MonoidalOpposite.mop (𝟙_ D₁.carrier, (D₂.central.right.obj a).1))
                (a' := MonoidalOpposite.mop (𝟙_ D₁.carrier, (D₂.central.right.obj a).1) ⊗
                  MonoidalOpposite.mop q)
                (((λ_ q.1).hom ≫ (ρ_ q.1).inv) ×ₘ ((D₂.central.right.obj a).2.β q.2).hom :
                  (𝟙_ D₁.carrier, (D₂.central.right.obj a).1) ⊗ q ⟶
                    q ⊗ (𝟙_ D₁.carrier, (D₂.central.right.obj a).1)).mop ≫
              (R.actAssoc h.restrictsUniquely
                (MonoidalOpposite.mop (𝟙_ D₁.carrier, (D₂.central.right.obj a).1))
                (MonoidalOpposite.mop q)).hom := by
  let _ := (sourcePairData M N).action k
  let _ := (targetPairData M N).action k
  refine ActionExtension.centering_right_crossing h.restrictsUniquely L R _ _ _
    (fun p q _ _ f ↦ pairComm_natural M N p q f) _ _ fun y ↦ ?_
  refine (centeringRightPair_right_action M N a q y).trans ?_
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  exact ((congrArg (_ ≫ ·) (BalancedPair.pair_comp_pair (x := ⟨_, _⟩)
    (y := ⟨_, _⟩) (z := ⟨_, _⟩) _ _ _ _)).trans
    (BalancedPair.pair_comp_pair (x := ⟨_, _⟩) (y := ⟨_, _⟩) (z := ⟨_, _⟩) _ _ _ _)).symm

/-- The centred structure for the last braided category on the product is multiplicative. -/
theorem centeringRightLift_tensor (a b : A₃.carrier) :
    letI := (sourcePairData M N).action k
    letI := (targetPairData M N).action k
    (centeringRightLift M N h L R (a ⊗ b)).hom =
      L.actMap h.restrictsUniquely
          ((λ_ (𝟙_ C₁.carrier)).inv ×ₘ (δ C₂.central.right a b).f :
            (𝟙_ C₁.carrier, (C₂.central.right.obj (a ⊗ b)).1) ⟶
              (𝟙_ C₁.carrier, (C₂.central.right.obj a).1) ⊗
                (𝟙_ C₁.carrier, (C₂.central.right.obj b).1)) ≫
        (L.actAssoc h.restrictsUniquely (𝟙_ C₁.carrier, (C₂.central.right.obj a).1)
            (𝟙_ C₁.carrier, (C₂.central.right.obj b).1)).hom ≫
          Functor.whiskerRight (centeringRightLift M N h L R b).hom
              (L.functor (𝟙_ C₁.carrier, (C₂.central.right.obj a).1)) ≫
            (productComm M N h L R (𝟙_ C₁.carrier, (C₂.central.right.obj a).1)
                (MonoidalOpposite.mop (𝟙_ D₁.carrier, (D₂.central.right.obj b).1))).inv ≫
              Functor.whiskerRight (centeringRightLift M N h L R a).hom
                  (R.functor
                    (MonoidalOpposite.mop (𝟙_ D₁.carrier, (D₂.central.right.obj b).1))) ≫
                (R.actAssoc h.restrictsUniquely
                    (MonoidalOpposite.mop (𝟙_ D₁.carrier, (D₂.central.right.obj b).1))
                    (MonoidalOpposite.mop (𝟙_ D₁.carrier, (D₂.central.right.obj a).1))).inv ≫
                  R.actMap h.restrictsUniquely
                    (a := MonoidalOpposite.mop (𝟙_ D₁.carrier, (D₂.central.right.obj b).1) ⊗
                      MonoidalOpposite.mop (𝟙_ D₁.carrier, (D₂.central.right.obj a).1))
                    ((λ_ (𝟙_ D₁.carrier)).hom ×ₘ (μ D₂.central.right a b).f :
                      (𝟙_ D₁.carrier, (D₂.central.right.obj a).1) ⊗
                          (𝟙_ D₁.carrier, (D₂.central.right.obj b).1) ⟶
                        (𝟙_ D₁.carrier, (D₂.central.right.obj (a ⊗ b)).1)).mop := by
  let _ := (sourcePairData M N).action k
  let _ := (targetPairData M N).action k
  refine ActionExtension.centering_tensor h.restrictsUniquely L R _ _ _
    (fun p q _ _ f ↦ pairComm_natural M N p q f) _ _ _ _ _ _ fun y ↦ ?_
  refine (centeringRightPair_tensor M N a b y).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congr (congrArg (· ≫ ·) (BalancedPair.pair_comp_pair (x := ⟨_, _⟩)
    (y := ⟨_, _⟩) (z := ⟨_, _⟩) _ _ _ _).symm)
    (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)))
  exact (BalancedPair.pair_comp_pair (x := ⟨_, _⟩) (y := ⟨_, _⟩) (z := ⟨_, _⟩) _ _ _ _).symm

end CenteredBimodule

end Canon
