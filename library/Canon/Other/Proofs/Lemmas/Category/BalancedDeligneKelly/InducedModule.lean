import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.Family
import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.Restrict

/-!
# Balanced functors out of an induced module category

For a monoidal functor `g : A ⥤ Q`, a right `A`-module category `X` and an `A`-linear functor `j`
from `X` to a right `Q`-module category `T`, suppose that `T` is induced from `X`: acting on the
image of `j` exhibits `T` as the balanced Deligne–Kelly product of `X` and `Q` over `A`. Then
restriction along `g` and `j` identifies balanced functors over `Q` out of `T` and any left
`Q`-module category with balanced functors over `A` out of `X` and that category.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.6.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.LaxRightLinear Functor.OplaxRightLinear

namespace Canon

universe w v u₁ u₂ u₃ u₅ u u'

variable {k : Type w} [CommRing k]
  {A : Type u₁} [Category.{v} A] [MonoidalCategory A]
  {Q : Type u₂} [Category.{v} Q] [MonoidalCategory Q] [Preadditive Q] [Linear k Q]
  {X : Type u₃} [Category.{v} X] [Preadditive X] [Linear k X] [MonoidalRightAction A X]
  {T : Type u} [Category.{v} T] [Preadditive T] [Linear k T] [MonoidalRightAction Q T]
  {V : Type u₅} [Category.{v} V] [Preadditive V] [Linear k V] [MonoidalLeftAction Q V]
  {L : Type u'} [Category.{v} L] [Preadditive L] [Linear k L]

attribute [local instance] MonoidalCategory.selfLeftAction

namespace BalancedFunctor

/-- A right action, right exact linear in each variable, as a balanced functor out of the module
category and the acting one. -/
def ofRightAction
    (h₁ : ∀ q : Q, IsRightExactLinear k (MonoidalRightAction.actionRight T q))
    (h₂ : ∀ t : T, IsRightExactLinear k (MonoidalRightAction.actionLeft Q t : Q ⥤ T)) :
    BalancedFunctor k Q T Q T where
  toFunctor := (MonoidalRightAction.curriedAction Q T).flip
  rightExactLinear_left := h₂
  rightExactLinear_right := h₁
  balance t q r := (MonoidalRightAction.actionAssocIso t q r).symm
  balance_naturality_left {t t'} f q r := by
    change (f ⊵ᵣ q) ⊵ᵣ r ≫ (αᵣ t' q r).inv = (αᵣ t q r).inv ≫ f ⊵ᵣ (q ⊗ r)
    simp
  balance_naturality_middle t {q q'} f r := by
    change (t ⊴ᵣ f) ⊵ᵣ r ≫ (αᵣ t q' r).inv = (αᵣ t q r).inv ≫ t ⊴ᵣ (f ▷ r)
    simp
  balance_naturality_right t q {r r'} f := by
    change (t ⊙ᵣ q) ⊴ᵣ f ≫ (αᵣ t q r').inv = (αᵣ t q r).inv ≫ t ⊴ᵣ (q ◁ f)
    simp
  pentagon t q q' r := by
    change (αᵣ t (q ⊗ q') r).inv ≫ t ⊴ᵣ (α_ q q' r).hom =
      (αᵣ t q q').hom ⊵ᵣ r ≫ (αᵣ (t ⊙ᵣ q) q' r).inv ≫ (αᵣ t q (q' ⊗ r)).inv
    simp [Iso.inv_comp_eq, ← MonoidalRightAction.actionHom_associator_assoc]
  triangle t r := by
    change (αᵣ t (𝟙_ Q) r).inv ≫ t ⊴ᵣ (λ_ r).hom = (ρᵣ t).hom ⊵ᵣ r
    simp

variable (g : A ⥤ Q) [g.Monoidal] (j : X ⥤ T)
  (hj : letI := restrictRightAction g T; j.RightLinear A)
  (h₁ : ∀ q : Q, IsRightExactLinear k (MonoidalRightAction.actionRight T q))
  (h₂ : ∀ t : T, IsRightExactLinear k (MonoidalRightAction.actionLeft Q t : Q ⥤ T))

/-- Acting on the image of `j`, as a balanced functor over `A`. -/
def inducedBalanced (hj' : IsRightExactLinear k j) :
    letI := restrictLeftAction g Q
    BalancedFunctor k A X Q T :=
  (ofRightAction h₁ h₂).restrictAlong g j hj hj'

variable {g j hj h₁ h₂} {hj' : IsCocontinuousLinear k j} [IsLocallyPresentable.{v} L]
  [Small.{max u (v + 1)} L]
  (hG : letI := restrictLeftAction g Q
    (inducedBalanced g j hj h₁ h₂ hj'.isRightExactLinear).IsBalancedDeligneKellyProduct)

include hG

/-- Balanced transformations out of an induced module category agree as soon as they agree on the
image of `j`. -/
theorem hom_ext_induced {F G : CocontinuousBalancedFunctor k Q T V L} {η θ : F ⟶ G}
    (h : ∀ x v, (η.hom.toNatTrans.app (j.obj x)).app v =
      (θ.hom.toNatTrans.app (j.obj x)).app v) : η = θ := by
  refine ObjectProperty.hom_ext _ (BalancedFunctor.hom_ext ?_)
  let := restrictLeftAction g Q
  let := restrictRightAction g T
  ext t v
  refine congr_app (hG.natTrans_ext (F.property.cocontinuousLinear_right v)
    (G.property.cocontinuousLinear_right v)
    (α := ((flipFunctor T V L).map η.hom.toNatTrans).app v)
    (β := ((flipFunctor T V L).map θ.hom.toNatTrans).app v) fun x q ↦ ?_) t
  change (η.hom.toNatTrans.app (j.obj x ⊙ᵣ q)).app v = (θ.hom.toNatTrans.app (j.obj x ⊙ᵣ q)).app v
  rw [← cancel_mono (G.obj.balance (j.obj x) q v).hom, ← η.hom.comm, ← θ.hom.comm, h]

/-- A balanced transformation over `A` between restrictions comes from one over `Q`. -/
theorem exists_transformation_induced
    (hT : ∀ q : Q, IsCocontinuousLinear k (MonoidalRightAction.actionRight T q))
    (F G : CocontinuousBalancedFunctor k Q T V L)
    (τ : letI := restrictLeftAction g V
      (restrictAlongFunctor g j hj hj').obj F ⟶ (restrictAlongFunctor g j hj hj').obj G) :
    letI := restrictLeftAction g V
    ∃ η : F ⟶ G, ∀ x v, (η.hom.toNatTrans.app (j.obj x)).app v =
      (τ.hom.toNatTrans.app x).app v := by
  let := restrictLeftAction g Q
  let := restrictLeftAction g V
  let := restrictRightAction g T
  let := hj
  obtain ⟨σ, hσ, hσx, hσv, hσa⟩ :
      ∃ σ : ∀ x v, (F.obj.toFunctor.obj (j.obj x)).obj v ⟶ (G.obj.toFunctor.obj (j.obj x)).obj v,
        (∀ x v, σ x v = (τ.hom.toNatTrans.app x).app v) ∧
        (∀ {x x'} (f : x ⟶ x') v, (F.obj.toFunctor.map (j.map f)).app v ≫ σ x' v =
          σ x v ≫ (G.obj.toFunctor.map (j.map f)).app v) ∧
        (∀ x {v v'} (f : v ⟶ v'), (F.obj.toFunctor.obj (j.obj x)).map f ≫ σ x v' =
          σ x v ≫ (G.obj.toFunctor.obj (j.obj x)).map f) ∧
        ∀ x a v, (F.obj.toFunctor.map (δᵣ j x a)).app v ≫
            (F.obj.balance (j.obj x) (g.obj a) v).hom ≫ σ x (g.obj a ⊙ₗ v) =
          σ (x ⊙ᵣ a) v ≫ (G.obj.toFunctor.map (δᵣ j x a)).app v ≫
            (G.obj.balance (j.obj x) (g.obj a) v).hom :=
    ⟨fun x v ↦ (τ.hom.toNatTrans.app x).app v, fun _ _ ↦ rfl,
      fun f v ↦ NatTrans.congr_app (τ.hom.toNatTrans.naturality f) v,
      fun x _ _ f ↦ (τ.hom.toNatTrans.app x).naturality f,
      fun x a v ↦ (Category.assoc _ _ _).symm.trans (τ.hom.comm x a v)⟩
  let φ : ∀ (v : V) (x : X) (q : Q), (F.obj.toFunctor.obj (j.obj x ⊙ᵣ q)).obj v ⟶
      (G.obj.toFunctor.obj (j.obj x ⊙ᵣ q)).obj v := fun v x q ↦
    (F.obj.balance (j.obj x) q v).hom ≫ σ x (q ⊙ₗ v) ≫ (G.obj.balance (j.obj x) q v).inv
  have hφx : ∀ (v : V) {x x' : X} (f : x ⟶ x') (q : Q),
      (F.obj.toFunctor.map (j.map f ⊵ᵣ q)).app v ≫ φ v x' q =
        φ v x q ≫ (G.obj.toFunctor.map (j.map f ⊵ᵣ q)).app v := fun v x x' f q ↦ by
    rw [← cancel_mono (G.obj.balance (j.obj x') q v).hom]
    simp [φ, G.obj.balance_naturality_left,
      reassoc_of% (F.obj.balance_naturality_left (j.map f) q v), hσx]
  have hφq : ∀ (v : V) (x : X) {q q' : Q} (f : q ⟶ q'),
      (F.obj.toFunctor.map (j.obj x ⊴ᵣ f)).app v ≫ φ v x q' =
        φ v x q ≫ (G.obj.toFunctor.map (j.obj x ⊴ᵣ f)).app v := fun v x q q' f ↦ by
    rw [← cancel_mono (G.obj.balance (j.obj x) q' v).hom]
    simp [φ, G.obj.balance_naturality_middle,
      reassoc_of% (F.obj.balance_naturality_middle (j.obj x) f v), hσv]
  have hpent : ∀ (H : CocontinuousBalancedFunctor k Q T V L) (v : V) (t : T) (q r : Q),
      (H.obj.toFunctor.map (αᵣ t q r).inv).app v ≫ (H.obj.balance t (q ⊗ r) v).hom =
        (H.obj.balance (t ⊙ᵣ q) r v).hom ≫ (H.obj.balance t q (r ⊙ₗ v)).hom ≫
          (H.obj.toFunctor.obj t).map (αₗ q r v).inv := fun H v t q r ↦ by
    rw [← cancel_mono ((H.obj.toFunctor.obj t).map (αₗ q r v).hom)]
    simp only [Category.assoc, H.obj.pentagon, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.comp_id, ← NatTrans.comp_app_assoc]
    simp
  have hφb : ∀ (v : V) (x : X) (a : A) (q : Q),
      (F.obj.toFunctor.map ((δᵣ j x a) ⊵ᵣ q ≫ (αᵣ (j.obj x) (g.obj a) q).inv)).app v ≫
          φ v x (g.obj a ⊗ q) =
        φ v (x ⊙ᵣ a) q ≫
          (G.obj.toFunctor.map ((δᵣ j x a) ⊵ᵣ q ≫ (αᵣ (j.obj x) (g.obj a) q).inv)).app v :=
    fun v x a q ↦ by
      rw [← cancel_mono (G.obj.balance (j.obj x) (g.obj a ⊗ q) v).hom]
      simp [φ, hpent, reassoc_of% (hpent F v (j.obj x) (g.obj a) q), hσv]
      erw [reassoc_of% (F.obj.balance_naturality_left (δᵣ j x a) q v),
        reassoc_of% (hσa x a (q ⊙ₗ v)),
        reassoc_of% (G.obj.balance_naturality_left (δᵣ j x a) q v), Iso.inv_hom_id_assoc]
  choose η hη using fun v ↦ hG.exists_natTrans (F.property.cocontinuousLinear_right v)
    (G.property.cocontinuousLinear_right v) (fun x q ↦ φ v x q)
    (fun f q ↦ hφx v f q) (fun x _ _ f ↦ hφq v x f) (fun x a q ↦ hφb v x a q)
  have hnat : ∀ {v v' : V} (f : v ⟶ v') (t : T),
      (F.obj.toFunctor.obj t).map f ≫ (η v').app t =
        (η v).app t ≫ (G.obj.toFunctor.obj t).map f := fun {v v'} f t ↦ by
    refine congr_app (hG.natTrans_ext (F.property.cocontinuousLinear_right v)
      (G.property.cocontinuousLinear_right v')
      (α := F.obj.toFunctor.flip.map f ≫ η v')
      (β := η v ≫ G.obj.toFunctor.flip.map f) fun x q ↦ ?_) t
    change (F.obj.toFunctor.obj (j.obj x ⊙ᵣ q)).map f ≫ (η v').app _ =
      (η v).app _ ≫ (G.obj.toFunctor.obj (j.obj x ⊙ᵣ q)).map f
    erw [hη, hη]
    rw [← cancel_mono (G.obj.balance (j.obj x) q v').hom]
    simp [φ, G.obj.balance_naturality_right,
      reassoc_of% (F.obj.balance_naturality_right (j.obj x) q f), hσv]
  let η' : F.obj.toFunctor ⟶ G.obj.toFunctor :=
    { app := fun t ↦ { app := fun v ↦ (η v).app t, naturality := fun _ _ f ↦ hnat f t }
      naturality := fun _ _ f ↦ NatTrans.ext (funext fun v ↦ (η v).naturality f) }
  have hη' : ∀ x v, (η v).app (j.obj x) = σ x v := fun x v ↦ by
    have h := (η v).naturality (MonoidalRightAction.actionUnitIso (C := Q) (j.obj x)).hom
    erw [hη] at h
    change (F.obj.toFunctor.map (MonoidalRightAction.actionUnitIso (C := Q) (j.obj x)).hom).app v
        ≫ _ = φ v x (𝟙_ Q) ≫
      (G.obj.toFunctor.map (MonoidalRightAction.actionUnitIso (C := Q) (j.obj x)).hom).app v at h
    rw [← F.obj.triangle, ← G.obj.triangle] at h
    simp [φ, ← hσv] at h
    exact (cancel_epi _).1 h
  refine ⟨ObjectProperty.homMk { toNatTrans := η', comm := ?_ },
    fun x v ↦ (hη' x v).trans (hσ x v)⟩
  intro t q v
  refine hG.hom_ext (F := MonoidalRightAction.actionRight T q ⋙ F.obj.toFunctor.flip.obj v)
    (G := G.obj.toFunctor.flip.obj (q ⊙ₗ v)) ?_ ?_
    (fun t ↦ (F.obj.balance t q v).hom ≫ (η (q ⊙ₗ v)).app t)
    (fun t ↦ (η v).app (t ⊙ᵣ q) ≫ (G.obj.balance t q v).hom) ?_ ?_ ?_ t
  · have := hT q
    have h := F.property.cocontinuousLinear_right v
    obtain ⟨_, _, _⟩ := this
    obtain ⟨_, _, _⟩ := h
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  · exact G.property.cocontinuousLinear_right (q ⊙ₗ v)
  · intro t t' u
    change (F.obj.toFunctor.map (u ⊵ᵣ q)).app v ≫ (F.obj.balance t' q v).hom ≫ _ =
      ((F.obj.balance t q v).hom ≫ _) ≫ (G.obj.toFunctor.map u).app (q ⊙ₗ v)
    rw [reassoc_of% (F.obj.balance_naturality_left u q v), Category.assoc]
    exact congrArg (_ ≫ ·) ((η (q ⊙ₗ v)).naturality u)
  · intro t t' u
    change (F.obj.toFunctor.map (u ⊵ᵣ q)).app v ≫ (η v).app (t' ⊙ᵣ q) ≫ _ =
      ((η v).app (t ⊙ᵣ q) ≫ (G.obj.balance t q v).hom) ≫ (G.obj.toFunctor.map u).app (q ⊙ₗ v)
    rw [Category.assoc, ← G.obj.balance_naturality_left u q v, ← Category.assoc,
      ← Category.assoc]
    exact congrArg (· ≫ _) ((η v).naturality (u ⊵ᵣ q))
  · intro x p
    change (F.obj.balance (j.obj x ⊙ᵣ p) q v).hom ≫ (η (q ⊙ₗ v)).app (j.obj x ⊙ᵣ p) =
      (η v).app ((j.obj x ⊙ᵣ p) ⊙ᵣ q) ≫ (G.obj.balance (j.obj x ⊙ᵣ p) q v).hom
    have h₁ := (η v).naturality (αᵣ (j.obj x) p q).inv
    erw [hη] at h₁
    have h₂ : (η (q ⊙ₗ v)).app (j.obj x ⊙ᵣ p) = φ (q ⊙ₗ v) x p := hη _ _ _
    change (F.obj.toFunctor.map (αᵣ (j.obj x) p q).inv).app v ≫ φ v x (p ⊗ q) =
      (η v).app ((j.obj x ⊙ᵣ p) ⊙ᵣ q) ≫
        (G.obj.toFunctor.map (αᵣ (j.obj x) p q).inv).app v at h₁
    rw [h₂, ← cancel_mono (G.obj.balance (j.obj x) p (q ⊙ₗ v)).hom,
      ← cancel_mono ((G.obj.toFunctor.obj (j.obj x)).map (αₗ p q v).inv)]
    simp only [Category.assoc]
    rw [← hpent G v (j.obj x) p q, ← reassoc_of% h₁]
    simp [φ, hσv, reassoc_of% (hpent F v (j.obj x) p q)]

omit hG in
/-- A balanced functor over `A` out of `X` and `V`, fed with the action of `Q` on a fixed object
of `V`. -/
def actionSection
    (hV : ∀ v : V, IsCocontinuousLinear k (MonoidalLeftAction.actionRight Q v : Q ⥤ V))
    (F : letI := restrictLeftAction g V; CocontinuousBalancedFunctor k A X V L) (v : V) :
    letI := restrictLeftAction g Q
    CocontinuousBalancedFunctor k A X Q L :=
  letI := restrictLeftAction g Q
  letI := restrictLeftAction g V
  ⟨{ toFunctor := F.obj.toFunctor ⋙
      (Functor.whiskeringLeft Q V L).obj (MonoidalLeftAction.actionRight Q v)
     rightExactLinear_left := fun x ↦
      (hV v).isRightExactLinear.comp (F.obj.rightExactLinear_left x)
     rightExactLinear_right := fun q ↦ F.obj.rightExactLinear_right (q ⊙ₗ v)
     balance := fun x a q ↦ F.obj.balance x a (q ⊙ₗ v) ≪≫
      (F.obj.toFunctor.obj x).mapIso (αₗ (g.obj a) q v).symm
     balance_naturality_left := fun {x x'} f a q ↦ by
      change (F.obj.toFunctor.map (f ⊵ᵣ a)).app (q ⊙ₗ v) ≫
          (F.obj.balance x' a (q ⊙ₗ v)).hom ≫
            (F.obj.toFunctor.obj x').map (αₗ (g.obj a) q v).inv =
        ((F.obj.balance x a (q ⊙ₗ v)).hom ≫
            (F.obj.toFunctor.obj x).map (αₗ (g.obj a) q v).inv) ≫
          (F.obj.toFunctor.map f).app ((g.obj a ⊗ q) ⊙ₗ v)
      rw [reassoc_of% (F.obj.balance_naturality_left f a (q ⊙ₗ v)), Category.assoc]
      exact congrArg (_ ≫ ·) ((F.obj.toFunctor.map f).naturality _).symm
     balance_naturality_middle := fun x {a a'} f q ↦ by
      change (F.obj.toFunctor.map (x ⊴ᵣ f)).app (q ⊙ₗ v) ≫
          (F.obj.balance x a' (q ⊙ₗ v)).hom ≫
            (F.obj.toFunctor.obj x).map (αₗ (g.obj a') q v).inv =
        ((F.obj.balance x a (q ⊙ₗ v)).hom ≫
            (F.obj.toFunctor.obj x).map (αₗ (g.obj a) q v).inv) ≫
          (F.obj.toFunctor.obj x).map ((g.map f ▷ q) ⊵ₗ v)
      rw [reassoc_of% (F.obj.balance_naturality_middle x f (q ⊙ₗ v)), Category.assoc,
        ← Functor.map_comp, ← Functor.map_comp]
      refine congrArg (_ ≫ ·) (congrArg (F.obj.toFunctor.obj x).map ?_)
      change g.map f ⊵ₗ (q ⊙ₗ v) ≫ _ = _
      simp
     balance_naturality_right := fun x a {q q'} h ↦ by
      change (F.obj.toFunctor.obj (x ⊙ᵣ a)).map (h ⊵ₗ v) ≫
          (F.obj.balance x a (q' ⊙ₗ v)).hom ≫
            (F.obj.toFunctor.obj x).map (αₗ (g.obj a) q' v).inv =
        ((F.obj.balance x a (q ⊙ₗ v)).hom ≫
            (F.obj.toFunctor.obj x).map (αₗ (g.obj a) q v).inv) ≫
          (F.obj.toFunctor.obj x).map ((g.obj a ◁ h) ⊵ₗ v)
      rw [reassoc_of% (F.obj.balance_naturality_right x a (h ⊵ₗ v)), Category.assoc,
        ← Functor.map_comp, ← Functor.map_comp]
      refine congrArg (_ ≫ ·) (congrArg (F.obj.toFunctor.obj x).map ?_)
      change g.obj a ⊴ₗ (h ⊵ₗ v) ≫ _ = _
      simp
     pentagon := fun x a b q ↦ by
      change ((F.obj.balance x (a ⊗ b) (q ⊙ₗ v)).hom ≫
            (F.obj.toFunctor.obj x).map (αₗ (g.obj (a ⊗ b)) q v).inv) ≫
          (F.obj.toFunctor.obj x).map ((δ g a b ▷ q ≫ (α_ (g.obj a) (g.obj b) q).hom) ⊵ₗ v) =
        (F.obj.toFunctor.map (αᵣ x a b).hom).app (q ⊙ₗ v) ≫
          ((F.obj.balance (x ⊙ᵣ a) b (q ⊙ₗ v)).hom ≫
            (F.obj.toFunctor.obj (x ⊙ᵣ a)).map (αₗ (g.obj b) q v).inv) ≫
          (F.obj.balance x a ((g.obj b ⊗ q) ⊙ₗ v)).hom ≫
            (F.obj.toFunctor.obj x).map (αₗ (g.obj a) (g.obj b ⊗ q) v).inv
      simp only [Category.assoc]
      rw [reassoc_of% (F.obj.balance_naturality_right x a (αₗ (g.obj b) q v).inv)]
      erw [← reassoc_of% (F.obj.pentagon x a b (q ⊙ₗ v))]
      refine congrArg (_ ≫ ·) ?_
      rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
      refine congrArg (F.obj.toFunctor.obj x).map ?_
      change _ = (δ g a b ⊵ₗ (q ⊙ₗ v) ≫ (αₗ (g.obj a) (g.obj b) (q ⊙ₗ v)).hom) ≫
        g.obj a ⊴ₗ (αₗ (g.obj b) q v).inv ≫ _
      simp [← MonoidalLeftAction.associator_actionHom_assoc]
     triangle := fun x q ↦ by
      change ((F.obj.balance x (𝟙_ A) (q ⊙ₗ v)).hom ≫
            (F.obj.toFunctor.obj x).map (αₗ (g.obj (𝟙_ A)) q v).inv) ≫
          (F.obj.toFunctor.obj x).map ((η g ▷ q ≫ (λ_ q).hom) ⊵ₗ v) =
        (F.obj.toFunctor.map (ρᵣ x).hom).app (q ⊙ₗ v)
      rw [← F.obj.triangle x (q ⊙ₗ v), Category.assoc, ← Functor.map_comp]
      refine congrArg (_ ≫ ·) (congrArg (F.obj.toFunctor.obj x).map ?_)
      change _ = η g ⊵ₗ (q ⊙ₗ v) ≫ (λₗ (q ⊙ₗ v)).hom
      simp },
    ⟨fun x ↦ by
      obtain ⟨_, _, _⟩ := hV v
      obtain ⟨_, _, _⟩ := F.property.cocontinuousLinear_left x
      exact ⟨inferInstanceAs
          (MonoidalLeftAction.actionRight Q v ⋙ F.obj.toFunctor.obj x).Additive,
        inferInstanceAs ((MonoidalLeftAction.actionRight Q v ⋙ F.obj.toFunctor.obj x).Linear k),
        inferInstanceAs (PreservesColimitsOfSize.{v, v}
          (MonoidalLeftAction.actionRight Q v ⋙ F.obj.toFunctor.obj x))⟩,
      fun q ↦ F.property.cocontinuousLinear_right (q ⊙ₗ v)⟩⟩

omit hG in
/-- The actions of `Q` on all objects of `V`, fed to a balanced functor over `A`. -/
def actionSectionFunctor
    (hV : ∀ v : V, IsCocontinuousLinear k (MonoidalLeftAction.actionRight Q v : Q ⥤ V))
    (F : letI := restrictLeftAction g V; CocontinuousBalancedFunctor k A X V L) :
    letI := restrictLeftAction g Q
    V ⥤ CocontinuousBalancedFunctor k A X Q L :=
  letI := restrictLeftAction g Q
  letI := restrictLeftAction g V
  { obj := actionSection hV F
    map := fun {v v'} h ↦ ObjectProperty.homMk
      { toNatTrans :=
          { app := fun x ↦
              { app := fun q ↦ (F.obj.toFunctor.obj x).map (q ⊴ₗ h)
                naturality := fun q q' f ↦
                  ((F.obj.toFunctor.obj x).map_comp _ _).symm.trans
                    ((congrArg (F.obj.toFunctor.obj x).map
                      (MonoidalLeftAction.action_exchange f h).symm).trans
                      ((F.obj.toFunctor.obj x).map_comp _ _)) }
            naturality := fun x x' f ↦ NatTrans.ext (funext fun q ↦
              ((F.obj.toFunctor.map f).naturality (q ⊴ₗ h)).symm) }
        comm := fun x a q ↦ by
          change ((F.obj.balance x a (q ⊙ₗ v)).hom ≫
                (F.obj.toFunctor.obj x).map (αₗ (g.obj a) q v).inv) ≫
              (F.obj.toFunctor.obj x).map ((g.obj a ⊗ q) ⊴ₗ h) =
            (F.obj.toFunctor.obj (x ⊙ᵣ a)).map (q ⊴ₗ h) ≫
              (F.obj.balance x a (q ⊙ₗ v')).hom ≫
                (F.obj.toFunctor.obj x).map (αₗ (g.obj a) q v').inv
          rw [reassoc_of% (F.obj.balance_naturality_right x a (q ⊴ₗ h)), Category.assoc,
            ← Functor.map_comp, ← Functor.map_comp]
          refine congrArg (_ ≫ ·) (congrArg (F.obj.toFunctor.obj x).map ?_)
          change _ = g.obj a ⊴ₗ (q ⊴ₗ h) ≫ _
          simp }
    map_id := fun v ↦ by
      ext x q
      change (F.obj.toFunctor.obj x).map (q ⊴ₗ 𝟙 v) = 𝟙 ((F.obj.toFunctor.obj x).obj (q ⊙ₗ v))
      simp
    map_comp := fun {v v' v''} h h' ↦ by
      ext x q
      change (F.obj.toFunctor.obj x).map (q ⊴ₗ (h ≫ h')) =
        (F.obj.toFunctor.obj x).map (q ⊴ₗ h) ≫ (F.obj.toFunctor.obj x).map (q ⊴ₗ h')
      simp }

section Extended

variable
  (F : letI := restrictLeftAction g V; CocontinuousBalancedFunctor k A X V L)
  (S : V ⥤ T ⥤ L) (hS : ∀ v, IsCocontinuousLinear k (S.obj v))
  (i : letI := restrictLeftAction g V
    ∀ v x q, (S.obj v).obj (j.obj x ⊙ᵣ q) ≅ (F.obj.toFunctor.obj x).obj (q ⊙ₗ v))
  (hix : letI := restrictLeftAction g V
    ∀ v {x x' : X} (f : x ⟶ x') (q : Q), (S.obj v).map (j.map f ⊵ᵣ q) ≫ (i v x' q).hom =
      (i v x q).hom ≫ (F.obj.toFunctor.map f).app (q ⊙ₗ v))
  (hiq : letI := restrictLeftAction g V
    ∀ v x {q q' : Q} (f : q ⟶ q'), (S.obj v).map (j.obj x ⊴ᵣ f) ≫ (i v x q').hom =
      (i v x q).hom ≫ (F.obj.toFunctor.obj x).map (f ⊵ₗ v))
  (hib : letI := restrictRightAction g T; letI := restrictLeftAction g V; letI := hj
    ∀ v x a q, (S.obj v).map (δᵣ j x a ⊵ᵣ q) ≫
        (S.obj v).map (αᵣ (j.obj x) (g.obj a) q).inv ≫ (i v x (g.obj a ⊗ q)).hom =
      (i v (x ⊙ᵣ a) q).hom ≫ (F.obj.balance x a (q ⊙ₗ v)).hom ≫
        (F.obj.toFunctor.obj x).map (αₗ (g.obj a) q v).inv)

include hS hix hiq hib

/-- The balancing over `Q` of the extension, with its values on the image of `j`. -/
theorem exists_balance_induced
    (hT : ∀ q : Q, IsCocontinuousLinear k (MonoidalRightAction.actionRight T q)) :
    letI := restrictLeftAction g V
    ∃ b : ∀ q v t, (S.obj v).obj (t ⊙ᵣ q) ≅ (S.obj (q ⊙ₗ v)).obj t,
      (∀ {t t' : T} (f : t ⟶ t') q v, (S.obj v).map (f ⊵ᵣ q) ≫ (b q v t').hom =
        (b q v t).hom ≫ (S.obj (q ⊙ₗ v)).map f) ∧
      ∀ x p q v, (b q v (j.obj x ⊙ᵣ p)).hom =
        (S.obj v).map (αᵣ (j.obj x) p q).inv ≫ (i v x (p ⊗ q)).hom ≫
          (F.obj.toFunctor.obj x).map (αₗ p q v).hom ≫ (i (q ⊙ₗ v) x p).inv := by
  let := restrictLeftAction g Q
  let := restrictLeftAction g V
  let := restrictRightAction g T
  let := hj
  obtain ⟨φ, hφ⟩ : ∃ φ : ∀ q v x p, (S.obj v).obj ((j.obj x ⊙ᵣ p) ⊙ᵣ q) ≅
        (S.obj (q ⊙ₗ v)).obj (j.obj x ⊙ᵣ p),
      ∀ q v x p, (φ q v x p).hom = (S.obj v).map (αᵣ (j.obj x) p q).inv ≫
        (i v x (p ⊗ q)).hom ≫ (F.obj.toFunctor.obj x).map (αₗ p q v).hom ≫
          (i (q ⊙ₗ v) x p).inv :=
    ⟨fun q v x p ↦ (S.obj v).mapIso (αᵣ (j.obj x) p q).symm ≪≫ i v x (p ⊗ q) ≪≫
      (F.obj.toFunctor.obj x).mapIso (αₗ p q v) ≪≫ (i (q ⊙ₗ v) x p).symm, fun _ _ _ _ ↦ rfl⟩
  have hφx : ∀ q v {x x'} (f : x ⟶ x') p, (S.obj v).map ((j.map f ⊵ᵣ p) ⊵ᵣ q) ≫
      (φ q v x' p).hom = (φ q v x p).hom ≫ (S.obj (q ⊙ₗ v)).map (j.map f ⊵ᵣ p) :=
    fun q v x x' f p ↦ by
      rw [← cancel_mono (i (q ⊙ₗ v) x' p).hom]
      simp only [hφ, Category.assoc, Iso.inv_hom_id, Category.comp_id, hix, Iso.inv_hom_id_assoc]
      rw [← Functor.map_comp_assoc, show (j.map f ⊵ᵣ p) ⊵ᵣ q ≫ (αᵣ (j.obj x') p q).inv =
        (αᵣ (j.obj x) p q).inv ≫ j.map f ⊵ᵣ (p ⊗ q) by simp, Functor.map_comp_assoc,
        reassoc_of% (hix v f (p ⊗ q)), NatTrans.naturality]
  have hφp : ∀ q v x {p p' : Q} (f : p ⟶ p'), (S.obj v).map ((j.obj x ⊴ᵣ f) ⊵ᵣ q) ≫
      (φ q v x p').hom = (φ q v x p).hom ≫ (S.obj (q ⊙ₗ v)).map (j.obj x ⊴ᵣ f) :=
    fun q v x p p' f ↦ by
      rw [← cancel_mono (i (q ⊙ₗ v) x p').hom]
      simp only [hφ, Category.assoc, Iso.inv_hom_id, Category.comp_id, hiq, Iso.inv_hom_id_assoc]
      rw [← Functor.map_comp_assoc, show (j.obj x ⊴ᵣ f) ⊵ᵣ q ≫ (αᵣ (j.obj x) p' q).inv =
        (αᵣ (j.obj x) p q).inv ≫ j.obj x ⊴ᵣ (f ▷ q) by simp, Functor.map_comp_assoc,
        reassoc_of% (hiq v x (f ▷ q))]
      simp [← Functor.map_comp]
  have hφa : ∀ q v x a p,
      (S.obj v).map ((δᵣ j x a ⊵ᵣ p ≫ (αᵣ (j.obj x) (g.obj a) p).inv) ⊵ᵣ q) ≫
          (φ q v x (g.obj a ⊗ p)).hom =
        (φ q v (x ⊙ᵣ a) p).hom ≫
          (S.obj (q ⊙ₗ v)).map (δᵣ j x a ⊵ᵣ p ≫ (αᵣ (j.obj x) (g.obj a) p).inv) :=
    fun q v x a p ↦ by
      rw [← cancel_mono (i (q ⊙ₗ v) x (g.obj a ⊗ p)).hom]
      simp only [hφ, Category.assoc, Iso.inv_hom_id, Category.comp_id, Functor.map_comp, hib,
        Iso.inv_hom_id_assoc]
      rw [← Functor.map_comp_assoc,
        show (δᵣ j x a ⊵ᵣ p ≫ (αᵣ (j.obj x) (g.obj a) p).inv) ⊵ᵣ q ≫
            (αᵣ (j.obj x) (g.obj a ⊗ p) q).inv =
          ((αᵣ (j.obj (x ⊙ᵣ a)) p q).inv ≫ δᵣ j x a ⊵ᵣ (p ⊗ q)) ≫
            (αᵣ (j.obj x) (g.obj a) (p ⊗ q)).inv ≫ j.obj x ⊴ᵣ (α_ (g.obj a) p q).inv by
          simp only [MonoidalRightAction.comp_actionHomLeft, actionHomLeft_tensor, Category.assoc,
            Iso.inv_hom_id_assoc]
          refine congrArg (_ ≫ ·) ?_
          rw [← cancel_epi ((αᵣ (j.obj x) (g.obj a) p).hom ⊵ᵣ q),
            ← cancel_epi (αᵣ (j.obj x) (g.obj a ⊗ p) q).hom]
          simp [← MonoidalRightAction.actionHom_associator_assoc]
          erw [Iso.hom_inv_id_assoc]
          simp]
      simp only [Functor.map_comp, Category.assoc]
      rw [reassoc_of% (hiq v x (α_ (g.obj a) p q).inv), reassoc_of% (hib v x a (p ⊗ q)),
        reassoc_of% (F.obj.balance_naturality_right x a (αₗ p q v).hom)]
      simp only [← Functor.map_comp]
      refine congrArg (fun t ↦ _ ≫ _ ≫ _ ≫ t) (congrArg (F.obj.toFunctor.obj x).map ?_)
      change _ = g.obj a ⊴ₗ (αₗ p q v).hom ≫ _
      rw [← cancel_mono (αₗ (g.obj a) p (q ⊙ₗ v)).hom,
        ← cancel_epi (αₗ (g.obj a) (p ⊗ q) v).hom, ← cancel_epi ((α_ (g.obj a) p q).hom ⊵ₗ v)]
      simp
  choose b hb using fun q v ↦ hG.exists_natIso
    (F := MonoidalRightAction.actionRight T q ⋙ S.obj v) (G := S.obj (q ⊙ₗ v))
    (by
      obtain ⟨_, _, _⟩ := hT q
      obtain ⟨_, _, _⟩ := hS v
      exact ⟨inferInstance, inferInstance, inferInstance⟩) (hS _)
    (fun x p ↦ (φ q v x p).hom) (fun f p ↦ hφx q v f p) (fun x _ _ f ↦ hφp q v x f)
    (fun x a p ↦ hφa q v x a p) (fun x p ↦ (φ q v x p).isIso_hom)
  exact ⟨fun q v t ↦ (b q v).app t, fun f q v ↦ (b q v).hom.naturality f,
    fun x p q v ↦ (hb q v x p).trans (hφ q v x p)⟩

/-- The extension is a functor balanced over `Q`. -/
theorem exists_balancedFunctor_induced
    (hS' : ∀ t, IsCocontinuousLinear k (S.flip.obj t))
    (hip : letI := restrictLeftAction g V
      ∀ {v v' : V} (h : v ⟶ v') x q, (S.map h).app (j.obj x ⊙ᵣ q) ≫ (i v' x q).hom =
        (i v x q).hom ≫ (F.obj.toFunctor.obj x).map (q ⊴ₗ h))
    (hT : ∀ q : Q, IsCocontinuousLinear k (MonoidalRightAction.actionRight T q)) :
    letI := restrictLeftAction g V
    ∃ G : CocontinuousBalancedFunctor k Q T V L,
      Nonempty ((restrictAlongFunctor g j hj hj').obj G ≅ F) := by
  let := restrictLeftAction g Q
  let := restrictLeftAction g V
  let := restrictRightAction g T
  let := hj
  obtain ⟨b, hnl, hb⟩ := exists_balance_induced (hj' := hj') hG F S hS i hix hiq hib hT
  have hRS : ∀ q v, IsCocontinuousLinear k (MonoidalRightAction.actionRight T q ⋙ S.obj v) :=
    fun q v ↦ by
      obtain ⟨_, _, _⟩ := hT q
      obtain ⟨_, _, _⟩ := hS v
      exact ⟨inferInstance, inferInstance, inferInstance⟩
  have hnm : ∀ t {q q' : Q} (f : q ⟶ q') v, (S.obj v).map (t ⊴ᵣ f) ≫ (b q' v t).hom =
      (b q v t).hom ≫ (S.map (f ⊵ₗ v)).app t := fun t q q' f v ↦ by
    refine hG.hom_ext (hRS q v) (hS (q' ⊙ₗ v))
      (fun t ↦ (S.obj v).map (t ⊴ᵣ f) ≫ (b q' v t).hom)
      (fun t ↦ (b q v t).hom ≫ (S.map (f ⊵ₗ v)).app t) (fun {t t'} u ↦ ?_) (fun {t t'} u ↦ ?_)
      (fun x p ↦ ?_) t
    · change (S.obj v).map (u ⊵ᵣ q) ≫ (S.obj v).map (t' ⊴ᵣ f) ≫ (b q' v t').hom =
        ((S.obj v).map (t ⊴ᵣ f) ≫ (b q' v t).hom) ≫ (S.obj (q' ⊙ₗ v)).map u
      rw [← Functor.map_comp_assoc, ← MonoidalRightAction.action_exchange, Functor.map_comp_assoc,
        hnl, Category.assoc]
    · change (S.obj v).map (u ⊵ᵣ q) ≫ (b q v t').hom ≫ (S.map (f ⊵ₗ v)).app t' =
        ((b q v t).hom ≫ (S.map (f ⊵ₗ v)).app t) ≫ (S.obj (q' ⊙ₗ v)).map u
      rw [reassoc_of% (hnl u q v), Category.assoc, NatTrans.naturality]
    · change (S.obj v).map ((j.obj x ⊙ᵣ p) ⊴ᵣ f) ≫ (b q' v (j.obj x ⊙ᵣ p)).hom =
        (b q v (j.obj x ⊙ᵣ p)).hom ≫ (S.map (f ⊵ₗ v)).app (j.obj x ⊙ᵣ p)
      rw [hb, hb, ← cancel_mono (i (q' ⊙ₗ v) x p).hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hip, Iso.inv_hom_id_assoc]
      rw [← Functor.map_comp_assoc, show (j.obj x ⊙ᵣ p) ⊴ᵣ f ≫ (αᵣ (j.obj x) p q').inv =
        (αᵣ (j.obj x) p q).inv ≫ j.obj x ⊴ᵣ (p ◁ f) by simp, Functor.map_comp_assoc,
        reassoc_of% (hiq v x (p ◁ f))]
      simp [← Functor.map_comp]
  have hnr : ∀ t q {v v' : V} (h : v ⟶ v'), (S.map h).app (t ⊙ᵣ q) ≫ (b q v' t).hom =
      (b q v t).hom ≫ (S.map (q ⊴ₗ h)).app t := fun t q v v' h ↦ by
    refine hG.hom_ext (hRS q v) (hS (q ⊙ₗ v'))
      (fun t ↦ (S.map h).app (t ⊙ᵣ q) ≫ (b q v' t).hom)
      (fun t ↦ (b q v t).hom ≫ (S.map (q ⊴ₗ h)).app t) (fun {t t'} u ↦ ?_) (fun {t t'} u ↦ ?_)
      (fun x p ↦ ?_) t
    · change (S.obj v).map (u ⊵ᵣ q) ≫ (S.map h).app (t' ⊙ᵣ q) ≫ (b q v' t').hom =
        ((S.map h).app (t ⊙ᵣ q) ≫ (b q v' t).hom) ≫ (S.obj (q ⊙ₗ v')).map u
      rw [NatTrans.naturality_assoc, hnl, Category.assoc]
    · change (S.obj v).map (u ⊵ᵣ q) ≫ (b q v t').hom ≫ (S.map (q ⊴ₗ h)).app t' =
        ((b q v t).hom ≫ (S.map (q ⊴ₗ h)).app t) ≫ (S.obj (q ⊙ₗ v')).map u
      rw [reassoc_of% (hnl u q v), Category.assoc, NatTrans.naturality]
    · change (S.map h).app ((j.obj x ⊙ᵣ p) ⊙ᵣ q) ≫ (b q v' (j.obj x ⊙ᵣ p)).hom =
        (b q v (j.obj x ⊙ᵣ p)).hom ≫ (S.map (q ⊴ₗ h)).app (j.obj x ⊙ᵣ p)
      rw [hb, hb, ← cancel_mono (i (q ⊙ₗ v') x p).hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hip, Iso.inv_hom_id_assoc]
      rw [← NatTrans.naturality_assoc, reassoc_of% (hip h x (p ⊗ q))]
      simp [← Functor.map_comp]
  have hpent : ∀ t q r v, (b (q ⊗ r) v t).hom ≫ (S.map (αₗ q r v).hom).app t =
      (S.obj v).map (αᵣ t q r).hom ≫ (b r v (t ⊙ᵣ q)).hom ≫
        (b q (r ⊙ₗ v) t).hom := fun t q r v ↦ by
    refine hG.hom_ext (hRS (q ⊗ r) v) (hS (q ⊙ₗ (r ⊙ₗ v)))
      (fun t ↦ (b (q ⊗ r) v t).hom ≫ (S.map (αₗ q r v).hom).app t)
      (fun t ↦ (S.obj v).map (αᵣ t q r).hom ≫ (b r v (t ⊙ᵣ q)).hom ≫
        (b q (r ⊙ₗ v) t).hom) (fun {t t'} u ↦ ?_) (fun {t t'} u ↦ ?_) (fun x p ↦ ?_) t
    · change (S.obj v).map (u ⊵ᵣ (q ⊗ r)) ≫ (b (q ⊗ r) v t').hom ≫
          (S.map (αₗ q r v).hom).app t' =
        ((b (q ⊗ r) v t).hom ≫ (S.map (αₗ q r v).hom).app t) ≫ (S.obj _).map u
      rw [reassoc_of% (hnl u (q ⊗ r) v), Category.assoc, NatTrans.naturality]
    · change (S.obj v).map (u ⊵ᵣ (q ⊗ r)) ≫ (S.obj v).map (αᵣ t' q r).hom ≫ _ = _
      rw [← Functor.map_comp_assoc, show u ⊵ᵣ (q ⊗ r) ≫ (αᵣ t' q r).hom =
        (αᵣ t q r).hom ≫ (u ⊵ᵣ q) ⊵ᵣ r by simp, Functor.map_comp_assoc,
        reassoc_of% (hnl (u ⊵ᵣ q) r v), hnl u q (r ⊙ₗ v)]
      simp only [Category.assoc]
      rfl
    · change (b (q ⊗ r) v (j.obj x ⊙ᵣ p)).hom ≫
          (S.map (αₗ q r v).hom).app (j.obj x ⊙ᵣ p) =
        (S.obj v).map (αᵣ (j.obj x ⊙ᵣ p) q r).hom ≫
          (b r v ((j.obj x ⊙ᵣ p) ⊙ᵣ q)).hom ≫ (b q (r ⊙ₗ v) (j.obj x ⊙ᵣ p)).hom
      rw [hb, hb, ← cancel_mono (i (q ⊙ₗ (r ⊙ₗ v)) x p).hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hip, Iso.inv_hom_id_assoc]
      rw [← reassoc_of% (hnl (αᵣ (j.obj x) p q).inv r v), hb]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
        show ((αᵣ (j.obj x ⊙ᵣ p) q r).hom ≫ (αᵣ (j.obj x) p q).inv ⊵ᵣ r) ≫
            (αᵣ (j.obj x) (p ⊗ q) r).inv =
          (αᵣ (j.obj x) p (q ⊗ r)).inv ≫ j.obj x ⊴ᵣ (α_ p q r).inv by
        rw [← cancel_epi (αᵣ (j.obj x) p (q ⊗ r)).hom,
          ← cancel_epi (j.obj x ⊴ᵣ (α_ p q r).hom)]
        simp, Functor.map_comp_assoc, reassoc_of% (hiq v x (α_ p q r).inv)]
      simp only [← Functor.map_comp]
      refine congrArg (fun t ↦ _ ≫ _ ≫ t) (congrArg (F.obj.toFunctor.obj x).map ?_)
      rw [← cancel_epi ((α_ p q r).hom ⊵ₗ v)]
      simp
  have htri : ∀ t v, (b (𝟙_ Q) v t).hom ≫ (S.map (λₗ v).hom).app t =
      (S.obj v).map (ρᵣ t).hom := fun t v ↦ by
    refine hG.hom_ext (hRS (𝟙_ Q) v) (hS v)
      (fun t ↦ (b (𝟙_ Q) v t).hom ≫ (S.map (λₗ v).hom).app t)
      (fun t ↦ (S.obj v).map (ρᵣ t).hom) (fun {t t'} u ↦ ?_) (fun {t t'} u ↦ ?_)
      (fun x p ↦ ?_) t
    · change (S.obj v).map (u ⊵ᵣ 𝟙_ Q) ≫ (b (𝟙_ Q) v t').hom ≫ (S.map (λₗ v).hom).app t' =
        ((b (𝟙_ Q) v t).hom ≫ (S.map (λₗ v).hom).app t) ≫ (S.obj v).map u
      rw [reassoc_of% (hnl u (𝟙_ Q) v), Category.assoc, NatTrans.naturality]
    · change (S.obj v).map (u ⊵ᵣ 𝟙_ Q) ≫ (S.obj v).map (ρᵣ t').hom =
        (S.obj v).map (ρᵣ t).hom ≫ (S.obj v).map u
      rw [← Functor.map_comp, ← Functor.map_comp,
        MonoidalRightAction.actionUnitIso_hom_naturality]
    · change (b (𝟙_ Q) v (j.obj x ⊙ᵣ p)).hom ≫ (S.map (λₗ v).hom).app (j.obj x ⊙ᵣ p) =
        (S.obj v).map (ρᵣ (j.obj x ⊙ᵣ p)).hom
      rw [hb, ← cancel_mono (i v x p).hom]
      simp only [Category.assoc, hip, Iso.inv_hom_id_assoc, ← Functor.map_comp]
      rw [show (αₗ p (𝟙_ Q) v).hom ≫ p ⊴ₗ (λₗ v).hom = (ρ_ p).hom ⊵ₗ v by simp,
        ← hiq v x (ρ_ p).hom, ← Functor.map_comp_assoc,
        show (αᵣ (j.obj x) p (𝟙_ Q)).inv ≫ j.obj x ⊴ᵣ (ρ_ p).hom =
          (ρᵣ (j.obj x ⊙ᵣ p)).hom by simp]
  let G : CocontinuousBalancedFunctor k Q T V L :=
    ⟨{  toFunctor := S.flip
        rightExactLinear_left := fun t ↦ (hS' t).isRightExactLinear
        rightExactLinear_right := fun v ↦ (hS v).isRightExactLinear
        balance := fun t q v ↦ b q v t
        balance_naturality_left := fun f q v ↦ hnl f q v
        balance_naturality_middle := fun t _ _ f v ↦ hnm t f v
        balance_naturality_right := fun t q _ _ h ↦ hnr t q h
        pentagon := hpent
        triangle := htri }, ⟨hS', hS⟩⟩
  let e : ∀ x v, (S.obj v).obj (j.obj x) ≅ (F.obj.toFunctor.obj x).obj v := fun x v ↦
    (S.obj v).mapIso (ρᵣ (j.obj x)).symm ≪≫ i v x (𝟙_ Q) ≪≫
      (F.obj.toFunctor.obj x).mapIso (λₗ v)
  have hex : ∀ {x x'} (f : x ⟶ x') v, (S.obj v).map (j.map f) ≫ (e x' v).hom =
      (e x v).hom ≫ (F.obj.toFunctor.map f).app v := fun {x x'} f v ↦ by
    simp only [e, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
    rw [← Functor.map_comp_assoc, ← MonoidalRightAction.actionUnitIso_inv_naturality,
      Functor.map_comp_assoc,
      reassoc_of% (hix v f (𝟙_ Q))]
    simp
  have hev : ∀ x {v v' : V} (h : v ⟶ v'), (S.map h).app (j.obj x) ≫ (e x v').hom =
      (e x v).hom ≫ (F.obj.toFunctor.obj x).map h := fun x v v' h ↦ by
    simp only [e, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
    rw [← NatTrans.naturality_assoc, reassoc_of% (hip h x (𝟙_ Q))]
    simp [← Functor.map_comp]
  have hea : ∀ x a v, ((S.obj v).map (δᵣ j x a) ≫ (b (g.obj a) v (j.obj x)).hom) ≫
      (e x (g.obj a ⊙ₗ v)).hom = (e (x ⊙ᵣ a) v).hom ≫ (F.obj.balance x a v).hom := fun x a v ↦ by
    simp only [e, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
    rw [← reassoc_of% (hnl (ρᵣ (j.obj x)).inv (g.obj a) v), hb,
      F.obj.balance_naturality_right x a (λₗ v).hom]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp]
    rw [← MonoidalLeftAction.leftUnitor_actionHom,
      show a ⊴ₗ (λₗ v).hom = (αₗ (g.obj a) (𝟙_ Q) v).inv ≫ (ρ_ (g.obj a)).hom ⊵ₗ v by
        rw [MonoidalLeftAction.rightUnitor_actionHom, Iso.inv_hom_id_assoc]; rfl,
      Functor.map_comp, ← reassoc_of% (hib v x a (𝟙_ Q)), ← hiq v x (ρ_ (g.obj a)).hom,
      ← hiq v x (λ_ (g.obj a)).hom]
    simp only [← Functor.map_comp_assoc]
    refine congrArg (fun t ↦ (S.obj v).map t ≫ _) ?_
    rw [show (ρᵣ (j.obj x)).inv ⊵ᵣ g.obj a ≫ (αᵣ (j.obj x) (𝟙_ Q) (g.obj a)).inv ≫
        j.obj x ⊴ᵣ (λ_ (g.obj a)).hom = 𝟙 _ by
          rw [MonoidalRightAction.actionHom_leftUnitor, Iso.inv_hom_id_assoc,
            MonoidalRightAction.inv_hom_actionHomLeft],
      show (αᵣ (j.obj x) (g.obj a) (𝟙_ Q)).inv ≫ j.obj x ⊴ᵣ (ρ_ (g.obj a)).hom =
        (ρᵣ (j.obj x ⊙ᵣ g.obj a)).hom by
          rw [← cancel_epi (αᵣ (j.obj x) (g.obj a) (𝟙_ Q)).hom, Iso.hom_inv_id_assoc,
            MonoidalRightAction.actionHom_rightUnitor],
      MonoidalRightAction.actionUnitIso_inv_naturality_assoc]
    exact congrArg (δᵣ j x a ≫ ·) (Iso.inv_hom_id _).symm
  let ε₀ : ∀ x, (S.flip.obj (j.obj x)) ≅ F.obj.toFunctor.obj x := fun x ↦
    NatIso.ofComponents (e x) (fun h ↦ hev x h)
  let E : j ⋙ S.flip ≅ F.obj.toFunctor := NatIso.ofComponents ε₀
    (fun f ↦ NatTrans.ext (funext fun v ↦ hex f v))
  exact ⟨G, ⟨ObjectProperty.isoMk _
    { hom := { toNatTrans := E.hom, comm := hea }
      inv := { toNatTrans := E.inv, comm := fun x a v ↦
        (CommSq.horiz_inv (f := e (x ⊙ᵣ a) v) (i := e x (g.obj a ⊙ₗ v)) ⟨(hea x a v).symm⟩).w.symm }
      hom_inv_id := BalancedFunctor.hom_ext E.hom_inv_id
      inv_hom_id := BalancedFunctor.hom_ext E.inv_hom_id }⟩⟩

end Extended

/-- Restriction identifies balanced functors over `Q` out of an induced module category with
balanced functors over `A` out of the module category it is induced from. -/
theorem isEquivalence_restrictAlongFunctor
    (hT : ∀ q : Q, IsCocontinuousLinear k (MonoidalRightAction.actionRight T q))
    (hV : ∀ v : V, IsCocontinuousLinear k (MonoidalLeftAction.actionRight Q v : Q ⥤ V))
    (hV' : ∀ q : Q, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft V q)) :
    letI := restrictLeftAction g V
    (restrictAlongFunctor g j hj hj' : CocontinuousBalancedFunctor k Q T V L ⥤
      CocontinuousBalancedFunctor k A X V L).IsEquivalence := by
  let := restrictLeftAction g Q
  let := restrictLeftAction g V
  let := restrictRightAction g T
  let := hj
  refine { faithful := ⟨fun {F G η θ} h ↦ hom_ext_induced (hj' := hj') hG fun x v ↦ ?_⟩,
           full := ⟨fun {F G} τ ↦ ?_⟩, essSurj := ⟨fun F ↦ ?_⟩ }
  · exact congrArg (fun t ↦ (t.hom.toNatTrans.app x).app v) h
  · obtain ⟨η, hη⟩ := exists_transformation_induced (hj' := hj') hG hT F G τ
    exact ⟨η, ObjectProperty.hom_ext _
      (BalancedFunctor.hom_ext (NatTrans.ext (funext fun x ↦ NatTrans.ext (funext (hη x)))))⟩
  · let fam := actionSectionFunctor (g := g) hV F
    refine exists_balancedFunctor_induced (hj' := hj') hG F (hG.liftFamily fam)
      (hG.isCocontinuousLinear_liftFamily_obj fam) (hG.liftFamilyIso fam)
      (fun v _ _ f q ↦ hG.liftFamilyIso_naturality_left fam v f q)
      (fun v x _ _ f ↦ hG.liftFamilyIso_naturality_right fam v x f) (fun v x a q ↦ ?_)
      (hG.isCocontinuousLinear_liftFamily_flip fam
        (fun x q ↦ MonoidalLeftAction.actionLeft V q ⋙ F.obj.toFunctor.obj x) (fun x q ↦ ?_)
        (hG.liftFamilyIso fam) (fun h x q ↦ hG.liftFamilyIso_naturality_param fam h x q))
      (fun h x q ↦ hG.liftFamilyIso_naturality_param fam h x q) hT
    · have h := hG.liftFamilyIso_balance fam v x a q
      erw [Functor.map_comp, Category.assoc] at h
      exact h
    · obtain ⟨_, _, _⟩ := hV' q
      obtain ⟨_, _, _⟩ := F.property.cocontinuousLinear_left x
      exact ⟨inferInstance, inferInstance, inferInstance⟩

omit [IsLocallyPresentable.{v} L] in
/-- Restriction along an induced module category preserves and reflects balanced Deligne–Kelly
products. -/
theorem isBalancedDeligneKellyProduct_restrictAlong_iff
    (hT : ∀ q : Q, IsCocontinuousLinear k (MonoidalRightAction.actionRight T q))
    (hV : ∀ v : V, IsCocontinuousLinear k (MonoidalLeftAction.actionRight Q v : Q ⥤ V))
    (hV' : ∀ q : Q, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft V q))
    {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]
    (B : CocontinuousBalancedFunctor k Q T V L) :
    letI := restrictLeftAction g V
    ((restrictAlongFunctor g j hj hj').obj B).obj.IsBalancedDeligneKellyProduct ↔
      B.obj.IsBalancedDeligneKellyProduct := by
  let := restrictLeftAction g V
  let R (L : Type (max u (v + 1))) [Category.{v} L] [Preadditive L] [Linear k L] :
      CocontinuousBalancedFunctor k Q T V L ⥤ CocontinuousBalancedFunctor k A X V L :=
    restrictAlongFunctor g j hj hj'
  have hR : ∀ (L : Type (max u (v + 1))) [Category.{v} L] [Preadditive L] [Linear k L]
      [IsLocallyPresentable.{v} L], (R L).IsEquivalence := fun L _ _ _ _ ↦
    isEquivalence_restrictAlongFunctor (hj' := hj') hG hT hV hV'
  have e : ∀ (M : Type (max u (v + 1))) [Category.{v} M] [Preadditive M] [Linear k M],
      Nonempty (cocontinuousPostcomp ((restrictAlongFunctor g j hj hj').obj B).property M ≅
        cocontinuousPostcomp B.property M ⋙ R M) := fun M _ _ _ ↦ by
    refine ⟨NatIso.ofComponents (fun G ↦ ObjectProperty.isoMk _
      { hom := { toNatTrans := 𝟙 _, comm := ?_ }
        inv := { toNatTrans := 𝟙 _, comm := ?_ }
        hom_inv_id := BalancedFunctor.hom_ext (Category.id_comp _)
        inv_hom_id := BalancedFunctor.hom_ext (Category.id_comp _) }) fun η ↦ ?_⟩
    · exact fun x a v ↦ (Category.comp_id _).trans
        ((G.obj.map_comp _ _).trans (Category.id_comp _).symm)
    · exact fun x a v ↦ (Category.comp_id _).trans
        ((G.obj.map_comp _ _).symm.trans (Category.id_comp _).symm)
    · exact ObjectProperty.hom_ext _
        (BalancedFunctor.hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm))
  refine ⟨fun h ↦ ⟨h.isLocallyPresentable, B.property, fun M _ _ _ _ ↦ ?_⟩,
    fun h ↦ ⟨h.isLocallyPresentable, ((restrictAlongFunctor g j hj hj').obj B).property,
      fun M _ _ _ _ ↦ ?_⟩⟩
  · have := hR M
    have := h.isEquivalence M
    have := Functor.isEquivalence_of_iso (e M).some
    exact Functor.isEquivalence_of_comp_right _ (R M)
  · have := hR M
    have := h.isEquivalence M
    exact Functor.isEquivalence_of_iso (e M).some.symm

end BalancedFunctor

end Canon
