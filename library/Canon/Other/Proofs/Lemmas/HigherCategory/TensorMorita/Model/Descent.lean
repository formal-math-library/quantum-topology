import Canon.Other.Proofs.HigherCategory.TensorMorita.Composition
import Canon.Other.Proofs.Lemmas.Category.RightExactLinear
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.UniversalExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.ParametrisedExtension

/-!
# Descent of balanced trifunctors

A family of balanced functors on `M` and `N`, balanced also between `N` and the parameter `P`,
descends to a balanced functor on `M ⊠ N` and `P`; likewise on the other side, to `M` and
`N ⊠ P`.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Definition 2.2.16.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v u v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {k : Type w} [CommRing k]

/-- Evaluation of balanced functors at a pair of objects. -/
@[simps]
def BalancedFunctor.evalAt {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
    {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
    {L : Type u₄} [Category.{v₄} L] [Preadditive L] [Linear k L] (m : M) (n : N) :
    BalancedFunctor k C M N L ⥤ L where
  obj F := (F.toFunctor.obj m).obj n
  map η := (η.toNatTrans.app m).app n
  map_id _ := rfl
  map_comp _ _ := rfl

section Right

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E] [Preadditive E] [Linear k E]
  {M : Type u} [Category.{v} M] [Abelian M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory k C D M]
  {N : Type u} [Category.{v} N] [Abelian N] [Linear k N]
  [MonoidalLeftAction D N] [MonoidalRightAction E N] [BimoduleCategory k D E N]
  {X : Type u} [Category.{v} X] [Abelian X] [Linear k X]
  [MonoidalLeftAction C X] [MonoidalRightAction E X] [BimoduleCategory k C E X]

variable (k D E M N) in
/-- A trifunctor on `M`, `N` and `P` balanced over `D` and over `E`, as a family of balanced
functors on `M` and `N`. -/
structure RightBalancedFamily (P : Type u₄) [Category.{v₄} P] [Preadditive P] [Linear k P]
    [MonoidalLeftAction E P] (L : Type u) [Category.{v} L] [Abelian L] [Linear k L] where
  /-- The family of balanced functors. -/
  toFamily : P ⥤ BalancedFunctor k D M N L
  rightExactLinear (m : M) (n : N) :
    IsRightExactLinear k (toFamily ⋙ BalancedFunctor.evalAt m n)
  /-- The balancing between `N` and the parameter. -/
  balance (m : M) (n : N) (e : E) (p : P) :
    ((toFamily.obj p).toFunctor.obj m).obj (n ⊙ᵣ e) ≅
      ((toFamily.obj (e ⊙ₗ p)).toFunctor.obj m).obj n
  balance_naturality_left {m m' : M} (f : m ⟶ m') (n : N) (e : E) (p : P) :
    ((toFamily.obj p).toFunctor.map f).app (n ⊙ᵣ e) ≫ (balance m' n e p).hom =
      (balance m n e p).hom ≫ ((toFamily.obj (e ⊙ₗ p)).toFunctor.map f).app n
  balance_naturality_middle (m : M) {n n' : N} (g : n ⟶ n') (e : E) (p : P) :
    ((toFamily.obj p).toFunctor.obj m).map (g ⊵ᵣ e) ≫ (balance m n' e p).hom =
      (balance m n e p).hom ≫ ((toFamily.obj (e ⊙ₗ p)).toFunctor.obj m).map g
  balance_naturality_acting (m : M) (n : N) {e e' : E} (h : e ⟶ e') (p : P) :
    ((toFamily.obj p).toFunctor.obj m).map (n ⊴ᵣ h) ≫ (balance m n e' p).hom =
      (balance m n e p).hom ≫ ((toFamily.map (h ⊵ₗ p)).toNatTrans.app m).app n
  balance_naturality_right (m : M) (n : N) (e : E) {p p' : P} (u : p ⟶ p') :
    ((toFamily.map u).toNatTrans.app m).app (n ⊙ᵣ e) ≫ (balance m n e p').hom =
      (balance m n e p).hom ≫ ((toFamily.map (e ⊴ₗ u)).toNatTrans.app m).app n
  balance_balance (m : M) (d : D) (n : N) (e : E) (p : P) :
    (balance (m ⊙ᵣ d) n e p).hom ≫ ((toFamily.obj (e ⊙ₗ p)).balance m d n).hom =
      ((toFamily.obj p).balance m d (n ⊙ᵣ e)).hom ≫
        ((toFamily.obj p).toFunctor.obj m).map (BimoduleCategory.middle k d n e).inv ≫
          (balance m (d ⊙ₗ n) e p).hom
  pentagon (m : M) (n : N) (e e' : E) (p : P) :
    (balance m n (e ⊗ e') p).hom ≫
        ((toFamily.map (MonoidalLeftAction.actionAssocIso e e' p).hom).toNatTrans.app m).app n =
      ((toFamily.obj p).toFunctor.obj m).map (MonoidalRightAction.actionAssocIso n e e').hom ≫
        (balance m (n ⊙ᵣ e) e' p).hom ≫ (balance m n e (e' ⊙ₗ p)).hom
  triangle (m : M) (n : N) (p : P) :
    (balance m n (𝟙_ E) p).hom ≫
        ((toFamily.map (MonoidalLeftAction.actionUnitIso p).hom).toNatTrans.app m).app n =
      ((toFamily.obj p).toFunctor.obj m).map (MonoidalRightAction.actionUnitIso n).hom

variable {P : Type u₄} [Category.{v₄} P] [Abelian P] [Linear k P] [MonoidalLeftAction E P]
  {L : Type u} [Category.{v} L] [Abelian L] [Linear k L]

/-- The descent of a family along a balanced functor `B` out of `M` and `N`: a balanced functor
on the target of `B` and the parameters, with its comparison on products of objects. -/
structure RightBalancedFamily.Descent (F : RightBalancedFamily k D E M N P L)
    (B : BimoduleBalancedFunctor k C D E M N X) where
  /-- The descended balanced functor. -/
  functor : BalancedFunctor k E X P L
  /-- The comparison on products of objects. -/
  iso (m : M) (n : N) (p : P) :
    (functor.toFunctor.obj ((B.toFunctor.obj m).obj n)).obj p ≅
      ((F.toFamily.obj p).toFunctor.obj m).obj n
  iso_naturality_left {m m' : M} (f : m ⟶ m') (n : N) (p : P) :
    (functor.toFunctor.map ((B.toFunctor.map f).app n)).app p ≫ (iso m' n p).hom =
      (iso m n p).hom ≫ ((F.toFamily.obj p).toFunctor.map f).app n
  iso_naturality_middle (m : M) {n n' : N} (g : n ⟶ n') (p : P) :
    (functor.toFunctor.map ((B.toFunctor.obj m).map g)).app p ≫ (iso m n' p).hom =
      (iso m n p).hom ≫ ((F.toFamily.obj p).toFunctor.obj m).map g
  iso_naturality_right (m : M) (n : N) {p p' : P} (u : p ⟶ p') :
    (functor.toFunctor.obj ((B.toFunctor.obj m).obj n)).map u ≫ (iso m n p').hom =
      (iso m n p).hom ≫ ((F.toFamily.map u).toNatTrans.app m).app n
  iso_balance (m : M) (d : D) (n : N) (p : P) :
    (functor.toFunctor.map (B.balance m d n).hom).app p ≫ (iso m (d ⊙ₗ n) p).hom =
      (iso (m ⊙ᵣ d) n p).hom ≫ ((F.toFamily.obj p).balance m d n).hom
  iso_outerBalance (m : M) (n : N) (e : E) (p : P) :
    (functor.toFunctor.map (B.rightIso m n e).hom).app p ≫ (iso m (n ⊙ᵣ e) p).hom ≫
        (F.balance m n e p).hom =
      (functor.balance ((B.toFunctor.obj m).obj n) e p).hom ≫ (iso m n (e ⊙ₗ p)).hom

/-- A family of balanced functors balanced with its parameter descends along a universal balanced
functor. -/
theorem RightBalancedFamily.nonempty_descent (F : RightBalancedFamily k D E M N P L)
    (B : BimoduleBalancedFunctor k C D E M N X) (hB : B.toBalancedFunctor.IsRelativeTensor) :
    Nonempty (F.Descent B) := by
  let S := hB.liftFamily F.toFamily
  let i := hB.liftFamilyIso F.toFamily
  have hS : ∀ p, IsRightExactLinear k (S.obj p) := hB.isRightExactLinear_liftFamily_obj _
  have iL : ∀ (p : P) {m m' : M} (f : m ⟶ m') (n : N),
      (S.obj p).map ((B.toFunctor.map f).app n) ≫ (i p m' n).hom =
        (i p m n).hom ≫ ((F.toFamily.obj p).toFunctor.map f).app n :=
    fun p _ _ f n ↦ hB.liftFamilyIso_naturality_left F.toFamily p f n
  have iR : ∀ (p : P) (m : M) {n n' : N} (g : n ⟶ n'),
      (S.obj p).map ((B.toFunctor.obj m).map g) ≫ (i p m n').hom =
        (i p m n).hom ≫ ((F.toFamily.obj p).toFunctor.obj m).map g :=
    fun p m _ _ g ↦ hB.liftFamilyIso_naturality_right F.toFamily p m g
  have iB : ∀ (p : P) (m : M) (d : D) (n : N),
      (S.obj p).map (B.balance m d n).hom ≫ (i p m (d ⊙ₗ n)).hom =
        (i p (m ⊙ᵣ d) n).hom ≫ ((F.toFamily.obj p).balance m d n).hom :=
    fun p m d n ↦ hB.liftFamilyIso_balance F.toFamily p m d n
  have iP : ∀ {p p' : P} (u : p ⟶ p') (m : M) (n : N),
      (S.map u).app ((B.toFunctor.obj m).obj n) ≫ (i p' m n).hom =
        (i p m n).hom ≫ ((F.toFamily.map u).toNatTrans.app m).app n :=
    fun u m n ↦ hB.liftFamilyIso_naturality_param F.toFamily u m n
  have hact : ∀ (e : E) (p : P),
      IsRightExactLinear k (MonoidalRightAction.actionRight X e ⋙ S.obj p) :=
    fun e p ↦ (BimoduleCategory.right_actionRight (C := C) e).comp (hS p)
  let φ : ∀ (e : E) (p : P) (m : M) (n : N),
      (S.obj p).obj ((B.toFunctor.obj m).obj n ⊙ᵣ e) ⟶
        (S.obj (e ⊙ₗ p)).obj ((B.toFunctor.obj m).obj n) := fun e p m n ↦
    (S.obj p).map (B.rightIso m n e).hom ≫ (i p m (n ⊙ᵣ e)).hom ≫ (F.balance m n e p).hom ≫
      (i (e ⊙ₗ p) m n).inv
  have hφ : ∀ e p m n, φ e p m n ≫ (i (e ⊙ₗ p) m n).hom =
      (S.obj p).map (B.rightIso m n e).hom ≫ (i p m (n ⊙ᵣ e)).hom ≫ (F.balance m n e p).hom :=
    fun e p m n ↦ by simp [φ]
  have hJ : ∀ (e : E) (p : P),
      ∃ J : MonoidalRightAction.actionRight X e ⋙ S.obj p ≅ S.obj (e ⊙ₗ p),
        ∀ m n, J.hom.app ((B.toFunctor.obj m).obj n) ≫ (i (e ⊙ₗ p) m n).hom =
          (S.obj p).map (B.rightIso m n e).hom ≫ (i p m (n ⊙ᵣ e)).hom ≫
            (F.balance m n e p).hom := by
    intro e p
    obtain ⟨J, hJ⟩ := hB.exists_natIso (hact e p) (hS (e ⊙ₗ p)) (φ e p)
      (fun {m m'} f n ↦ by
        change (S.obj p).map (_ ⊵ᵣ e) ≫ φ e p m' n = φ e p m n ≫ (S.obj (e ⊙ₗ p)).map _
        rw [← cancel_mono (i (e ⊙ₗ p) m' n).hom, Category.assoc, hφ, ← Functor.map_comp_assoc,
          B.rightIso_naturality_left, Functor.map_comp_assoc, reassoc_of% (iL p f (n ⊙ᵣ e)),
          F.balance_naturality_left, Category.assoc, iL (e ⊙ₗ p) f n, reassoc_of% (hφ e p m n)])
      (fun m {n n'} g ↦ by
        change (S.obj p).map (_ ⊵ᵣ e) ≫ φ e p m n' = φ e p m n ≫ (S.obj (e ⊙ₗ p)).map _
        rw [← cancel_mono (i (e ⊙ₗ p) m n').hom, Category.assoc, hφ, ← Functor.map_comp_assoc,
          B.rightIso_naturality_middle, Functor.map_comp_assoc,
          reassoc_of% (iR p m (g ⊵ᵣ e)), F.balance_naturality_middle, Category.assoc,
          iR (e ⊙ₗ p) m g, reassoc_of% (hφ e p m n)])
      (fun m d n ↦ by
        change (S.obj p).map (_ ⊵ᵣ e) ≫ φ e p m (d ⊙ₗ n) =
          φ e p (m ⊙ᵣ d) n ≫ (S.obj (e ⊙ₗ p)).map _
        rw [← cancel_mono (i (e ⊙ₗ p) m (d ⊙ₗ n)).hom, Category.assoc, hφ,
          ← Functor.map_comp_assoc, B.rightIso_balance, Functor.map_comp_assoc,
          Functor.map_comp_assoc, reassoc_of% (iR p m (BimoduleCategory.middle k d n e).inv),
          reassoc_of% (iB p m d (n ⊙ᵣ e)), Category.assoc, iB (e ⊙ₗ p) m d n,
          reassoc_of% (hφ e p (m ⊙ᵣ d) n), F.balance_balance])
      (fun m n ↦ inferInstanceAs (IsIso ((S.obj p).map (B.rightIso m n e).hom ≫
        (i p m (n ⊙ᵣ e)).hom ≫ (F.balance m n e p).hom ≫ (i (e ⊙ₗ p) m n).inv)))
    exact ⟨J, fun m n ↦ (congrArg (· ≫ _) (hJ m n)).trans (hφ e p m n)⟩
  choose J hJ' using hJ
  -- the comparison, typed by the values of the extensions
  let bal : ∀ (x : X) (e : E) (p : P), (S.obj p).obj (x ⊙ᵣ e) ≅ (S.obj (e ⊙ₗ p)).obj x :=
    fun x e p ↦ (J e p).app x
  have hb : ∀ {x x' : X} (f : x ⟶ x') (e : E) (p : P),
      (S.obj p).map (f ⊵ᵣ e) ≫ (bal x' e p).hom = (bal x e p).hom ≫ (S.obj (e ⊙ₗ p)).map f :=
    fun f e p ↦ (J e p).hom.naturality f
  have hJ : ∀ (e : E) (p : P) (m : M) (n : N),
      (bal ((B.toFunctor.obj m).obj n) e p).hom ≫ (i (e ⊙ₗ p) m n).hom =
        (S.obj p).map (B.rightIso m n e).hom ≫ (i p m (n ⊙ᵣ e)).hom ≫ (F.balance m n e p).hom :=
    hJ'
  have hext : ∀ (e : E) (p q : P) (f g : ∀ x : X, (S.obj p).obj (x ⊙ᵣ e) ⟶ (S.obj q).obj x),
      (∀ {x x' : X} (v : x ⟶ x'), (S.obj p).map (v ⊵ᵣ e) ≫ f x' = f x ≫ (S.obj q).map v) →
      (∀ {x x' : X} (v : x ⟶ x'), (S.obj p).map (v ⊵ᵣ e) ≫ g x' = g x ≫ (S.obj q).map v) →
      (∀ m n, f ((B.toFunctor.obj m).obj n) = g ((B.toFunctor.obj m).obj n)) → ∀ x, f x = g x :=
    fun e p q f g hf hg h ↦ hB.hom_ext (hact e p) (hS q) f g hf hg h
  let K : BalancedFunctor k E X P L :=
    { toFunctor := S.flip
      rightExactLinear_left := fun x ↦
        hB.isRightExactLinear_liftFamily_flip F.toFamily
          (fun m n ↦ F.toFamily ⋙ BalancedFunctor.evalAt m n) F.rightExactLinear i
          (fun u m n ↦ iP u m n) x
      rightExactLinear_right := fun p ↦ hS p
      balance := bal
      balance_naturality_left := fun f e p ↦ hb f e p
      balance_naturality_middle := fun x e e' h p ↦ by
        refine hext e p (e' ⊙ₗ p)
          (fun y ↦ (S.obj p).map (y ⊴ᵣ h) ≫ (bal y e' p).hom)
          (fun y ↦ (bal y e p).hom ≫ (S.map (h ⊵ₗ p)).app y)
          (fun {y y'} v ↦ ?_) (fun {y y'} v ↦ ?_) (fun m n ↦ ?_) x
        · rw [← Functor.map_comp_assoc, ← MonoidalRightAction.action_exchange,
            Functor.map_comp_assoc, Category.assoc]
          rw [hb]
        · rw [reassoc_of% (hb v e p), (S.map (h ⊵ₗ p)).naturality, Category.assoc]
        · rw [← cancel_mono (i (e' ⊙ₗ p) m n).hom, Category.assoc, Category.assoc, hJ,
            ← Functor.map_comp_assoc, B.rightIso_naturality_right, Functor.map_comp_assoc,
            reassoc_of% (iR p m (n ⊴ᵣ h)), F.balance_naturality_acting, iP,
            reassoc_of% (hJ e p m n)]
      balance_naturality_right := fun x e p p' u ↦ by
        refine hext e p (e ⊙ₗ p')
          (fun y ↦ (S.map u).app (y ⊙ᵣ e) ≫ (bal y e p').hom)
          (fun y ↦ (bal y e p).hom ≫ (S.map (e ⊴ₗ u)).app y)
          (fun {y y'} v ↦ ?_) (fun {y y'} v ↦ ?_) (fun m n ↦ ?_) x
        · rw [reassoc_of% ((S.map u).naturality (v ⊵ᵣ e)), hb v e p', Category.assoc]
        · rw [reassoc_of% (hb v e p), (S.map (e ⊴ₗ u)).naturality, Category.assoc]
        · rw [← cancel_mono (i (e ⊙ₗ p') m n).hom, Category.assoc, Category.assoc, hJ,
            ← NatTrans.naturality_assoc, reassoc_of% (iP u m (n ⊙ᵣ e)),
            F.balance_naturality_right, iP, reassoc_of% (hJ e p m n)]
      pentagon := fun x e e' p ↦ by
        refine hext (e ⊗ e') p (e ⊙ₗ e' ⊙ₗ p)
          (fun y ↦ (bal y (e ⊗ e') p).hom ≫ (S.map (αₗ e e' p).hom).app y)
          (fun y ↦ (S.obj p).map (αᵣ y e e').hom ≫ (bal (y ⊙ᵣ e) e' p).hom ≫
            (bal y e (e' ⊙ₗ p)).hom)
          (fun {y y'} v ↦ ?_) (fun {y y'} v ↦ ?_) (fun m n ↦ ?_) x
        · rw [reassoc_of% (hb v (e ⊗ e') p), (S.map (αₗ e e' p).hom).naturality, Category.assoc]
        · rw [← Functor.map_comp_assoc,
            show v ⊵ᵣ (e ⊗ e') ≫ (αᵣ y' e e').hom = (αᵣ y e e').hom ≫ (v ⊵ᵣ e) ⊵ᵣ e' by simp,
            Functor.map_comp_assoc, Category.assoc, Category.assoc, reassoc_of% (hb (v ⊵ᵣ e) e' p),
            hb v e (e' ⊙ₗ p)]
        · rw [← cancel_mono (i (e ⊙ₗ e' ⊙ₗ p) m n).hom]
          simp only [Category.assoc]
          rw [iP, reassoc_of% (hJ (e ⊗ e') p m n), hJ e (e' ⊙ₗ p) m n]
          have key : (bal ((B.toFunctor.obj m).obj n ⊙ᵣ e) e' p).hom ≫
              (S.obj (e' ⊙ₗ p)).map (B.rightIso m n e).hom ≫ (i (e' ⊙ₗ p) m (n ⊙ᵣ e)).hom =
              (S.obj p).map ((B.rightIso m n e).hom ⊵ᵣ e') ≫
                (S.obj p).map (B.rightIso m (n ⊙ᵣ e) e').hom ≫
                  (i p m ((n ⊙ᵣ e) ⊙ᵣ e')).hom ≫ (F.balance m (n ⊙ᵣ e) e' p).hom := by
            rw [← hJ e' p m (n ⊙ᵣ e)]
            rw [reassoc_of% (hb (B.rightIso m n e).hom e' p)]
          rw [F.pentagon, reassoc_of% key, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
            Category.assoc, ← B.rightIso_assoc, Functor.map_comp_assoc,
            reassoc_of% (iR p m (αᵣ n e e').hom)]
      triangle := fun x p ↦ by
        refine hext (𝟙_ E) p p
          (fun y ↦ (bal y (𝟙_ E) p).hom ≫ (S.map (λₗ p).hom).app y)
          (fun y ↦ (S.obj p).map (ρᵣ y).hom)
          (fun {y y'} v ↦ ?_) (fun {y y'} v ↦ ?_) (fun m n ↦ ?_) x
        · rw [reassoc_of% (hb v (𝟙_ E) p), (S.map (λₗ p).hom).naturality, Category.assoc]
        · rw [← Functor.map_comp, ← MonoidalRightAction.actionUnitIso_hom_naturality,
            Functor.map_comp]
        · rw [← cancel_mono (i p m n).hom, Category.assoc, iP, reassoc_of% (hJ (𝟙_ E) p m n),
            F.triangle, ← B.rightIso_unit, Functor.map_comp_assoc,
            iR p m (ρᵣ n).hom] }
  exact ⟨{
    functor := K
    iso := fun m n p ↦ i p m n
    iso_naturality_left := fun f n p ↦ iL p f n
    iso_naturality_middle := fun m _ _ g p ↦ iR p m g
    iso_naturality_right := fun m n _ _ u ↦ iP u m n
    iso_balance := fun m d n p ↦ iB p m d n
    iso_outerBalance := fun m n e p ↦ (hJ e p m n).symm }⟩

end Right

section Left

variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E] [Preadditive E] [Linear k E]
  {G : Type u₁} [Category.{v₁} G] [MonoidalCategory G] [Preadditive G] [Linear k G]
  {N : Type u} [Category.{v} N] [Abelian N] [Linear k N]
  [MonoidalLeftAction D N] [MonoidalRightAction E N] [BimoduleCategory k D E N]
  {P : Type u} [Category.{v} P] [Abelian P] [Linear k P]
  [MonoidalLeftAction E P] [MonoidalRightAction G P] [BimoduleCategory k E G P]
  {Y : Type u} [Category.{v} Y] [Abelian Y] [Linear k Y]
  [MonoidalLeftAction D Y] [MonoidalRightAction G Y] [BimoduleCategory k D G Y]

variable (k D E N P) in
/-- A trifunctor on `M`, `N` and `P` balanced over `D` and over `E`, as a family of balanced
functors on `N` and `P`. -/
structure LeftBalancedFamily (M : Type u₄) [Category.{v₄} M] [Preadditive M] [Linear k M]
    [MonoidalRightAction D M] (L : Type u) [Category.{v} L] [Abelian L] [Linear k L] where
  /-- The family of balanced functors. -/
  toFamily : M ⥤ BalancedFunctor k E N P L
  rightExactLinear (n : N) (p : P) :
    IsRightExactLinear k (toFamily ⋙ BalancedFunctor.evalAt n p)
  /-- The balancing between the parameter and `N`. -/
  balance (m : M) (d : D) (n : N) (p : P) :
    ((toFamily.obj (m ⊙ᵣ d)).toFunctor.obj n).obj p ≅
      ((toFamily.obj m).toFunctor.obj (d ⊙ₗ n)).obj p
  balance_naturality_left {m m' : M} (f : m ⟶ m') (d : D) (n : N) (p : P) :
    ((toFamily.map (f ⊵ᵣ d)).toNatTrans.app n).app p ≫ (balance m' d n p).hom =
      (balance m d n p).hom ≫ ((toFamily.map f).toNatTrans.app (d ⊙ₗ n)).app p
  balance_naturality_acting (m : M) {d d' : D} (h : d ⟶ d') (n : N) (p : P) :
    ((toFamily.map (m ⊴ᵣ h)).toNatTrans.app n).app p ≫ (balance m d' n p).hom =
      (balance m d n p).hom ≫ ((toFamily.obj m).toFunctor.map (h ⊵ₗ n)).app p
  balance_naturality_middle (m : M) (d : D) {n n' : N} (g : n ⟶ n') (p : P) :
    ((toFamily.obj (m ⊙ᵣ d)).toFunctor.map g).app p ≫ (balance m d n' p).hom =
      (balance m d n p).hom ≫ ((toFamily.obj m).toFunctor.map (d ⊴ₗ g)).app p
  balance_naturality_right (m : M) (d : D) (n : N) {p p' : P} (u : p ⟶ p') :
    ((toFamily.obj (m ⊙ᵣ d)).toFunctor.obj n).map u ≫ (balance m d n p').hom =
      (balance m d n p).hom ≫ ((toFamily.obj m).toFunctor.obj (d ⊙ₗ n)).map u
  balance_balance (m : M) (d : D) (n : N) (e : E) (p : P) :
    ((toFamily.obj (m ⊙ᵣ d)).balance n e p).hom ≫ (balance m d n (e ⊙ₗ p)).hom =
      (balance m d (n ⊙ᵣ e) p).hom ≫
        ((toFamily.obj m).toFunctor.map (BimoduleCategory.middle k d n e).inv).app p ≫
          ((toFamily.obj m).balance (d ⊙ₗ n) e p).hom
  pentagon (m : M) (d d' : D) (n : N) (p : P) :
    (balance m (d ⊗ d') n p).hom ≫
        ((toFamily.obj m).toFunctor.map (MonoidalLeftAction.actionAssocIso d d' n).hom).app p =
      ((toFamily.map (MonoidalRightAction.actionAssocIso m d d').hom).toNatTrans.app n).app p ≫
        (balance (m ⊙ᵣ d) d' n p).hom ≫ (balance m d (d' ⊙ₗ n) p).hom
  triangle (m : M) (n : N) (p : P) :
    (balance m (𝟙_ D) n p).hom ≫
        ((toFamily.obj m).toFunctor.map (MonoidalLeftAction.actionUnitIso n).hom).app p =
      ((toFamily.map (MonoidalRightAction.actionUnitIso m).hom).toNatTrans.app n).app p

variable {M : Type u₄} [Category.{v₄} M] [Abelian M] [Linear k M] [MonoidalRightAction D M]
  {L : Type u} [Category.{v} L] [Abelian L] [Linear k L]

/-- The descent of a family along a balanced functor `B` out of `N` and `P`: a balanced functor
on the parameters and the target of `B`, with its comparison on products of objects. -/
structure LeftBalancedFamily.Descent (F : LeftBalancedFamily k D E N P M L)
    (B : BimoduleBalancedFunctor k D E G N P Y) where
  /-- The descended balanced functor. -/
  functor : BalancedFunctor k D M Y L
  /-- The comparison on products of objects. -/
  iso (m : M) (n : N) (p : P) :
    (functor.toFunctor.obj m).obj ((B.toFunctor.obj n).obj p) ≅
      ((F.toFamily.obj m).toFunctor.obj n).obj p
  iso_naturality_left {m m' : M} (f : m ⟶ m') (n : N) (p : P) :
    (functor.toFunctor.map f).app ((B.toFunctor.obj n).obj p) ≫ (iso m' n p).hom =
      (iso m n p).hom ≫ ((F.toFamily.map f).toNatTrans.app n).app p
  iso_naturality_middle (m : M) {n n' : N} (g : n ⟶ n') (p : P) :
    (functor.toFunctor.obj m).map ((B.toFunctor.map g).app p) ≫ (iso m n' p).hom =
      (iso m n p).hom ≫ ((F.toFamily.obj m).toFunctor.map g).app p
  iso_naturality_right (m : M) (n : N) {p p' : P} (u : p ⟶ p') :
    (functor.toFunctor.obj m).map ((B.toFunctor.obj n).map u) ≫ (iso m n p').hom =
      (iso m n p).hom ≫ ((F.toFamily.obj m).toFunctor.obj n).map u
  iso_balance (m : M) (n : N) (e : E) (p : P) :
    (functor.toFunctor.obj m).map (B.balance n e p).hom ≫ (iso m n (e ⊙ₗ p)).hom =
      (iso m (n ⊙ᵣ e) p).hom ≫ ((F.toFamily.obj m).balance n e p).hom
  iso_outerBalance (m : M) (d : D) (n : N) (p : P) :
    (functor.balance m d ((B.toFunctor.obj n).obj p)).hom ≫
        (functor.toFunctor.obj m).map (B.leftIso d n p).hom ≫ (iso m (d ⊙ₗ n) p).hom =
      (iso (m ⊙ᵣ d) n p).hom ≫ (F.balance m d n p).hom

/-- A family of balanced functors balanced with its parameter on the left descends along a
universal balanced functor. -/
theorem LeftBalancedFamily.nonempty_descent (F : LeftBalancedFamily k D E N P M L)
    (B : BimoduleBalancedFunctor k D E G N P Y) (hB : B.toBalancedFunctor.IsRelativeTensor) :
    Nonempty (F.Descent B) := by
  let S := hB.liftFamily F.toFamily
  let i := hB.liftFamilyIso F.toFamily
  have hS : ∀ m, IsRightExactLinear k (S.obj m) := hB.isRightExactLinear_liftFamily_obj _
  have iL : ∀ (m : M) {n n' : N} (g : n ⟶ n') (p : P),
      (S.obj m).map ((B.toFunctor.map g).app p) ≫ (i m n' p).hom =
        (i m n p).hom ≫ ((F.toFamily.obj m).toFunctor.map g).app p :=
    fun m _ _ g p ↦ hB.liftFamilyIso_naturality_left F.toFamily m g p
  have iR : ∀ (m : M) (n : N) {p p' : P} (u : p ⟶ p'),
      (S.obj m).map ((B.toFunctor.obj n).map u) ≫ (i m n p').hom =
        (i m n p).hom ≫ ((F.toFamily.obj m).toFunctor.obj n).map u :=
    fun m n _ _ u ↦ hB.liftFamilyIso_naturality_right F.toFamily m n u
  have iB : ∀ (m : M) (n : N) (e : E) (p : P),
      (S.obj m).map (B.balance n e p).hom ≫ (i m n (e ⊙ₗ p)).hom =
        (i m (n ⊙ᵣ e) p).hom ≫ ((F.toFamily.obj m).balance n e p).hom :=
    fun m n e p ↦ hB.liftFamilyIso_balance F.toFamily m n e p
  have iP : ∀ {m m' : M} (f : m ⟶ m') (n : N) (p : P),
      (S.map f).app ((B.toFunctor.obj n).obj p) ≫ (i m' n p).hom =
        (i m n p).hom ≫ ((F.toFamily.map f).toNatTrans.app n).app p :=
    fun f n p ↦ hB.liftFamilyIso_naturality_param F.toFamily f n p
  have hact : ∀ (d : D) (m : M),
      IsRightExactLinear k (MonoidalLeftAction.actionLeft Y d ⋙ S.obj m) :=
    fun d m ↦ (BimoduleCategory.left_actionLeft (D := G) d).comp (hS m)
  let ψ : ∀ (d : D) (m : M) (n : N) (p : P),
      (S.obj (m ⊙ᵣ d)).obj ((B.toFunctor.obj n).obj p) ⟶
        (S.obj m).obj (d ⊙ₗ (B.toFunctor.obj n).obj p) := fun d m n p ↦
    (i (m ⊙ᵣ d) n p).hom ≫ (F.balance m d n p).hom ≫ (i m (d ⊙ₗ n) p).inv ≫
      (S.obj m).map (B.leftIso d n p).inv
  have hψ : ∀ d m n p, ψ d m n p ≫ (S.obj m).map (B.leftIso d n p).hom ≫
      (i m (d ⊙ₗ n) p).hom = (i (m ⊙ᵣ d) n p).hom ≫ (F.balance m d n p).hom :=
    fun d m n p ↦ by simp [ψ]
  have hJ : ∀ (d : D) (m : M),
      ∃ J : S.obj (m ⊙ᵣ d) ≅ MonoidalLeftAction.actionLeft Y d ⋙ S.obj m,
        ∀ n p, J.hom.app ((B.toFunctor.obj n).obj p) = ψ d m n p := by
    intro d m
    refine hB.exists_natIso (hS (m ⊙ᵣ d)) (hact d m) (ψ d m)
      (fun {n n'} g p ↦ ?_) (fun n {p p'} u ↦ ?_) (fun n e p ↦ ?_)
      (fun n p ↦ inferInstanceAs (IsIso ((i (m ⊙ᵣ d) n p).hom ≫ (F.balance m d n p).hom ≫
        (i m (d ⊙ₗ n) p).inv ≫ (S.obj m).map (B.leftIso d n p).inv)))
    · change (S.obj (m ⊙ᵣ d)).map _ ≫ ψ d m n' p = ψ d m n p ≫ (S.obj m).map (d ⊴ₗ _)
      rw [← cancel_mono ((S.obj m).map (B.leftIso d n' p).hom ≫ (i m (d ⊙ₗ n') p).hom),
        Category.assoc, hψ, Category.assoc, ← Functor.map_comp_assoc,
        B.leftIso_naturality_middle, Functor.map_comp_assoc, iL m (d ⊴ₗ g) p,
        reassoc_of% (hψ d m n p), reassoc_of% (iL (m ⊙ᵣ d) g p), F.balance_naturality_middle]
    · change (S.obj (m ⊙ᵣ d)).map _ ≫ ψ d m n p' = ψ d m n p ≫ (S.obj m).map (d ⊴ₗ _)
      rw [← cancel_mono ((S.obj m).map (B.leftIso d n p').hom ≫ (i m (d ⊙ₗ n) p').hom),
        Category.assoc, hψ, Category.assoc, ← Functor.map_comp_assoc,
        B.leftIso_naturality_right, Functor.map_comp_assoc, iR m (d ⊙ₗ n) u,
        reassoc_of% (hψ d m n p), reassoc_of% (iR (m ⊙ᵣ d) n u), F.balance_naturality_right]
    · change (S.obj (m ⊙ᵣ d)).map _ ≫ ψ d m n (e ⊙ₗ p) =
        ψ d m (n ⊙ᵣ e) p ≫ (S.obj m).map (d ⊴ₗ _)
      rw [← cancel_mono ((S.obj m).map (B.leftIso d n (e ⊙ₗ p)).hom ≫
          (i m (d ⊙ₗ n) (e ⊙ₗ p)).hom),
        Category.assoc, hψ, Category.assoc, ← Functor.map_comp_assoc, B.leftIso_balance,
        Functor.map_comp_assoc, Functor.map_comp_assoc, iB m (d ⊙ₗ n) e p,
        reassoc_of% (iL m (BimoduleCategory.middle k d n e).inv p),
        reassoc_of% (hψ d m (n ⊙ᵣ e) p), reassoc_of% (iB (m ⊙ᵣ d) n e p), F.balance_balance]
  choose J hJ' using hJ
  let bal : ∀ (m : M) (d : D) (y : Y), (S.obj (m ⊙ᵣ d)).obj y ≅ (S.obj m).obj (d ⊙ₗ y) :=
    fun m d y ↦ (J d m).app y
  have hb : ∀ (m : M) (d : D) {y y' : Y} (v : y ⟶ y'),
      (S.obj (m ⊙ᵣ d)).map v ≫ (bal m d y').hom = (bal m d y).hom ≫ (S.obj m).map (d ⊴ₗ v) :=
    fun m d _ _ v ↦ (J d m).hom.naturality v
  have hJ : ∀ (m : M) (d : D) (n : N) (p : P),
      (bal m d ((B.toFunctor.obj n).obj p)).hom ≫ (S.obj m).map (B.leftIso d n p).hom ≫
        (i m (d ⊙ₗ n) p).hom = (i (m ⊙ᵣ d) n p).hom ≫ (F.balance m d n p).hom :=
    fun m d n p ↦ (congrArg (· ≫ _) (hJ' d m n p)).trans (hψ d m n p)
  have hext : ∀ (d : D) (q m : M) (f g : ∀ y : Y, (S.obj q).obj y ⟶ (S.obj m).obj (d ⊙ₗ y)),
      (∀ {y y' : Y} (v : y ⟶ y'), (S.obj q).map v ≫ f y' = f y ≫ (S.obj m).map (d ⊴ₗ v)) →
      (∀ {y y' : Y} (v : y ⟶ y'), (S.obj q).map v ≫ g y' = g y ≫ (S.obj m).map (d ⊴ₗ v)) →
      (∀ n p, f ((B.toFunctor.obj n).obj p) = g ((B.toFunctor.obj n).obj p)) → ∀ y, f y = g y :=
    fun d q m f g hf hg h ↦ hB.hom_ext (hS q) (hact d m) f g hf hg h
  let K : BalancedFunctor k D M Y L :=
    { toFunctor := S
      rightExactLinear_left := hS
      rightExactLinear_right := fun y ↦
        hB.isRightExactLinear_liftFamily_flip F.toFamily
          (fun n p ↦ F.toFamily ⋙ BalancedFunctor.evalAt n p) F.rightExactLinear i
          (fun f n p ↦ iP f n p) y
      balance := bal
      balance_naturality_left := fun {m m'} f d y ↦ by
        refine hext d (m ⊙ᵣ d) m' (fun y ↦ (S.map (f ⊵ᵣ d)).app y ≫ (bal m' d y).hom)
          (fun y ↦ (bal m d y).hom ≫ (S.map f).app (d ⊙ₗ y))
          (fun {y y'} v ↦ ?_) (fun {y y'} v ↦ ?_) (fun n p ↦ ?_) y
        · rw [reassoc_of% ((S.map (f ⊵ᵣ d)).naturality v), hb m' d v, Category.assoc]
        · rw [reassoc_of% (hb m d v), (S.map f).naturality, Category.assoc]
        · rw [← cancel_mono ((S.obj m').map (B.leftIso d n p).hom ≫ (i m' (d ⊙ₗ n) p).hom),
            Category.assoc, Category.assoc, hJ, reassoc_of% (iP (f ⊵ᵣ d) n p),
            F.balance_naturality_left, ← NatTrans.naturality_assoc, iP,
            reassoc_of% (hJ m d n p)]
      balance_naturality_middle := fun m {d d'} h y ↦ by
        refine hext d' (m ⊙ᵣ d) m (fun y ↦ (S.map (m ⊴ᵣ h)).app y ≫ (bal m d' y).hom)
          (fun y ↦ (bal m d y).hom ≫ (S.obj m).map (h ⊵ₗ y))
          (fun {y y'} v ↦ ?_) (fun {y y'} v ↦ ?_) (fun n p ↦ ?_) y
        · rw [reassoc_of% ((S.map (m ⊴ᵣ h)).naturality v), hb m d' v, Category.assoc]
        · rw [reassoc_of% (hb m d v), Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
            MonoidalLeftAction.action_exchange]
        · rw [← cancel_mono ((S.obj m).map (B.leftIso d' n p).hom ≫ (i m (d' ⊙ₗ n) p).hom),
            Category.assoc, Category.assoc, hJ, reassoc_of% (iP (m ⊴ᵣ h) n p),
            F.balance_naturality_acting, ← Functor.map_comp_assoc, B.leftIso_naturality_left,
            Functor.map_comp_assoc, iL m (h ⊵ₗ n) p, reassoc_of% (hJ m d n p)]
      balance_naturality_right := fun m d y y' v ↦ hb m d v
      pentagon := fun m d d' y ↦ by
        refine (hB.hom_ext (hS (m ⊙ᵣ (d ⊗ d')))
          ((BimoduleCategory.left_actionLeft (D := G) d').comp (hact d m))
          (fun y ↦ ((bal m (d ⊗ d') y).hom ≫ (S.obj m).map (αₗ d d' y).hom :
            (S.obj (m ⊙ᵣ (d ⊗ d'))).obj y ⟶ (S.obj m).obj (d ⊙ₗ d' ⊙ₗ y)))
          (fun y ↦ ((S.map (αᵣ m d d').hom).app y ≫ (bal (m ⊙ᵣ d) d' y).hom ≫
            (bal m d (d' ⊙ₗ y)).hom :
            (S.obj (m ⊙ᵣ (d ⊗ d'))).obj y ⟶ (S.obj m).obj (d ⊙ₗ d' ⊙ₗ y)))
          (fun {y y'} v ↦ ?_) (fun {y y'} v ↦ ?_) (fun n p ↦ ?_) y)
        · change (S.obj (m ⊙ᵣ (d ⊗ d'))).map v ≫ _ = (_ ≫ _) ≫ (S.obj m).map (d ⊴ₗ d' ⊴ₗ v)
          rw [reassoc_of% (hb m (d ⊗ d') v), Category.assoc, ← Functor.map_comp,
            ← Functor.map_comp]
          simp
        · change (S.obj (m ⊙ᵣ (d ⊗ d'))).map v ≫ _ = (_ ≫ _) ≫ (S.obj m).map (d ⊴ₗ d' ⊴ₗ v)
          rw [reassoc_of% ((S.map (αᵣ m d d').hom).naturality v),
            reassoc_of% (hb (m ⊙ᵣ d) d' v), hb m d (d' ⊴ₗ v), Category.assoc, Category.assoc]
        · change (_ : (S.obj (m ⊙ᵣ (d ⊗ d'))).obj _ ⟶ (S.obj m).obj (d ⊙ₗ d' ⊙ₗ _)) = _
          rw [← cancel_mono ((S.obj m).map (d ⊴ₗ (B.leftIso d' n p).hom) ≫
            (S.obj m).map (B.leftIso d (d' ⊙ₗ n) p).hom ≫ (i m (d ⊙ₗ d' ⊙ₗ n) p).hom)]
          simp only [Category.assoc]
          rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc,
            ← B.leftIso_assoc, Functor.map_comp_assoc, iL m (αₗ d d' n).hom p,
            reassoc_of% (hJ m (d ⊗ d') n p), F.pentagon,
            ← reassoc_of% (hb m d (B.leftIso d' n p).hom), hJ m d (d' ⊙ₗ n) p,
            reassoc_of% (hJ (m ⊙ᵣ d) d' n p), reassoc_of% (iP (αᵣ m d d').hom n p)]
      triangle := fun m y ↦ by
        refine hB.hom_ext (hS (m ⊙ᵣ 𝟙_ D)) (hS m)
          (fun y ↦ (bal m (𝟙_ D) y).hom ≫ (S.obj m).map (λₗ y).hom)
          (fun y ↦ (S.map (ρᵣ m).hom).app y)
          (fun {y y'} v ↦ ?_) (fun {y y'} v ↦ (S.map (ρᵣ m).hom).naturality v)
          (fun n p ↦ ?_) y
        · rw [reassoc_of% (hb m (𝟙_ D) v), Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
            MonoidalLeftAction.actionUnitIso_hom_naturality]
        · rw [← cancel_mono (i m n p).hom, Category.assoc, iP, ← B.leftIso_unit,
            Functor.map_comp_assoc, iL m (λₗ n).hom p, reassoc_of% (hJ m (𝟙_ D) n p),
            F.triangle] }
  exact ⟨{
    functor := K
    iso := fun m n p ↦ i m n p
    iso_naturality_left := fun f n p ↦ iP f n p
    iso_naturality_middle := fun m _ _ g p ↦ iL m g p
    iso_naturality_right := fun m n _ _ u ↦ iR m n u
    iso_balance := fun m n e p ↦ iB m n e p
    iso_outerBalance := fun m d n p ↦ hJ m d n p }⟩

end Left

end Canon
