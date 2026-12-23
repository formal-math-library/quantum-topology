import Canon.Bridge.Proofs.TensorCat.TC.Composite
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Descent
import Canon.Published3.TensorCat.CompletelyBalanced

/-!
# Completely balanced functors

The proofs on the Morita theory of tensor categories describe a completely balanced functor of three
variables by the balanced functors of two variables that it gives when its last or its first
variable is fixed.

## Main results

* `Published3.Links.CompletelyBalanced.rightEquiv`: families of balanced functors with the last
  variable as parameter.
* `Published3.Links.CompletelyBalanced.leftEquiv`: families of balanced functors with the first
  variable as parameter.
-/

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

namespace Published3.Links.CompletelyBalanced

variable {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {M : Type u} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalRightAction C M]
  {N : Type u} [Category.{v} N] [Abelian N] [Linear k N]
  [MonoidalLeftAction C N] [MonoidalRightAction D N]
  [Canon.BimoduleCategory k C D N] [BimoduleCategory C D N]
  {P : Type u} [Category.{v} P] [Abelian P] [Linear k P] [MonoidalLeftAction D P]
  {L : Type u} [Category.{v} L] [Abelian L] [Linear k L]

/-! ### The last variable as parameter -/

section

/-- The functor of three variables of a family of balanced functors on `M × N`. -/
def rightFunctor (F : Canon.RightBalancedFamily k C D M N P L) : M ⥤ N ⥤ P ⥤ L where
  obj m :=
    { obj := fun n =>
        { obj := fun p => ((F.toFamily.obj p).toFunctor.obj m).obj n
          map := fun t => ((F.toFamily.map t).toNatTrans.app m).app n
          map_id := fun p => by rw [F.toFamily.map_id]; rfl
          map_comp := fun t t' => by rw [F.toFamily.map_comp]; rfl }
      map := fun g =>
        { app := fun p => ((F.toFamily.obj p).toFunctor.obj m).map g
          naturality := fun p p' t => (((F.toFamily.map t).toNatTrans.app m).naturality g).symm }
      map_id := fun n => by ext p; exact ((F.toFamily.obj p).toFunctor.obj m).map_id n
      map_comp := fun g g' => by ext p; exact ((F.toFamily.obj p).toFunctor.obj m).map_comp g g' }
  map f :=
    { app := fun n =>
        { app := fun p => ((F.toFamily.obj p).toFunctor.map f).app n
          naturality := fun p p' t =>
            (congr_app ((F.toFamily.map t).toNatTrans.naturality f) n).symm }
      naturality := fun n n' g => by
        ext p; exact ((F.toFamily.obj p).toFunctor.map f).naturality g }
  map_id m := by ext n p; exact congr_app ((F.toFamily.obj p).toFunctor.map_id m) n
  map_comp f f' := by ext n p; exact congr_app ((F.toFamily.obj p).toFunctor.map_comp f f') n

/-- The balanced functor on `M × N` that a completely balanced functor gives at an object of `P`. -/
def fixLast (G : CompletelyBalancedFunctor k C D M N P L) (p : P) : BalancedFunctor k C M N L where
  functor :=
    { obj := fun m => (G.functor.obj m).flip.obj p
      map := fun f =>
        { app := fun n => ((G.functor.map f).app n).app p
          naturality := fun n n' g => congr_app ((G.functor.map f).naturality g) p }
      map_id := fun m => by ext n; exact congr_app (congr_app (G.functor.map_id m) n) p
      map_comp := fun f f' => by
        ext n; exact congr_app (congr_app (G.functor.map_comp f f') n) p }
  isRightExactBilinear :=
    ⟨fun m => (G.isRightExactBilinear m).2 p, fun n => G.isRightExactLinear n p⟩
  balancing m c n := G.balancingFst m c n p
  balancing_naturality f x g := by
    have h := G.balancingFst_naturality f x g (𝟙 p)
    simp only [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp] at h
    exact h
  pentagon m c c' n := G.pentagonFst m c c' n p
  triangle m n := G.triangleFst m n p

variable (h : ∀ (c : C) (n : N) (d : D),
  Canon.BimoduleCategory.middle k c n d = BimoduleCategory.middleAssocIso c n d)

/-- The completely balanced functor of a family of balanced functors on `M × N`. -/
def ofRight (F : Canon.RightBalancedFamily k C D M N P L) :
    CompletelyBalancedFunctor k C D M N P L where
  functor := rightFunctor F
  isRightExactLinear n p :=
    isRightExactLinear_iff_other.2 ((F.toFamily.obj p).rightExactLinear_right n)
  isRightExactBilinear m := ⟨fun n => isRightExactLinear_iff_other.2 (F.rightExactLinear m n),
    fun p => isRightExactLinear_iff_other.2 ((F.toFamily.obj p).rightExactLinear_left m)⟩
  balancingFst m c n p := (F.toFamily.obj p).balance m c n
  balancingSnd m n d p := F.balance m n d p
  balancingFst_naturality {m m' c c' n n' p p'} f x g t := by
    have h₁ := (BalancedFunctor.ofOther (F.toFamily.obj p)).balancing_naturality f x g
    change ((F.toFamily.obj p).toFunctor.map (f ⊙ᵣₘ x)).app n ≫
      ((F.toFamily.obj p).toFunctor.obj (m' ⊙ᵣ c')).map g ≫
        ((F.toFamily.obj p).balance m' c' n').hom = ((F.toFamily.obj p).balance m c n).hom ≫
      ((F.toFamily.obj p).toFunctor.map f).app (c ⊙ₗ n) ≫
        ((F.toFamily.obj p).toFunctor.obj m').map (x ⊙ₗₘ g) at h₁
    change ((F.toFamily.obj p).toFunctor.map (f ⊙ᵣₘ x)).app n ≫
      ((F.toFamily.obj p).toFunctor.obj (m' ⊙ᵣ c')).map g ≫
        ((F.toFamily.map t).toNatTrans.app (m' ⊙ᵣ c')).app n' ≫
          ((F.toFamily.obj p').balance m' c' n').hom =
      ((F.toFamily.obj p).balance m c n).hom ≫
        ((F.toFamily.obj p).toFunctor.map f).app (c ⊙ₗ n) ≫
          ((F.toFamily.obj p).toFunctor.obj m').map (x ⊙ₗₘ g) ≫
            ((F.toFamily.map t).toNatTrans.app m').app (c' ⊙ₗ n')
    rw [← (F.toFamily.map t).comm, reassoc_of% h₁]
  balancingSnd_naturality {m m' n n' d d' p p'} f g y t := by
    change ((F.toFamily.obj p).toFunctor.map f).app (n ⊙ᵣ d) ≫
      ((F.toFamily.obj p).toFunctor.obj m').map (g ⊙ᵣₘ y) ≫
        ((F.toFamily.map t).toNatTrans.app m').app (n' ⊙ᵣ d') ≫ (F.balance m' n' d' p').hom =
      (F.balance m n d p).hom ≫ ((F.toFamily.obj (d ⊙ₗ p)).toFunctor.map f).app n ≫
        ((F.toFamily.obj (d ⊙ₗ p)).toFunctor.obj m').map g ≫
          ((F.toFamily.map (y ⊙ₗₘ t)).toNatTrans.app m').app n'
    have e : ((F.toFamily.map (y ⊙ₗₘ t)).toNatTrans.app m').app n' =
        ((F.toFamily.map (y ⊵ₗ p)).toNatTrans.app m').app n' ≫
          ((F.toFamily.map (d' ⊴ₗ t)).toNatTrans.app m').app n' := by
      rw [MonoidalLeftAction.actionHom_def, F.toFamily.map_comp]
      rfl
    rw [e, F.balance_naturality_right, MonoidalRightAction.actionHom_def, Functor.map_comp,
      Category.assoc, reassoc_of% (F.balance_naturality_acting m' n' y p),
      reassoc_of% (F.balance_naturality_middle m' g d p),
      reassoc_of% (F.balance_naturality_left f n d p)]
  pentagonFst m c c' n p := ((F.toFamily.obj p).pentagon m c c' n).symm
  pentagonSnd m n d d' p := (F.pentagon m n d d' p).symm
  triangleFst m n p := (F.toFamily.obj p).triangle m n
  triangleSnd m n p := F.triangle m n p
  consistency m c n d p := by
    rw [← h]
    exact (F.balance_balance m c n d p).symm

/-- The family of balanced functors on `M × N` of a completely balanced functor. -/
def toRight (G : CompletelyBalancedFunctor k C D M N P L) :
    Canon.RightBalancedFamily k C D M N P L where
  toFamily :=
    { obj := fun p => (fixLast G p).toOther
      map := fun t =>
        { toNatTrans :=
            { app := fun m => (G.functor.obj m).flip.map t
              naturality := fun m m' f => by
                ext n; exact (((G.functor.map f).app n).naturality t).symm }
          comm := fun m c n => by
            have h := (G.balancingFst_naturality (𝟙 m) (𝟙 c) (𝟙 n) t).symm
            simp only [CategoryTheory.Functor.map_id, NatTrans.id_app,
              MonoidalLeftAction.actionHom_id, MonoidalLeftAction.id_actionHomLeft,
              MonoidalRightAction.actionHom_id, MonoidalRightAction.id_actionHomLeft,
              Category.id_comp] at h
            exact h }
      map_id := fun p => by ext m n; exact ((G.functor.obj m).obj n).map_id p
      map_comp := fun t t' => by ext m n; exact ((G.functor.obj m).obj n).map_comp t t' }
  rightExactLinear m n := isRightExactLinear_iff_other.1 ((G.isRightExactBilinear m).1 n)
  balance m n d p := G.balancingSnd m n d p
  balance_naturality_left f n d p := by
    have h := G.balancingSnd_naturality f (𝟙 n) (𝟙 d) (𝟙 p)
    simp only [MonoidalRightAction.actionHom_id, MonoidalRightAction.id_actionHomLeft,
      CategoryTheory.Functor.map_id, NatTrans.id_app, MonoidalLeftAction.actionHom_id,
      MonoidalLeftAction.id_actionHomLeft, Category.id_comp, Category.comp_id] at h
    exact h
  balance_naturality_middle m _ _ g d p := by
    have h := G.balancingSnd_naturality (𝟙 m) g (𝟙 d) (𝟙 p)
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, MonoidalRightAction.actionHom_id,
      MonoidalLeftAction.actionHom_id, MonoidalLeftAction.id_actionHomLeft, Category.id_comp,
      Category.comp_id] at h
    exact h
  balance_naturality_acting m n _ _ y p := by
    have h := G.balancingSnd_naturality (𝟙 m) (𝟙 n) y (𝟙 p)
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, MonoidalRightAction.id_actionHom,
      MonoidalLeftAction.actionHom_id, Category.id_comp] at h
    exact h
  balance_naturality_right m n d _ _ t := by
    have h := G.balancingSnd_naturality (𝟙 m) (𝟙 n) (𝟙 d) t
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, MonoidalRightAction.actionHom_id,
      MonoidalRightAction.id_actionHomLeft, MonoidalLeftAction.id_actionHom, Category.id_comp] at h
    exact h
  balance_balance m c n d p := by
    have e := (G.consistency m c n d p).symm
    rw [← h] at e
    exact e
  pentagon m n d d' p := (G.pentagonSnd m n d d' p).symm
  triangle m n p := G.triangleSnd m n p

/-- The completely balanced functors are the balanced functors on `M × N` that depend on a parameter
in `P` and are balanced with it. The two structures of a bimodule category on `N` have the same
middle isomorphism. -/
def rightEquiv :
    Canon.RightBalancedFamily k C D M N P L ≃ CompletelyBalancedFunctor k C D M N P L where
  toFun := ofRight h
  invFun := toRight h
  left_inv _ := rfl
  right_inv _ := rfl

end

/-! ### The first variable as parameter -/

/-- The balanced functor on `N × P` that a completely balanced functor gives at an object of `M`. -/
def fixFirst (G : CompletelyBalancedFunctor k C D M N P L) (m : M) : BalancedFunctor k D N P L where
  functor := G.functor.obj m
  isRightExactBilinear := G.isRightExactBilinear m
  balancing n d p := G.balancingSnd m n d p
  balancing_naturality g y t := by
    have h := G.balancingSnd_naturality (𝟙 m) g y t
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
    exact h
  pentagon n d d' p := G.pentagonSnd m n d d' p
  triangle n p := G.triangleSnd m n p

variable (h : ∀ (c : C) (n : N) (d : D),
  Canon.BimoduleCategory.middle k c n d = BimoduleCategory.middleAssocIso c n d)

/-- The completely balanced functor of a family of balanced functors on `N × P`. -/
def ofLeft (F : Canon.LeftBalancedFamily k C D N P M L) :
    CompletelyBalancedFunctor k C D M N P L where
  functor :=
    { obj := fun m => (F.toFamily.obj m).toFunctor
      map := fun f => (F.toFamily.map f).toNatTrans
      map_id := fun m => by rw [F.toFamily.map_id]; rfl
      map_comp := fun f f' => by rw [F.toFamily.map_comp]; rfl }
  isRightExactLinear n p := isRightExactLinear_iff_other.2 (F.rightExactLinear n p)
  isRightExactBilinear m := (BalancedFunctor.ofOther (F.toFamily.obj m)).isRightExactBilinear
  balancingFst m c n p := F.balance m c n p
  balancingSnd m n d p := (F.toFamily.obj m).balance n d p
  balancingFst_naturality {m m' c c' n n' p p'} f x g t := by
    have e : ((F.toFamily.map (f ⊙ᵣₘ x)).toNatTrans.app n).app p =
        ((F.toFamily.map (f ⊵ᵣ c)).toNatTrans.app n).app p ≫
          ((F.toFamily.map (m' ⊴ᵣ x)).toNatTrans.app n).app p := by
      rw [MonoidalRightAction.actionHom_def, F.toFamily.map_comp]
      rfl
    rw [e, F.balance_naturality_right, MonoidalLeftAction.actionHom_def, Functor.map_comp,
      NatTrans.comp_app, Category.assoc, Category.assoc,
      reassoc_of% (F.balance_naturality_middle m' c' g p),
      reassoc_of% (F.balance_naturality_acting m' x n p),
      reassoc_of% (F.balance_naturality_left f c n p)]
  balancingSnd_naturality {m m' n n' d d' p p'} f g y t := by
    have h₁ := (BalancedFunctor.ofOther (F.toFamily.obj m')).balancing_naturality g y t
    change ((F.toFamily.obj m').toFunctor.map (g ⊙ᵣₘ y)).app p ≫
      ((F.toFamily.obj m').toFunctor.obj (n' ⊙ᵣ d')).map t ≫
        ((F.toFamily.obj m').balance n' d' p').hom = ((F.toFamily.obj m').balance n d p).hom ≫
      ((F.toFamily.obj m').toFunctor.map g).app (d ⊙ₗ p) ≫
        ((F.toFamily.obj m').toFunctor.obj n').map (y ⊙ₗₘ t) at h₁
    rw [h₁, ← reassoc_of% ((F.toFamily.map f).comm n d p)]
  pentagonFst m c c' n p := (F.pentagon m c c' n p).symm
  pentagonSnd m n d d' p := ((F.toFamily.obj m).pentagon n d d' p).symm
  triangleFst m n p := F.triangle m n p
  triangleSnd m n p := (F.toFamily.obj m).triangle n p
  consistency m c n d p := by
    rw [← h]
    exact (F.balance_balance m c n d p).symm

/-- The family of balanced functors on `N × P` of a completely balanced functor. -/
def toLeft (G : CompletelyBalancedFunctor k C D M N P L) :
    Canon.LeftBalancedFamily k C D N P M L where
  toFamily :=
    { obj := fun m => (fixFirst G m).toOther
      map := fun f =>
        { toNatTrans := G.functor.map f
          comm := fun n d p => by
            have h := (G.balancingSnd_naturality f (𝟙 n) (𝟙 d) (𝟙 p)).symm
            simp only [CategoryTheory.Functor.map_id, NatTrans.id_app,
              MonoidalLeftAction.actionHom_id, MonoidalLeftAction.id_actionHomLeft,
              MonoidalRightAction.actionHom_id, MonoidalRightAction.id_actionHomLeft,
              Category.id_comp, Category.comp_id] at h
            exact h }
      map_id := fun m => by ext n p; exact congr_app (congr_app (G.functor.map_id m) n) p
      map_comp := fun f f' => by
        ext n p; exact congr_app (congr_app (G.functor.map_comp f f') n) p }
  rightExactLinear n p := isRightExactLinear_iff_other.1 (G.isRightExactLinear n p)
  balance m c n p := G.balancingFst m c n p
  balance_naturality_left f c n p := by
    have h := G.balancingFst_naturality f (𝟙 c) (𝟙 n) (𝟙 p)
    simp only [MonoidalRightAction.actionHom_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
      MonoidalLeftAction.actionHom_id, MonoidalLeftAction.id_actionHomLeft, Category.id_comp,
      Category.comp_id] at h
    exact h
  balance_naturality_acting m _ _ x n p := by
    have h := G.balancingFst_naturality (𝟙 m) x (𝟙 n) (𝟙 p)
    simp only [MonoidalRightAction.id_actionHom, CategoryTheory.Functor.map_id, NatTrans.id_app,
      MonoidalLeftAction.actionHom_id, Category.id_comp, Category.comp_id] at h
    exact h
  balance_naturality_middle m c _ _ g p := by
    have h := G.balancingFst_naturality (𝟙 m) (𝟙 c) g (𝟙 p)
    simp only [MonoidalRightAction.actionHom_id, MonoidalRightAction.id_actionHomLeft,
      CategoryTheory.Functor.map_id, NatTrans.id_app, MonoidalLeftAction.id_actionHom,
      Category.id_comp, Category.comp_id] at h
    exact h
  balance_naturality_right m c n _ _ t := by
    have h := G.balancingFst_naturality (𝟙 m) (𝟙 c) (𝟙 n) t
    simp only [MonoidalRightAction.actionHom_id, MonoidalRightAction.id_actionHomLeft,
      CategoryTheory.Functor.map_id, NatTrans.id_app, MonoidalLeftAction.actionHom_id,
      MonoidalLeftAction.id_actionHomLeft, Category.id_comp] at h
    exact h
  balance_balance m c n d p := by
    have e := (G.consistency m c n d p).symm
    rw [← h] at e
    exact e
  pentagon m c c' n p := (G.pentagonFst m c c' n p).symm
  triangle m n p := G.triangleFst m n p

/-- The completely balanced functors are the balanced functors on `N × P` that depend on a parameter
in `M` and are balanced with it. The two structures of a bimodule category on `N` have the same
middle isomorphism. -/
def leftEquiv :
    Canon.LeftBalancedFamily k C D N P M L ≃ CompletelyBalancedFunctor k C D M N P L where
  toFun := ofLeft h
  invFun := toLeft h
  left_inv _ := rfl
  right_inv _ := rfl

end Published3.Links.CompletelyBalanced
