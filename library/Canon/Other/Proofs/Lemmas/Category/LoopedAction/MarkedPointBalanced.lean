import Canon.Other.Proofs.Lemmas.Category.LoopedAction.InternalEnd
import Canon.Other.Proofs.Lemmas.Category.LoopedAction.MarkedPointCategory

/-!
# The balanced functor into the category at a marked point

For a right action of `A` on `E` with internal morphisms `G` out of an object `O`, every `P` in `E`
and `m` in a left module category give a module `G P ⊙ m` over the algebra `G O`. Its reflection is
balanced: acting on `P` by `a` is acting on `m` by `a`.

## Main definitions

* `Canon.pureModule`: the module `G P ⊙ m`.
* `Canon.pureShift`: acting on `P` is acting on `m`.
* `Canon.loopTensor`: the reflected bifunctor, with `Canon.loopShift` its balancing.
-/

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction MonObj

noncomputable section

namespace Canon

universe v u u' vE uE

variable {A : Type u} [Category.{v} A] [MonoidalCategory A]
  {E : Type uE} [Category.{vE} E]

attribute [local instance] endofunctorMonoidalCategory

open Functor.LaxMonoidal (μ_natural_left μ_natural_right)
open Functor.OplaxMonoidal (δ)

open RightActionEnd

variable {act : A ⥤ E ⥤ E} [act.Monoidal] {O : E} {G : E ⥤ A} (adj : act.flip.obj O ⊣ G)

namespace RightActionEnd

/-- The projection formula commutes with the action of `G O`. -/
@[reassoc]
theorem actOn_tau (P : E) (c : A) :
    actOn adj P ▷ c ≫ tau adj P c =
      (α_ (G.obj O) (G.obj P) c).hom ≫ G.obj O ◁ tau adj P c ≫ actOn adj ((act.obj c).obj P) := by
  have h := tau_tensor adj O (G.obj P) c
  simp only [actOn, comp_whiskerRight, Category.assoc]
  rw [tau_naturality_left, tau_naturality_right_assoc, ← Functor.map_comp, tau_ev,
    ← reassoc_of% h, ← Functor.map_comp, μ_δ_app_assoc]

end RightActionEnd

variable (M : Type u') [Category.{v} M] [MonoidalLeftAction A M]

theorem pureModule_unit (P : E) (m : M) :
    ((λₗ[A] (G.obj P ⊙ₗ m)).inv ≫ one adj ⊵ₗ (G.obj P ⊙ₗ m)) ≫
      (αₗ (G.obj O) (G.obj P) m).inv ≫ actOn adj P ⊵ₗ m = 𝟙 (G.obj P ⊙ₗ m) := by
  rw [← cancel_epi (λₗ[A] (G.obj P ⊙ₗ m)).hom, ← cancel_epi (αₗ (𝟙_ A) (G.obj P) m).hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Category.comp_id]
  rw [← reassoc_of% (whiskerRight_actionHomLeft (G.obj P) (one adj) m), ← comp_actionHomLeft,
    one_actOn]
  simp

theorem pureModule_assoc (P : E) (m : M) :
    ((αₗ (G.obj O) (G.obj O) (G.obj P ⊙ₗ m)).inv ≫ actOn adj O ⊵ₗ (G.obj P ⊙ₗ m)) ≫
        (αₗ (G.obj O) (G.obj P) m).inv ≫ actOn adj P ⊵ₗ m =
      G.obj O ⊴ₗ ((αₗ (G.obj O) (G.obj P) m).inv ≫ actOn adj P ⊵ₗ m) ≫
        (αₗ (G.obj O) (G.obj P) m).inv ≫ actOn adj P ⊵ₗ m := by
  rw [← cancel_epi (αₗ (G.obj O) (G.obj O) (G.obj P ⊙ₗ m)).hom,
    ← cancel_epi (αₗ (G.obj O ⊗ G.obj O) (G.obj P) m).hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← reassoc_of% (whiskerRight_actionHomLeft (G.obj P) (actOn adj O) m), ← comp_actionHomLeft,
    actOn_assoc]
  simp only [comp_actionHomLeft, actionHomRight_comp, whiskerLeft_actionHomLeft, Category.assoc]
  rw [← associator_actionHom_assoc]
  simp

/-- The module `G P ⊙ m`. -/
def pureModule (P : E) (m : M) : (actionMonad (algebra adj) M).Algebra where
  A := G.obj P ⊙ₗ m
  a := (αₗ (G.obj O) (G.obj P) m).inv ≫ actOn adj P ⊵ₗ m
  unit := pureModule_unit adj M P m
  assoc := pureModule_assoc adj M P m

variable {M}

/-- The action of `G O` on a module over the algebra of internal endomorphisms. -/
def endAct (Y : (actionMonad (algebra adj) M).Algebra) : G.obj O ⊙ₗ Y.A ⟶ Y.A := moduleAct Y

/-- Maps of modules commute with the action of `G O`. -/
@[reassoc]
theorem endAct_comm {X Y : (actionMonad (algebra adj) M).Algebra} (g : X ⟶ Y) :
    G.obj O ⊴ₗ g.f ≫ endAct adj Y = endAct adj X ≫ g.f :=
  g.h

@[simp]
theorem endAct_pureModule (P : E) (m : M) :
    endAct adj (pureModule adj M P m) = (αₗ (G.obj O) (G.obj P) m).inv ≫ actOn adj P ⊵ₗ m :=
  rfl

variable (M) in
/-- The bifunctor `(P, m) ↦ G P ⊙ m` to modules. -/
def pureModuleFunctor : E ⥤ M ⥤ (actionMonad (algebra adj) M).Algebra where
  obj P :=
    { obj := pureModule adj M P
      map := fun {m m'} f ↦
        { f := G.obj P ⊴ₗ f
          h := by
            change G.obj O ⊴ₗ G.obj P ⊴ₗ f ≫ (αₗ (G.obj O) (G.obj P) m').inv ≫
                actOn adj P ⊵ₗ m' = ((αₗ (G.obj O) (G.obj P) m).inv ≫ actOn adj P ⊵ₗ m) ≫ _
            rw [Category.assoc, ← action_exchange]
            simp }
      map_id := fun m ↦ Monad.Algebra.Hom.ext (actionHomRight_id (G.obj P) m)
      map_comp := fun f g ↦ Monad.Algebra.Hom.ext (actionHomRight_comp (G.obj P) f g) }
  map {P P'} g :=
    { app := fun m ↦
        { f := G.map g ⊵ₗ m
          h := by
            change G.obj O ⊴ₗ G.map g ⊵ₗ m ≫ (αₗ (G.obj O) (G.obj P') m).inv ≫
                actOn adj P' ⊵ₗ m = ((αₗ (G.obj O) (G.obj P) m).inv ≫ actOn adj P ⊵ₗ m) ≫ _
            rw [Category.assoc, ← comp_actionHomLeft, ← actOn_natural]
            simp }
      naturality := fun m m' f ↦ Monad.Algebra.Hom.ext (action_exchange (G.map g) f) }
  map_id P := NatTrans.ext (funext fun m ↦ Monad.Algebra.Hom.ext (by
    change G.map (𝟙 P) ⊵ₗ m = 𝟙 _
    simp))
  map_comp g g' := NatTrans.ext (funext fun m ↦ Monad.Algebra.Hom.ext (by
    change G.map (g ≫ g') ⊵ₗ m = G.map g ⊵ₗ m ≫ G.map g' ⊵ₗ m
    simp))

section Shift

variable [∀ P c, IsIso (tau adj P c)]

/-- The comparison `G P ⊙ (a ⊙ m) ≅ G (P acted on by a) ⊙ m`. -/
def shiftIso (P : E) (a : A) (m : M) :
    G.obj P ⊙ₗ (a ⊙ₗ m) ≅ G.obj ((act.obj a).obj P) ⊙ₗ m :=
  (αₗ (G.obj P) a m).symm ≪≫ ((curriedAction A M).mapIso (asIso (tau adj P a))).app m

/-- Acting on `P` by `a` is acting on `m` by `a`. -/
def pureShift (P : E) (a : A) (m : M) :
    pureModule adj M P (a ⊙ₗ m) ≅ pureModule adj M ((act.obj a).obj P) m :=
  Monad.Algebra.isoMk (shiftIso adj P a m) (by
    change G.obj O ⊴ₗ ((αₗ (G.obj P) a m).inv ≫ tau adj P a ⊵ₗ m) ≫
        (αₗ (G.obj O) (G.obj ((act.obj a).obj P)) m).inv ≫ actOn adj ((act.obj a).obj P) ⊵ₗ m =
      ((αₗ (G.obj O) (G.obj P) (a ⊙ₗ m)).inv ≫ actOn adj P ⊵ₗ (a ⊙ₗ m)) ≫
        (αₗ (G.obj P) a m).inv ≫ tau adj P a ⊵ₗ m
    rw [← cancel_epi (αₗ (G.obj O) (G.obj P) (a ⊙ₗ m)).hom,
      ← cancel_epi (αₗ (G.obj O ⊗ G.obj P) a m).hom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← reassoc_of% (whiskerRight_actionHomLeft a (actOn adj P) m), ← comp_actionHomLeft,
      actOn_tau]
    simp only [comp_actionHomLeft, actionHomRight_comp, whiskerLeft_actionHomLeft, Category.assoc]
    rw [← associator_actionHom_assoc]
    simp)

theorem pureShift_natural_left {P P' : E} (g : P ⟶ P') (a : A) (m : M) :
    ((pureModuleFunctor adj M).map g).app (a ⊙ₗ m) ≫ (pureShift adj P' a m).hom =
      (pureShift adj P a m).hom ≫ ((pureModuleFunctor adj M).map ((act.obj a).map g)).app m := by
  refine Monad.Algebra.Hom.ext ?_
  change G.map g ⊵ₗ (a ⊙ₗ m) ≫ (αₗ (G.obj P') a m).inv ≫ tau adj P' a ⊵ₗ m =
    ((αₗ (G.obj P) a m).inv ≫ tau adj P a ⊵ₗ m) ≫ G.map ((act.obj a).map g) ⊵ₗ m
  rw [Category.assoc, ← comp_actionHomLeft, ← tau_naturality_left]
  simp

theorem pureShift_natural_middle (P : E) {a a' : A} (h : a ⟶ a') (m : M) :
    ((pureModuleFunctor adj M).obj P).map (h ⊵ₗ m) ≫ (pureShift adj P a' m).hom =
      (pureShift adj P a m).hom ≫ ((pureModuleFunctor adj M).map ((act.map h).app P)).app m := by
  refine Monad.Algebra.Hom.ext ?_
  change G.obj P ⊴ₗ h ⊵ₗ m ≫ (αₗ (G.obj P) a' m).inv ≫ tau adj P a' ⊵ₗ m =
    ((αₗ (G.obj P) a m).inv ≫ tau adj P a ⊵ₗ m) ≫ G.map ((act.map h).app P) ⊵ₗ m
  rw [Category.assoc, ← comp_actionHomLeft, ← tau_naturality_right]
  simp

theorem pureShift_natural_right (P : E) (a : A) {m m' : M} (f : m ⟶ m') :
    ((pureModuleFunctor adj M).obj P).map (a ⊴ₗ f) ≫ (pureShift adj P a m').hom =
      (pureShift adj P a m).hom ≫ ((pureModuleFunctor adj M).obj ((act.obj a).obj P)).map f := by
  refine Monad.Algebra.Hom.ext ?_
  change G.obj P ⊴ₗ a ⊴ₗ f ≫ (αₗ (G.obj P) a m').inv ≫ tau adj P a ⊵ₗ m' =
    ((αₗ (G.obj P) a m).inv ≫ tau adj P a ⊵ₗ m) ≫ G.obj ((act.obj a).obj P) ⊴ₗ f
  rw [Category.assoc, ← action_exchange]
  simp

/-- Acting by `a` and then by `b` is acting by `a ⊗ b`. -/
theorem pureShift_tensor (P : E) (a b : A) (m : M) :
    (pureShift adj P a (b ⊙ₗ m)).hom ≫ (pureShift adj ((act.obj a).obj P) b m).hom ≫
        ((pureModuleFunctor adj M).map ((Functor.LaxMonoidal.μ act a b).app P)).app m =
      ((pureModuleFunctor adj M).obj P).map (αₗ a b m).inv ≫ (pureShift adj P (a ⊗ b) m).hom := by
  refine Monad.Algebra.Hom.ext ?_
  change ((αₗ (G.obj P) a (b ⊙ₗ m)).inv ≫ tau adj P a ⊵ₗ (b ⊙ₗ m)) ≫
      ((αₗ (G.obj ((act.obj a).obj P)) b m).inv ≫ tau adj ((act.obj a).obj P) b ⊵ₗ m) ≫
      G.map ((Functor.LaxMonoidal.μ act a b).app P) ⊵ₗ m =
    G.obj P ⊴ₗ (αₗ a b m).inv ≫ (αₗ (G.obj P) (a ⊗ b) m).inv ≫ tau adj P (a ⊗ b) ⊵ₗ m
  simp only [Category.assoc, ← comp_actionHomLeft]
  rw [← cancel_epi (αₗ (G.obj P) a (b ⊙ₗ m)).hom, ← cancel_epi (αₗ (G.obj P ⊗ a) b m).hom]
  simp only [Iso.hom_inv_id_assoc]
  rw [← reassoc_of% (whiskerRight_actionHomLeft b (tau adj P a) m), ← comp_actionHomLeft,
    tau_tensor, ← associator_actionHom_assoc]
  simp

/-- Acting by the unit does nothing. -/
theorem pureShift_unit (P : E) (m : M) :
    (pureShift adj P (𝟙_ A) m).hom ≫
        ((pureModuleFunctor adj M).map ((Functor.OplaxMonoidal.η act).app P)).app m =
      ((pureModuleFunctor adj M).obj P).map (λₗ[A] m).hom := by
  refine Monad.Algebra.Hom.ext ?_
  change ((αₗ (G.obj P) (𝟙_ A) m).inv ≫ tau adj P (𝟙_ A) ⊵ₗ m) ≫ _ ⊵ₗ m =
    G.obj P ⊴ₗ (λₗ[A] m).hom
  rw [Category.assoc, ← comp_actionHomLeft, tau_unit]
  simp

end Shift

section Loop

variable [BraidedCategory A] [BraidedModuleCategory A M]
  (c : CoendCowedge A) (μB : c.pt ⟶ (algebra adj).X) (hA : RightDualFamily.{v} A)
  [HasColimitsOfSize.{v, v} M] [∀ X : A, PreservesColimitsOfSize.{v, v} (actionLeft M X)]

variable (M) in
/-- The reflection of `G P ⊙ m`. -/
def loopTensor : E ⥤ M ⥤ LoopModule M c μB :=
  pureModuleFunctor adj M ⋙ (Functor.whiskeringRight M _ _).obj (loopReflect M c μB hA)

variable [∀ P c, IsIso (tau adj P c)]

/-- Acting on `P` is acting on `m`, in the reflection. -/
def loopShift (P : E) (a : A) (m : M) :
    ((loopTensor adj M c μB hA).obj P).obj (a ⊙ₗ m) ≅
      ((loopTensor adj M c μB hA).obj ((act.obj a).obj P)).obj m :=
  (loopReflect M c μB hA).mapIso (pureShift adj P a m)

@[reassoc]
theorem loopShift_natural_left {P P' : E} (g : P ⟶ P') (a : A) (m : M) :
    ((loopTensor adj M c μB hA).map g).app (a ⊙ₗ m) ≫ (loopShift adj c μB hA P' a m).hom =
      (loopShift adj c μB hA P a m).hom ≫
        ((loopTensor adj M c μB hA).map ((act.obj a).map g)).app m :=
  ((loopReflect M c μB hA).map_comp _ _).symm.trans
    ((congrArg (fun t ↦ (loopReflect M c μB hA).map t)
      (pureShift_natural_left adj g a m)).trans
      ((loopReflect M c μB hA).map_comp _ _))

@[reassoc]
theorem loopShift_natural_middle (P : E) {a a' : A} (h : a ⟶ a') (m : M) :
    ((loopTensor adj M c μB hA).obj P).map (h ⊵ₗ m) ≫ (loopShift adj c μB hA P a' m).hom =
      (loopShift adj c μB hA P a m).hom ≫
        ((loopTensor adj M c μB hA).map ((act.map h).app P)).app m :=
  ((loopReflect M c μB hA).map_comp _ _).symm.trans
    ((congrArg (fun t ↦ (loopReflect M c μB hA).map t)
      (pureShift_natural_middle adj P h m)).trans
      ((loopReflect M c μB hA).map_comp _ _))

@[reassoc]
theorem loopShift_natural_right (P : E) (a : A) {m m' : M} (f : m ⟶ m') :
    ((loopTensor adj M c μB hA).obj P).map (a ⊴ₗ f) ≫ (loopShift adj c μB hA P a m').hom =
      (loopShift adj c μB hA P a m).hom ≫
        ((loopTensor adj M c μB hA).obj ((act.obj a).obj P)).map f :=
  ((loopReflect M c μB hA).map_comp _ _).symm.trans
    ((congrArg (fun t ↦ (loopReflect M c μB hA).map t)
      (pureShift_natural_right adj P a f)).trans
      ((loopReflect M c μB hA).map_comp _ _))

theorem loopShift_tensor (P : E) (a b : A) (m : M) :
    (loopShift adj c μB hA P a (b ⊙ₗ m)).hom ≫
        (loopShift adj c μB hA ((act.obj a).obj P) b m).hom ≫
        ((loopTensor adj M c μB hA).map ((Functor.LaxMonoidal.μ act a b).app P)).app m =
      ((loopTensor adj M c μB hA).obj P).map (αₗ a b m).inv ≫
        (loopShift adj c μB hA P (a ⊗ b) m).hom :=
  ((congrArg (_ ≫ ·) ((loopReflect M c μB hA).map_comp _ _).symm).trans
      ((loopReflect M c μB hA).map_comp _ _).symm).trans
    ((congrArg (fun t ↦ (loopReflect M c μB hA).map t)
      (pureShift_tensor adj P a b m)).trans
      ((loopReflect M c μB hA).map_comp _ _))

theorem loopShift_unit (P : E) (m : M) :
    (loopShift adj c μB hA P (𝟙_ A) m).hom ≫
        ((loopTensor adj M c μB hA).map ((Functor.OplaxMonoidal.η act).app P)).app m =
      ((loopTensor adj M c μB hA).obj P).map (λₗ[A] m).hom :=
  ((loopReflect M c μB hA).map_comp _ _).symm.trans
    (congrArg (fun t ↦ (loopReflect M c μB hA).map t) (pureShift_unit adj P m))

end Loop

end Canon

end
