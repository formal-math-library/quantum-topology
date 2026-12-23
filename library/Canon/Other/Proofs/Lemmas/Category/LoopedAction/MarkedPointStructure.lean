import Canon.Other.Proofs.Lemmas.Category.LoopedAction.MarkedPointLoop

/-!
# Balanced bifunctors compatible with the loops

A bifunctor on the category of a looped action and a braided module category is loop balanced when
acting on the first variable is acting on the second, compatibly with tensor products and the unit
at a chosen object, and takes the loops of the action to those of the module. The bifunctor into the
category at a marked point is one, as is any functor after it.

## Main definitions

* `Canon.LoopBalanced`: loop balanced bifunctors.
* `Canon.loopTensorBalanced`: the one into the category at a marked point.
-/

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction MonObj

noncomputable section

namespace Canon

universe v u u' vE uE vT uT vT' uT'

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  (M : Type u') [Category.{v} M] [MonoidalLeftAction A M] [BraidedModuleCategory A M]
  {E : Type uE} [Category.{vE} E]

attribute [local instance] endofunctorMonoidalCategory

open RightActionEnd
open BraidedModuleCategory (loop)

variable {act : A ⥤ E ⥤ E} [act.Monoidal] (O : E)

/-- A bifunctor in which acting on the first variable is acting on the second, coherently at `O`,
and in which the two loops agree. -/
structure LoopBalanced (L : LoopedAction act) (T : Type uT) [Category.{vT} T] where
  /-- The bifunctor. -/
  functor : E ⥤ M ⥤ T
  /-- Acting on the first variable is acting on the second. -/
  shift : ∀ (P : E) (a : A) (m : M),
    (functor.obj P).obj (a ⊙ₗ m) ≅ (functor.obj ((act.obj a).obj P)).obj m
  shift_natural_left : ∀ {P P' : E} (g : P ⟶ P') (a : A) (m : M),
    (functor.map g).app (a ⊙ₗ m) ≫ (shift P' a m).hom =
      (shift P a m).hom ≫ (functor.map ((act.obj a).map g)).app m
  shift_natural_middle : ∀ (P : E) {a a' : A} (h : a ⟶ a') (m : M),
    (functor.obj P).map (h ⊵ₗ m) ≫ (shift P a' m).hom =
      (shift P a m).hom ≫ (functor.map ((act.map h).app P)).app m
  shift_natural_right : ∀ (P : E) (a : A) {m m' : M} (f : m ⟶ m'),
    (functor.obj P).map (a ⊴ₗ f) ≫ (shift P a m').hom =
      (shift P a m).hom ≫ (functor.obj ((act.obj a).obj P)).map f
  shift_tensor : ∀ (a b : A) (m : M),
    (shift O a (b ⊙ₗ m)).hom ≫ (shift ((act.obj a).obj O) b m).hom ≫
        (functor.map ((Functor.LaxMonoidal.μ act a b).app O)).app m =
      (functor.obj O).map (αₗ a b m).inv ≫ (shift O (a ⊗ b) m).hom
  shift_unit : ∀ m : M,
    (shift O (𝟙_ A) m).hom ≫ (functor.map ((Functor.OplaxMonoidal.η act).app O)).app m =
      (functor.obj O).map (λₗ[A] m).hom
  shift_loop : ∀ (P : E) (a : A) (m : M),
    (functor.obj P).map (loop a m).hom ≫ (shift P a m).hom =
      (shift P a m).hom ≫ (functor.map ((L.loop a).hom.app P)).app m

variable {M O}

namespace LoopBalanced

variable {L : LoopedAction act} {T : Type uT} [Category.{vT} T] (Q : LoopBalanced M O L T)

attribute [reassoc] shift_natural_left shift_natural_middle shift_natural_right shift_tensor
  shift_unit shift_loop

/-- A loop balanced bifunctor followed by a functor. -/
@[simps functor]
def map {T' : Type uT'} [Category.{vT'} T'] (Φ : T ⥤ T') : LoopBalanced M O L T' where
  functor := Q.functor ⋙ (Functor.whiskeringRight M T T').obj Φ
  shift P a m := Φ.mapIso (Q.shift P a m)
  shift_natural_left g a m :=
    (Φ.map_comp _ _).symm.trans
      ((congrArg (fun t ↦ Φ.map t) (Q.shift_natural_left g a m)).trans (Φ.map_comp _ _))
  shift_natural_middle P {_ _} h m :=
    (Φ.map_comp _ _).symm.trans
      ((congrArg (fun t ↦ Φ.map t) (Q.shift_natural_middle P h m)).trans (Φ.map_comp _ _))
  shift_natural_right P a {_ _} f :=
    (Φ.map_comp _ _).symm.trans
      ((congrArg (fun t ↦ Φ.map t) (Q.shift_natural_right P a f)).trans (Φ.map_comp _ _))
  shift_tensor a b m :=
    ((congrArg (_ ≫ ·) (Φ.map_comp _ _).symm).trans (Φ.map_comp _ _).symm).trans
      ((congrArg (fun t ↦ Φ.map t) (Q.shift_tensor a b m)).trans (Φ.map_comp _ _))
  shift_unit m :=
    (Φ.map_comp _ _).symm.trans (congrArg (fun t ↦ Φ.map t) (Q.shift_unit m))
  shift_loop P a m :=
    (Φ.map_comp _ _).symm.trans
      ((congrArg (fun t ↦ Φ.map t) (Q.shift_loop P a m)).trans (Φ.map_comp _ _))

/-- A contracted loop of the action at `O` is one of the module. -/
theorem shift_contraction (V : A) [HasRightDual V] (m : M) :
    (Q.shift O ((Vᘁ : A) ⊗ V) m).hom ≫ (Q.functor.map (L.contraction O V)).app m =
      (Q.functor.obj O).map (loopContraction m V) := by
  have hx : (Q.shift O ((Vᘁ : A) ⊗ V) m).hom =
      (Q.functor.obj O).map (αₗ (Vᘁ : A) V m).hom ≫
        (Q.shift O (Vᘁ : A) (V ⊙ₗ m)).hom ≫
        (Q.shift ((act.obj (Vᘁ : A)).obj O) V m).hom ≫
        (Q.functor.map ((Functor.LaxMonoidal.μ act (Vᘁ : A) V).app O)).app m := by
    rw [Q.shift_tensor, ← Functor.map_comp_assoc, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  rw [hx]
  simp only [LoopedAction.contraction, Category.assoc, ← NatTrans.comp_app, ← Functor.map_comp,
    μ_δ_app_assoc]
  simp only [Functor.map_comp, NatTrans.comp_app]
  rw [← Q.shift_loop_assoc, ← Q.shift_natural_right_assoc, Q.shift_tensor_assoc,
    ← Q.shift_natural_middle_assoc, Q.shift_unit]
  simp [loopContraction, whiskeredLoop]

end LoopBalanced

/-- The bifunctor into the category at a marked point is loop balanced. -/
def loopTensorBalanced {G : E ⥤ A} (adj : act.flip.obj O ⊣ G)
    (c : CoendCowedge A) (μB : c.pt ⟶ (algebra adj).X) (hA : RightDualFamily.{v} A)
    [HasColimitsOfSize.{v, v} M] [∀ X : A, PreservesColimitsOfSize.{v, v} (actionLeft M X)]
    [∀ P a, IsIso (tau adj P a)] [IsFinitelyAccessibleCategory.{v} A]
    [∀ m : M, PreservesColimitsOfSize.{v, v} (actionRight A m)]
    (L : LoopedAction act)
    (hμ : ∀ (V : A) [HasRightDual V], c.ι V ≫ μB = transpose adj (L.contraction O V))
    (hdual : ∀ V : A, IsFinitelyPresentable.{v} V → Nonempty (HasRightDual V)) :
    LoopBalanced M O L (LoopModule M c μB) where
  functor := loopTensor adj M c μB hA
  shift := loopShift adj c μB hA
  shift_natural_left := loopShift_natural_left adj c μB hA
  shift_natural_middle := fun P {_ _} h m ↦ loopShift_natural_middle adj c μB hA P h m
  shift_natural_right := fun P a {_ _} f ↦ loopShift_natural_right adj c μB hA P a f
  shift_tensor := loopShift_tensor adj c μB hA O
  shift_unit := loopShift_unit adj c μB hA O
  shift_loop := loopTensor_loop adj c μB hA L hμ hdual

end Canon

end
