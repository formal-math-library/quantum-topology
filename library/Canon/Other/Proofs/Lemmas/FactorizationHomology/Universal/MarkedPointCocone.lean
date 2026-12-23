import Canon.Other.Proofs.FactorizationHomology.MarkedPoint
import Canon.Other.Proofs.FactorizationHomology.MomentMap
import Canon.Other.Proofs.Lemmas.Category.LoopedAction.MarkedPointStructure
import Canon.Other.Proofs.Lemmas.Category.LoopedAction.MarkedPointLinear
import Canon.Other.Proofs.Lemmas.FactorizationHomology.BoundaryAction
import Canon.Other.Proofs.Lemmas.FactorizationHomology.ShiftedAction

/-!
# The cocone at a marked point of a balanced bifunctor

A bifunctor on the values of a cocone off a point and the category at the point, linear and
cocontinuous in each variable, in which acting by a disc is acting at the point and the two loops
agree, turns the cocone into one on the surface with the marked point.

## Main definitions

* `Canon.markedPointCoconeOfBalanced`: this cocone.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction hiding curriedAction actionLeft actionRight

noncomputable section

namespace Canon

universe w v u u' uE uT uS

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {S : Type uS} [TopologicalSpace S] [T2Space S] {o : SurfaceOrientation S}
  {d : DiscEmbeddings o 1}
  {E : Type uE} [Category.{v} E] [Preadditive E] [Linear k E]

attribute [local instance] endofunctorMonoidalCategory
attribute [local instance] MarkedInterval.BoundaryAction.monoidal

namespace MarkedInterval.JoinCoconeIso

variable {σ : DiscCocone k A E
    (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl)}
  {act : A ⥤ E ⥤ E} (T : JoinCoconeIso d.punctureInterval σ act)
  {E' : Type uT} [Category E'] [Preadditive E'] [Linear k E'] (Φ : E ⥤ E') [Φ.Additive]
  [Φ.Linear k] [PreservesColimitsOfSize.{v, v} Φ] {act' : A ⥤ E' ⥤ E'}
  (θ : act' ⋙ (Functor.whiskeringLeft E E' E').obj Φ ≅
    act ⋙ (Functor.whiskeringRight E E E').obj Φ)

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A]
  [Preadditive E] [Preadditive E'] [Linear k E'] [Φ.Additive] [Φ.Linear k]
  [PreservesColimitsOfSize.{v, v} Φ] in
private theorem conj_mapIso {W Z : E} {V : E'} (f : V ≅ Φ.obj W) (g : W ≅ Z) (t : Z ≅ Z) :
    (f ≪≫ Φ.mapIso g) ≪≫ Φ.mapIso t ≪≫ (f ≪≫ Φ.mapIso g).symm =
      f ≪≫ Φ.mapIso (g ≪≫ t ≪≫ g.symm) ≪≫ f.symm :=
  Iso.ext (by simp)

/-- The loop after a functor. -/
theorem postcomp_loopIso {r : ℕ}
    (e : DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r)
    (a : A) (X : Fin r → A) :
    (T.postcomp Φ θ).loopIso e a X =
      (θ.app a).app (σ.value.obj e X) ≪≫ Φ.mapIso (T.loopIso e a X) ≪≫
        ((θ.app a).app (σ.value.obj e X)).symm := by
  have h : (σ.postcomp Φ).value.transport (d.punctureLoop e) (Fin.cons a X) =
      Φ.mapIso (σ.value.transport (d.punctureLoop e) (Fin.cons a X)) := Iso.ext rfl
  refine (congrArg (fun g ↦ (T.postcomp Φ θ).comparisonAt e a X ≪≫ g ≪≫
    ((T.postcomp Φ θ).comparisonAt e a X).symm) h).trans ?_
  have h' : (T.postcomp Φ θ).comparisonAt e a X =
      (θ.app a).app (σ.value.obj e X) ≪≫ Φ.mapIso (T.comparisonAt e a X) := rfl
  rw [h', loopIso]
  exact conj_mapIso Φ _ _ _

end MarkedInterval.JoinCoconeIso

variable {σ : DiscCocone k A E
    (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl)}
  (B : d.punctureInterval.BoundaryAction σ) {L : LoopedAction B.act}
  {M : Type u'} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction A M]
  [BraidedModuleCategory A M]
  {T : Type uT} [Category.{v} T] [Preadditive T] [Linear k T] [HasColimitsOfSize.{v, v} T]
  (Q : LoopBalanced M σ.distinguished L T)

/-- Acting at the point before the bifunctor is acting by a disc. -/
def balancingIso :
    precompAction A T M ⋙ (Functor.whiskeringLeft E (M ⥤ T) (M ⥤ T)).obj Q.functor ≅
      B.act ⋙ (Functor.whiskeringRight E E (M ⥤ T)).obj Q.functor :=
  NatIso.ofComponents
    (fun a ↦ NatIso.ofComponents
      (fun P ↦ NatIso.ofComponents (fun m ↦ Q.shift P a m)
        fun f ↦ Q.shift_natural_right P a f)
      fun g ↦ NatTrans.ext (funext fun m ↦ Q.shift_natural_left g a m))
    fun h ↦ NatTrans.ext (funext fun P ↦ NatTrans.ext (funext fun m ↦
      Q.shift_natural_middle P h m))

variable (hQ : IsCocontinuousBilinear k Q.functor)
  (htensor : ∀ (P : E) (a b : A) (m : M),
    (Q.shift P a (b ⊙ₗ m)).hom ≫ (Q.shift ((B.act.obj a).obj P) b m).hom ≫
        (Q.functor.map ((Functor.LaxMonoidal.μ B.act a b).app P)).app m =
      (Q.functor.obj P).map (αₗ a b m).inv ≫ (Q.shift P (a ⊗ b) m).hom)
  (hloop : ∀ {r : ℕ}
    (e : DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r)
    (a : A) (X : Fin r → A),
    (L.loop a).hom.app (σ.value.obj e X) = (B.insertion.loopIso e a X).hom)

include hQ in
theorem loopBalanced_isCocontinuous :
    Q.functor.Additive ∧ Q.functor.Linear k ∧ PreservesColimitsOfSize.{v, v} Q.functor :=
  isCocontinuous_of_flip Q.functor hQ.cocontinuousLinear_right

/-- The cocone on a surface with a marked point of a loop balanced bifunctor. -/
def markedPointCoconeOfBalanced : MarkedPointCocone k A T M d :=
  haveI := (loopBalanced_isCocontinuous B Q hQ).1
  haveI := (loopBalanced_isCocontinuous B Q hQ).2.1
  haveI := (loopBalanced_isCocontinuous B Q hQ).2.2
  { toDiscCocone := σ.postcomp Q.functor
    preservesColimits_disc := fun e X i m ↦
      haveI := σ.preservesColimits e X i
      haveI : PreservesColimitsOfSize.{v, v} (Q.functor ⋙ (evaluation M T).obj m) :=
        (hQ.cocontinuousLinear_right m).preservesColimits
      comp_preservesColimits (DiscTuple.update X i ⋙ (σ.value _).obj ⟨e⟩)
        (Q.functor ⋙ (evaluation M T).obj m)
    preservesColimits_value := fun e X ↦
      (hQ.cocontinuousLinear_left (σ.value.obj e X)).preservesColimits
    additive_value := fun e X ↦ (hQ.cocontinuousLinear_left (σ.value.obj e X)).additive
    linear_value := fun e X ↦ (hQ.cocontinuousLinear_left (σ.value.obj e X)).linear
    insertion := B.insertion.postcomp Q.functor (balancingIso B Q)
    insertion_assoc := fun {r} e a b X m ↦ by
      rw [MarkedInterval.JoinCoconeIso.postcomp_assocIso]
      change (Q.shift _ a (b ⊙ₗ m)).hom ≫ (Q.shift _ b m).hom ≫
        (Q.functor.map (B.insertion.assocIso e a b X).hom).app m ≫
          (Q.shift (σ.value.obj e X) (a ⊗ b) m).inv = (Q.functor.obj _).map (αₗ a b m).inv
      rw [← B.μ_value e a b X, reassoc_of% (htensor (σ.value.obj e X) a b m), Iso.hom_inv_id,
        Category.comp_id]
    insertion_unit := fun m ↦ by
      rw [MarkedInterval.JoinCoconeIso.postcomp_unitIso]
      change (Q.shift σ.distinguished (𝟙_ A) m).hom ≫
        (Q.functor.map B.insertion.unitIso.hom).app m = (Q.functor.obj _).map (λₗ m).hom
      have h : (Functor.OplaxMonoidal.η B.act).app σ.distinguished = B.insertion.unitIso.hom := by
        rw [← cancel_mono B.insertion.unitIso.inv, Iso.hom_inv_id, ← B.ε_distinguished]
        exact η_ε_app ..
      rw [← h]
      exact Q.shift_unit m
    loop_eq := fun {r} e a X m ↦ by
      rw [MarkedInterval.JoinCoconeIso.postcomp_loopIso]
      change (Q.shift _ a m).hom ≫ (Q.functor.map (B.insertion.loopIso e a X).hom).app m ≫
        (Q.shift (σ.value.obj e X) a m).inv =
          (Q.functor.obj _).map (BraidedModuleCategory.loop a m).hom
      rw [← hloop e a X, ← reassoc_of% (Q.shift_loop (σ.value.obj e X) a m), Iso.hom_inv_id,
        Category.comp_id] }

end Canon

end
