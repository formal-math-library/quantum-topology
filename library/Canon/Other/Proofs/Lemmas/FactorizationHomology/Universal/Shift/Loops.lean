import Canon.Other.Proofs.Lemmas.Category.LoopedAction.Basic
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Bridges
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.LoopRelations
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Shift.Action
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Shift.LoopShift

/-!
# The loops of an action at a puncture

An action at the interval next to a puncture, on a universal cocone, has the loops round the
puncture: at the values the loop of an object is that of the marked disc, and the relations of
these loops make it a looped action.

## Main definitions

* `Canon.MarkedInterval.BoundaryAction.loopedAction`: the action with its loops.

## Main results

* `Canon.MarkedInterval.BoundaryAction.loopedAction_app`: the loops at the values.
-/

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace Canon

universe w v u uD uS

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {D : PresentableLinearCategory.{w, v, uD} k}
  {S : Type uS} [TopologicalSpace S] [T2Space S] {o : SurfaceOrientation S}
  {d : DiscEmbeddings o 1}
  {σ : DiscCocone k A D (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl)}

namespace MarkedInterval.BoundaryAction

/-- Conjugated squares commute. -/
theorem conjugate_square {C : Type*} [Category C] {X X' Y Y' : C} {f : X ⟶ Y} {g : X' ⟶ Y'}
    {c : X ≅ X'} {c' : Y ≅ Y'} {l : X' ≅ X'} {l' : Y' ≅ Y'}
    (h : f ≫ c'.hom = c.hom ≫ g) (hl : g ≫ l'.hom = l.hom ≫ g) :
    f ≫ (c' ≪≫ l' ≪≫ c'.symm).hom = (c ≪≫ l ≪≫ c.symm).hom ≫ f := by
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% h, reassoc_of% hl]
  refine congrArg (c.hom ≫ l.hom ≫ ·) ?_
  rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

variable (T : d.punctureInterval.BoundaryAction σ)

theorem act_property (a : A) :
    ∃ _ : (T.act.obj a).Additive, (T.act.obj a).Linear k ∧
      PreservesColimitsOfSize.{v, v} (T.act.obj a) :=
  let ⟨h₁, h₂, h₃⟩ := T.colinear.cocontinuousLinear_left a
  ⟨h₁, h₂, h₃⟩

theorem act_comp_property (a b : A) :
    ∃ _ : (T.act.obj a ⋙ T.act.obj b).Additive, (T.act.obj a ⋙ T.act.obj b).Linear k ∧
      PreservesColimitsOfSize.{v, v} (T.act.obj a ⋙ T.act.obj b) := by
  obtain ⟨_, _, _⟩ := T.act_property a
  obtain ⟨_, _, _⟩ := T.act_property b
  exact ⟨inferInstance, inferInstance, comp_preservesColimits _ _⟩

/-- The loop of the marked disc as an automorphism of the cocone acted on by `a`. -/
def loopHom (a : A) :
    haveI := (T.colinear.cocontinuousLinear_left a).additive
    haveI := (T.colinear.cocontinuousLinear_left a).linear
    haveI := (T.colinear.cocontinuousLinear_left a).preservesColimits
    (σ.postcomp (T.act.obj a)).Hom (σ.postcomp (T.act.obj a)) where
  iso r := (T.insertion.comparison r).app a ≪≫ (d.shiftLoopHom σ a).iso r ≪≫
    ((T.insertion.comparison r).app a).symm
  relabel_comm {r} τ := by
    ext e X
    refine conjugate_square
      (l := (((d.shiftLoopHom σ a).iso r).app
        ⟨(DiscConfiguration.relabel τ).precomp e.as⟩).app (X ∘ τ))
      (l' := (((d.shiftLoopHom σ a).iso r).app e).app X)
      (congrArg Iso.hom (T.insertion.comparison_relabel τ e.as a X)) ?_
    exact (congr_app (congr_app ((d.shiftLoopHom σ a).relabel_comm τ) e) X)
  fuse_comm r := by
    ext e X
    obtain ⟨b, c, U, rfl⟩ : ∃ b c U, Fin.cons b (Fin.cons c U) = X :=
      ⟨X 0, X 1, fun i => X i.succ.succ, funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))⟩
    refine conjugate_square
      (l := (((d.shiftLoopHom σ a).iso (r + 2)).app
        ⟨(DiscConfiguration.pair r).precomp e.as⟩).app (Fin.cons b (Fin.cons c U)))
      (l' := (((d.shiftLoopHom σ a).iso (r + 1)).app e).app (Fin.cons (b ⊗ c) U))
      (congrArg Iso.hom ((T.insertion.comparison_fuse e.as a b c U).trans
        (congrArg (_ ≪≫ ·) (Iso.trans_assoc _ _ _).symm))) ?_
    exact (congr_app (congr_app ((d.shiftLoopHom σ a).fuse_comm r) e) (Fin.cons b (Fin.cons c U)))
  unit_comm r := by
    ext e X
    refine conjugate_square
      (l := (((d.shiftLoopHom σ a).iso r).app
        ⟨(DiscConfiguration.drop r).precomp e.as⟩).app X)
      (l' := (((d.shiftLoopHom σ a).iso (r + 1)).app e).app (Fin.cons (𝟙_ A) X))
      (congrArg Iso.hom (T.insertion.comparison_unit e.as a X)) ?_
    exact (congr_app (congr_app ((d.shiftLoopHom σ a).unit_comm r) e) X)

variable (hσ : σ.IsUniversal)

/-- The loop of an object, on all of the category. -/
def loop (a : A) : T.act.obj a ≅ T.act.obj a :=
  haveI := hσ D
  haveI := (T.colinear.cocontinuousLinear_left a).additive
  haveI := (T.colinear.cocontinuousLinear_left a).linear
  haveI := (T.colinear.cocontinuousLinear_left a).preservesColimits
  (ObjectProperty.ι _).mapIso ((σ.postcompTransformations D).preimageIso
    (X := ⟨T.act.obj a, T.act_property a⟩) (Y := ⟨T.act.obj a, T.act_property a⟩)
    (T.loopHom a).toIso)

theorem loop_app (a : A) {r : ℕ}
    (e : DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r)
    (X : Fin r → A) :
    (T.loop hσ a).hom.app (σ.value.obj e X) = (T.insertion.loopIso e a X).hom :=
  haveI := hσ D
  haveI := (T.colinear.cocontinuousLinear_left a).additive
  haveI := (T.colinear.cocontinuousLinear_left a).linear
  haveI := (T.colinear.cocontinuousLinear_left a).preservesColimits
  congrArg (fun t => ((DiscCocone.Transformation.app t r).app ⟨e⟩).app X)
    ((σ.postcompTransformations D).map_preimage (X := ⟨T.act.obj a, T.act_property a⟩)
      (Y := ⟨T.act.obj a, T.act_property a⟩) (T.loopHom a).toIso.hom)

theorem loop_app_act (a c : A) {r : ℕ}
    (e : DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r)
    (X : Fin r → A) :
    (T.loop hσ a).hom.app ((T.act.obj c).obj (σ.value.obj e X)) =
      (T.act.obj a).map (T.insertion.comparisonAt e c X).hom ≫
        (T.insertion.loopIso (d.punctureInterval.join r e) a (Fin.cons c X)).hom ≫
        (T.act.obj a).map (T.insertion.comparisonAt e c X).inv := by
  rw [← T.loop_app hσ, ← NatTrans.naturality, ← Functor.map_comp_assoc, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

theorem loop_naturality {a b : A} (f : a ⟶ b) :
    T.act.map f ≫ (T.loop hσ b).hom = (T.loop hσ a).hom ≫ T.act.map f := by
  refine DiscCocone.natTrans_ext_values hσ (T.act_property a) (T.act_property b) fun r e X => ?_
  rw [NatTrans.comp_app, NatTrans.comp_app, T.loop_app, T.loop_app]
  exact conjugate_square (T.insertion.comparisonAt_act f X)
    (((σ.value (r + 1)).map (Path.Homotopic.Quotient.mk (d.punctureLoop e))).naturality _)

section Monoidal

attribute [local instance] endofunctorMonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

theorem δ_value {r : ℕ}
    (e : DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r)
    (a b : A) (X : Fin r → A) :
    letI := T.monoidal
    (δ T.act a b).app (σ.value.obj e X) = (T.insertion.assocIso e a b X).inv := by
  let := T.monoidal
  rw [← cancel_epi (T.insertion.assocIso e a b X).hom, Iso.hom_inv_id, ← T.μ_value e a b X]
  exact congr_app (Functor.Monoidal.μ_δ T.act a b) _

theorem loop_act (a c : A) (P : D.carrier) :
    letI := T.monoidal
    (T.loop hσ a).hom.app ((T.act.obj c).obj P) =
      (μ T.act c a).app P ≫ (T.act.map (β_ a c).inv).app P ≫ (δ T.act a c).app P ≫
        (T.act.obj c).map ((T.loop hσ a).hom.app P) ≫ (μ T.act a c).app P ≫
        (T.act.map (β_ c a).inv).app P ≫ (δ T.act c a).app P := by
  let := T.monoidal
  refine congr_app (DiscCocone.natTrans_ext_values hσ (T.act_comp_property c a)
    (T.act_comp_property c a) (η := Functor.whiskerLeft (T.act.obj c) (T.loop hσ a).hom)
    (θ := μ T.act c a ≫ T.act.map (β_ a c).inv ≫ δ T.act a c ≫
      Functor.whiskerRight (T.loop hσ a).hom (T.act.obj c) ≫ μ T.act a c ≫
      T.act.map (β_ c a).inv ≫ δ T.act c a) fun r e X => ?_) P
  show _ = (μ T.act c a).app _ ≫ (T.act.map (β_ a c).inv).app _ ≫ (δ T.act a c).app _ ≫
    (T.act.obj c).map ((T.loop hσ a).hom.app _) ≫ (μ T.act a c).app _ ≫
    (T.act.map (β_ c a).inv).app _ ≫ (δ T.act c a).app _
  rw [Functor.whiskerLeft_app, T.loop_app_act, T.loop_app, T.μ_value, T.μ_value, T.δ_value,
    T.δ_value, T.insertion.loop_join]
  simp only [Category.assoc, Iso.map_hom_inv_id_assoc, Iso.map_hom_inv_id, Category.comp_id]

theorem loop_tensor (a b : A) (P : D.carrier) :
    letI := T.monoidal
    (T.loop hσ (a ⊗ b)).hom.app P =
      (T.act.map ((β_ b a).inv ≫ (β_ a b).inv)).app P ≫ (δ T.act a b).app P ≫
        (T.loop hσ b).hom.app ((T.act.obj a).obj P) ≫
        (T.act.obj b).map ((T.loop hσ a).hom.app P) ≫ (μ T.act a b).app P := by
  let := T.monoidal
  refine congr_app (DiscCocone.natTrans_ext_values hσ (T.act_property (a ⊗ b))
    (T.act_property (a ⊗ b)) (η := (T.loop hσ (a ⊗ b)).hom)
    (θ := T.act.map ((β_ b a).inv ≫ (β_ a b).inv) ≫ δ T.act a b ≫
      Functor.whiskerLeft (T.act.obj a) (T.loop hσ b).hom ≫
      Functor.whiskerRight (T.loop hσ a).hom (T.act.obj b) ≫ μ T.act a b) fun r e X => ?_) P
  show _ = (T.act.map ((β_ b a).inv ≫ (β_ a b).inv)).app _ ≫ (δ T.act a b).app _ ≫
    (T.loop hσ b).hom.app ((T.act.obj a).obj _) ≫
    (T.act.obj b).map ((T.loop hσ a).hom.app _) ≫ (μ T.act a b).app _
  rw [T.loop_app, T.loop_app_act, T.loop_app, T.μ_value, T.δ_value, T.insertion.loop_tensor]
  simp only [Category.assoc]

/-- The action with the loops round the puncture. -/
def loopedAction :
    letI := T.monoidal
    LoopedAction T.act :=
  letI := T.monoidal
  { loop := T.loop hσ
    naturality := T.loop_naturality hσ
    loop_act := T.loop_act hσ
    loop_tensor := T.loop_tensor hσ }

/-- At the values the loops are those of the marked disc round the puncture. -/
theorem loopedAction_app {r : ℕ}
    (e : DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r)
    (a : A) (X : Fin r → A) :
    letI := T.monoidal
    ((T.loopedAction hσ).loop a).hom.app (σ.value.obj e X) = (T.insertion.loopIso e a X).hom :=
  T.loop_app hσ a e X

end Monoidal

end MarkedInterval.BoundaryAction

end Canon

end
