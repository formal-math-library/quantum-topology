import Canon.Other.Proofs.FactorizationHomology.MarkedPoint
import Canon.Other.Proofs.Lemmas.Category.LoopedAction.MarkedPointStructure
import Canon.Other.Proofs.Lemmas.FactorizationHomology.BoundaryAction
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.MarkedPointShift
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Shift.Action

/-!
# Cocones at a marked point as balanced bifunctors

When the cocone off the point is universal, a cocone on the surface with the marked point is, at
each object at the point, a functor out of its values. Fusing discs into the point balances these
functors, and the loop round the point balances the loops.

## Main definitions

* `Canon.MarkedPointCocone.liftBifunctor`: the bifunctor of a cocone.
* `Canon.MarkedPointCocone.liftShift`: its balancing.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction hiding curriedAction actionLeft actionRight

noncomputable section

namespace Canon

universe w v u u' uD uS uE uE'

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {S : Type uS} [TopologicalSpace S] [T2Space S] {o : SurfaceOrientation S}
  {d : DiscEmbeddings o 1}

attribute [local instance] endofunctorMonoidalCategory
attribute [local instance] MarkedInterval.BoundaryAction.monoidal

instance evaluation_linear {C : Type uE} [Category C] {C' : Type uE'} [Category C'] [Preadditive C']
    [Linear k C'] (X : C) : ((evaluation C C').obj X).Linear k where
  map_smul _ _ := rfl

variable {D E : PresentableLinearCategory.{w, v, uD} k}
  {σ : DiscCocone k A D (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl)}

variable {M : Type u'} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction A M]
  [BraidedModuleCategory A M] (τ : MarkedPointCocone k A E M d)

namespace MarkedPointCocone

instance : HasColimitsOfSize.{v, v} E.carrier := by
  obtain ⟨κ, _, _⟩ := E.isLocallyPresentable.exists_cardinal
  exact IsCardinalLocallyPresentable.toHasColimitsOfSize κ

/-- A cocone at each object at the point, naturally in it. -/
def evalFunctor :
    M ⥤ DiscCoconeCat k A E (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl)
    where
  obj m := ⟨τ.toDiscCocone.postcomp ((evaluation M E.carrier).obj m)⟩
  map f :=
    { app := fun r ↦ Functor.whiskerLeft (τ.toDiscCocone.value r)
        ((Functor.whiskeringRight _ _ _).map ((evaluation M E.carrier).map f))
      relabel_comm := fun π ↦ by
        ext e X; exact ((evaluation M E.carrier).map f).naturality _
      fuse_comm := fun r ↦ by ext e X; exact ((evaluation M E.carrier).map f).naturality _
      unit_comm := fun r ↦ by ext e X; exact ((evaluation M E.carrier).map f).naturality _ }
  map_id m := DiscCocone.Transformation.ext (funext fun r ↦ by
    ext e X
    exact (((τ.toDiscCocone.value r).obj e).obj X).map_id m)
  map_comp f g := DiscCocone.Transformation.ext (funext fun r ↦ by
    ext e X
    exact (((τ.toDiscCocone.value r).obj e).obj X).map_comp f g)

variable (hσ : σ.IsUniversal)

/-- The functors out of the values given by the cocones at the objects at the point. -/
def liftObjects : M ⥤ ObjectProperty.FullSubcategory (fun F : D.carrier ⥤ E.carrier ↦
    ∃ _ : F.Additive, F.Linear k ∧ PreservesColimitsOfSize.{v, v} F) :=
  haveI := hσ E
  τ.evalFunctor ⋙ (σ.postcompTransformations E).inv

/-- At each object at the point they give the cocone back. -/
def liftObjectsIso : τ.liftObjects hσ ⋙ σ.postcompTransformations E ≅ τ.evalFunctor :=
  haveI := hσ E
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft τ.evalFunctor (σ.postcompTransformations E).asEquivalence.counitIso ≪≫
    τ.evalFunctor.rightUnitor

/-- The bifunctor of a cocone at a marked point. -/
def liftBifunctor : D.carrier ⥤ M ⥤ E.carrier :=
  (τ.liftObjects hσ ⋙ ObjectProperty.ι _).flip

variable {r : ℕ}
  (e : DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r)

/-- At values the bifunctor is the cocone. -/
def liftValueIso (X : Fin r → A) (m : M) :
    ((τ.liftBifunctor hσ).obj (σ.value.obj e X)).obj m ≅
      (τ.toDiscCocone.value.obj e X).obj m :=
  (((DiscCoconeCat.homOfIso ((τ.liftObjectsIso hσ).app m)).iso r).app ⟨e⟩).app X

@[reassoc]
theorem liftValueIso_natural (X : Fin r → A) {m m' : M} (f : m ⟶ m') :
    ((τ.liftBifunctor hσ).obj (σ.value.obj e X)).map f ≫ (τ.liftValueIso hσ e X m').hom =
      (τ.liftValueIso hσ e X m).hom ≫ (τ.toDiscCocone.value.obj e X).map f :=
  congr_app (congr_app (congrArg (fun t ↦ DiscCocone.Transformation.app t r)
    ((τ.liftObjectsIso hσ).hom.naturality f)) ⟨e⟩) X

@[reassoc]
theorem liftValueIso_value {X Y : Fin r → A} (f : X ⟶ Y) (m : M) :
    ((τ.liftBifunctor hσ).map (((σ.value r).obj ⟨e⟩).map f)).app m ≫
        (τ.liftValueIso hσ e Y m).hom =
      (τ.liftValueIso hσ e X m).hom ≫ (((τ.toDiscCocone.value r).obj ⟨e⟩).map f).app m :=
  ((((τ.liftObjectsIso hσ).hom.app m).app r).app ⟨e⟩).naturality f

variable (B : d.punctureInterval.BoundaryAction σ)

theorem act_lift (a : A) (m : M) :
    ∃ _ : (B.act.obj a ⋙ ((τ.liftObjects hσ).obj m).1).Additive,
      (B.act.obj a ⋙ ((τ.liftObjects hσ).obj m).1).Linear k ∧
        PreservesColimitsOfSize.{v, v} (B.act.obj a ⋙ ((τ.liftObjects hσ).obj m).1) := by
  obtain ⟨_, _, _⟩ := ((τ.liftObjects hσ).obj m).2
  obtain ⟨_, _, _⟩ := B.colinear.cocontinuousLinear_left a
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- Fusing a disc into the point, on the cocones at the objects at the point. -/
def liftShiftCoconeIso (a : A) (m : M) :
    (σ.postcompTransformations E).obj ((τ.liftObjects hσ).obj (a ⊙ₗ m)) ≅
      (σ.postcompTransformations E).obj
        ⟨B.act.obj a ⋙ ((τ.liftObjects hσ).obj m).1, τ.act_lift hσ B a m⟩ :=
  haveI : ((precompAction A E.carrier M).obj a ⋙ (evaluation M E.carrier).obj m).Additive :=
    ⟨fun {_ _ _ _} ↦ rfl⟩
  haveI : ((precompAction A E.carrier M).obj a ⋙ (evaluation M E.carrier).obj m).Linear k :=
    ⟨fun _ _ ↦ rfl⟩
  haveI : PreservesColimitsOfSize.{v, v}
      ((precompAction A E.carrier M).obj a ⋙ (evaluation M E.carrier).obj m) :=
    inferInstanceAs (PreservesColimitsOfSize.{v, v} ((evaluation M E.carrier).obj (a ⊙ₗ m)))
  haveI := (τ.act_lift hσ B a m).1
  haveI := (τ.act_lift hσ B a m).2.1
  haveI := (τ.act_lift hσ B a m).2.2
  haveI := ((τ.liftObjects hσ).obj m).2.1
  haveI := ((τ.liftObjects hσ).obj m).2.2.1
  haveI := ((τ.liftObjects hσ).obj m).2.2.2
  (τ.liftObjectsIso hσ).app (a ⊙ₗ m) ≪≫
    τ.insertion.toShiftIso ((evaluation M E.carrier).obj m) a ≪≫
    (MarkedInterval.shiftCoconeFunctor d.punctureInterval a).mapIso
      ((τ.liftObjectsIso hσ).app m).symm ≪≫
    (B.insertion.toShiftIso ((τ.liftObjects hσ).obj m).1 a).symm

/-- Acting at the point is acting by discs. -/
def liftShift (P : D.carrier) (a : A) (m : M) :
    ((τ.liftBifunctor hσ).obj P).obj (a ⊙ₗ m) ≅
      ((τ.liftBifunctor hσ).obj ((B.act.obj a).obj P)).obj m :=
  haveI := hσ E
  ((ObjectProperty.ι _).mapIso
    ((σ.postcompTransformations E).preimageIso (τ.liftShiftCoconeIso hσ B a m))).app P

private theorem cancel_tail {C : Type uE} [Category C] {U V W X Y : C} (p : U ⟶ V) (q : V ⟶ W)
    (i : X ≅ W) (j : Y ≅ X) :
    (p ≫ q ≫ i.inv ≫ j.inv) ≫ j.hom ≫ i.hom = p ≫ q := by
  simp

/-- Fusing a disc into the point, on the values. -/
@[reassoc]
theorem liftShift_value (a : A) (X : Fin r → A) (m : M) :
    (τ.liftShift hσ B (σ.value.obj e X) a m).hom ≫
        ((τ.liftBifunctor hσ).map (B.insertion.comparisonAt e a X).hom).app m ≫
          (τ.liftValueIso hσ (d.punctureInterval.join r e) (Fin.cons a X) m).hom =
      (τ.liftValueIso hσ e X (a ⊙ₗ m)).hom ≫ (τ.insertion.comparisonAt e a X).hom.app m := by
  have := hσ E
  have h : (τ.liftShift hσ B (σ.value.obj e X) a m).hom =
      (τ.liftValueIso hσ e X (a ⊙ₗ m)).hom ≫ (τ.insertion.comparisonAt e a X).hom.app m ≫
        (τ.liftValueIso hσ (d.punctureInterval.join r e) (Fin.cons a X) m).inv ≫
          ((τ.liftBifunctor hσ).map (B.insertion.comparisonAt e a X).inv).app m :=
    congr_app (congr_app (congrArg (fun t ↦ DiscCocone.Transformation.app t r)
      ((σ.postcompTransformations E).map_preimage (τ.liftShiftCoconeIso hσ B a m).hom)) ⟨e⟩) X
  rw [h]
  exact cancel_tail _ _ _ (((τ.liftBifunctor hσ).mapIso (B.insertion.comparisonAt e a X)).app m)

end MarkedPointCocone

end Canon

end
