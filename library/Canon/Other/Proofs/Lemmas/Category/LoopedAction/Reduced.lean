import Canon.Other.Proofs.Category.PresentableLinearCategory
import Canon.Other.Proofs.Lemmas.Category.Coend.Existence
import Canon.Other.Proofs.Lemmas.Category.LoopedAction.Contraction
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Limits.FullSubcategory

/-!
# The reduced objects of a looped action

With a small family meeting all objects with right duals, the quotient of an object by the
differences of the contractions and the evaluations is its reflection into the reduced objects,
which are closed under colimits. So on a presentable category they form a presentable one.

## Main definitions

* `Canon.LoopedAction.reducedQuotient`: the largest reduced quotient.
* `Canon.LoopedAction.reflectionAdjunction`: it is left adjoint to the inclusion.
* `Canon.LoopedAction.reducedCategory`: the presentable category of reduced objects.
-/

open CategoryTheory Limits MonoidalCategory ExactPairing

noncomputable section

namespace Canon

universe w v u vE uE

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]

attribute [local instance] endofunctorMonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace LoopedAction

section

variable {E : Type uE} [Category.{vE} E]

/-- A pair acting and being evaluated. -/
def pairEval (act : A ⥤ E ⥤ E) [act.Monoidal] (P : E) (V : A) [HasRightDual V] :
    (act.obj ((Vᘁ : A) ⊗ V)).obj P ⟶ P :=
  (act.map (ε_ V (Vᘁ : A))).app P ≫ (η act).app P

variable {act : A ⥤ E ⥤ E} [act.Monoidal] (L : LoopedAction act)

omit [BraidedCategory A] in
@[reassoc]
theorem pairEval_natural {P Q : E} (f : P ⟶ Q) (V : A) [HasRightDual V] :
    (act.obj ((Vᘁ : A) ⊗ V)).map f ≫ pairEval act Q V = pairEval act P V ≫ f := by
  simp only [pairEval, Category.assoc, NatTrans.naturality_assoc]
  exact congrArg (_ ≫ ·) ((η act).naturality f)

omit [BraidedCategory A] in
theorem pairEval_of_iso (P : E) {V W : A} [HasRightDual V] [HasRightDual W] (e : V ≅ W) :
    pairEval act P V =
      (act.map (e.invᘁ ▷ V ≫ (Wᘁ : A) ◁ e.hom)).app P ≫ pairEval act P W := by
  simp only [pairEval, ← map_comp_app_assoc]
  rw [Category.assoc, ← rightAdjointMate_comp_evaluation, ← comp_whiskerRight_assoc,
    ← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id, id_whiskerRight,
    Category.id_comp]

theorem contraction_of_iso (P : E) {V W : A} [HasRightDual V] [HasRightDual W] (e : V ≅ W) :
    L.contraction P V =
      (act.map (e.invᘁ ▷ V ≫ (Wᘁ : A) ◁ e.hom)).app P ≫ L.contraction P W := by
  rw [map_comp_app, Category.assoc, L.contraction_dinatural, ← map_comp_app_assoc,
    ← comp_whiskerRight, ← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id,
    id_whiskerRight]
  simp

end

variable {E : Type uE} [Category.{v} E] [Abelian E] [HasColimitsOfSize.{v, v} E]
  {act : A ⥤ E ⥤ E} [act.Monoidal] (L : LoopedAction act) (S : RightDualFamily A)

/-- The differences of the contractions and the evaluations at `P`. -/
def reducingMap (P : E) :
    ∐ (fun i => (act.obj ((S.obj i)ᘁ ⊗ S.obj i)).obj P) ⟶ P :=
  Sigma.desc fun i => L.contraction P (S.obj i) - pairEval act P (S.obj i)

/-- The largest reduced quotient of an object. -/
def reducedQuotient (P : E) : E :=
  cokernel (L.reducingMap S P)

/-- The projection to the reduced quotient. -/
def toReducedQuotient (P : E) : P ⟶ L.reducedQuotient S P :=
  cokernel.π _

instance (P : E) : Epi (L.toReducedQuotient S P) :=
  inferInstanceAs (Epi (cokernel.π _))

theorem contraction_toReducedQuotient (P : E) (V : A) [HasRightDual V] :
    L.contraction P V ≫ L.toReducedQuotient S P = pairEval act P V ≫ L.toReducedQuotient S P := by
  obtain ⟨i, ⟨e⟩⟩ := S.exists_iso V
  rw [L.contraction_of_iso P e, pairEval_of_iso P e, Category.assoc, Category.assoc]
  congr 1
  have h := Sigma.ι (fun i => (act.obj ((S.obj i)ᘁ ⊗ S.obj i)).obj P) i ≫=
    cokernel.condition (L.reducingMap S P)
  simp only [reducingMap, Sigma.ι_desc_assoc, Preadditive.sub_comp] at h
  erw [comp_zero] at h
  exact sub_eq_zero.1 h

variable [∀ a : A, PreservesColimitsOfSize.{v, v} (act.obj a)]

theorem isReduced_reducedQuotient (P : E) : L.IsReduced (L.reducedQuotient S P) := fun V _ => by
  have := preservesSmallestColimits_of_preservesColimits (act.obj ((Vᘁ : A) ⊗ V))
  rw [← cancel_epi ((act.obj ((Vᘁ : A) ⊗ V)).map (L.toReducedQuotient S P)),
    L.contraction_natural, L.contraction_toReducedQuotient]
  exact (pairEval_natural (L.toReducedQuotient S P) V).symm

omit [∀ a : A, PreservesColimitsOfSize.{v, v} (act.obj a)] in
theorem reducingMap_comp {P Q : E} (f : P ⟶ Q) (hQ : L.IsReduced Q) :
    L.reducingMap S P ≫ f = 0 :=
  Sigma.hom_ext _ _ fun i => by
    rw [reducingMap, Sigma.ι_desc_assoc, comp_zero, Preadditive.sub_comp, ← pairEval_natural,
      ← L.contraction_natural, hQ, pairEval, sub_self]

/-- Maps out of the reduced quotient are the maps into a reduced object. -/
def reducedQuotientEquiv (P : E) {Q : E} (hQ : L.IsReduced Q) :
    (L.reducedQuotient S P ⟶ Q) ≃ (P ⟶ Q) where
  toFun g := L.toReducedQuotient S P ≫ g
  invFun f := cokernel.desc _ f (L.reducingMap_comp S f hQ)
  left_inv _ := (cancel_epi (L.toReducedQuotient S P)).1 (cokernel.π_desc _ _ _)
  right_inv _ := cokernel.π_desc _ _ _

/-- The reflection into reduced objects. -/
def reflection : E ⥤ ObjectProperty.FullSubcategory L.IsReduced :=
  Adjunction.leftAdjointOfEquiv (G := ObjectProperty.ι L.IsReduced)
    (F_obj := fun P => ⟨L.reducedQuotient S P, L.isReduced_reducedQuotient S P⟩)
    (fun P Q => InducedCategory.homEquiv.trans (L.reducedQuotientEquiv S P Q.property))
    (fun _ _ _ _ _ => (Category.assoc _ _ _).symm)

/-- The reflection is left adjoint to the inclusion. -/
def reflectionAdjunction : L.reflection S ⊣ ObjectProperty.ι L.IsReduced :=
  Adjunction.adjunctionOfEquivLeft _ _

theorem reflectionAdjunction_unit_app (P : E) :
    (L.reflectionAdjunction S).unit.app P = L.toReducedQuotient S P :=
  Category.comp_id _

omit [Abelian E] [HasColimitsOfSize.{v, v} E] in
/-- Reduced objects are closed under colimits. -/
theorem isClosedUnderColimitsOfShape_isReduced (J : Type v) [SmallCategory J] :
    ObjectProperty.IsClosedUnderColimitsOfShape (L.IsReduced : ObjectProperty E) J where
  colimitsOfShape_le := by
    rintro X ⟨p⟩ V hV
    refine (isColimitOfPreserves (act.obj ((Vᘁ : A) ⊗ V)) p.isColimit).hom_ext fun j => ?_
    change (act.obj ((Vᘁ : A) ⊗ V)).map (p.ι.app j) ≫ L.contraction X V =
      (act.obj ((Vᘁ : A) ⊗ V)).map (p.ι.app j) ≫ pairEval act X V
    rw [L.contraction_natural, pairEval_natural, p.prop_diag_obj j V]
    rfl

variable [IsLocallyPresentable.{v} E]

include S in
/-- The reduced objects form a locally presentable category. -/
theorem isLocallyPresentable_isReduced :
    IsLocallyPresentable.{v} (ObjectProperty.FullSubcategory L.IsReduced) := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{v} E
  have := L.isClosedUnderColimitsOfShape_isReduced
  have : (ObjectProperty.ι L.IsReduced).IsCardinalAccessible κ := ⟨fun J _ _ => inferInstance⟩
  exact ⟨⟨κ, inferInstance, (L.reflectionAdjunction S).isCardinalLocallyPresentable κ⟩⟩

/-- The presentable category of reduced objects. -/
def reducedCategory (k : Type w) [CommRing k] [Linear k E] :
    PresentableLinearCategory.{w, v, uE} k :=
  letI := L.isLocallyPresentable_isReduced S
  { carrier := ObjectProperty.FullSubcategory L.IsReduced }

end LoopedAction

end Canon

end
