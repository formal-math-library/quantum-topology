/-
Identifications of module categories with components of an extension with central structure.
-/
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ExtensionModel
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ModelCentral
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.SwapAssociator

/-!
# Frames of module categories in an extension with central structure

A bimodule functor from a module category into an extension with central structure is a frame when
its right lineator is the left one followed by the passing of the acting object.  Comparisons
between frames only exist for products of module categories.

* `TensorCat.GradedExtension.componentLift`: a functor with image in a component, into it.
* `TensorCat.GradedExtension.CentralStructure.IsFrame`: frames.
* `TensorCat.GradedExtension.CentralStructure.isModuleComposite_of_comparison`: a composite
  compared with the tensor product of frames is a product of module categories.
* `TensorCat.ModuleGluingData.Model.isFrame_comp`: a model is made of frames.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w t

namespace GradedExtension

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]
  {E : GradedExtension C G}

section Lift

variable {Q : FinBimodCat k C C} (q : Q ⟶ E.toBimod) {g : G}
  (hq : ∀ u, E.grading.component g ((intoTotal q).obj u))

include hq in
/-- A functor with image in the component, as a functor to the component. -/
def componentLiftFunctor : Q.carrier ⥤ (E.component g).carrier :=
  ObjectProperty.lift (E.grading.component g) (intoTotal q) hq

/-- A bimodule functor with image in a component, into the component. -/
def componentLift : Q ⟶ E.component g where
  toFunctor := componentLiftFunctor q hq
  leftLinear := leftLinearOfLineator (componentLiftFunctor q hq)
    (fun c u => (E.grading.component g).isoMk (@asIso _ _ _ _ (leftLineator q c u) (inferInstanceAs (IsIso (δₗ q.toFunctor c u)))))
    (fun f u => ObjectProperty.hom_ext _ (δₗ_naturality_left q.toFunctor f u))
    (fun c _ _ f => ObjectProperty.hom_ext _ (δₗ_naturality_right q.toFunctor c f))
    (fun c c' u => ObjectProperty.hom_ext _ (δₗ_associativity q.toFunctor c c' u))
    (fun u => ObjectProperty.hom_ext _ (δₗ_unitality_hom q.toFunctor u))
  rightLinear := rightLinearOfLineator (componentLiftFunctor q hq)
    (fun u c => (E.grading.component g).isoMk (@asIso _ _ _ _ (rightLineator q u c) (inferInstanceAs (IsIso (δᵣ q.toFunctor u c)))))
    (fun u _ _ f => ObjectProperty.hom_ext _ (δᵣ_naturality_right q.toFunctor u f))
    (fun f c => ObjectProperty.hom_ext _ (δᵣ_naturality_left q.toFunctor f c))
    (fun u c c' => ObjectProperty.hom_ext _ (δᵣ_associativity q.toFunctor u c c'))
    (fun u => ObjectProperty.hom_ext _ (δᵣ_unitality_hom q.toFunctor u))
  isRightExactLinear := E.isRightExactLinear_of_comp_component_ι q.isRightExactLinear
  middle c u d := ObjectProperty.hom_ext _ (q.middle c u d)

theorem leftLineator_componentLift (c : C.carrier) (u : Q.carrier) :
    leftLineator (componentLift q hq ≫ E.componentIncl g) c u = leftLineator q c u :=
  Category.comp_id _

theorem rightLineator_componentLift (u : Q.carrier) (c : C.carrier) :
    rightLineator (componentLift q hq ≫ E.componentIncl g) u c = rightLineator q u c :=
  Category.comp_id _

theorem isEquivalence_componentLift [(intoTotal q).Full] [(intoTotal q).Faithful]
    (he : ∀ x, E.grading.component g x → (intoTotal q).essImage x) :
    (componentLift q hq).toFunctor.IsEquivalence := by
  let L := ObjectProperty.lift (E.grading.component g) (intoTotal q) hq
  have : (L ⋙ (E.grading.component g).ι).Full := ‹(intoTotal q).Full›
  have : (L ⋙ (E.grading.component g).ι).Faithful := ‹(intoTotal q).Faithful›
  have hf : (componentLift q hq).toFunctor.Full :=
    Functor.Full.of_comp_faithful L (E.grading.component g).ι
  have hf' : (componentLift q hq).toFunctor.Faithful :=
    Functor.Faithful.of_comp L (E.grading.component g).ι
  refine { full := hf, faithful := hf', essSurj := ⟨fun X => ?_⟩ }
  obtain ⟨u, ⟨i⟩⟩ := he X.obj X.property
  exact ⟨u, ⟨ObjectProperty.isoMk _ i⟩⟩

end Lift

/-- How comparisons turn the right lineator of a composite into the left one. -/
private theorem comp_eq_of_lineators {T : Type*} [Category T] [MonoidalCategory T]
    {X A B Ax Bx Q Qx Q₁ Q₂ : T} (K : Q ≅ A ⊗ B) {K₁ : Q₁ ⟶ Ax ⊗ B} {K₂ : Q₂ ⟶ A ⊗ Bx}
    {R : Q₁ ⟶ Q₂} {dR : Q₂ ⟶ Qx} {dL : Q₁ ⟶ Qx} {lq : Qx ⟶ X ⊗ Q} {rq : Qx ⟶ Q ⊗ X} [IsIso rq]
    {la : Ax ⟶ X ⊗ A} {ra : Ax ⟶ A ⊗ X} {lb : Bx ⟶ X ⊗ B} {rb : Bx ⟶ B ⊗ X}
    {mA : X ⊗ A ⟶ A ⊗ X} {mB : X ⊗ B ⟶ B ⊗ X} {mQ : X ⊗ Q ⟶ Q ⊗ X}
    (hq : rq = lq ≫ mQ) (ha : ra = la ≫ mA) (hb : rb = lb ≫ mB)
    (hn : X ◁ K.hom ≫ (α_ X A B).inv ≫ mA ▷ B ≫ (α_ A X B).hom ≫ A ◁ mB ≫ (α_ A B X).inv =
      mQ ≫ K.hom ▷ X)
    (right : dR ≫ rq ≫ K.hom ▷ X = K₂ ≫ A ◁ rb ≫ (α_ A B X).inv)
    (left : dL ≫ lq ≫ X ◁ K.hom = K₁ ≫ la ▷ B ≫ (α_ X A B).hom)
    (bal : R ≫ K₂ ≫ A ◁ lb = K₁ ≫ ra ▷ B ≫ (α_ A X B).hom) : R ≫ dR = dL := by
  rw [← cancel_mono (rq ≫ K.hom ▷ X), Category.assoc, right, hb, whiskerLeft_comp,
    Category.assoc, reassoc_of% bal, hq, Category.assoc, ← hn, reassoc_of% left, ha]
  simp

variable [BraidedCategory C.carrier]

namespace CentralStructure

variable (κ : E.CentralStructure) {M N P : SemisimpleModuleCat k C}

/-- The right lineator is the left one followed by the passing of the acting object. -/
def IsFrame (q : M.revBimod ⟶ E.toBimod) : Prop :=
  ∀ (m : M.revBimod.carrier) (b : C.carrier),
    rightLineator q m b = leftLineator q b m ≫ (κ.move b ((intoTotal q).obj m)).hom

theorem isFrame_comp (g : G) : κ.IsFrame (κ.comp g) := fun m b => by
  rw [κ.rightLineator_comp, κ.leftLineator_comp]
  exact (Category.id_comp _).symm

variable {κ}

/-- A composite compared with the tensor product of frames is a product of module categories. -/
theorem isModuleComposite_of_comparison
    {c : FinBimodCat.Composite M.revBimod N.revBimod P.revBimod} {a : M.revBimod ⟶ E.toBimod}
    {b : N.revBimod ⟶ E.toBimod} {q : P.revBimod ⟶ E.toBimod} (ha : κ.IsFrame a)
    (hb : κ.IsFrame b) (hq : κ.IsFrame q) [(intoTotal q).Faithful] (K : Comparison c a b q) :
    @SemisimpleModuleCat.IsModuleComposite k _ C (reverseBraiding C.carrier) _ _ _ c := by
  intro m x n
  refine (intoTotal q).map_injective ?_
  let R := (intoTotal q).mapIso (c.functor.balancing m x n)
  have key : R.hom ≫ (intoTotal q).map (δᵣ (c.functor.functor.obj m) n x) =
      (intoTotal q).map (δₗ (c.functor.functor.flip.obj n) x m) :=
    comp_eq_of_lineators (K.iso m n) (K₁ := (K.iso (m ⊙ᵣ x) n).hom)
      (K₂ := (K.iso m (x ⊙ₗ n)).hom) (lq := leftLineator q x _) (rq := rightLineator q _ x)
      (mA := (κ.move x ((intoTotal a).obj m)).hom) (mB := (κ.move x ((intoTotal b).obj n)).hom)
      (mQ := (κ.move x _).hom) (la := leftLineator a x m) (ra := rightLineator a m x)
      (lb := leftLineator b x n) (rb := rightLineator b n x)
      (hq _ x) (ha m x) (hb n x)
      (by erw [← κ.move_tensor]; exact κ.move_naturality_right x (K.iso m n).hom)
      (K.right m n x) (K.left x m n) (K.balancing m x n)
  exact ((Iso.eq_inv_comp R).2 key).trans ((intoTotal q).map_comp _ _).symm

end CentralStructure

end GradedExtension

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]
  [IsSemisimple C.carrier] {G : Type t} [Group G] {D : ModuleGluingData C G}

namespace ModuleGluingData.Model

/-- A model is made of frames. -/
theorem isFrame_comp (P : D.Model) (g : G) : P.central.IsFrame (P.comp g) := fun m b => by
  have h := P.rightLineator_exchangeIso g m b
  rw [← P.central_β_comp g m b] at h
  exact (Iso.eq_comp_inv _).2 h

end ModuleGluingData.Model

end TensorCat

end
