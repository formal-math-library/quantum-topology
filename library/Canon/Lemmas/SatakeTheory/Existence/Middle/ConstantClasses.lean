import Canon.Lemmas.SatakeTheory.Existence.Middle.ConstantPower
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Space

/-!
# Spaces of bundles along maps of operations that keep the output

Along a map of operations that is a bijection on the labels of the outputs and keeps their kind, and
an isomorphism of algebras, a tuple keeps its classes of linked labels.  So the spaces of tuples
with a bundle for each class are constant along homotopies over such maps.

## Main definitions and results

* `SatakeTheory.KeepsOutput f`: the maps of operations.
* `SatakeTheory.bijective_labelClassMap`: a tuple keeps its classes.
* `SatakeTheory.isConstantAlong_spectralSpace`: the spaces are constant.
-/

universe v u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement ClassicalLanglands CartesianMonoidalCategory SSet

noncomputable section

namespace SatakeTheory

/-- A degenerate arrow is an isomorphism. -/
theorem isIso_hom_σ {C : Type*} [Category C] (R : (nerve C) _⦋0⦌) :
    IsIso ((nerve C).σ 0 R : ComposableArrows C 1).hom :=
  (congrArg IsIso ((R : ComposableArrows C 0).map_id 0)).mpr inferInstance

/-- A map of operations *keeps the output* when it is a bijection on the labels of the outputs, and
these are of the same kind. -/
def KeepsOutput {ρ σ : FactorisationOperation.{u}} (f : ρ ⟶ σ) : Prop :=
  Function.Bijective (FactorisationOperation.labelMap f) ∧
    ((FactorisationOperation.colour ρ).isHecke = true →
      (FactorisationOperation.colour σ).isHecke = true)

/-- Discrete right fibrations of elements are constant along homotopies over whose paths the
elements correspond. -/
theorem isConstantAlong_nerveMap_proj {D : Type (max u v)} [Category.{v} D]
    (F : Dᵒᵖ ⥤ Type (max u v)) {K : SSet.{max u v}} {t : K ⊗ Δ[1] ⟶ nerve D}
    (ht : ∀ y : K _⦋0⦌, Function.Bijective
      (F.map ((homotopyEdge t y).edge : ComposableArrows D 1).hom.op)) :
    IsConstantAlong (nerveMap (PresheafElements.proj F)) t := by
  refine isConstantAlong_of_isDiscreteRightFibration
    (isDiscreteRightFibration_nerveMap_proj.{v, u} F) fun y z hz => ?_
  have key : ∀ (c : ComposableArrows D 1), Function.Bijective (F.map c.hom.op) →
      (nerve D).δ 1 c = (nerveMap (PresheafElements.proj F)).app _ z →
      ∃! e : (nerve (PresheafElements F)) _⦋1⦌,
        (nerveMap (PresheafElements.proj F)).app _ e = c ∧
          (nerve (PresheafElements F)).δ 1 e = z := by
    intro c hc h
    obtain ⟨⟨d, a⟩, rfl⟩ := ComposableArrows.mk₀_surjective z
    obtain rfl : c.obj 0 = d := congrArg (fun s : ComposableArrows D 0 => s.obj 0) h
    obtain ⟨x, hx⟩ := hc.2 a
    refine ⟨PresheafElements.liftLast F c x, ⟨rfl, ?_⟩, ?_⟩
    · exact ComposableArrows.ext₀ (congrArg (PresheafElements.mk (c.obj 0)) hx)
    · rintro e ⟨rfl, he⟩
      refine PresheafElements.chain_ext F _ _ rfl
        (Eq.trans ?_ (PresheafElements.liftLast_obj_last F _ x).symm)
      have h₀ : (⟨(e.obj 0).base, a⟩ : PresheafElements F) = e.obj 0 :=
        (congrArg (fun s : ComposableArrows (PresheafElements F) 0 => s.obj 0) he).symm
      have h₁ : a = (e.obj 0).elt := eq_of_heq (PresheafElements.mk.inj h₀).2
      refine congrArg (PresheafElements.mk (e.obj 1).base) (hc.1 ?_)
      exact (e.map (homOfLE (Fin.zero_le 1))).2.trans (h₁.symm.trans hx.symm)
  exact key _ (ht y) ((homotopyEdge t y).src_eq.trans hz.symm)

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- Labels of a restricted tuple meet when they meet in the tuple, along an isomorphism of
algebras. -/
theorem LabelsMeet.of_map {e e' : (operationTupleFunctor X).Elements} (f : e ⟶ e') [IsIso f.1.2]
    {i j : TupleLabel X e'} (h : LabelsMeet X e (tupleLabelMap f i) (tupleLabelMap f j)) :
    LabelsMeet X e' i j := fun h' => h (by
  have key : ∀ l, e.2.down.1 (tupleLabelMap f l) =
      (algSpec (CommRingCat.of k)).map (inv f.1.2).op ≫ e'.2.down.1 l := fun l => by
    rw [point_tupleLabelMap f l, ← Category.assoc, ← Functor.map_comp, ← op_comp,
      IsIso.hom_inv_id, op_id, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [key i, key j]
  simpa using h'.restrict ((algSpec (CommRingCat.of k)).map (inv f.1.2).op).left)

/-- **A tuple keeps its classes** along a map of operations that keeps the output and an
isomorphism of algebras. -/
theorem bijective_labelClassMap {e e' : (operationTupleFunctor X).Elements} (f : e ⟶ e')
    (hf : KeepsOutput f.1.1) [IsIso f.1.2] : Function.Bijective (LabelClass.map f) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hc⟩ ⟨c', hc'⟩ h
    refine Subtype.ext ?_
    induction c using Quotient.inductionOn with | h i =>
    induction c' using Quotient.inductionOn with | h j =>
    have h' : labelSetoid X e (tupleLabelMap f i) (tupleLabelMap f j) :=
      Quotient.exact (congrArg Subtype.val h)
    have key : ∀ {a b : TupleLabel X e}, Relation.EqvGen (LabelsMeet X e) a b →
        ∀ i j, tupleLabelMap f i = a → tupleLabelMap f j = b → labelSetoid X e' i j := by
      intro a b hab
      induction hab with
      | rel a b h =>
        rintro i j rfl rfl
        exact .rel _ _ (h.of_map f)
      | refl a =>
        intro i j hi hj
        obtain rfl := hf.1.1 (hi.trans hj.symm)
        exact .refl _
      | symm a b _ ih => exact fun i j hi hj => .symm _ _ (ih j i hj hi)
      | trans a b c _ _ ih ih' =>
        intro i j hi hj
        obtain ⟨l, hl⟩ := hf.1.2 b
        exact .trans _ _ _ (ih i l hi hl) (ih' l j hl hj)
    exact Quotient.sound (key h' i j rfl rfl)
  · rintro ⟨c, hc⟩
    induction c using Quotient.inductionOn with | h j =>
    obtain ⟨i, rfl⟩ := hf.1.2 j
    exact ⟨⟨Quotient.mk _ i, hf.2 hc⟩, rfl⟩

variable {K : SSet.{u + 1}} {t : K ⊗ Δ[1] ⟶ (operationTuples X).left} {b : K ⟶ animatedAlgebras k}

section Family

variable (ht : ∀ y : K _⦋0⦌, KeepsOutput ((homotopyEdge (t ≫ (operationTuples X).hom ≫ fst _ _)
    y).edge : ComposableArrows FactorisationOperation.{u + 1} 1).hom)
  (hb : t ≫ operationTuples.toAlgebras X = fst _ _ ≫ b)

include ht hb

/-- The classes of labels are constant along homotopies over families of maps of operations that
keep the output. -/
theorem isConstantAlong_classesOver : IsConstantAlong (classesOver X).hom t := by
  refine IsConstantAlong.of_isPullback (IsPullback.of_hasPullback _ _).flip
    (isConstantAlong_nerveMap_proj.{u, u + 1} (labelClasses X) fun y => ?_)
  let z := (homotopyEdge t y).edge
  let c : ComposableArrows (operationTupleFunctor X).Elements 1 := (tupleNerve X).app _ z
  let P : ComposableArrows (OperationWithAlgebra k) 1 → Prop := fun d =>
    KeepsOutput d.hom.1 ∧ IsIso d.hom.2
  have h₂ : ((operationTuples X).hom.app _ z).2 = (animatedAlgebras k).σ 0 (b.app _ y) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hb (op ⦋1⦌)) _).trans
      (NatTrans.naturality_apply b (SimplexCategory.σ 0).op y)
  have hP : P ((reducedChains (k := k)).app _ ((operationTuples X).hom.app _ z)) := by
    refine ⟨ht y, ?_⟩
    have e := NatTrans.naturality_apply (animatedAlgebras.reducedPiZero k) (SimplexCategory.σ 0).op
      (b.app _ y)
    exact (congrArg (fun d : ComposableArrows (CommAlgCat.{u} k) 1 => IsIso d.hom)
      ((congrArg ((animatedAlgebras.reducedPiZero k).app _) h₂).trans e)).mpr (isIso_hom_σ _)
  have hc : KeepsOutput c.hom.1.1 ∧ IsIso c.hom.1.2 :=
    (congrArg P (ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := reducedChains (k := k))
        (g := nerveMap (CategoryOfElements.π (operationTupleFunctor X)))) _) z)).mp hP
  have := hc.2
  have hbij := bijective_labelClassMap c.hom hc.1
  refine ⟨fun v v' h => ?_, fun v => ?_⟩
  · exact ULift.ext _ _ (hbij.1 (congrArg ULift.down h))
  · obtain ⟨v', hv'⟩ := hbij.2 v.down
    exact ⟨⟨v'⟩, ULift.ext _ _ hv'⟩

/-- **The spaces of tuples with a bundle for each class of labels are constant** along homotopies
over families of maps of operations that keep the output. -/
theorem isConstantAlong_spectralSpace_of_forall (W : Prestack k) :
    IsConstantAlong (spectralSpace X W).hom t :=
  variablePower.isConstantAlong (isConstantAlong_classesOver ht hb) hb

end Family

/-- Homotopies over one map of operations that keeps the output are over families of such maps. -/
theorem keepsOutput_homotopyEdge {ρ σ : FactorisationOperation.{u + 1}} {f : ρ ⟶ σ}
    (hf : KeepsOutput f) {h : K ⊗ Δ[1] ⟶ nerve FactorisationOperation.{u + 1}}
    (hh : h = snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge) (y : K _⦋0⦌) :
    KeepsOutput ((homotopyEdge h y).edge : ComposableArrows FactorisationOperation 1).hom := by
  have h₀ : (SSet.yonedaEquiv.symm (nerve.edgeMk f).edge : (Δ[1] : SSet.{u + 1}) ⟶ _).app _
      (SSet.yonedaEquiv (𝟙 Δ[1])) = (nerve.edgeMk f).edge := by
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  have h₁ : (homotopyEdge h y).edge = ComposableArrows.mk₁ f :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hh (op ⦋1⦌)) _).trans h₀
  rw [h₁]
  exact hf

/-- The spaces are constant along homotopies over one map of operations that keeps the output. -/
theorem isConstantAlong_spectralSpace {ρ σ : FactorisationOperation.{u + 1}} {f : ρ ⟶ σ}
    (hf : KeepsOutput f) (ht : t ≫ (operationTuples X).hom ≫ fst _ _ =
      snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge)
    (hb : t ≫ operationTuples.toAlgebras X = fst _ _ ≫ b) (W : Prestack k) :
    IsConstantAlong (spectralSpace X W).hom t :=
  isConstantAlong_spectralSpace_of_forall (keepsOutput_homotopyEdge hf ht) hb W

end SatakeTheory

end
