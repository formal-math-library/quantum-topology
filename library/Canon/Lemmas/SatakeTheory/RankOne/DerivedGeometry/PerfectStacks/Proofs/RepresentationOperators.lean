import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Proofs.Dualisable
import Canon.Lemmas.InfinityCat.Operators.UnderlyingFunctor
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.RepresentationTriangles
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# Representations in a monoidal homotopy category

A symmetric monoidal functor out of the tuples of complexes of representations gives a functor
from representations to the monoidal homotopy category of its target.  Some representation goes to
the unit, and finite-dimensional ones go to objects with duals.

See more: BFN, proof of Proposition 3.21.

## Main definitions and results

* `DerivedGeometry.PerfectStacks.representationOperatorMap`: the map of categories of operators;
* `DerivedGeometry.PerfectStacks.representationColours`: the functor;
* `DerivedGeometry.PerfectStacks.exists_iso_unit_representationColours`: the unit;
* `DerivedGeometry.PerfectStacks.exists_exactPairing_representationColours`: the duals.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.Operators
  MonoidalCategory DerivedGeometry.ComoduleTuple DerivedGeometry.ComoduleComplex
  DerivedGeometry.Koszul

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

open _root_.DerivedGeometry

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {D : SymmetricMonoidalInfinityCategory.{u + 1}} {l : nerve (ComoduleTuple k H) ⟶ D.total}
  (hl : IsSymMonFunctor (ComoduleTuple.proj k H) D.proj l)

/-- The map of categories of operators of a symmetric monoidal functor out of tuples of complexes
of representations. -/
def representationOperatorMap : OperatorMap (toFinPtd k H) (homotopyIndex D.proj) :=
  haveI : Quasicategory D.total := quasicategory_total D
  let π : nerve (ComoduleTuple k H) ⟶ nerve FinPtd.{u + 1} := ComoduleTuple.proj k H
  have hπ : ∀ (n : SimplexCategoryᵒᵖ) (F : (nerve (ComoduleTuple k H)).obj n),
      (π.app n F : ComposableArrows FinPtd.{u + 1} n.unop.len) = F ⋙ toFinPtd k H := fun _ _ => rfl
  let Ψ : ComoduleTuple k H ⥤ ((truncation 2).obj D.total).HomotopyCategory :=
    nerveToHo ⋙ Truncated.mapHomotopyCategory ((truncation 2).map l)
  { functor := Ψ
    over_eq := (Functor.assoc _ _ _).trans ((congrArg (nerveToHo ⋙ ·)
      ((mapHomotopyCategory_comp_indexFunctor (projNerve D) l).trans
        (congrArg (fun g => indexFunctor (D := FinPtd.{u + 1}) g) hl.1))).trans
      (nerveToHo_comp_indexFunctor hπ))
    preservesUniversal := fun f hf => isUniversalArrow_of_isStronglyCocartesian
      (isStronglyCocartesian_map_nerveToHo (p := projNerve D) hπ l hl.1 hl.2 _ f
        (hf.isStronglyCocartesian (IsHomLift.map _ f))) }

/-- A representation as an object of the monoidal homotopy category. -/
def representationColours : Comod.{u, u, u} k H ⥤ Colours (isOperatorCategory_homotopyIndex D) :=
  representationPoint k H ⋙
    (show Point k H ⥤ Colours (isOperatorCategory_homotopyIndex D) from
      colourFunctor (isOperatorCategory_toFinPtd k H) _ (representationOperatorMap hl))

/-- A tensor product of no complexes lives in degree zero. -/
theorem isZero_toCochain_tensor_of_isEmpty {p : ℕ} [IsEmpty (Fin p)]
    (M : Fin p → ComoduleComplex k H) (S : Finset (Fin p)) {i : ℤ} (hi : i ≠ 0) :
    IsZero ((ComoduleComplex.tensor M S).toCochain.X i) := by
  have hdeg : ∀ x ∈ (ComoduleComplex.tensor M S).deg (-i), x = 0 := fun x hx => by
    refine Finsupp.ext fun a => eq_zero_of_mem_groundDeg k ?_ (hx a)
    have ha : (tensorModel M S).degree a = 0 :=
      Finset.sum_eq_zero fun b _ => (IsEmpty.false (α := Fin p) b.1).elim
    rw [ha, sub_zero, neg_ne_zero]
    exact hi
  refine (IsZero.iff_id_eq_zero _).2 (Comod.hom_ext (LinearMap.ext fun x => ?_))
  exact Subtype.ext (hdeg x.1 x.2)

/-- The underlying space of a tensor product of no complexes is the field. -/
theorem nonempty_iso_toCochain_tensor_of_isEmpty {p : ℕ} [IsEmpty (Fin p)]
    (M : Fin p → ComoduleComplex k H) (S : Finset (Fin p)) :
    Nonempty ((Comod.forget k H).obj ((ComoduleComplex.tensor M S).toCochain.X 0) ≅
      ModuleCat.of k k) := by
  let : Unique (TensorIndex M S) := Pi.uniqueOfIsEmpty _
  let F : (ComoduleComplex.tensor M S).deg (-0) →ₗ[k] k :=
    (Finsupp.LinearEquiv.finsuppUnique k k (TensorIndex M S)).toLinearMap ∘ₗ Submodule.subtype _
  have hF : Function.Bijective F := by
    refine ⟨(Finsupp.LinearEquiv.finsuppUnique k k (TensorIndex M S)).injective.comp
      Subtype.val_injective, fun c =>
      ⟨⟨(Finsupp.LinearEquiv.finsuppUnique k k (TensorIndex M S)).symm c, fun a => ?_⟩,
        (Finsupp.LinearEquiv.finsuppUnique k k (TensorIndex M S)).apply_symm_apply c⟩⟩
    have ha : (tensorModel M S).degree a = 0 :=
      Finset.sum_eq_zero fun b _ => (IsEmpty.false (α := Fin p) b.1).elim
    rw [ha, neg_zero, sub_zero]
    simp [groundDeg]
  exact ⟨(LinearEquiv.ofBijective F hF).toModuleIso⟩

/-- **Some representation with underlying space the field goes to the unit.** -/
theorem exists_iso_unit_representationColours :
    ∃ V₁ : Comod.{u, u, u} k H, Nonempty ((Comod.forget k H).obj V₁ ≅ ModuleCat.of k k) ∧
      Nonempty ((representationColours hl).obj V₁ ≅
        𝟙_ (Colours (isOperatorCategory_homotopyIndex D))) := by
  let hP := isOperatorCategory_toFinPtd k H
  let a := emptyObj hP
  let f := noPoint ((toFinPtd k H).obj a)
  let X : Point k H := ⟨liftObj a f, rfl⟩
  obtain ⟨M, hM⟩ := exists_eq_point X
  have : IsEmpty (Fin a.index.card) := by
    have h : a.index.card = 0 :=
      congrArg (fun m : FinPtd.{u + 1} => m.card) (obj_emptyObj hP)
    rw [h]
    infer_instance
  have hz : ∀ i ≠ (0 : ℤ), IsZero (((toCochainFunctor k H).obj X).X i) := fun i hi =>
    isZero_toCochain_tensor_of_isEmpty a.obj (Koszul.fibre f (pos X)) hi
  have : ((toCochainFunctor k H).obj X).IsStrictlyGE 0 :=
    (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi => hz i (by omega)
  have : ((toCochainFunctor k H).obj X).IsStrictlyLE 0 :=
    (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi => hz i (by omega)
  obtain ⟨V₁, ⟨e⟩⟩ := ((toCochainFunctor k H).obj X).exists_iso_single 0
  let e₁ : (representationPoint k H).obj V₁ ≅ X :=
    (toCochainFunctor k H).preimageIso
      ((toCochainFunctor k H).asEquivalence.counitIso.app _ ≪≫ e.symm)
  let e₂ : X ≅ liftColour hP a f := descIso (g := liftOp hP a f)
    (x := X) (isUniversalArrow_of_isStronglyCocartesian (isStronglyCocartesian_liftHom f))
    (isUniversalArrow_liftOp hP a f) (by rw [selection_liftOp]; exact Category.comp_id _)
  let F := colourFunctor hP (isOperatorCategory_homotopyIndex D) (representationOperatorMap hl)
  have e₃ : X ≅ unitColour hP := e₂
  obtain ⟨e₄⟩ := nonempty_iso_toCochain_tensor_of_isEmpty a.obj (Koszul.fibre f (pos X))
  let e₅ : ((HomologicalComplex.single (Comod.{u, u, u} k H) (ComplexShape.up ℤ) 0).obj V₁).X 0 ≅
      ((toCochainFunctor k H).obj X).X 0 :=
    ⟨e.inv.f 0, e.hom.f 0, by rw [← HomologicalComplex.comp_f, Iso.inv_hom_id]; rfl,
      by rw [← HomologicalComplex.comp_f, Iso.hom_inv_id]; rfl⟩
  exact ⟨V₁, ⟨(Comod.forget k H).mapIso ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
      V₁).symm ≪≫ e₅) ≪≫ e₄⟩,
    ⟨F.mapIso (e₁ ≪≫ e₃) ≪≫ (unitComparison hP _ (representationOperatorMap hl)).symm⟩⟩

/-- **Finite-dimensional representations go to objects with duals.** -/
theorem exists_exactPairing_representationColours (W : Comod.{u, u, u} k H)
    [Module.Finite k W.carrier] :
    ∃ L, Nonempty (ExactPairing ((representationColours hl).obj W) L) := by
  let K := (HomologicalComplex.single (Comod.{u, u, u} k H) (ComplexShape.up ℤ) 0).obj W
  have hzero : ∀ i, i < 0 ∨ 0 < i → IsZero (K.X i) := fun i hi =>
    HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)
  have hfin : ∀ i, Module.Finite k ((Comod.forget k H).obj (K.X i)) := fun i => by
    by_cases hi : i = 0
    · subst hi
      have : Module.Finite k ((Comod.forget k H).obj W) := ‹Module.Finite k W.carrier›
      exact Module.Finite.equiv (((Comod.forget k H).mapIso
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 W).symm).toLinearEquiv)
    · have := ModuleCat.subsingleton_of_isZero ((Comod.forget k H).map_isZero
        (hzero i (by omega)))
      infer_instance
  obtain ⟨d, e, c, _, hd, ⟨iK⟩⟩ := exists_matrixData_iso K hzero hfin
  let i₀ : (representationPoint k H).obj W ≅ point (ofMatrixData hd) :=
    (toCochainFunctor k H).preimageIso
      ((toCochainFunctor k H).asEquivalence.counitIso.app K ≪≫ iK.symm)
  have hpair := isDualPair_of_comoduleTuple D.isSymmetricMonoidal hl hd.isDualPair
  let x : ∀ M : ComoduleComplex k H, (underlying D.proj : SSet.{u + 1}) _⦋0⦌ := fun M =>
    (InfinityCat.underlyingMap l hl.1).app _ (ComoduleTuple.objectVertex M)
  have hx : ∀ M, (x M).1 = l.app (op ⦋0⦌) (nerveEquiv.symm (ComoduleTuple.single M)) := fun M =>
    congrArg (fun φ : (underlying (ComoduleTuple.proj k H) : SSet.{u + 1}) ⟶ D.total =>
      φ.app (op ⦋0⦌) (ComoduleTuple.objectVertex M)) (InfinityCat.underlyingMap_ι l hl.1)
  obtain ⟨L, ⟨p⟩⟩ := (isDualisable_iff_exactPairing (C := D) (x := x (ofMatrixData hd))).1
    ⟨x (ofMatrixData hd.dual), by rw [hx, hx]; exact hpair⟩
  let F : Point k H ⥤ Colours (isOperatorCategory_homotopyIndex D) :=
    colourFunctor (isOperatorCategory_toFinPtd k H) _ (representationOperatorMap hl)
  have he : F.obj (point (ofMatrixData hd)) = (underlyingToColours D).obj
      (Truncated.HomotopyCategory.mk (x (ofMatrixData hd))) :=
    Subtype.ext (congrArg Truncated.HomotopyCategory.mk (hx (ofMatrixData hd)).symm)
  exact ⟨L, ⟨exactPairingCongrLeft (F.mapIso i₀ ≪≫ eqToIso he)⟩⟩

end SatakeTheory.RankOne.DerivedGeometry.PerfectStacks
