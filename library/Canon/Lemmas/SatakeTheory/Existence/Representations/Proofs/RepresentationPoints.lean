import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.RepresentationTriangles
import Canon.Lemmas.SatakeTheory.Existence.Representations.TupleAlgebra

/-!
# Representations in degree zero, in two forms

A finite-dimensional representation is a complex in degree zero as a tuple with one member and as
a cochain complex.  The two forms agree naturally.

## Main definitions

* `SatakeTheory.degreeZeroPoint`: the tuples with one member.
* `SatakeTheory.degreeZeroCochainIso`, `SatakeTheory.degreeZeroPointIso`: the comparison.
-/

universe u

open CategoryTheory Limits LanglandsStatement DerivedGeometry DerivedGeometry.ComoduleTuple
  DerivedGeometry.PerfectStacks DerivedGeometry.ComoduleComplex

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

variable (k H) in
/-- Finite-dimensional representations among all representations. -/
def toComod : FDComod.{u, u} k H ⥤ Comod.{u, u, u} k H where
  obj V := V.toComod
  map f := ⟨f.1, f.2⟩

variable (k H) in
/-- Representations in degree zero as tuples with one member. -/
def degreeZeroPoint : FDComod.{u, u} k H ⥤ Point k H :=
  Functor.Fiber.inducedFunctor (F := StepTuple.ofRepFunctor ⋙ StepTuple.toTuple)
    (Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq rfl)

/-- Vectors as elements of the part of degree zero. -/
def toPieceZero (V : FDComod.{u, u} k H) : V.carrier ≃ₗ[k] (degreeZero V).deg (-0) :=
  (LinearEquiv.ofTop _ (by simp [zeroGrading])).symm

/-- The term of degree zero of a representation in degree zero. -/
def pieceZero (V : FDComod.{u, u} k H) : (degreeZero V).toCochain.X 0 ≅ V.toComod :=
  (Comod.isoOfLinearEquiv (M := V.toComod) (N := (degreeZero V).piece (-0)) (toPieceZero V)
    (LinearMap.ext fun v => (degreeZero V).injective_rTensor_subtype _
      (((degreeZero V).rTensor_subtype_piece_coact _ (toPieceZero V v)).trans (by
        rw [LinearMap.comp_apply, ← LinearMap.rTensor_comp_apply,
          show ((degreeZero V).deg (-0)).subtype ∘ₗ (toPieceZero V).toLinearMap = LinearMap.id
            from rfl, LinearMap.rTensor_id]
        rfl)))).symm

/-- The other terms vanish. -/
theorem isZero_toCochain_X (V : FDComod.{u, u} k H) {i : ℤ} (hi : i ≠ 0) :
    IsZero ((degreeZero V).toCochain.X i) :=
  (IsZero.iff_id_eq_zero _).2 (Comod.hom_ext (LinearMap.ext fun x =>
    Subtype.ext (eq_zero_of_mem_zeroGrading (neg_ne_zero.2 hi) x.2)))

/-- A representation in degree zero as a complex with one term. -/
def toSingle (V : FDComod.{u, u} k H) : (degreeZero V).toCochain ⟶
    (HomologicalComplex.single (Comod.{u, u, u} k H) (ComplexShape.up ℤ) 0).obj V.toComod :=
  HomologicalComplex.mkHomToSingle (pieceZero V).hom fun i hi =>
    (isZero_toCochain_X V (by rintro rfl; exact absurd hi (by simp))).eq_of_src _ _

instance isIso_toSingle (V : FDComod.{u, u} k H) : IsIso (toSingle V) := by
  have : ∀ i, IsIso ((toSingle V).f i) := fun i => by
    by_cases hi : i = 0
    · subst hi
      rw [toSingle, HomologicalComplex.mkHomToSingle_f]
      infer_instance
    · exact (isZero_toCochain_X V hi).isIso (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi) _
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The term of degree zero is natural. -/
theorem cochainMap_pieceZero {V W : FDComod.{u, u} k H} (f : V ⟶ W) :
    (cochainMap ((degreeZeroPoint k H).map f)).f 0 ≫ (pieceZero W).hom =
      (pieceZero V).hom ≫ (toComod k H).map f := by
  refine Comod.hom_ext (LinearMap.ext fun x => ?_)
  exact congrArg (fun v => f.1 v) rfl

/-- The comparison of the two forms of complexes is natural. -/
theorem cochainMap_toSingle {V W : FDComod.{u, u} k H} (f : V ⟶ W) :
    (toCochainFunctor k H).map ((degreeZeroPoint k H).map f) ≫ toSingle W = toSingle V ≫
      (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map ((toComod k H).map f) := by
  refine HomologicalComplex.to_single_hom_ext ?_
  let j : ∀ V : FDComod.{u, u} k H, _ ≅ V.toComod := fun V =>
    HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 V.toComod
  have hf : ∀ V : FDComod.{u, u} k H, (toSingle V).f 0 = (pieceZero V).hom ≫ (j V).inv := fun V =>
    HomologicalComplex.mkHomToSingle_f _ _
  refine ((congrArg ((cochainMap ((degreeZeroPoint k H).map f)).f 0 ≫ ·) (hf W)).trans
    (Category.assoc _ _ _).symm).trans ((congrArg (· ≫ (j W).inv) (cochainMap_pieceZero f)).trans
      (Eq.trans ?_ (congrArg₂ (· ≫ ·) (hf V).symm (HomologicalComplex.single_map_f_self
        (ComplexShape.up ℤ) 0 ((toComod k H).map f)).symm)))
  exact (Category.assoc _ _ _).trans ((congrArg ((pieceZero V).hom ≫ ·)
    (Iso.inv_hom_id_assoc _ _).symm).trans (Category.assoc _ _ _).symm)

/-- The comparison of the two forms of complexes. -/
def degreeZeroCochainIso : degreeZeroPoint k H ⋙ toCochainFunctor k H ≅
    toComod k H ⋙ HomologicalComplex.single _ (ComplexShape.up ℤ) 0 :=
  NatIso.ofComponents (fun V => @asIso _ _ _ _ (toSingle V) (isIso_toSingle V)) cochainMap_toSingle

/-- **The two forms agree.** -/
def degreeZeroPointIso : toComod k H ⋙ representationPoint k H ≅ degreeZeroPoint k H :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight degreeZeroCochainIso.symm _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
      (toCochainFunctor k H).asEquivalence.unitIso.symm ≪≫ Functor.rightUnitor _

end SatakeTheory
