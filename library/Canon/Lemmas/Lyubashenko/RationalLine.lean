/-
Rational lines in a single degree as a ribbon category with all structural scalars `1`.
-/
import Canon.Lemmas.RibbonDiagram.LineWeight
import Canon.Lemmas.RibbonGraph.Deformation
import Canon.Lemmas.TensorCat.Shimizu.DualTranslation
import Canon.Lyubashenko.LinkNumber
import Canon.TensorCat.DualCoend

/-!
# Ribbon graphs coloured by lines

The rational lines graded by the group with one element form a ribbon category with the scalar
`1` for every braiding, twist, evaluation and coevaluation.  So the Reshetikhin–Turaev functor
gives the scalar `1` to every expression without coupons.

## Main results

* `Lyubashenko.RationalLine.v_eval`: expressions without coupons have the scalar `1`.
* `Lyubashenko.RationalLine.isDualCoend`: the coend is the unit object.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB CategoryTheory.SphericalStructureSanity

noncomputable section

namespace Lyubashenko.RationalLine

/-- The rational lines in a single degree. -/
abbrev Line : Type := Ln ℚ Unit

instance rigidCategory : RigidCategory Line where
  toRightRigidCategory := inferInstance
  leftDual X :=
    { leftDual := ⟨X.as⁻¹⟩
      exact :=
        { coevaluation' := ofEq (Subsingleton.elim _ _) 1
          evaluation' := ofEq (Subsingleton.elim _ _) 1
          coevaluation_evaluation' := hom_ext (by simp)
          evaluation_coevaluation' := hom_ext (by simp) } }

/-- Two objects have the same degree. -/
theorem as_eq (X Y : Line) : X.as = Y.as := Subsingleton.elim _ _

/-- An isomorphism with the scalar `1` between any two objects. -/
def oneIso (X Y : Line) : X ≅ Y := isoOfEq (as_eq X Y) 1

/-- Every object is projective. -/
theorem projective (X : Line) : Projective X where
  factors {E Y} f e _ := by
    by_cases h : v e = 0
    · refine ⟨0, ?_⟩
      have h0 : e = 0 := hom_ext (by rw [h, v_zero])
      have h1 : 𝟙 Y = 0 := by
        rw [← cancel_epi e, Category.comp_id, Limits.comp_zero, h0]
      rw [Limits.zero_comp, ← Category.comp_id f, h1, Limits.comp_zero]
    · exact ⟨ofEq (as_eq X E) (v f / v e), hom_ext (by simp [h])⟩

/-- The linear forms that read the scalar. -/
def scalarForm : ∀ P : (isProjective Line).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℚ] ℚ := fun _ =>
  { toFun := v
    map_add' := v_add
    map_smul' := v_smul }

/-- The trace of an endomorphism is its scalar. -/
theorem scalarForm_apply {X : Line} (hX : isProjective Line X) (f : X ⟶ X) :
    scalarForm ⟨X, hX⟩ f = v f := rfl

/-- The legs with the scalar `1`. -/
def legs (X : Line) : X ⊗ (ᘁX : Line) ⟶ 𝟙_ Line := ofEq (as_eq _ _) 1

/-- The chosen evaluation of the left dual has the scalar `1`. -/
@[simp]
theorem v_evaluation (X : Line) : v (ε_ (ᘁX : Line) X) = 1 := rfl

/-- The chosen coevaluation of the left dual has the scalar `1`. -/
@[simp]
theorem v_coevaluation (X : Line) : v (η_ (ᘁX : Line) X) = 1 := rfl

/-- A left mate keeps the scalar. -/
@[simp]
theorem v_leftMate {X Y : Line} (f : X ⟶ Y) : v (ᘁf) = v f := by
  simp [leftAdjointMate]

/-- The unit object with the scalar-one legs is the coend. -/
theorem isDualCoend : TensorCat.IsDualCoend (𝟭 Line) (𝟙_ Line) legs := by
  refine ⟨fun A B f => hom_ext (by simp [legs]), fun Z g hg => ?_⟩
  have key : ∀ L, v (g L) = v (g (𝟙_ Line)) := fun L => by
    have e := congrArg v (hg (oneIso L (𝟙_ Line)).hom)
    simpa [oneIso] using e.symm
  refine ⟨ofEq (as_eq _ _) (v (g (𝟙_ Line))), fun L => hom_ext (by simp [legs, key L]),
    fun h hh => hom_ext ?_⟩
  have e := congrArg v (hh (𝟙_ Line))
  simpa [legs] using e

/-- A structural morphism has the scalar `1`. -/
theorem v_projectMap {X Y : FreeMonoidalCategory (Line × Bool)} (s : X ⟶ Y) :
    v ((FreeMonoidalCategory.project RibbonDiagramB.signedObj).map s) = 1 := by
  induction s using Quotient.ind with
  | _ p =>
    show v (FreeMonoidalCategory.projectMapAux RibbonDiagramB.signedObj p) = 1
    induction p <;> simp [*]

/-- At the identity twist an expression without coupons has the scalar `1`. -/
theorem v_eval {X Y : FreeMonoidalCategory (Line × Bool)} (E : RibbonDiagramB Line X Y)
    (hE : E.figure.couponColours = ∅) : v (RibbonDiagramB.eval (Iso.refl (𝟭 Line)) E) = 1 := by
  induction E with
  | id X => rfl
  | comp f g ihf ihg =>
    simp only [RibbonDiagramB.figure, Figure.couponColours_sup, Figure.couponColours_map,
      union_empty_iff] at hE
    simp [RibbonDiagramB.eval, ihf hE.1, ihg hE.2]
  | tensor f g ihf ihg =>
    simp only [RibbonDiagramB.figure, Figure.couponColours_sup, Figure.couponColours_map,
      union_empty_iff] at hE
    show v (RibbonDiagramB.eval _ f ⊗ₘ RibbonDiagramB.eval _ g) = 1
    erw [v_tensorHom, ihf hE.1, ihg hE.2, one_mul]
  | struct s => exact v_projectMap s
  | crossing X Y => rfl
  | crossingInv X Y => simp [RibbonDiagramB.eval, v]; rfl
  | twist X => rfl
  | twistInv X => rfl
  | cup V => exact v_coev V
  | cap V => exact v_ev V
  | coupon X Y f =>
    exfalso
    rw [RibbonDiagramB.figure, Figure.couponColours_sup] at hE
    simp [Figure.couponColours] at hE
    exact (Set.insert_nonempty _ _).ne_empty hE

/-- The powers of the integral of scalar `c` have the scalar `c ^ n`. -/
theorem v_powPoint (Λ : 𝟙_ Line ⟶ 𝟙_ Line) : ∀ n, v (powPoint Λ n) = v Λ ^ n
  | 0 => by
    rw [pow_zero]
    exact v_id _
  | n + 1 => by
    simp [powPoint, v_powPoint Λ n]
    ring

/-- The inverse of the comparison of the two duals has the scalar `1`. -/
@[simp]
theorem v_leftDualOfRightDualIso_inv (X : Line) :
    v (TensorCat.leftDualOfRightDualIso X).inv = 1 := by
  simp [TensorCat.leftDualOfRightDualIso, leftDualIso]

end Lyubashenko.RationalLine
