import Canon.Lemmas.RibbonDiagram.LineWeight
import Canon.Lemmas.RibbonGraph.Deformation
import Canon.Lemmas.TensorCat.Shimizu.DualTranslation
import Canon.Lyubashenko.LinkNumber
import Canon.Lyubashenko.RenormalizedInvariant

/-!
# Rational lines with labels

The category of rational lines with a label in `ℤ/2` that morphisms do not see: the morphisms
between any two objects are the rational numbers, and all structure morphisms are `1`. It is
equivalent to the category with one line, but has two objects.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB

noncomputable section

namespace Lyubashenko.LabelledLine

/-- A rational line with a label. -/
structure Line : Type where
  /-- The label. -/
  label : Bool

/-- A morphism is a rational number. -/
structure Hom (X Y : Line) : Type where
  /-- The number. -/
  scalar : ℚ

instance : Category.{0} Line where
  Hom := Hom
  id _ := ⟨1⟩
  comp f g := ⟨f.scalar * g.scalar⟩
  id_comp f := congrArg Hom.mk (one_mul f.scalar)
  comp_id f := congrArg Hom.mk (mul_one f.scalar)
  assoc f g h := congrArg Hom.mk (mul_assoc f.scalar g.scalar h.scalar)

/-- The scalar of a morphism. -/
def v {X Y : Line} (f : X ⟶ Y) : ℚ := Hom.scalar f

/-- The morphism with a given scalar. -/
def ofScalar {X Y : Line} (a : ℚ) : X ⟶ Y := Hom.mk a

theorem hom_ext {X Y : Line} {f g : X ⟶ Y} (h : v f = v g) : f = g := congrArg Hom.mk h

@[simp] theorem v_ofScalar {X Y : Line} (a : ℚ) : v (ofScalar a : X ⟶ Y) = a := rfl
@[simp] theorem v_id (X : Line) : v (𝟙 X) = 1 := rfl
@[simp] theorem v_comp {X Y Z : Line} (f : X ⟶ Y) (g : Y ⟶ Z) : v (f ≫ g) = v f * v g := rfl

/-- The isomorphism with the scalar `1`. -/
def oneIso (X Y : Line) : X ≅ Y where
  hom := ofScalar 1
  inv := ofScalar 1
  hom_inv_id := hom_ext (by simp)
  inv_hom_id := hom_ext (by simp)

@[simp] theorem v_oneIso_hom (X Y : Line) : v (oneIso X Y).hom = 1 := rfl
@[simp] theorem v_oneIso_inv (X Y : Line) : v (oneIso X Y).inv = 1 := rfl

instance : MonoidalCategoryStruct Line where
  tensorObj X Y := ⟨xor X.label Y.label⟩
  whiskerLeft _ _ _ f := ofScalar (v f)
  whiskerRight f _ := ofScalar (v f)
  tensorHom f g := ofScalar (v f * v g)
  tensorUnit := ⟨false⟩
  associator _ _ _ := oneIso _ _
  leftUnitor _ := oneIso _ _
  rightUnitor _ := oneIso _ _

@[simp] theorem v_whiskerLeft (X : Line) {Y Z : Line} (f : Y ⟶ Z) : v (X ◁ f) = v f := rfl
@[simp] theorem v_whiskerRight {Y Z : Line} (f : Y ⟶ Z) (X : Line) : v (f ▷ X) = v f := rfl
@[simp] theorem v_tensorHom {X Y X' Y' : Line} (f : X ⟶ Y) (g : X' ⟶ Y') :
    v (f ⊗ₘ g) = v f * v g := rfl
@[simp] theorem v_associator_hom (X Y Z : Line) : v (α_ X Y Z).hom = 1 := rfl
@[simp] theorem v_associator_inv (X Y Z : Line) : v (α_ X Y Z).inv = 1 := rfl
@[simp] theorem v_leftUnitor_hom (X : Line) : v (λ_ X).hom = 1 := rfl
@[simp] theorem v_leftUnitor_inv (X : Line) : v (λ_ X).inv = 1 := rfl
@[simp] theorem v_rightUnitor_hom (X : Line) : v (ρ_ X).hom = 1 := rfl
@[simp] theorem v_rightUnitor_inv (X : Line) : v (ρ_ X).inv = 1 := rfl

instance : MonoidalCategory Line where
  tensorHom_def _ _ := hom_ext (by simp)
  id_tensorHom_id _ _ := hom_ext (by simp)
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext (by simp; ring)
  whiskerLeft_id _ _ := hom_ext (by simp)
  id_whiskerRight _ _ := hom_ext (by simp)
  associator_naturality _ _ _ := hom_ext (by simp; ring)
  leftUnitor_naturality _ := hom_ext (by simp)
  rightUnitor_naturality _ := hom_ext (by simp)
  pentagon _ _ _ _ := hom_ext (by simp)
  triangle _ _ := hom_ext (by simp)

instance : BraidedCategory Line where
  braiding _ _ := oneIso _ _
  braiding_naturality_left _ _ := hom_ext (by simp)
  braiding_naturality_right _ _ _ _ := hom_ext (by simp)
  hexagon_forward _ _ _ := hom_ext (by simp)
  hexagon_reverse _ _ _ := hom_ext (by simp)

@[simp] theorem v_braiding_hom (X Y : Line) : v (β_ X Y).hom = 1 := rfl
@[simp] theorem v_braiding_inv (X Y : Line) : v (β_ X Y).inv = 1 := rfl

/-- Any two objects are dual to each other. -/
@[reducible]
def pairing (X Y : Line) : ExactPairing X Y where
  coevaluation' := ofScalar 1
  evaluation' := ofScalar 1
  coevaluation_evaluation' := hom_ext (by simp)
  evaluation_coevaluation' := hom_ext (by simp)

instance : RigidCategory Line where
  rightDual X := { rightDual := X, exact := pairing _ _ }
  leftDual X := { leftDual := X, exact := pairing _ _ }

/-- The morphisms between two objects. -/
def homEquiv (X Y : Line) : (X ⟶ Y) ≃ ℚ := ⟨v, ofScalar, fun _ => rfl, fun _ => rfl⟩

instance : Preadditive Line where
  homGroup X Y := (homEquiv X Y).addCommGroup
  add_comp _ _ _ f f' g := hom_ext (add_mul (v f) (v f') (v g))
  comp_add _ _ _ f g g' := hom_ext (mul_add (v f) (v g) (v g'))

instance : Linear ℚ Line where
  homModule X Y := (homEquiv X Y).module ℚ
  smul_comp _ _ _ r f g := hom_ext (mul_assoc r (v f) (v g))
  comp_smul _ _ _ f r g := hom_ext (mul_left_comm (v f) r (v g))

instance : Nontrivial Line := ⟨⟨false⟩, ⟨true⟩, fun h => Bool.false_ne_true (congrArg Line.label h)⟩

@[simp] theorem v_zero {X Y : Line} : v (0 : X ⟶ Y) = 0 := rfl
@[simp] theorem v_smul {X Y : Line} (a : ℚ) (f : X ⟶ Y) : v (a • f) = a * v f := rfl
theorem v_add {X Y : Line} (f g : X ⟶ Y) : v (f + g) = v f + v g := rfl
@[simp] theorem v_rightEvaluation (X : Line) : v (ε_ X (Xᘁ : Line)) = 1 := rfl
@[simp] theorem v_rightCoevaluation (X : Line) : v (η_ X (Xᘁ : Line)) = 1 := rfl
@[simp] theorem v_leftEvaluation (X : Line) : v (ε_ (ᘁX : Line) X) = 1 := rfl
@[simp] theorem v_leftCoevaluation (X : Line) : v (η_ (ᘁX : Line) X) = 1 := rfl
@[simp] theorem v_rightMate {X Y : Line} (f : X ⟶ Y) : v (fᘁ) = v f := by
  simp [rightAdjointMate]
@[simp] theorem v_leftMate {X Y : Line} (f : X ⟶ Y) : v (ᘁf) = v f := by
  simp [leftAdjointMate]

/-- Every object is projective. -/
theorem projective (X : Line) : Projective X where
  factors {E Y} f e _ := by
    by_cases h : v e = 0
    · refine ⟨0, ?_⟩
      have h0 : e = 0 := hom_ext (by rw [h, v_zero])
      have h1 : 𝟙 Y = 0 := by
        rw [← cancel_epi e, Category.comp_id, Limits.comp_zero, h0]
      rw [Limits.zero_comp, ← Category.comp_id f, h1, Limits.comp_zero]
    · exact ⟨ofScalar (v f / v e), hom_ext (by simp [h])⟩

/-- The linear forms that read the scalar. -/
def scalarForm : ∀ P : (isProjective Line).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℚ] ℚ := fun _ =>
  { toFun := v
    map_add' := v_add
    map_smul' := v_smul }

/-- The trace of an endomorphism is its scalar. -/
theorem scalarForm_apply {X : Line} (hX : isProjective Line X) (f : X ⟶ X) :
    scalarForm ⟨X, hX⟩ f = v f := rfl

/-- The legs with the scalar `1`. -/
def legs (X : Line) : X ⊗ (ᘁX : Line) ⟶ 𝟙_ Line := ofScalar 1

@[simp] theorem v_legs (X : Line) : v (legs X) = 1 := rfl

/-- The unit object with these legs is the coend. -/
theorem isDualCoend : TensorCat.IsDualCoend (𝟭 Line) (𝟙_ Line) legs := by
  refine ⟨fun A B f => hom_ext (by simp), fun Z g hg => ?_⟩
  have key : ∀ L, v (g L) = v (g (𝟙_ Line)) := fun L => by
    have e := congrArg v (hg (oneIso L (𝟙_ Line)).hom)
    simpa using e.symm
  refine ⟨ofScalar (v (g (𝟙_ Line))), fun L => hom_ext (by simp [key L]),
    fun h hh => hom_ext ?_⟩
  have e := congrArg v (hh (𝟙_ Line))
  simpa using e

/-- The identity is a twist. -/
theorem isRibbon : TensorCat.IsRibbon (Iso.refl (𝟭 Line)) :=
  ⟨fun X Y => hom_ext (by simp), fun X => hom_ext (by simp)⟩

/-- Reading the scalar is a modified trace on the projectives. -/
theorem isRightTrace :
    ModifiedTrace.IsRightTrace (Iso.refl (𝟭 Line)) (isProjective Line) scalarForm := by
  refine ⟨isRibbon, ⟨⟨fun _ _ => projective _⟩, fun _ _ _ => ⟨projective _, projective _⟩⟩,
    fun V W f g => ?_, fun V W h f => ?_⟩
  · show v (f ≫ g) = v (g ≫ f)
    simp [mul_comm]
  · show v f = v (ModifiedTrace.rightPartialTrace _ W f)
    simp [ModifiedTrace.rightPartialTrace, ModifiedTrace.twistedEvaluation]

/-- The morphism of scalar `1` multiplies the coend. -/
theorem isDualCoendMul :
    TensorCat.IsDualCoendMul (𝟭 Line) isDualCoend (λ_ (𝟙_ Line)).hom :=
  fun L M => ⟨hom_ext (by
    simp [TensorCat.dualCoendBraidLM, leftDualTensorIso, leftDualIso, leftAdjointMate]
    change (1 : ℚ) = v (_ ≫ _)
    simp [monoidalComp]), hom_ext (by
    simp [TensorCat.dualCoendBraidML, leftDualTensorIso, leftDualIso, leftAdjointMate]
    change (1 : ℚ) = v (_ ≫ _)
    simp [monoidalComp])⟩

/-- The identity of the unit is the counit of the coend. -/
theorem isCoendCounit :
    TensorCat.IsCoendCounit (𝟭 Line) (𝟙_ Line) legs (𝟙 _) :=
  ⟨isDualCoend, fun X => hom_ext (by simp)⟩

/-- Every morphism to the coend is a two-sided integral. -/
theorem exists_integral (Λ : 𝟙_ Line ⟶ 𝟙_ Line) :
    ∃ (m : 𝟙_ Line ⊗ 𝟙_ Line ⟶ 𝟙_ Line) (ε : 𝟙_ Line ⟶ 𝟙_ Line),
      TensorCat.IsDualCoendMul (𝟭 Line) isDualCoend m ∧
        TensorCat.IsCoendCounit (𝟭 Line) (𝟙_ Line) legs ε ∧
          TensorCat.IsTwoSidedIntegral m ε Λ :=
  ⟨_, _, isDualCoendMul, isCoendCounit, hom_ext (by simp), hom_ext (by simp)⟩

/-- The scalar `2` is a nonzero integral. -/
theorem isNonzeroIntegral_two : IsNonzeroIntegral isDualCoend (ofScalar 2 : 𝟙_ Line ⟶ 𝟙_ Line) :=
  ⟨fun h => two_ne_zero (α := ℚ) (congrArg v h), exists_integral _⟩

/-- Its constants are `D = 2` and `δ = 1`. -/
theorem isRenormalizationPair_two :
    IsRenormalizationPair ℚ (Iso.refl (𝟭 Line)) legs (ofScalar 2 : 𝟙_ Line ⟶ 𝟙_ Line) 2 1 :=
  ⟨2, 2, ⟨_, Iso.refl _, isCoendCounit, fun X => hom_ext (by simp), hom_ext (by simp),
    hom_ext (by simp), two_ne_zero, two_ne_zero⟩, by norm_num, by norm_num⟩

/-- A structural morphism has the scalar `1`. -/
theorem v_projectMap {X Y : FreeMonoidalCategory (Line × Bool)} (s : X ⟶ Y) :
    v ((FreeMonoidalCategory.project RibbonDiagramB.signedObj).map s) = 1 := by
  induction s using Quotient.ind with
  | _ p =>
    induction p with
    | comp f g hf hg => exact (congrArg₂ (· * ·) hf hg).trans (one_mul 1)
    | tensor f g hf hg => exact (congrArg₂ (· * ·) hf hg).trans (one_mul 1)
    | whiskerLeft X f hf => exact hf
    | whiskerRight f X hf => exact hf
    | _ => rfl

/-- At the identity twist an expression without coupons has the scalar `1`. -/
theorem v_eval {X Y : FreeMonoidalCategory (Line × Bool)} (E : RibbonDiagramB Line X Y)
    (hE : E.figure.2 = ∅) : v (RibbonDiagramB.eval (Iso.refl (𝟭 Line)) E) = 1 := by
  induction E with
  | comp f g hf hg =>
    rw [RibbonDiagramB.figure] at hE
    obtain ⟨h1, h2⟩ := union_empty_iff.1 hE
    exact (congrArg₂ (· * ·) (hf (image_eq_empty.1 h1)) (hg (image_eq_empty.1 h2))).trans
      (one_mul 1)
  | tensor f g hf hg =>
    rw [RibbonDiagramB.figure] at hE
    obtain ⟨h1, h2⟩ := union_empty_iff.1 hE
    exact (congrArg₂ (· * ·) (hf (image_eq_empty.1 h1)) (hg (image_eq_empty.1 h2))).trans
      (one_mul 1)
  | struct s => exact v_projectMap s
  | coupon X Y f =>
    rw [RibbonDiagramB.figure] at hE
    exact absurd (union_empty_iff.1 hE).2 (singleton_ne_empty _)
  | _ => rfl

/-- The powers of a morphism to the coend. -/
theorem v_powPoint (Λ : 𝟙_ Line ⟶ 𝟙_ Line) : ∀ n, v (powPoint Λ n) = v Λ ^ n
  | 0 => (pow_zero _).symm
  | n + 1 => (one_mul (v Λ * v (powPoint Λ n))).trans (by rw [v_powPoint Λ n, pow_succ'])

/-- The legs on `Xᘁ ⊗ X` have the scalar `1`. -/
theorem v_toRightCoendLeg (X : Line) : v (TensorCat.toRightCoendLeg legs X) = 1 := by
  simp [TensorCat.toRightCoendLeg, TensorCat.leftDualOfRightDualIso, leftDualIso]

/-- The legs of the bottom row have the scalar `1`. -/
theorem v_bottomLegs : ∀ (n : ℕ) (X : Fin n → Line) (V : Line), v (bottomLegs legs n X V) = 1
  | 0, _, _ => rfl
  | n + 1, X, V => (mul_one _).trans
    ((congrArg₂ (· * ·) (v_toRightCoendLeg (X 0)) (v_bottomLegs n _ V)).trans (one_mul 1))

/-- A cut of a graph without coupons whose link has `n` components gives `c ^ n` at the integral
of scalar `c` and nothing else. -/
theorem eq_pow_of_isCutValueAt {Λ : 𝟙_ Line ⟶ 𝟙_ Line}
    {G : Diagram (Boundary.empty : Boundary Line) Boundary.empty}
    (hG : G.figure.2 = ∅) {n : ℕ} {κ : Fin n → Fin G.graph.ribbons} {V : Line} {x : ℚ}
    (h : IsCutValueAt ℚ (Iso.refl (𝟭 Line)) isDualCoend Λ scalarForm G κ V x) :
    x = v Λ ^ n := by
  obtain ⟨-, -, hV, T, f, hG', hf, rfl⟩ := h
  let X : Fin n → Line := fun _ => 𝟙_ Line
  obtain ⟨G', ⟨hG₂, -⟩, D, hD, hdef⟩ := hG' X
  have hc : (RibbonDiagramB.closure ((bottomArcs n X V).comp (T X))).figure.couponColours = ∅ := by
    rw [← hD, Figure.couponColours, hdef.couponColours_eq, hG₂, hG, image_empty]
  simp only [RibbonDiagramB.closure, RibbonDiagramB.figure, Figure.couponColours_sup,
    Figure.couponColours_map, union_empty_iff] at hc
  have he : v (bottomLegs legs n X V) * v f = 1 :=
    (congrArg v (hf X)).trans (v_eval (T X) (image_eq_empty.1 hc.2.1.1.1.2))
  rw [v_bottomLegs, one_mul] at he
  show 1 * (v (powPoint Λ n) * v f) = _
  rw [he, v_powPoint, one_mul, mul_one]

open scoped Manifold ContDiff in
/-- A graph without coupons in a closed manifold has the value `1 / 2` at the integral `2` and no
other. -/
theorem eq_half_of_isRenormalizedValueAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M} {T : InManifold Line o}
    (hT : T.figure.2 = ∅) {V : Line} {z : ℚ}
    (h : IsRenormalizedValueAt ℚ (Iso.refl (𝟭 Line)) isDualCoend (ofScalar 2) scalarForm 2 1 T V
      z) : z = 1 / 2 := by
  obtain ⟨-, n, L, Tb, φ, G, κ, x, ⟨-, -, -, hfig⟩, hx, rfl⟩ := h
  have hG : G.figure.2 = ∅ := eq_empty_of_forall_notMem fun w hw => by
    have h1 : (φ ∘ CGP.sphereChart ∘ w.1, w.2) ∈ T.figure.2 := by
      rw [hfig]
      exact ⟨w, hw, rfl, IsSameCoupon.refl _⟩
    rw [hT] at h1
    exact h1
  rw [eq_pow_of_isCutValueAt hG hx, v_ofScalar, one_zpow, mul_one, zpow_sub₀ (two_ne_zero' ℚ)]
  simp [zpow_natCast]

end Lyubashenko.LabelledLine
