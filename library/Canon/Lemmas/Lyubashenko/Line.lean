import Canon.Lyubashenko.CTangle
import Canon.Lemmas.DrinfeldCenter.PointedCenter
import Canon.Lemmas.TensorCat.PointedExamples
import Canon.Lemmas.TensorCat.PointedPivotal
import Canon.TensorCat.DualCoend

/-!
# The category with one object and the morphisms `ℚ`

The pointed category of the group of one element is a ribbon category in which `𝟙` with the
evaluations is the coend and in which every tangle has the value `1`.

## Main results

* `Lyubashenko.LineCoend.isDualCoend_line`: the coend.
* `Lyubashenko.LineCoend.scalar_of_hasValue`: every value by the rules has the scalar `1`.
* `Lyubashenko.LineCoend.scalar_cTangleMorphism`: every tangle of a link represents the scalar `1`.
-/

open CategoryTheory MonoidalCategory

namespace Lyubashenko

open TensorCat TensorCat.Pointed TangleB TangleB.RibbonCat Autonomous.WordCat Autonomous

attribute [local instance] TensorCat.Pointed.rigidCategory

namespace LineCoend

/-- The bicharacter with the value `1` on the group of one element. -/
def oneChar : Bicharacter (ZMod 1) ℚ where
  toFun _ _ := 1
  map_add_left := by simp
  map_add_right := by simp

/-- The category with one object and the morphisms `ℚ`. -/
abbrev Line := Pointed oneChar

/-- The category has one degree. -/
theorem deg_eq (x y : Line) : x.deg = y.deg := Subsingleton.elim _ _

/-- In the category with one object the coend is the unit object with the evaluations. -/
theorem isDualCoend_line : IsDualCoend (𝟭 Line) (𝟙_ Line) (fun L => ε_ (ᘁL : Line) L) := by
  refine ⟨fun A B f => ?_, fun Z g hg => ?_⟩
  · exact (leftAdjointMate_comp_evaluation f).symm
  · have key : ∀ L, scalar (g L) = scalar (g (𝟙_ Line)) := by
      intro L
      have e := congrArg scalar (hg (ofScalar 1 (deg_eq L (𝟙_ Line)) : L ⟶ 𝟙_ Line))
      simpa [leftAdjointMate, scalar_evaluation_leftDual, scalar_coevaluation_leftDual] using e.symm
    refine ⟨ofScalar (scalar (g (𝟙_ Line))) (deg_eq _ _), fun L => ?_, fun h hh => ?_⟩
    · apply Pointed.hom_ext
      simp [scalar_evaluation_leftDual, key L]
    · apply Pointed.hom_ext
      have e := congrArg scalar (hh (𝟙_ Line))
      simpa [scalar_evaluation_leftDual] using e

/-- A value by the rules has the scalar `1` if the twist has. -/
theorem scalar_of_hasValue {θ : 𝟭 Line ≅ 𝟭 Line} (hθ : ∀ x, scalar (θ.hom.app x) = 1)
    {v w : List Bool} {f : FramedHom v w}
    {vb vt : List (Line × Bool)} {φ : listObj signedObj vb ⟶ listObj signedObj vt}
    (h : FramedHom.HasValue θ f vb vt φ) : scalar φ = 1 := by
  have ha : ∀ X Y : List (Line × Bool),
      scalar (appIso signedObj X Y).hom = 1 ∧ scalar (appIso signedObj X Y).inv = 1 := by
    intro X Y
    induction X with
    | nil => simp [appIso]
    | cons x X ih => simp [appIso, ih.1, ih.2]
  refine h (fun {v w} _ vb vt φ => scalar φ = 1) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro vb; exact scalar_id _
  · intro s t X Y
    refine Eq.trans (b := (1 : ℚ) * (1 * 1)) ?_ (by norm_num)
    rfl
  · intro s t X Y
    refine Eq.trans (b := (1 : ℚ) * (((1 : ℚˣ)⁻¹ : ℚˣ) * ((1 : ℚˣ)⁻¹ : ℚˣ))) ?_ (by norm_num)
    rfl
  · intro X
    refine Eq.trans (b := (1 : ℚ) * ((1 : ℚˣ)⁻¹ : ℚˣ)) ?_ (by norm_num)
    rfl
  · intro X
    have e : scalar ((θ.app X).inv) = 1 := by
      have e : scalar (θ.hom.app X) * scalar (θ.inv.app X) = 1 :=
        congrArg scalar (θ.hom_inv_id_app X)
      rwa [hθ, one_mul] at e
    refine (scalar_comp _ _).trans ?_
    refine Eq.trans (congrArg₂ (x' := 1) (y' := 1) (· * ·) ?_ ?_) (one_mul _)
    · refine (congrArg scalar (Pivotal.twistedSwap_coevaluation X (Xᘁ : Line) (θ.app X))).trans ?_
      erw [scalar_comp, scalar_comp, scalar_coevaluation, scalar_whiskerLeft, e]
      simp
    · exact scalar_rightUnitor_inv X
  · intro X
    refine Eq.trans (b := (1 : ℚ) * 1) ?_ (by norm_num)
    rfl
  · intro X
    refine (scalar_comp _ _).trans ?_
    refine Eq.trans (congrArg₂ (x' := 1) (y' := 1) (· * ·) ?_ ?_) (one_mul _)
    · exact scalar_rightUnitor_hom (Xᘁ : Line)
    · refine (congrArg scalar (Pivotal.twistedSwap_evaluation X (Xᘁ : Line) (θ.app X))).trans ?_
      simp only [Pivotal.swapEvaluation, scalar_comp, scalar_whiskerRight, Iso.app_hom, hθ,
        scalar_braiding_hom, scalar_evaluation]
      simp [oneChar]
  · intros u v w f g h vb vm vt a b _ ha hb
    erw [scalar_comp, ha, hb]
    simp
  · intros u v w z f g h vb vt vb' vt' a b _ h1 h2
    erw [scalar_comp, scalar_comp, scalar_tensorHom, h1, h2, (ha _ _).1, (ha _ _).2]
    simp

/-- The identification of the ends has the scalar `1`. -/
theorem scalar_cutObjIso : ∀ (m : ℕ) (X : Fin m → Line), scalar (cutObjIso m X).hom = 1
  | 0, _ => rfl
  | m + 1, X => by
    refine (scalar_comp _ _).trans ?_
    erw [scalar_tensorHom, scalar_whiskerRight, scalar_associator_hom, scalar_cutObjIso m]
    rw [mul_one, mul_one]
    simp only [rightDualIso, rightAdjointMate, scalar_comp, scalar_whiskerLeft,
      scalar_whiskerRight, scalar_id, scalar_rightUnitor_inv, scalar_associator_inv,
      scalar_leftUnitor_hom]
    erw [scalar_evaluation_leftDual]
    simp

/-- The quadratic form is a ribbon structure. -/
theorem isRibbon_line : IsRibbon (quadraticTwist oneChar) := isRibbon_quadraticTwist _

/-- The tangle of every framed link represents the scalar `1`. -/
theorem scalar_cTangleMorphism {m : ℕ} {L : Knot.FramedLink (ℝ × ℝ × ℝ) m}
    {f : TangleB.FT.of (cutWord m) ⟶ TangleB.FT.of []} (hf : IsCutTangle f L) (X : Fin m → Line) :
    scalar (cTangleMorphism isRibbon_line hf X) = 1 := by
  rw [cTangleMorphism, scalar_comp, scalar_cutObjIso, one_mul]
  exact scalar_of_hasValue (fun _ => rfl) (Exists.choose_spec _)

end LineCoend

end Lyubashenko
