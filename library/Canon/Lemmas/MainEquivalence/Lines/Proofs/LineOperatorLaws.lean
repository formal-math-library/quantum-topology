import Canon.Lemmas.CategoryTheory.CompHEq
import Canon.Lemmas.MainEquivalence.Lines.Proofs.LineClassTensor
import Canon.Lemmas.MainEquivalence.Lines.Proofs.LineOperator
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.AdditiveSheaves

/-!
# Laws of multiplication with the class of a line

Multiplication with the class of a line on sheaves commutes with inverse images, it is zero for the
trivial line, and for a tensor product of lines it is the sum of the two.

## Main definitions and results

* `LanglandsStatement.StackLine.lineTwistIso`: the coefficients pull back to the coefficients.
* `LanglandsStatement.StackLine.lineOperator_pullback`, `lineOperator_tensor` and
  `lineOperator_trivial`: the laws.
-/

universe u

open CategoryTheory SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  LanglandsSpectral.RankOne ClassicalLanglands MonoidalCategory Functor.LaxMonoidal

noncomputable section

namespace LanglandsStatement.StackLine

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_dgAlgebra RK1.hasShift_hoSheaves
  SatakeTheory.additiveColours

variable {k : Type u} [Field k] [CharZero k] {L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})}
  (c : unitSheaf (linePrestack k).deRham ⟶ (hoPullback (toPoint (linePrestack k).deRham)).obj L)
  {Y Z : ClassicalPrestack k}

/-- The coefficients pull back to the coefficients. -/
def lineTwistIso (L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})) {W V : Prestack k}
    (f : W ⟶ V) : lineTwist L W ≅ (colourPullback f).obj (lineTwist L V) :=
  (pullbackColourMapOfEq (isCoCartesianFamily_moduleFamilyProj k)
    (toPoint_ext (f ≫ toPoint V) (toPoint W))).app _

/-- The class of the inverse image of a line, as a morphism from the unit. -/
theorem lineArrow_pullback (F : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory) (M : StackLine Z) :
    (M.pullback F).lineArrow c =
      ε (colourPullback (ClassicalPrestack.deRhamMap F)) ≫
        (colourPullback (ClassicalPrestack.deRhamMap F)).map (M.lineArrow c) ≫
          (lineTwistIso L (ClassicalPrestack.deRhamMap F)).inv := by
  refine ((congrArg (colourClass _) (lineClass_pullback c F M)).trans
    (colourClass_pullback (isCoCartesianFamily_moduleFamilyProj k) _ _)).trans
      (congrArg (fun z => ε _ ≫ (colourPullback (ClassicalPrestack.deRhamMap F)).map
        (M.lineArrow c) ≫ z) ?_)
  unfold lineTwistIso
  refine eq_of_heq (HEq.trans ?_ (heq_of_eq (Iso.app_inv _ _)).symm)
  apply Iso.inv_app_heq <;> rfl

/-- Multiplication with the class of a line, spelt out. -/
theorem lineOperator_app (M : StackLine Z) (A : sheafColours Z.deRham) :
    (M.lineOperator c).app A = (ρ_ A).inv ≫ A ◁ M.lineArrow c :=
  rfl

/-- **Multiplication with the class of a line commutes with inverse images.** -/
theorem lineOperator_pullback (F : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory) (M : StackLine Z)
    (A : sheafColours Z.deRham) :
    (colourPullback (ClassicalPrestack.deRhamMap F)).map ((M.lineOperator c).app A) =
      ((M.pullback F).lineOperator c).app _ ≫
        _ ◁ (lineTwistIso L (ClassicalPrestack.deRhamMap F)).hom ≫ μ _ _ _ := by
  rw [lineOperator_app, lineOperator_app, lineArrow_pullback]
  simp

/-- Classes over the point, as morphisms from the unit, can be added. -/
theorem colourClass_add_additiveColours {V : Prestack k}
    (a b : unitSheaf V ⟶ (hoPullback (toPoint V)).obj L) :
    letI := RK1.preadditive_hoSheaves V
    colourClass (isCoCartesianFamily_moduleFamilyProj k) (a + b) =
      (colourClass (isCoCartesianFamily_moduleFamilyProj k) a +
        colourClass (isCoCartesianFamily_moduleFamilyProj k) b :
          𝟙_ (sheafColours V) ⟶ lineTwist L V) := by
  have h := LanglandsTheory.Hecke.additive_sheafToColours (isCoCartesianFamily_moduleFamilyProj k) V
  simp only [colourClass]
  refine Eq.trans ?_ (Preadditive.comp_add _ _ _ _ _ _)
  congr 1
  refine Eq.trans ?_ (Preadditive.add_comp _ _ _ _ _ _)
  exact congrArg (· ≫ _) (h.map_add (f := a) (g := b))

/-- **Multiplication with the class of a tensor product is the sum.** -/
theorem lineOperator_tensor (i : L ≅ (unitSheaf (point k))⟦(2 : ℤ)⟧) (M N : StackLine Z)
    (A : sheafColours Z.deRham) :
    ((M.tensor N).lineOperator c).app A =
      ((M.lineOperator c).app A + (N.lineOperator c).app A : A ⟶ A ⊗ lineTwist L Z.deRham) := by
  have := SatakeTheory.monoidalPreadditive_colours Z.deRham
  have h : (M.tensor N).lineArrow c = M.lineArrow c + N.lineArrow c :=
    (congrArg (colourClass _) (lineClass_tensor c i M N)).trans
      (colourClass_add_additiveColours _ _)
  rw [lineOperator_app, lineOperator_app, lineOperator_app, h]
  simp

/-- **Multiplication with the class of the trivial line is zero.** -/
theorem lineOperator_trivial (i : L ≅ (unitSheaf (point k))⟦(2 : ℤ)⟧)
    (A : sheafColours Z.deRham) :
    ((trivial Z).lineOperator c).app A = (0 : A ⟶ A ⊗ lineTwist L Z.deRham) := by
  let := RK1.preadditive_hoSheaves Z.deRham
  have := SatakeTheory.monoidalPreadditive_colours Z.deRham
  have h₀ : (trivial Z).lineClass c = 0 := lineClass_trivial c i
  have h : (trivial Z).lineArrow c = 0 := by
    have h₁ := colourClass_add_additiveColours ((trivial Z).lineClass c) 0
    rw [add_zero, h₀, left_eq_add] at h₁
    exact (congrArg (colourClass _) h₀).trans h₁
  rw [lineOperator_app, h]
  simp

end LanglandsStatement.StackLine

end
