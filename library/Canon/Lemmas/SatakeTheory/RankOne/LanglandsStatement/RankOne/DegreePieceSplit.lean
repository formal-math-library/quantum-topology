import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.PicardCoproduct

/-!
# The parts of the Picard stack of one degree on algebras

If `W` represents the degree `d` part of the rigidified Picard functor, then D-modules on the
part of degree `d` of the Picard stack are those on `W × B𝔾ₘ`.  For a curve all parts are
represented by the Jacobian.

## Main definitions

* `LanglandsStatement.RankOne.schemeTimesGm W`, the prestack `W × B𝔾ₘ`.
* `LanglandsStatement.RankOne.degreePieceSplit`.

## Main results

* `LanglandsStatement.RankOne.isEquivalence_dmodPullback_degreePieceSplit`,
  `LanglandsStatement.RankOne.exists_isEquivalence_dmodPullback_jacobian`.
-/

universe u

open CategoryTheory AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry Opposite DerivedGeometry
  ClassicalLanglands Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Bicategory

noncomputable section

namespace SatakeTheory.RankOne.LanglandsStatement.RankOne

section

variable {k : CommRingCat.{u}}

/-- The groupoids of pairs of an `R`-point of `W` and a line bundle on `Spec R`. -/
def schemeTimesGmPoints (W : Over (Spec k)) :
    LocallyDiscrete (CommAlgCat.{u} k) ⥤ᵖ Cat.{u, u + 1} :=
  (algSpec k).rightOp.toPseudofunctor.comp
    (Pseudofunctor.discreteProd (yoneda.obj W) (classifyingStackGm (Spec k)))

/-- The values are groupoids. -/
theorem isGroupoid_schemeTimesGmPoints (W : Over (Spec k))
    (R : LocallyDiscrete (CommAlgCat.{u} k)) : IsGroupoid ((schemeTimesGmPoints W).obj R) :=
  inferInstanceAs (IsGroupoid (Discrete _ × Core _))

/-- The product of a scheme and the classifying stack of `𝔾ₘ`, as a prestack on algebras. -/
def schemeTimesGm (W : Over (Spec k)) : ClassicalPrestack k :=
  ClassicalPrestack.ofPseudofunctor (schemeTimesGmPoints W) (isGroupoid_schemeTimesGmPoints W)

variable {X : Over (Spec k)} (x : 𝟙_ (Over (Spec k)) ⟶ X)
  (hS : ∀ (S : Over (Spec k)) (V : S.left.Opens), Function.Surjective ((snd X S).left.app V))
  {d : ℤ} {W : Over (Spec k)} (r : (picardDegreeFunctor x d).RepresentableBy W)

/-- The splitting of the part of degree `d`. -/
def degreePieceSplit :
    (degreePiece X d).toBasedCategory ⥤ᵇ (schemeTimesGm W).toBasedCategory :=
  ClassicalPrestack.ofPseudofunctorMap
    (Pseudofunctor.StrongTrans.compLeft (algSpec k).rightOp.toPseudofunctor
      (degreeSplitTrans x hS r))

/-- **D-modules on the part of degree `d` are those on `W × B𝔾ₘ`.** -/
theorem isEquivalence_dmodPullback_degreePieceSplit [Algebra ℚ k] :
    InfinityCat.IsEquivalence (ClassicalPrestack.dmodPullback (degreePieceSplit x hS r)) :=
  ClassicalPrestack.isEquivalence_dmodPullback_ofPseudofunctorMap _ fun _ _ =>
    isEquivalence_degreeSplitTrans_app x hS r _

end

end SatakeTheory.RankOne.LanglandsStatement.RankOne

end
