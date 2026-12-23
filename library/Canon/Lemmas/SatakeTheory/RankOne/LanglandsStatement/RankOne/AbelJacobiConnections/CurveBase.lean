import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Autoduality.SumMapInput
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.AbelJacobiConnections.PointBundles

/-!
# Bundles from the Jacobian are trivial along the base point

The Abel-Jacobi map of a pointed curve `(X, x)` sends `x` to the neutral element of the Jacobian,
so the pullback to `X × T` of a bundle rigidified at the neutral element is trivial along `x`.

## Main results

* `ClassicalLanglands.comp_abelJacobi_eq_unit`: `x` goes to the neutral element.
* `ClassicalLanglands.nonempty_pullback_sectionAlong_curveBundle_iso_unit`: the pullback is
  trivial along `x`.
-/

noncomputable section

universe u

open AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry CategoryTheory Opposite
open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped MonObj

namespace SatakeTheory.RankOne.ClassicalLanglands

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

open _root_.AlgebraicGeometry.Scheme.Modules _root_.AlgebraicGeometry.Scheme.LineClass

variable {k : Type u} [Field k] [IsAlgClosed k] {X J : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [GrpObj J] {x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X}
  {f : X ⟶ J}

/-- The Abel-Jacobi map sends the base point to the neutral element. -/
theorem comp_abelJacobi_eq_unit (r : (picardDegreeFunctor x 0).RepresentableBy J)
    {U : RigidifiedLineBundle x J} (hU : (r.homEquiv (𝟙 J)).1 = Quotient.mk'' U)
    (hμ : ∀ (S : Over (Spec (CommRingCat.of k))) (a b : S ⟶ J),
      Nonempty ((Scheme.Modules.pullback (X ◁ (a * b)).left).obj U.bundle.1 ≅
        Scheme.Modules.tensorObj ((Scheme.Modules.pullback (X ◁ a).left).obj U.bundle.1)
          ((Scheme.Modules.pullback (X ◁ b).left).obj U.bundle.1)))
    (hf : ∀ y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X,
      Nonempty (Scheme.Modules.tensorObj
          ((Scheme.Modules.pullback (X ◁ (y ≫ f)).left).obj U.bundle.1)
          (Scheme.Modules.idealModule (lift y (𝟙 (𝟙_ _))).left) ≅
        Scheme.Modules.idealModule (lift x (𝟙 (𝟙_ _))).left)) :
    x ≫ f = η[J] := by
  refine UniversalClass.injective_along r hU (surjective_app_snd_left x) ?_
  change along (X ◁ (x ≫ f)) (Scheme.LineClass.mk U.bundle.1 U.bundle.2) =
    along (X ◁ η[J]) (Scheme.LineClass.mk U.bundle.1 U.bundle.2)
  rw [UniversalClass.along_unit_eq_one (UniversalClass.along_mul_of_nonempty_iso hμ)]
  have h : along (X ◁ (x ≫ f)) (Scheme.LineClass.mk U.bundle.1 U.bundle.2) *
      Autoduality.graphIdealClass x = Autoduality.graphIdealClass x :=
    mk_eq_mk_iff.2 (hf x)
  exact mul_eq_right.1 h

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- If `x` goes to the neutral element, the pullback to `X × T` along a point of the dual of a
bundle rigidified at the neutral element is trivial along `x`. -/
theorem nonempty_pullback_sectionAlong_curveBundle_iso_unit (hfx : x ≫ f = η[J])
    {D T : Over (Spec (CommRingCat.of k))} (Q : RigidifiedLineBundle η[J] D) (y : T ⟶ D) :
    Nonempty ((Scheme.Modules.pullback (sectionAlong x T).left).obj
        (curveBundle f Q.bundle.1 y) ≅ SheafOfModules.unit T.left.ringCatSheaf) := by
  have h : (sectionAlong x T).left ≫ (f ▷ T).left ≫ (J ◁ y).left =
      y.left ≫ (sectionAlong η[J] D).left := by
    simp only [← Over.comp_left]
    congr 1
    apply CartesianMonoidalCategory.hom_ext <;> simp [sectionAlong, hfx]
  exact ⟨(pullbackComp _ _).app _ ≪≫ (pullbackCongr h).app _ ≪≫
    ((pullbackComp _ _).app _).symm ≪≫ (Scheme.Modules.pullback y.left).mapIso Q.rigidification ≪≫
    pullbackUnitIso y.left⟩

end SatakeTheory.RankOne.ClassicalLanglands

end
