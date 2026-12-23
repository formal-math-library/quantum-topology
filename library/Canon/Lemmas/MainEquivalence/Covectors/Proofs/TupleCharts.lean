import Canon.LanglandsStatement.Hecke.Stack
import Canon.Lemmas.ClassicalLanglands.LocalFrame.OperatorEquiv
import Canon.Lemmas.MainEquivalence.Covectors.FieldCharts
import Canon.Lemmas.MainEquivalence.Covectors.FunctorPoints
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.SchemeCharts
import Canon.Lemmas.SatakeTheory.SmoothCrystalsLight.Descent.OpenClassicalPoints

/-!
# Charts of the stack of tuples of one point

Tuples of points of a scheme with one label are points of the scheme.  So if the scheme is separated
and smooth, then their stack has affine diagonal, and charts at all points with values in fields.
The charts are affine opens of the scheme.

## Main definition

* `LanglandsStatement.openTuples`: affine opens as tuples of one point.

## Main results

* `LanglandsStatement.hasAffineDiagonal_pointsStack`: fibre products.
* `LanglandsStatement.hasFieldCharts_pointsStack`: charts.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry Opposite
open DerivedGeometry.ClassicalPrestack
open SatakeTheory.SmoothCrystalsLight (openPoint)

namespace LanglandsStatement

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (ι : Type u)

/-- Affine opens of a scheme, as tuples of one point. -/
def openTuples : ObjectProperty (pointsStack X ι).obj :=
  fun (u : ((algSpec (CommRingCat.of k)).rightOp ⋙ markedPoints X ι).Elements) =>
    ∃ (W : X.left.Opens) (hW : IsAffineOpen W),
      u = ⟨CommAlgCat.of k Γ(X.left, W), fun _ => openPoint hW⟩

variable [Unique ι]

/-- Points as tuples with one label. -/
def pointsIso : (Scheme.schemePoints (CommRingCat.of k)).obj X ≅
    (algSpec (CommRingCat.of k)).rightOp ⋙ markedPoints X ι :=
  NatIso.ofComponents fun _ => (Equiv.funUnique ι _).symm.toIso

/-- **Tuples of one point of a separated scheme** have fibre products. -/
theorem hasAffineDiagonal_pointsStack [IsSeparated X.hom] :
    (pointsStack X ι).HasAffineDiagonal :=
  hasAffineDiagonal_scheme.of_iso (pointsIso X ι)

variable {X} in
/-- An affine scheme with an open immersion is an affine open. -/
theorem exists_openPoint_iso {A : CommAlgCat.{u} k}
    (a : (algSpec (CommRingCat.of k)).obj (op A) ⟶ X) [IsOpenImmersion a.left] :
    ∃ (W : X.left.Opens) (hW : IsAffineOpen W) (e : CommAlgCat.of k Γ(X.left, W) ≅ A),
      (algSpec (CommRingCat.of k)).map e.hom.op ≫ openPoint hW = a := by
  have := (algSpec.fullyFaithful (R := CommRingCat.of k)).full
  have := (algSpec.fullyFaithful (R := CommRingCat.of k)).faithful
  have hW : IsAffineOpen a.left.opensRange := isAffineOpen_opensRange a.left
  have : IsOpenImmersion (openPoint hW).left := inferInstanceAs (IsOpenImmersion hW.fromSpec)
  have hr : Set.range (openPoint hW).left = Set.range a.left := hW.range_fromSpec
  obtain ⟨g, hg⟩ := exists_factor_of_isOpenImmersion (openPoint hW) a hr.ge
  obtain ⟨h, hh⟩ := exists_factor_of_isOpenImmersion a (openPoint hW) hr.le
  obtain ⟨g, rfl⟩ := (algSpec (CommRingCat.of k)).map_surjective g
  obtain ⟨h, rfl⟩ := (algSpec (CommRingCat.of k)).map_surjective h
  have : Mono a := Over.mono_of_mono_left a
  refine ⟨_, hW, ⟨g.unop, h.unop, Quiver.Hom.op_inj ((algSpec (CommRingCat.of k)).map_injective
    ((cancel_mono (openPoint hW)).1 ?_)), Quiver.Hom.op_inj
      ((algSpec (CommRingCat.of k)).map_injective ((cancel_mono a).1 ?_))⟩, hg⟩
  · rw [op_comp, Functor.map_comp, Category.assoc]
    exact ((congrArg (_ ≫ ·) hg).trans hh).trans (by simp)
  · rw [op_comp, Functor.map_comp, Category.assoc]
    exact ((congrArg (_ ≫ ·) hh).trans hg).trans (by simp)

/-- **Charts of tuples of one point** of a smooth scheme are affine opens. -/
theorem hasFieldCharts_pointsStack [Smooth X.hom] :
    (pointsStack X ι).HasFieldCharts (openTuples X ι) := by
  intro x hx
  change ((algSpec (CommRingCat.of k)).rightOp ⋙ markedPoints X ι).Elements at x
  obtain ⟨⟨K, x⟩, rfl⟩ := exists_map_obj_eq (pointsIso X ι) x
  obtain ⟨A, a, n, c, ha, g, hg⟩ := exists_scheme_chart (k := k) (K := K) hx x
  obtain ⟨W, hW, e, rfl⟩ := exists_openPoint_iso a
  obtain ⟨c⟩ := CoordinateSystem.nonempty_of_algEquiv (CommAlgCat.algEquivOfIso e).symm c
  have : IsOpenImmersion (openPoint hW).left := inferInstanceAs (IsOpenImmersion hW.fromSpec)
  have h₁ := smooth_of_isOpenImmersion (openPoint hW)
  have h₂ := hasInfinitesimalLifting_of_isOpenImmersion (openPoint hW)
  let a' : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements :=
    ⟨CommAlgCat.of k Γ(X.left, W), openPoint hW⟩
  have hg' : (algSpec (CommRingCat.of k)).map (e.hom ≫ g).op ≫ openPoint hW = x := by
    rw [op_comp, Functor.map_comp, Category.assoc]
    exact hg
  exact ⟨_, 𝟙 _, _, (CategoryOfElements.map (pointsIso X ι).hom).map
    (CategoryOfElements.homMk a' ⟨K, x⟩ (e.hom ≫ g) hg'), n, c, ⟨W, hW, rfl⟩, hx, h₁, h₂.of_iso _⟩

end LanglandsStatement

end
