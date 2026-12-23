import Canon.Lemmas.MainEquivalence.Commutators.ZeroProducts
import Canon.Lemmas.MainEquivalence.CurveClasses.Proofs.AffineSpaceClasses
import Canon.Lemmas.MainEquivalence.Lines.Proofs.ZeroClasses
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.LineProducts

/-!
# Coefficients at affine spaces do not see the classes of lines

A coefficient of sheaves at a point does not see the maps that vanish at this point.  On affine
spaces over an affine open part of a curve multiplication with the class of a line is zero.

## Main results

* `SatakeTheory.MainEquivalence.colourCoefficient_map_eq_zero`: coefficients of maps that vanish.
* `SatakeTheory.MainEquivalence.map_lineOperator_eq_zero`: classes of lines at affine spaces.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands DerivedGeometry
open DerivedGeometry.Prestack LanglandsSpectral LanglandsStatement
open SatakeTheory.CoarseFunctor.Joint (directImage exponentialTwist)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open BunUnipotent (IsFreeExtension)

namespace SatakeTheory.MainEquivalence

attribute [local instance] additiveColours RK1.hasShift_hoSheaves quasicategory_dgAlgebra

variable {k : Type u} [Field k] [CharZero k]

/-- **The coefficient at a point** of a map that vanishes at this point is zero. -/
theorem colourCoefficient_map_eq_zero [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {S : CommAlgCat.{u} k} [Algebra.Smooth k S] {Y : ClassicalPrestack k} {z : Y.obj}
    [Algebra.Smooth k (Y.p.obj z)] (f : S ⟶ Y.p.obj z) (ψ : Y.p.obj z)
    {A B : sheafColours Y.deRham} {r : A ⟶ B}
    (h : (colourPullback (deRhamMap (pointsTo z))).map r = 0) :
    (colourCoefficient z f ψ).map r = 0 := by
  let b := basePoint (Y.p.obj z)
  obtain ⟨e⟩ := nonempty_colourPullback_colourCoefficient_iso (pointsTo z) (x := b)
    (pointLiftHom z b) (φ := b.2) (hφ := (Y.exists_lift z b.2).choose_spec.choose_spec)
    Function.bijective_id (f := f) (f' := f) (Category.comp_id f) (ψ := ψ) (ψ' := ψ) rfl
  have : (exponentialTwist (k := k) ψ).IsTriangulated := by
    delta exponentialTwist
    infer_instance
  exact Functor.map_eq_zero_of_iso e ((congrArg (colourCoefficient b f ψ).map h).trans
    ((congrArg (exponentialTwist ψ ⋙ directImage f.hom).map
      ((colourComplex b).map_zero _ _)).trans (Functor.map_zero _ _ _)))

/-- **Classes of lines vanish at affine spaces** over an affine open part of a curve. -/
theorem map_lineOperator_eq_zero [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {S B : CommAlgCat.{u} k}
    (s : (algSpec (.of k)).obj (op S) ⟶ X) [IsOpenImmersion s.left] {j : S ⟶ B} {n : ℕ}
    {x : Fin n → B} (hx : IsFreeExtension j x)
    {L : SSet.hoFunctor.obj (QCoh (point k) : SSet.{u + 1})}
    (i : L ≅ (unitSheaf (point k))⟦(2 : ℤ)⟧)
    (c : unitSheaf (linePrestack k).deRham ⟶
      (LanglandsSpectral.hoPullback (toPoint (linePrestack k).deRham)).obj L)
    {Y : ClassicalPrestack k} (F : (affineBase B).toBasedCategory ⥤ᵇ Y.toBasedCategory)
    (M : StackLine Y) (A : sheafColours Y.deRham) :
    (colourPullback (deRhamMap F)).map ((M.lineOperator c).app A) = 0 := by
  have h : (M.pullback F).lineArrow c = 0 :=
    _root_.MainEquivalence.eq_zero_of_isFreeExtension s hx i _
  have := monoidalPreadditive_colours (affineBase B).deRham
  exact (M.map_lineOperator_eq_zero_iff F A).2 (h ▸ MonoidalPreadditive.whiskerLeft_zero)

end SatakeTheory.MainEquivalence

end
