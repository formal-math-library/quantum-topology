import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.CurveClasses.BundleMapValues
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.CurveClasses.BundleTransition
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.CurveClasses.PointBundle
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.CurveClasses.Proofs.CurveTransition
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.CurveClasses.TransitionTransfer

/-!
# Abel–Jacobi maps at a rational point on two charts

The line bundle that an Abel–Jacobi map followed by evaluation at a rational point classifies is
that of the point, so on two charts around the point it has trivialisations whose transition has a
logarithmic differential of non-zero residue, and non-zero classes of degree two stay non-zero.

Original citation: Serre, Algebraic Groups and Class Fields.
See more: McMullen, Riemann Surfaces; Kleiman, The Picard scheme, arXiv:math/0504020.

## Main results

* `LanglandsSpectral.CurveClasses.exists_abelJacobi_transition`: charts, trivialisations and the
  transition.
* `LanglandsSpectral.CurveClasses.pointClassPullback_abelJacobi_ne_zero`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TopologicalSpace
  Opposite SSet InfinityCat InfinityFoundations DerivedGeometry DerivedGeometry.Prestack
open ClassicalLanglands
open AlgebraicSet (functionFieldAlgebra)
open SatakeTheory.RankOne.LanglandsSpectral.RK1 (classifyingGm trivialPointGm evaluationAt
  pointClassPullback)
open KaehlerDifferential (D)

namespace SatakeTheory.RankOne.LanglandsSpectral.CurveClasses

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] DivisionRing.toRatAlgebra RK1.quasicategory_hoSheaves
  RK1.preadditive_hoSheaves RK1.hasShift_hoSheaves RK1.hasZeroObject_hoSheaves
  RK1.additive_shift_hoSheaves RK1.pretriangulated_hoSheaves

attribute [local instance] DerivedGeometry.sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  [AlgebraicGeometry.IsIntegral X.left]
  (x : 𝟙_ (Over (AlgebraicGeometry.Spec (CommRingCat.of k))) ⟶ X)

/-- **An Abel–Jacobi map at a rational point on two charts**: trivialisations of its values on two
affine opens with coordinates, glued along a rational function, whose transition has a logarithmic
differential that is no sum of forms of the opens. -/
theorem exists_abelJacobi_transition
    {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (ha : HasPointValues a) :
    ∃ (U₁ U₂ : X.left.Opens) (_ : Nonempty U₁) (_ : Nonempty U₂) (_ : Nonempty ↑(U₁ ⊓ U₂))
      (hU₁ : IsAffineOpen U₁) (hU₂ : IsAffineOpen U₂) (hW : IsAffineOpen (U₁ ⊓ U₂))
      (α₁ : (trivialPointGm _).obj (chartPoint hU₁).1 ⟶
        (a.comp (evaluationAt x)).obj (chartPoint hU₁))
      (α₂ : (trivialPointGm _).obj (chartPoint hU₂).1 ⟶
        (a.comp (evaluationAt x)).obj (chartPoint hU₂))
      (α₁' α₂' : (trivialPointGm _).obj (chartPoint hW).1 ⟶
        (a.comp (evaluationAt x)).obj (chartPoint hW))
      (_ : IsTrivialisation α₁) (_ : IsTrivialisation α₂)
      (hα₁' : IsTrivialisation α₁') (hα₂' : IsTrivialisation α₂'),
      U₁ ⊔ U₂ = ⊤ ∧
      (∀ U ∈ ({U₁, U₂, U₁ ⊓ U₂} : Set X.left.Opens),
        Nonempty (CoordinateSystem k Γ(X.left, U) (Fin 1))) ∧
      (letI := functionFieldAlgebra X.hom
      ∃ τ : X.left.functionField, τ ≠ 0 ∧ τ ∈ (germAlgHom U₁).range ∧
        τ⁻¹ ∈ (germAlgHom U₂).range ∧
        (∀ w ∈ (germAlgHom U₁).range, ∃ n : ℕ, w * τ⁻¹ ^ n ∈ (germAlgHom U₂).range) ∧
        (∀ w ∈ (germAlgHom U₂).range, ∃ n : ℕ, w * τ ^ n ∈ (germAlgHom U₁).range) ∧
        ∀ w ∈ (germAlgHom (U₁ ⊓ U₂)).range, ∃ n : ℕ, w * τ ^ n ∈ (germAlgHom U₁).range) ∧
      (trivialPointGm _).map (chartRestriction hU₁ hW inf_le_left).1 ≫ α₁' =
        α₁ ≫ (a.comp (evaluationAt x)).map (chartRestriction hU₁ hW inf_le_left) ∧
      (trivialPointGm _).map (chartRestriction hU₂ hW inf_le_right).1 ≫ α₂' =
        α₂ ≫ (a.comp (evaluationAt x)).map (chartRestriction hU₂ hW inf_le_right) ∧
      (↑(trivialisationRatio hα₁' hα₂')⁻¹ : Γ(X.left, U₁ ⊓ U₂)) •
          D k Γ(X.left, U₁ ⊓ U₂) (trivialisationRatio hα₁' hα₂' : Γ(X.left, U₁ ⊓ U₂)ˣ) ∉
        LinearMap.range (restrictDifferentials (inf_le_left : U₁ ⊓ U₂ ≤ U₁)) ⊔
          LinearMap.range (restrictDifferentials (inf_le_right : U₁ ⊓ U₂ ≤ U₂)) := by
  obtain ⟨U₁, U₂, _, _, _, N, hN, n₁, n₂, v, hU₁, hU₂, hW, hcov, hclass, h₁, h₂, hv, hne, hcoord,
    hτ⟩ := exists_pointBundle x
  obtain ⟨β₁, β₂, β₁', β₂', hβ₁, hβ₂, hβ₁', hβ₂', eb₁, eb₂, hratio⟩ :=
    exists_bundleTrivialisations hN hU₁ hU₂ hW h₁ h₂ v hv
  obtain ⟨α₁, α₂, α₁', α₂', hα₁, hα₂, hα₁', hα₂', ea₁, ea₂, hne'⟩ :=
    exists_trivialisations_of_values (fun z => exists_vertical_of_mk_eq x ha z
      (Pseudofunctor.Grothendieck.fiber ((bundleMap hN).obj z))
      (congrArg (Scheme.LineClass.along _) hclass)) hU₁ hU₂ hW hβ₁ hβ₂
      hβ₁' hβ₂' eb₁ eb₂ hτ (hratio.symm ▸ hne)
  exact ⟨U₁, U₂, inferInstance, inferInstance, inferInstance, hU₁, hU₂, hW, α₁, α₂, α₁', α₂',
    hα₁, hα₂, hα₁', hα₂', hcov, hcoord, hτ, ea₁, ea₂, hne'⟩

/-- **Non-zero classes of degree two on `pt/𝔾ₘ` stay non-zero** along an Abel–Jacobi map followed
by evaluation at a rational point. -/
theorem pointClassPullback_abelJacobi_ne_zero
    {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (ha : HasPointValues a) {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})}
    (iL : L ≅ (unitSheaf (Prestack.point k))⟦(2 : ℤ)⟧)
    (c : unitSheaf (ClassicalPrestack.deRham (k := k) (classifyingGm (CommRingCat.of k))) ⟶
      (hoPullback (toPoint (ClassicalPrestack.deRham (k := k)
        (classifyingGm (CommRingCat.of k))))).obj L)
    (hc : c ≠ 0) :
    pointClassPullback (ClassicalPrestack.deRhamMap (k := k) (a.comp (evaluationAt x))) c ≠ 0 := by
  obtain ⟨U₁, U₂, _, _, _, hU₁, hU₂, hW, α₁, α₂, α₁', α₂', hα₁, hα₂, hα₁', hα₂', hcov, hcoord, -,
    ea₁, ea₂, hne⟩ := exists_abelJacobi_transition x ha
  obtain ⟨⟨d₁⟩, ⟨d₂⟩, ⟨d⟩⟩ : Nonempty (CoordinateSystem k Γ(X.left, U₁) (Fin 1)) ∧
      Nonempty (CoordinateSystem k Γ(X.left, U₂) (Fin 1)) ∧
      Nonempty (CoordinateSystem k Γ(X.left, U₁ ⊓ U₂) (Fin 1)) :=
    ⟨hcoord _ (by simp), hcoord _ (by simp), hcoord _ (by simp)⟩
  exact pointClassPullback_ne_zero_of_transition (a.comp (evaluationAt x)) iL c hc hU₁ hU₂ hW hcov
    d₁ d₂ d hα₁ hα₂ hα₁' hα₂' ea₁ ea₂ hne

end SatakeTheory.RankOne.LanglandsSpectral.CurveClasses

end
