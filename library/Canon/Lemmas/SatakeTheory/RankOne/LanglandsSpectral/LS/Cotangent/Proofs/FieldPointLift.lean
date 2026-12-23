import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Cotangent.Chart.Proofs.ChartFamilies
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Proofs.FieldPointsOver

/-!
# The lifts at the points over fields

For compared field points the value of the classifying family at a bundle is joined by the
comparison to the point of the bundle itself, so the families on opens can be taken through
exactly that point.

## Main results

* `LanglandsSpectral.IsComparedFieldPoints.exists_pointLift`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry ClassicalLanglands DerivedGeometry SatakeTheory.RankOne.DerivedGeometry
  InfinityCat
open InfinityCat.mappingFibration LanglandsStatement SatakeTheory.RankOne.LanglandsStatement
open InfinityCat.LeftLocalization SSet.ArrowRetraction
open HigherCat (hoMap hoVertex edgeHom)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom] {BG : Prestack k}
  {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
  {ρ : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left}
  {hρ : ρ ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _)}
  {f : Over.mk (nerveMap (propertyAlgebras (fieldBundles X H)) ≫
      animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X BG).obj}
  {e : (nerve (fieldBundles X H).FullSubcategory : SSet.{u + 1}) ⟶
    pullback (localSystems X BG).proj (fieldConstants k)}

/-- **The lift at a bundle over a field ends at its point.** -/
theorem IsComparedFieldPoints.exists_pointLift (h : IsComparedFieldPoints ψ f e)
    (hf : IsClassifyingFamily (propertyAlgebras (fieldBundles X H)) (ReductionPoint.forget X) ψ ρ
      hρ (LanglandsStatement.classicalPointsMap X) (propertyTorsors (fieldBundles X H)) f)
    (A : (fieldBundles X H).FullSubcategory) :
    ∃ S : PointLift A.1 BG ψ hρ,
      S.point = (e ≫ pullback.fst _ _).app (op ⦋0⦌) (ComposableArrows.mk₀ A) := by
  obtain ⟨-, G, L, hG₀, hG₁, hG, hL, hL₀, hL₁⟩ := h
  let a : (nerve (fieldBundles X H).FullSubcategory : SSet.{u + 1}) _⦋0⦌ :=
    ComposableArrows.mk₀ A
  let path := lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ L
  have hpath : ∀ (i : Fin 2) (g : (nerve (fieldBundles X H).FullSubcategory : SSet.{u + 1}) ⟶
      (localSystems X BG).points),
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ L = g →
        path.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i) = g.app _ a := by
    intro i g hg
    rw [← hg]
    exact congrArg (L.app _) (Prod.ext
      (SSet.const_app_vertex a (SSet.stdSimplex.obj₀Equiv.symm i))
      (SSet.const_app_vertex (SSet.stdSimplex.obj₀Equiv.symm i) a).symm)
  obtain ⟨S, hS⟩ := exists_pointLift_of_path (A := A.1) A.2 f hf hG₀ hG₁ hG path
    (by
      rw [Category.assoc, hL, lift_whiskerRight_assoc, SSet.const_comp]
      exact congrArg (fun x => lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ G)
        (ComposableArrows.ext₀ rfl))
    ((hpath 0 _ hL₀).trans (congrArg (f.left.app _) (ComposableArrows.ext₀ rfl)))
  exact ⟨S, (congrArg (fun p : (Δ[1] : SSet.{u + 1}) ⟶ (localSystems X BG).points =>
    p.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1)) hS).trans (hpath 1 _ hL₁)⟩

end SatakeTheory.RankOne.LanglandsSpectral
