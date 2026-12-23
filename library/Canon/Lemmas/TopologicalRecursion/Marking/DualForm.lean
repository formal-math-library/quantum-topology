/-
The holomorphic forms that are dual to the first homology of a compact Riemann surface.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.FurtherTheory.RiemannRelations.PeriodMatrix
import Canon.Lemmas.TopologicalRecursion.Marking.ClassIntegral
import Canon.Lemmas.TopologicalRecursion.Marking.PathIntegral

/-!
# The dual form of a homology class

On a compact connected Riemann surface the dual form of a closed curve depends only on the class of
the curve in the first integral homology, and it is additive in this class.

## Main results

* `TopologicalRecursion.exists_dualForm`: the homomorphism from homology to forms.
-/

open CategoryTheory AlgebraicTopology FundamentalGroup StandardForms.Blanchfield
open RiemannSurface StableMappingClass.Moduli FurtherTheory.RiemannRelations
open scoped Real

noncomputable section

namespace TopologicalRecursion

/-- Every first homology class of a connected space is that of a closed curve. -/
theorem exists_curveClass_eq {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (h : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of X)) : ∃ c : C(Circle, X), curveClass c = h := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨γ, hγ⟩ := QuotientGroup.mk_surjective
    ((Hurewicz.hurewiczAddEquiv (coeffEquiv.{0} ℤ) x).symm h).toMul
  obtain ⟨c, hc⟩ := exists_representsLoop_self γ
  refine ⟨c, (curveClass_eq_hurewicz hc).trans ?_⟩
  rw [← AddEquiv.eq_symm_apply]
  exact congrArg Additive.ofMul hγ

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X]

/-- **The dual form of a homology class.** -/
theorem exists_dualForm :
    ∃ η : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of X) →+ holomorphicOneForms X,
      ∀ c : C(Circle, X), IsDualForm (η (curveClass c)).1 fun t => c (Circle.exp (2 * π * t)) := by
  have := ChartedSpace.locallyPathConnectedSpace ℂ X
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  choose I hI hIΦ using fun θ : holomorphicOneForms X => exists_isPathIntegral θ.2
  choose P hP using fun θ => exists_addMonoidHom_curveClass (hI θ)
  -- the periods of a form
  have h1 : ∀ (θ : holomorphicOneForms X) (c : C(Circle, X)) (Φ : ℝ → ℂ),
      IsPrimitiveAlong θ.1 (fun t => c (Circle.exp (2 * π * t))) Φ →
      P θ (curveClass c) = Φ 1 - Φ 0 := fun θ c Φ hΦ => by
    have h2 := hΦ.comp (p := fun t => Set.projIcc 0 1 zero_le_one t)
      (continuous_subtype_val.comp (continuous_projIcc (h := zero_le_one)))
    have h3 := hIΦ θ _ _ (circleLoop c) _ h2
    rw [hP, h3]
    simp
  -- the form of one class
  have h2 : ∀ h, ∃ η : holomorphicOneForms X, ∀ θ, hermitianProduct X η θ = π * P θ h := fun h => by
    obtain ⟨c, rfl⟩ := exists_curveClass_eq h
    obtain ⟨η, hη⟩ := exists_isDualForm (circleLoop c).continuous_extend
    refine ⟨⟨η, hη.1⟩, fun θ => ?_⟩
    obtain ⟨Φ, hΦ⟩ := exists_isPrimitiveAlong θ.2 (circleLoop c)
    rw [hP, hIΦ θ _ _ _ Φ hΦ]
    exact hη.2 θ.1 θ.2 Φ hΦ
  choose η hη using h2
  -- a form is determined by its products
  have h3 : ∀ η η' : holomorphicOneForms X,
      (∀ θ, hermitianProduct X η θ = hermitianProduct X η' θ) → η = η' := fun η η' h => by
    by_contra hne
    have h4 := hermitianProduct_self_pos (sub_ne_zero.2 hne)
    rw [map_sub (hermitianProduct X), LinearMap.sub_apply, h, sub_self] at h4
    exact lt_irrefl 0 h4
  refine ⟨AddMonoidHom.mk' η fun a b => h3 _ _ fun θ => ?_, fun c => ⟨(η _).2, fun θ hθ Φ hΦ => ?_⟩⟩
  · rw [hη, map_add, map_add, LinearMap.add_apply, hη, hη, mul_add]
  · rw [← h1 ⟨θ, hθ⟩ c Φ hΦ]
    exact hη _ ⟨θ, hθ⟩

end TopologicalRecursion
