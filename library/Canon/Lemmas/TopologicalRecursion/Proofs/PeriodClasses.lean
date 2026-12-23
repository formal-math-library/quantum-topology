/-
The period data of a symplectic basis of the first homology of a compact Riemann surface.
-/
import Canon.Lemmas.TopologicalRecursion.Proofs.MarkingBasis

/-!
# Period data belong to homology classes

The integral of a holomorphic form along a closed curve depends only on the class of the curve in
the first homology.  So the holomorphic forms that are dual to the `A` cycles, and their periods on
the `B` cycles, are those of a symplectic basis of homology, whatever curves represent it.

## Main results

* `TopologicalRecursion.MarkingClasses.exists_periodHom`: the integral of a form on homology.
* `TopologicalRecursion.MarkingClasses.existsUnique_isPeriodData`: the period data of a symplectic
  basis of homology.
-/

open AlgebraicTopology StableMappingClass.Moduli FurtherTheory FurtherTheory.RiemannRelations
open StandardForms.Blanchfield (curveClass)
open scoped Manifold Real

noncomputable section

namespace TopologicalRecursion.MarkingClasses

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [ConnectedSpace X]

/-- **The integral of a holomorphic form** along closed curves is a homomorphism on homology. -/
theorem exists_periodHom {η : X → ℂ} (hη : IsHolomorphicForm η) :
    ∃ P : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of X) →+ ℂ, ∀ c : C(Circle, X),
        ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (fun t => c (Circle.exp (2 * π * t))) →
          P (curveClass c) = integralAlong η fun t => c (Circle.exp (2 * π * t)) := by
  have := ChartedSpace.locallyPathConnectedSpace ℂ X
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨I, hI, hIΦ⟩ := exists_isPathIntegral (formOf_mem hη)
  obtain ⟨P, hP⟩ := exists_addMonoidHom_curveClass hI
  refine ⟨P, fun c hc => ?_⟩
  have h := (isPrimitiveAlong_integral (formOf_mem hη) hc).comp
    (p := fun t => Set.projIcc 0 1 zero_le_one t)
    (continuous_subtype_val.comp (continuous_projIcc (h := zero_le_one)))
  have h' := hIΦ _ _ (FundamentalGroup.circleLoop c) _ h
  rw [hP, h', ← loopIntegral_formOf]
  simp [loopIntegral]

variable [CompactSpace X] {g : ℕ} {o : Manifold.Orientation 𝓘(ℝ, ℂ) X}

/-- **The period data of a symplectic basis of homology.**  There are exactly one system of
holomorphic forms and one matrix which are the period data of all cycles that represent the basis.
-/
theorem existsUnique_isPeriodData
    (ho : ∀ x, o.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    {b : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X))} (hb : Surface.IsSymplecticBasis o b) :
    ∃! d : (Fin g → X → ℂ) × Matrix (Fin g) (Fin g) ℂ, ∀ c : Fin g ⊕ Fin g → C(Circle, X),
      IsMarking (fun k t => c (.inl k) (Circle.exp (2 * π * t)))
        (fun k t => c (.inr k) (Circle.exp (2 * π * t))) → (∀ x, curveClass (c x) = b x) →
      IsPeriodData (fun k t => c (.inl k) (Circle.exp (2 * π * t)))
        (fun k t => c (.inr k) (Circle.exp (2 * π * t))) d.1 d.2 := by
  obtain ⟨c₀, h₀, hc₀⟩ := exists_isMarking ho hb
  obtain ⟨η, τ, hη⟩ := Marking.exists_isPeriodData h₀
  refine ⟨(η, τ), fun c h hc => ?_, fun d hd => ?_⟩
  · have key (j : Fin g) (x : Fin g ⊕ Fin g) (h₁ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1
        fun t => c x (Circle.exp (2 * π * t))) (h₂ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1
          fun t => c₀ x (Circle.exp (2 * π * t))) :
        integralAlong (η j) (fun t => c x (Circle.exp (2 * π * t))) =
          integralAlong (η j) fun t => c₀ x (Circle.exp (2 * π * t)) := by
      obtain ⟨P, hP⟩ := exists_periodHom (hη.holomorphic j)
      rw [← hP _ h₁, ← hP _ h₂, hc, hc₀]
    exact ⟨h, hη.holomorphic,
      fun j k => (key j _ (h.contMDiff k).1 (h₀.contMDiff k).1).trans (hη.periodA j k),
      fun j k => (key j _ (h.contMDiff k).2 (h₀.contMDiff k).2).trans (hη.periodB j k)⟩
  · have h := Marking.eq_of_isPeriodData hη (hd c₀ h₀ hc₀)
    exact Prod.ext h.1 h.2

end TopologicalRecursion.MarkingClasses
