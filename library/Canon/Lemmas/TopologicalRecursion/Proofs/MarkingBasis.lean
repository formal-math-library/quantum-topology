/-
Symplectic bases of cycles and symplectic bases of homology on a compact Riemann surface.
-/
import Canon.Lemmas.TopologicalRecursion.Marking.SymplecticBasis
import Canon.Lemmas.TopologicalRecursion.Proofs.MarkingClasses

/-!
# Symplectic bases of cycles are those of homology

The cycles of a `TopologicalRecursion.IsMarking` on a compact connected Riemann surface represent a
symplectic basis of the first homology, and every symplectic basis is represented so.

## Main results

* `TopologicalRecursion.MarkingClasses.exists_isSymplecticBasis_of_isMarking`: the classes of the
  cycles.
* `TopologicalRecursion.MarkingClasses.isSymplecticBasis_iff_exists_isMarking`: the bases that
  cycles represent.
-/

open AlgebraicTopology StableMappingClass.Moduli FurtherTheory
open StandardForms.Blanchfield (curveClass)
open scoped Manifold Real

noncomputable section

namespace TopologicalRecursion.MarkingClasses

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {g : ℕ} {o : Manifold.Orientation 𝓘(ℝ, ℂ) X}

/-- **The classes of a symplectic basis of cycles** are a symplectic basis of homology, for the
complex orientation. -/
theorem exists_isSymplecticBasis_of_isMarking {c : Fin g ⊕ Fin g → C(Circle, X)}
    (h : IsMarking (fun k t => c (.inl k) (Circle.exp (2 * π * t)))
      (fun k t => c (.inr k) (Circle.exp (2 * π * t))))
    (ho : ∀ x, o.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation) :
    ∃ b, Surface.IsSymplecticBasis o b ∧ ∀ x, curveClass (c x) = b x := by
  have hg : Surface.genus X = g :=
    (finrank_holomorphicOneForms X).symm.trans (Marking.finrank_eq h)
  obtain ⟨b₀, hb₀⟩ := exists_isSymplecticBasis (hg ▸ isOfType_genus X) ho
  obtain ⟨c₀, h₀, hc₀⟩ := exists_isMarking ho hb₀
  obtain ⟨b, hb, hc⟩ := h.exists_isSymplecticBasis h₀ hb₀ fun x => (hc₀ x).symm
  exact ⟨b, hb, fun x => (hc x).symm⟩

/-- **Symplectic bases of homology are those of cycles.**  A basis of homology is symplectic, for
the complex orientation, if and only if a symplectic basis of cycles represents it. -/
theorem isSymplecticBasis_iff_exists_isMarking
    (ho : ∀ x, o.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    {b : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X))} :
    Surface.IsSymplecticBasis o b ↔ ∃ c : Fin g ⊕ Fin g → C(Circle, X),
      IsMarking (fun k t => c (.inl k) (Circle.exp (2 * π * t)))
        (fun k t => c (.inr k) (Circle.exp (2 * π * t))) ∧ ∀ x, curveClass (c x) = b x := by
  refine ⟨exists_isMarking ho, fun ⟨c, h, hc⟩ => ?_⟩
  obtain ⟨b', hb', hc'⟩ := exists_isSymplecticBasis_of_isMarking h ho
  rwa [Module.Basis.eq_of_apply_eq fun x => (hc x).symm.trans (hc' x)]

end TopologicalRecursion.MarkingClasses
