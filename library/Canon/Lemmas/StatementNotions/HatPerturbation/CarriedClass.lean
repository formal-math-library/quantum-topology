/-
Transversality of one class of discs under a diffeomorphism.
-/
import Canon.Lemmas.HeegaardFloer.Conjugation.TransverseClass

/-!
# Carrying a class that is cut out transversally

A diffeomorphism of two models of the symmetric product that commutes with the quotient maps and
carries one path of almost complex structures to another carries the discs of a class together with
their linearised equations.

## Main results

* `StatementNotions.PlaneDiscs.isTransverseClass_classEquiv`: transversality is carried.
-/

open Set HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis
open scoped Manifold ContDiff

namespace StatementNotions.PlaneDiscs

variable {T X X' : Type*} {n : ℕ} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ X] [TopologicalSpace X'] [ChartedSpace (Fin n → ℂ) X']
  [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ X'] {q : (Fin n → T) → X} {q' : (Fin n → T) → X'}
  {a b : Fin n → Set T} {J : EndomorphismPath 𝓘(ℝ, Fin n → ℂ) X}
  {J' : EndomorphismPath 𝓘(ℝ, Fin n → ℂ) X'}

/-- **A diffeomorphism over the quotient maps carries a class that is cut out transversally** to
such a class. -/
theorem isTransverseClass_classEquiv {Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin n → ℂ), 𝓘(ℝ, Fin n → ℂ)⟯ X'}
    (h : ModuliTransport.Intertwines Φ J J') (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin n → ℂ) J)
    (hq : ∀ p, Φ.toHomeomorph (q p) = q' p) {x y : X}
    {φ : WhitneyClass (torus.model q a) (torus.model q b) x y}
    (ht : IsKnotFilteredComplex.IsTransverseClass q a b J φ) :
    IsKnotFilteredComplex.IsTransverseClass q' a b J'
      (MaslovTransport.classEquiv Φ.toHomeomorph hq a b x y φ) := by
  have himg : ∀ c : Fin n → Set T, Φ.toHomeomorph '' torus.model q c = torus.model q' c := fun c =>
    Subset.antisymm (image_subset_iff.2 (MaslovTransport.mapsTo_torus _ hq c)) fun y hy =>
      ⟨_, MaslovTransport.mapsTo_symm_torus Φ.toHomeomorph hq c hy,
        Φ.toHomeomorph.apply_symm_apply y⟩
  induction φ using Quot.ind with
  | _ u => exact isTransverseClass_comp h hJ (himg a) (himg b) u.2 _ ht

end StatementNotions.PlaneDiscs
