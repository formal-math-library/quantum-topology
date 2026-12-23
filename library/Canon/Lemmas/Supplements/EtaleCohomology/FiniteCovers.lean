import Canon.Lemmas.Supplements.EtaleCohomology.FiniteClasses
import Canon.Lemmas.Supplements.EtaleCohomology.Support

/-!
# Finite cohomology from an open cover

Let `G` be a bounded below complex of flasque functors on algebras. If elements of an algebra
generate the unit ideal and if the cohomology of `G` at the localisations at the products of these
elements is finite, so is the cohomology of `G` at the algebra.

## Main results

* `EtaleCohomology.hasFiniteClasses_of_span_eq_top`: finiteness from an open cover.
-/

universe u v

open CategoryTheory MonoidalCategory StatementNotions.EtaleCohomology
open StatementNotions.EtaleCohomology.FunctorComplex
open scoped TensorProduct

namespace Supplements.EtaleCohomology

variable {R : Type u} [CommRing R] {G : FunctorComplex.{v} (CommAlgCat.{u} R)}

section Support

variable {Q : ObjectProperty (CommAlgCat.{u} R)} (hQ : Q ≤ HasFiniteClasses G) {l : List R}
  (hl : ∀ x ∈ l, ∀ A, Q A → Q (A ⊗ .of R (Localization.Away x))) {A : CommAlgCat.{u} R}

include hQ hl

/-- If the cohomology of an algebra and of its localisations is finite, so is the cohomology with
support. -/
theorem HasFiniteClasses.support (hA : Q A) : HasFiniteClasses (support G l) A := by
  induction l generalizing A with
  | nil => exact hQ A hA
  | cons x l ih =>
    rw [List.forall_mem_cons] at hl
    exact (ih hl.2 hA).cone _ (ih hl.2 (hl.1 A hA))

/-- If the cohomology with support and that of the localisations is finite, so is the cohomology of
the algebra. -/
theorem HasFiniteClasses.of_support (hA : ∀ x ∈ l, Q (A ⊗ .of R (Localization.Away x)))
    (h : HasFiniteClasses (EtaleCohomology.support G l) A) : HasFiniteClasses G A := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    rw [List.forall_mem_cons] at hl hA
    exact ih hl.2 hA.2 (.of_cone _ h (.support hQ hl.2 hA.1))

end Support

theorem IsBoundedFlasque.restrictScalars (hG : IsBoundedFlasque G) (E : Type u) [CommRing E]
    [Algebra R E] : IsBoundedFlasque (G.restrictScalars E) where
  isFlasque n := (hG.isFlasque n).restrictScalars E
  exists_eq_zero := hG.2.imp fun _ h n hn _ x ↦ h n hn _ x

theorem hasFiniteClasses_restrictScalars_iff {E A : Type u} [CommRing E] [CommRing A] [Algebra R E]
    [Algebra R A] [Algebra E A] [IsScalarTower R E A] :
    HasFiniteClasses (G.restrictScalars E) (.of E A) ↔ HasFiniteClasses G (.of R A) :=
  ⟨fun h ↦ .of_iso ⟨h.1, h.2⟩ (restrictScalarsIso E A), fun h ↦
    have h := h.of_iso (restrictScalarsIso E A).symm
    ⟨h.1, h.2⟩⟩

/-- **Finiteness from an open cover**: if elements of an algebra generate the unit ideal and if the
cohomology of the localisations at their products is finite, so is the cohomology of the algebra. -/
theorem hasFiniteClasses_of_span_eq_top (hG : IsBoundedFlasque G) {E : Type u} [CommRing E]
    [Algebra R E] {s M : Set E} (hs : s.Finite) (hs' : Ideal.span s = ⊤) (hsM : s ⊆ M)
    (hM : ∀ a ∈ M, ∀ x ∈ s, a * x ∈ M)
    (h : ∀ a ∈ M, HasFiniteClasses G (.of R (Localization.Away a))) :
    HasFiniteClasses G (.of R E) := by
  obtain ⟨l, rfl⟩ : ∃ l : List E, s = {x | x ∈ l} := ⟨hs.toFinset.toList, by simp⟩
  let Q : ObjectProperty (CommAlgCat.{u} E) := fun A ↦ ∃ a ∈ M, IsLocalization.Away a A
  have hQ : Q ≤ HasFiniteClasses (G.restrictScalars E) := fun A ⟨a, ha, _⟩ ↦
    (hasFiniteClasses_restrictScalars_iff.2 (h a ha)).of_iso
      (CommAlgCat.isoMk (IsLocalization.algEquiv (.powers a) _ A))
  exact hasFiniteClasses_restrictScalars_iff.1 (.of_support hQ
    (fun x hx A ⟨a, ha, _⟩ ↦ ⟨a * x, hM a ha x hx, .mul' A (A ⊗[E] Localization.Away x) a x⟩)
    (fun x hx ↦ ⟨x, hsM hx, .tensor (S := E) x (Localization.Away x)⟩)
    (isExact_support (hG.restrictScalars E) (by simpa using hs')).hasFiniteClasses)

end Supplements.EtaleCohomology
