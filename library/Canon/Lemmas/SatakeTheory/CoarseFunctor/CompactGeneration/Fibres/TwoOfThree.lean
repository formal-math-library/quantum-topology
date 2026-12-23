import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Quasi-isomorphisms between short exact sequences of complexes

A map of short exact sequences of complexes that is a quasi-isomorphism on two of the three terms
is one on the third.  Mathlib has the case of the last term.

## Main results

* `SatakeTheory.CoarseFunctor.Fibres.quasiIso_τ₁`: the first term.
* `SatakeTheory.CoarseFunctor.Fibres.quasiIso_τ₂`: the middle term.
* `SatakeTheory.CoarseFunctor.Fibres.quasiIso_f`: injections with acyclic cokernel.
-/

open CategoryTheory Abelian ComposableArrows HomologicalComplex HomologicalComplex.HomologySequence

namespace SatakeTheory.CoarseFunctor.Fibres

variable {C ι : Type*} [Category* C] [Abelian C] {c : ComplexShape ι}
  {S₁ S₂ : ShortComplex (HomologicalComplex C c)} (φ : S₁ ⟶ S₂)
  (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact)

include hS₁ hS₂

/-- The first of three maps is a quasi-isomorphism if the others are. -/
theorem quasiIso_τ₁ (h₂ : QuasiIso φ.τ₂) (h₃ : QuasiIso φ.τ₃) : QuasiIso φ.τ₁ := by
  have e₂ (i : ι) : IsIso (homologyMap φ.τ₂ i) := inferInstance
  have e₃ (i : ι) : IsIso (homologyMap φ.τ₃ i) := inferInstance
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  by_cases hi : ∃ j, c.Rel j i
  · obtain ⟨j, hij⟩ := hi
    exact isIso_of_epi_of_isIso_of_isIso_of_mono' (k := 1) (by omega)
      (composableArrows₅_exact hS₁ j i hij) (composableArrows₅_exact hS₂ j i hij)
      (mapComposableArrows₅ φ hS₁ hS₂ j i hij) 1 2 3 4 5 rfl rfl rfl rfl rfl
      (e₂ j).epi_of_iso (e₃ j) (e₂ i) (e₃ i).mono_of_iso
  · have := hS₁.mono_f
    have := hS₂.mono_f
    exact isIso_of_isIso_of_mono (mapComposableArrows₂ φ i) (composableArrows₂_exact hS₁ i)
      (composableArrows₂_exact hS₂ i)
      (mono_homologyMap_of_mono_of_not_rel S₁.f i (by simpa using hi))
      (mono_homologyMap_of_mono_of_not_rel S₂.f i (by simpa using hi))
      (e₂ i) (e₃ i).mono_of_iso

/-- The middle one of three maps is a quasi-isomorphism if the others are. -/
theorem quasiIso_τ₂ (h₁ : QuasiIso φ.τ₁) (h₃ : QuasiIso φ.τ₃) : QuasiIso φ.τ₂ := by
  have e₁ (i : ι) : IsIso (homologyMap φ.τ₁ i) := inferInstance
  have e₃ (i : ι) : IsIso (homologyMap φ.τ₃ i) := inferInstance
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hm : Mono (homologyMap φ.τ₂ i) := by
    by_cases hi : ∃ j, c.Rel j i
    · obtain ⟨j, hij⟩ := hi
      exact mono_of_epi_of_mono_of_mono'' (k := 2) (by omega)
        (composableArrows₅_exact hS₁ j i hij) (composableArrows₅_exact hS₂ j i hij)
        (mapComposableArrows₅ φ hS₁ hS₂ j i hij) 2 3 4 5 rfl rfl rfl rfl
        (e₃ j).epi_of_iso (e₁ i).mono_of_iso (e₃ i).mono_of_iso
    · have := hS₂.mono_f
      exact mono_of_mono_of_mono_of_mono (mapComposableArrows₂ φ i) (composableArrows₂_exact hS₁ i)
        (mono_homologyMap_of_mono_of_not_rel S₂.f i (by simpa using hi))
        (e₁ i).mono_of_iso (e₃ i).mono_of_iso
  have he : Epi (homologyMap φ.τ₂ i) := by
    by_cases hi : ∃ j, c.Rel i j
    · obtain ⟨j, hij⟩ := hi
      exact epi_of_epi_of_epi_of_mono'' (k := 0) (by omega)
        (composableArrows₅_exact hS₁ i j hij) (composableArrows₅_exact hS₂ i j hij)
        (mapComposableArrows₅ φ hS₁ hS₂ i j hij) 0 1 2 3 rfl rfl rfl rfl
        (e₁ i).epi_of_iso (e₃ i).epi_of_iso (e₁ j).mono_of_iso
    · have := hS₁.epi_g
      exact epi_of_epi_of_epi_of_epi (mapComposableArrows₂ φ i) (composableArrows₂_exact hS₂ i)
        (epi_homologyMap_of_epi_of_not_rel S₁.g i (by simpa using hi))
        (e₁ i).epi_of_iso (e₃ i).epi_of_iso
  exact isIso_of_mono_of_epi _

omit hS₂ in
/-- An injection with acyclic cokernel is a quasi-isomorphism. -/
theorem quasiIso_f (h : S₁.X₃.Acyclic) : QuasiIso S₁.f := by
  have h₀ (i : ι) : Limits.IsZero (S₁.X₃.homology i) :=
    (exactAt_iff_isZero_homology _ i).1 (h i)
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have : Epi (homologyMap S₁.f i) := (hS₁.homology_exact₂ i).epi_f ((h₀ i).eq_of_tgt _ _)
  have : Mono (homologyMap S₁.f i) := by
    by_cases hi : ∃ j, c.Rel j i
    · obtain ⟨j, hij⟩ := hi
      exact (hS₁.homology_exact₁ j i hij).mono_g ((h₀ j).eq_of_src _ _)
    · have := hS₁.mono_f
      exact mono_homologyMap_of_mono_of_not_rel S₁.f i (by simpa using hi)
  exact isIso_of_mono_of_epi _

end SatakeTheory.CoarseFunctor.Fibres
