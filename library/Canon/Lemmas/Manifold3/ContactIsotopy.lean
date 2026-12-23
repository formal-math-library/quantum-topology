/-
Isotopic contact structures are those that an isotopy of the manifold carries to each other.
-/
import Canon.Lemmas.ContactOpenBook.Existence
import Canon.Lemmas.FloerTheory.ContactIsotopy.Supporting
import Canon.Lemmas.Manifold3.ContactPullback
import Canon.Lemmas.Manifold3.GrayStability

/-!
# Isotopy of contact structures

By Gray's theorem two positive contact structures on a closed three-manifold are homotopic through
contact structures if and only if an isotopy of the manifold carries one to the other.

## Main result

* `Manifold3.isContactIsotopic_iff_exists_isotopy`
-/

open scoped Manifold ContDiff

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  {α β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- **Gray's theorem.**  The contact structures of `α` and `β` are isotopic if and only if an
isotopy `φ` of the manifold carries the one to the other: `(φ 1)^* β` is a positive multiple of
`α`. -/
theorem isContactIsotopic_iff_exists_isotopy (hα : IsContactForm o α) (hβ : IsContactForm o β) :
    IsContactIsotopic o α β ↔
      ∃ φ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Manifold.IsCompactlySupportedIsotopy (𝓡 3) φ ∧
        ∃ g : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧ (∀ x, 0 < g x) ∧
          Manifold.pullback (𝓡 3) (𝓡 3) (φ 1) β = fun x => g x • α x := by
  refine ⟨exists_isotopy_pullback_eq_smul, ?_⟩
  rintro ⟨φ, hφ, g, hg, hg0, h⟩
  exact FloerTheory.ContactIsotopy.isContactIsotopic_trans
    (ContactOpenBook.isContactIsotopic_smul hα hg hg0)
    (h ▸ FloerTheory.ContactIsotopy.isContactIsotopic_symm (isContactIsotopic_pullback hφ hβ))

end Manifold3
