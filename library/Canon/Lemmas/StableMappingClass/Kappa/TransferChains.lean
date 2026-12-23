/-
Transfers given by equivariant maps of the induced complexes.
-/
import Canon.Lemmas.StableMappingClass.FibreIntegral.Existence

/-!
# Transfers from maps of induced complexes

A map of complexes from the bar complex of the base to the induced complex two degrees up that
starts at cycles gives a transfer on the chains of the fibre, with the pull-backs as its values.

## Main definitions and results

* `StableMappingClass.homChains`: the chains of a map, `isTransfer_homChains`.
-/

universe u

open CategoryTheory Finsupp Rep groupCohomology

noncomputable section

namespace StableMappingClass

variable {k G E : Type u} [CommRing k] [Group G] [Group E] {p : E →* G}
  (φ : ∀ n, Rep.free k G (Fin n → G) ⟶ Rep.free k G (Fin (n + 2) → E))

/-- The chains of the fibre of a family of equivariant maps. -/
def homChains (n : ℕ) (g : Fin n → G) : FibreChain k G E (n + 2) :=
  (toInduced k G E (n + 2)).symm ((φ n).hom (gen k g))

omit [Group E] in
/-- The value of a cochain on the chains is the pull-back. -/
theorem chainEval_homChains {n : ℕ} (f : (Fin (n + 2) → E) → k) (g : Fin n → G) :
    chainEval f (homChains φ n g) = pullCochain (φ n) f g := by
  rw [← evalChain_toInduced, homChains, LinearEquiv.apply_symm_apply]
  rfl

/-- **The chains form a transfer.** -/
theorem isTransfer_homChains (h₀ : φ 0 ≫ inducedBarD k p 1 = 0)
    (h : ∀ n, φ (n + 1) ≫ inducedBarD k p (n + 2) = barComplex.d k G n ≫ φ n) :
    IsTransfer p (homChains φ) := by
  have hT : ∀ n g, toInduced k G E (n + 2) (homChains φ n g) = (φ n).hom (gen k g) := fun n g =>
    (toInduced k G E (n + 2)).apply_symm_apply _
  refine ⟨fun g => ?_, fun n g => ?_⟩
  · apply (toInduced k G E 1).injective
    rw [toInduced_fibreBoundary, hT, map_zero]
    exact congrArg (fun ψ : Rep.free k G (Fin 0 → G) ⟶ Rep.free k G (Fin 1 → E) =>
      ψ.hom (gen k g)) h₀
  · apply (toInduced k G E (n + 2)).injective
    rw [toInduced_fibreBoundary, hT, map_add, map_sum, toInduced_translate, hT]
    refine (congrArg (fun ψ : Rep.free k G (Fin (n + 1) → G) ⟶ Rep.free k G (Fin (n + 2) → E) =>
      ψ.hom (gen k g)) (h n)).trans ?_
    refine (congrArg (φ n).hom (barComplex.d_single (k := k) n g)).trans ?_
    rw [map_add, map_sum, hom_single, one_smul]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
    rw [map_smul, hT, hom_single, map_one]
    rfl

end StableMappingClass
