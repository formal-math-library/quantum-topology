/-
Smooth families of bijections of representations induce diffeomorphisms of their classes.
-/
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.Walker.BaseCase.Count

/-!
# Diffeomorphisms of the space of irreducible classes

A smooth family of bijections of the representations of a group in `SU(2)` that commute with
conjugation and preserve irreducibility induces a smooth family of diffeomorphisms of the manifold
of irreducible classes.  If one member is the identity, all of them preserve every orientation.

## Main results

* `ComparisonTheorems.Walker.exists_classDiffeomorph`
* `ComparisonTheorems.Walker.preserves_of_classDiffeomorph`
-/

open Matrix SU2Rep
open scoped Manifold ContDiff

namespace ComparisonTheorems.Walker

variable {G : Type*} [Group G] {n : ℕ} [HasTraceCharts G n]
  {f f' : ℝ → (G →* specialUnitaryGroup (Fin 2) ℂ) → G →* specialUnitaryGroup (Fin 2) ℂ}

/-- The class of the image under two maps of classes that come from maps of representations. -/
theorem classMap_comp_apply {G₁ G₂ G₃ : Type*} [Group G₁] [Group G₂] [Group G₃]
    {φ : irreducibleLocus G₁ → irreducibleLocus G₂} {v : irreducibleLocus G₂ → irreducibleLocus G₃}
    {k : (G₁ →* specialUnitaryGroup (Fin 2) ℂ) → G₂ →* specialUnitaryGroup (Fin 2) ℂ}
    {l : (G₂ →* specialUnitaryGroup (Fin 2) ℂ) → G₃ →* specialUnitaryGroup (Fin 2) ℂ}
    (hφ : ∀ σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G₁),
      (φ ⟨RepSpace.mk σ, hσ⟩).1 = RepSpace.mk (k σ))
    (hv : ∀ σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G₂),
      (v ⟨RepSpace.mk σ, hσ⟩).1 = RepSpace.mk (l σ))
    (σ : G₁ →* specialUnitaryGroup (Fin 2) ℂ) (hσ : RepSpace.mk σ ∈ irreducibleLocus G₁) :
    (v (φ ⟨RepSpace.mk σ, hσ⟩)).1 = RepSpace.mk (l (k σ)) := by
  have h : RepSpace.mk (k σ) ∈ irreducibleLocus G₂ := by
    rw [← hφ σ hσ]
    exact (φ _).2
  rw [show φ ⟨RepSpace.mk σ, hσ⟩ = ⟨RepSpace.mk (k σ), h⟩ from Subtype.ext (hφ σ hσ)]
  exact hv _ h

/-- **A smooth family of bijections of representations**, with the inverses `f' t`, induces a smooth
family of diffeomorphisms of the irreducible locus. -/
theorem exists_classDiffeomorph (hG : HasTangentCharts G n)
    (hf : ∀ γ : G, ∃ (k : ℕ) (δ : Fin k → G)
      (F : ℝ × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ F ∧ ∀ t σ, F (t, fun i p q => (σ (δ i)).1 p q) = fun p q => (f t σ γ).1 p q)
    (hf' : ∀ γ : G, ∃ (k : ℕ) (δ : Fin k → G)
      (F : ℝ × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ F ∧ ∀ t σ, F (t, fun i p q => (σ (δ i)).1 p q) = fun p q => (f' t σ γ).1 p q)
    (hconj : ∀ t k σ, f t (conj k σ) = conj k (f t σ))
    (hirr : ∀ t σ, SU2Rep.IsIrreducible σ → SU2Rep.IsIrreducible (f t σ))
    (hirr' : ∀ t σ, SU2Rep.IsIrreducible σ → SU2Rep.IsIrreducible (f' t σ))
    (hl : ∀ t σ, f' t (f t σ) = σ) (hr : ∀ t σ, f t (f' t σ) = σ) :
    ∃ ψ : ℝ → irreducibleLocus G ≃ₘ⟮𝓡 n, 𝓡 n⟯ irreducibleLocus G,
      (ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ fun z : ℝ × irreducibleLocus G => ψ z.1 z.2) ∧
        ∀ t σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G),
          (ψ t ⟨RepSpace.mk σ, hσ⟩).1 = RepSpace.mk (f t σ) := by
  have hconj' : ∀ t k σ, f' t (conj k σ) = conj k (f' t σ) := fun t k σ => by
    conv_lhs => rw [← hr t σ, ← hconj, hl]
  obtain ⟨F, hF⟩ := exists_classFamily hconj hirr
  obtain ⟨F', hF'⟩ := exists_classFamily hconj' hirr'
  have hFs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ F := contMDiff_classes hG hf hF
  have hFs' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ F' := contMDiff_classes hG hf' hF'
  have hlF : ∀ t x, F' (t, F (t, x)) = x := by
    rintro t ⟨-, σ, rfl, hσ⟩
    have h1 : F (t, ⟨RepSpace.mk σ, _, rfl, hσ⟩) = ⟨RepSpace.mk (f t σ), _, rfl, hirr t σ hσ⟩ :=
      Subtype.ext (hF t σ _)
    rw [h1]
    exact Subtype.ext ((hF' t _ _).trans (congrArg _ (hl t σ)))
  have hrF : ∀ t x, F (t, F' (t, x)) = x := by
    rintro t ⟨-, σ, rfl, hσ⟩
    have h1 : F' (t, ⟨RepSpace.mk σ, _, rfl, hσ⟩) = ⟨RepSpace.mk (f' t σ), _, rfl, hirr' t σ hσ⟩ :=
      Subtype.ext (hF' t σ _)
    rw [h1]
    exact Subtype.ext ((hF t _ _).trans (congrArg _ (hr t σ)))
  exact ⟨fun t => ⟨⟨fun x => F (t, x), fun x => F' (t, x), hlF t, hrF t⟩,
    hFs.comp (contMDiff_const.prodMk contMDiff_id),
    hFs'.comp (contMDiff_const.prodMk contMDiff_id)⟩, hFs, hF⟩

/-- If the member at time `0` of a smooth family of diffeomorphisms of the irreducible locus comes
from the identity, all members preserve orientations. -/
theorem preserves_of_classDiffeomorph {ψ : ℝ → irreducibleLocus G ≃ₘ⟮𝓡 n, 𝓡 n⟯ irreducibleLocus G}
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ fun z : ℝ × irreducibleLocus G => ψ z.1 z.2)
    (h : ∀ t σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G),
      (ψ t ⟨RepSpace.mk σ, hσ⟩).1 = RepSpace.mk (f t σ))
    (h0 : ∀ σ, f 0 σ = σ) (o : Manifold.Orientation (𝓡 n) (irreducibleLocus G)) (t : ℝ) :
    o.Preserves o (ψ t) := by
  refine o.preserves_of_diffeomorph_family ψ hψ (Diffeomorph.ext ?_) t
  rintro ⟨-, σ, rfl, hσ⟩
  exact Subtype.ext ((h 0 σ _).trans (congrArg _ (h0 σ)))

end ComparisonTheorems.Walker
