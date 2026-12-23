/-
Gluing two solid tori onto an annulus times the circle to make the three-sphere.
-/
import Canon.Lemmas.Manifold3.DehnFillingAnnulus

/-!
# Two solid tori on an annulus times the circle

* `Manifold3.det_eq_one_or_neg_one_of_via`: if two solid tori attached to a copy of
  `annulus × S¹` with the slopes `(β₁, α₁)` and `(β₂, α₂)` give a space homeomorphic to the
  three-sphere, then `α₁ β₂ - α₂ β₁ = ± 1`.
-/

namespace Manifold3

open Set Metric Topology AnnulusFilling

variable {N Y : Type*} [TopologicalSpace N] [TopologicalSpace Y]

/-- Gluing maps that attach solid tori to a copy of the thickened torus along its two boundary
tori give the three-sphere only for slopes with determinant `± 1`. -/
theorem det_eq_one_or_neg_one_of_via (e : N ≃ₜ annulus × Circle) {j : N → Y}
    {T : Fin 2 → Set N} {c : Fin 2 → Circle → N} (h : IsDehnFillingVia j T c)
    (f : Y ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (α₁ β₁ α₂ β₂ : ℤ)
    (hT₀ : e '' T 0 = {x | ‖(x.1 : ℂ)‖ = 2}) (hT₁ : e '' T 1 = {x | ‖(x.1 : ℂ)‖ = 1 / 4})
    (hc₀ : ∀ t : Circle,
      ((e (c 0 t)).1 : ℂ) = 2 * ((t ^ β₁ : Circle) : ℂ) ∧ (e (c 0 t)).2 = t ^ α₁)
    (hc₁ : ∀ t : Circle,
      ((e (c 1 t)).1 : ℂ) = 1 / 4 * ((t ^ β₂ : Circle) : ℂ) ∧ (e (c 1 t)).2 = t ^ α₂) :
    α₁ * β₂ - α₂ * β₁ = 1 ∨ α₁ * β₂ - α₂ * β₁ = -1 := by
  obtain ⟨g, hg⟩ := h
  have hfill := (hg.of_homeomorph e).isDehnFilling_of_subset_boundary
    isTopologicalManifold_annulus_prod_circle fun i => by
      rw [boundary_annulus_prod_circle]
      fin_cases i
      · exact fun x hx => Or.inl (hT₀ ▸ hx :)
      · exact fun x hx => Or.inr (hT₁ ▸ hx :)
  exact (isDehnFilling_annulus_pair_sphere_iff (Homeomorph.refl (annulus × Circle)) α₁ β₁ α₂ β₂
    hT₀ hT₁ hc₀ hc₁).1 (hfill.of_homeomorph_right f)

end Manifold3
