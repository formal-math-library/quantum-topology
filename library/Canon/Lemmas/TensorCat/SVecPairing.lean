/-
Pairings of super vector spaces that satisfy a zigzag identity.
-/
import Canon.Lemmas.TensorCat.SVecInvolution

/-!
# Pairings of super vector spaces

One zigzag identity makes a pairing of super vector spaces non-degenerate on one side.

## Main results

* `TensorCat.SVec.eq_zero_of_zigzag`: the pairing is non-degenerate on one side.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

noncomputable section

namespace TensorCat.SVec

variable {X Y : SVec.1} {c : 𝟙_ SVec.1 ⟶ X ⊗ Y} {e : Y ⊗ X ⟶ 𝟙_ SVec.1}

/-- A pairing that satisfies one zigzag identity is non-degenerate on one side. -/
theorem eq_zero_of_zigzag (h : c ▷ X ≫ (α_ X Y X).hom ≫ X ◁ e = (λ_ X).hom ≫ (ρ_ X).inv)
    {x : X.V} (hx : ∀ y : Y.V, e.hom.hom.hom (y ⊗ₜ[ℂ] x) = 0) : x = 0 := by
  have h₀ : (X ◁ e).hom.hom.hom ∘ₗ (α_ X Y X).hom.hom.hom.hom ∘ₗ
      (TensorProduct.mk ℂ (X.V ⊗[ℂ] Y.V) X.V).flip x = 0 := TensorProduct.ext' fun a b =>
    (congrArg (fun r : ℂ => a ⊗ₜ[ℂ] r) (hx b)).trans (TensorProduct.tmul_zero _ a)
  have h₁ := congrArg (fun f : 𝟙_ SVec.1 ⊗ X ⟶ X => f.hom.hom.hom ((1 : ℂ) ⊗ₜ[ℂ] x))
    (congrArg (· ≫ (ρ_ X).hom) h)
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h₁
  refine (one_smul ℂ x).symm.trans (h₁.symm.trans ?_)
  exact (congrArg (ρ_ X).hom.hom.hom.hom (LinearMap.congr_fun h₀ (c.hom.hom.hom (1 : ℂ)))).trans
    (map_zero _)

end TensorCat.SVec
