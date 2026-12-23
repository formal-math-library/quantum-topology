/-
Rational singular cochains with complex values.
-/
import Canon.Lemmas.Duality.RelativeRationalClasses

/-!
# Complex values of rational cochains

A rational singular cochain has complex values.  This commutes with the coboundary and keeps the
chains on which the cochain vanishes.

## Main definitions

* `FarTopology.Rho.complexCochain`: the complex cochain of a rational one.
-/

open AlgebraicTopology

noncomputable section

namespace FarTopology.Rho

variable {W : Type} [TopologicalSpace W]

/-- A rational cochain with complex values. -/
abbrev complexCochain {k : ℕ} (τ : singularCochain W ℚ k) : singularCochain W ℂ k :=
  (Rat.castHom ℂ).toAddMonoidHom ∘ τ

/-- The coboundary commutes with taking complex values. -/
theorem singularCoboundary_complexCochain {k : ℕ} (τ : singularCochain W ℚ k) :
    singularCoboundary ℂ W ℂ k (complexCochain τ) =
      complexCochain (singularCoboundary ℚ W ℚ k τ) :=
  singularCoboundary_comp_addMonoidHom_ringChange ℚ ℂ _ τ

/-- Vanishing is kept on taking complex values. -/
theorem isVanishingOn_complexCochain {k : ℕ} {τ : singularCochain W ℚ k} {S : Set W}
    (h : IsVanishingOn τ S) : IsVanishingOn (complexCochain τ) S := fun σ hσ => by
  simp [h σ hσ]

end FarTopology.Rho
