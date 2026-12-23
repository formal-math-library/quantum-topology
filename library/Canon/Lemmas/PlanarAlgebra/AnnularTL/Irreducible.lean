import Canon.PlanarAlgebra.AnnularTL.SubfactorAction
import Mathlib.Order.Minimal

/-!
# Irreducible modules for annular tangles

* `PlanarAlgebraB.Presentation.isIrreducibleAnnularSubmodule_iff_minimal`: an irreducible submodule
  is a minimal nonzero one.
-/

namespace PlanarAlgebraB.Presentation

variable {L : ℕ → Type*} {K : Type*} [CommRing K] {P : ℕ → Type*} [∀ k, Ring (P k)]
  [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- **Irreducible submodules are the minimal nonzero ones.** -/
theorem isIrreducibleAnnularSubmodule_iff_minimal (Φ : Presentation K L P incl)
    (W : ∀ a, Submodule K (Φ.levelSpace a)) :
    Φ.IsIrreducibleAnnularSubmodule W ↔ Minimal (fun U => Φ.IsAnnularSubmodule U ∧ U ≠ ⊥) W := by
  have h0 : ∀ U : ∀ a, Submodule K (Φ.levelSpace a), U = ⊥ ↔ ∀ a, U a = ⊥ := fun U => funext_iff
  constructor
  · rintro ⟨hW, ⟨a, ha⟩, h⟩
    exact ⟨⟨hW, fun h => ha (congrFun h a)⟩, fun U hU hUW =>
      ((h U hU.1 hUW).resolve_left fun h => hU.2 ((h0 U).2 h)).ge⟩
  · rintro ⟨⟨hW, h1⟩, h⟩
    exact ⟨hW, not_forall.1 fun h => h1 ((h0 W).2 h), fun U hU hUW => or_iff_not_imp_left.2
      fun h2 => le_antisymm hUW (h ⟨hU, fun h => h2 ((h0 U).1 h)⟩ hUW)⟩

end PlanarAlgebraB.Presentation
