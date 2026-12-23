import Canon.Crystal.Tensor
import Canon.Lemmas.Links3.Proofs.Crystal.Basic

/-!
# Highest weight crystals, subcrystals and tensor products

The bijection `equivAbstract` between the two kinds of crystal over a root datum respects highest
weight crystals, subcrystals and tensor products.
-/

namespace Published3.Links.Crystal

variable {I X : Type*} [AddCommGroup X] {D : Canon.CartanDatum I} {R : Canon.RootDatum D X}
  {B B₁ B₂ : Type*} (C : Canon.Crystal R B)

/-- **Highest weight crystals** are the official ones. -/
theorem isHighestWeight_iff (μ : X) (b₀ : B) :
    C.IsHighestWeight μ b₀ ↔ (equivAbstract C).IsHighestWeight μ b₀ := by
  rw [Canon.Crystal.IsHighestWeight, isGeneratedBy_iff]
  rfl

/-- **Subcrystals.**  The crystal induced on a subset is the official one. -/
theorem equivAbstract_restrict (s : Set B) :
    equivAbstract (C.restrict s) = (equivAbstract C).restrict s := rfl

/-- **Tensor products** are the official ones. -/
theorem equivAbstract_tensor (C₁ : Canon.Crystal R B₁) (C₂ : Canon.Crystal R B₂) :
    equivAbstract (C₁.tensor C₂) = (equivAbstract C₁).tensor (equivAbstract C₂) := rfl

end Published3.Links.Crystal
