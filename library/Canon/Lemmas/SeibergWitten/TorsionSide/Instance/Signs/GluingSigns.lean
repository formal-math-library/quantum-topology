/-
Linear gluings have signs.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.GlueParity
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.Independence

/-!
# Linear gluings have signs

The product of two signs does not see the closing, so all closings of a glued manifold compare
the glued field with their own in one way.

## Main results

* `SeibergWitten.TorsionSide.TorusGluing.exists_hasSign`: **linear gluings have signs**.
-/

open scoped Manifold ContDiff
open Set Function Manifold

noncomputable section

namespace SeibergWitten.TorsionSide.TorusGluing

variable {E₁ E₂ M : TorusManifold} (f : TorusGluing E₁ E₂ M)

variable
  (hexc : ∀ {Y Y' : TorusManifold}, Y.numEnds = 0 → Y'.numEnds = 0 →
    ∀ (G : Y.carrier → Y'.carrier) (U K : Set Y.carrier), IsOpen U → InjOn G U →
    (∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G x) →
    (∀ x ∈ U, Y.orientation.PreservesAt Y'.orientation G x) → IsCompact K → K ⊆ U →
    ∀ (X₁ X₂ : Y.Field) (X₁' X₂' : Y'.Field),
    (∀ X ∈ [X₁, X₂], ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) Y.carrier)) ∧ ∀ x, X x ≠ 0) →
    (∀ X ∈ [X₁', X₂'], ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) Y'.carrier)) ∧ ∀ x, X x ≠ 0) →
    (∀ x ∉ K, X₁ x = X₂ x) → (∀ y ∉ G '' K, X₁' y = X₂' y) →
    (∀ x ∈ U, mfderiv (𝓡 3) (𝓡 3) G x (X₁ x) = X₁' (G x) ∧
      mfderiv (𝓡 3) (𝓡 3) G x (X₂ x) = X₂' (G x)) →
    Y.closedParity X₁ * Y.closedParity X₂ = Y'.closedParity X₁' * Y'.closedParity X₂')
include hexc

/-- **A linear gluing has a sign**, when both factors have outward fields. -/
theorem exists_hasSign (hf : f.IsLinear) (h₁ : ∃ Q : E₁.OutwardField, Q.bound ≤ -1)
    (h₂ : ∃ Q : E₂.OutwardField, Q.bound ≤ -1) : ∃ σ, f.HasSign σ := by
  have hM : ∃ Q : M.OutwardField, Q.bound ≤ -1 :=
    ⟨f.gluedField h₁ h₂, max_le h₁.choose_spec h₂.choose_spec⟩
  refine (f.exists_hasSign_iff hf h₁ h₂).2 fun κ κ' => ?_
  rw [κ.sign_eq_fieldSign hM, κ'.sign_eq_fieldSign hM]
  have h := κ.fieldSign_mul_fieldSign_eq hexc κ' (f.gluedField h₁ h₂) hM.choose
  have h' := congrArg (· * (κ'.fieldSign hM.choose * κ.fieldSign hM.choose)) h
  calc κ.fieldSign (f.gluedField h₁ h₂) * κ'.fieldSign hM.choose
      = κ.fieldSign (f.gluedField h₁ h₂) * κ.fieldSign hM.choose *
          (κ'.fieldSign hM.choose * κ.fieldSign hM.choose) := by
        rw [mul_mul_mul_comm, Int.units_mul_self, mul_one]
    _ = κ'.fieldSign (f.gluedField h₁ h₂) * κ'.fieldSign hM.choose *
          (κ'.fieldSign hM.choose * κ.fieldSign hM.choose) := h'
    _ = κ'.fieldSign (f.gluedField h₁ h₂) * κ.fieldSign hM.choose := by
        rw [mul_assoc, ← mul_assoc (κ'.fieldSign hM.choose), Int.units_mul_self, one_mul]

end SeibergWitten.TorsionSide.TorusGluing

end
