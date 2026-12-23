/-
The signs of gluings.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.Parity
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.SeamField

/-!
# The signs of gluings

The outward fields against which the closings of two manifolds are read glue to a field of their
gluing, run along the seams.  A sign belongs to a linear gluing when it compares this field with
the one against which the closings of the glued manifold are read: every closing of the glued
manifold has against the glued field that sign times its own.  So signs of zeros, read against
these fields, multiply under gluing up to the sign of the gluing.

## Main definitions

* `SeibergWitten.TorsionSide.TorusGluing.gluedField`: the glued field.
* `SeibergWitten.TorsionSide.TorusGluing.HasSign`: the signs of a gluing.

## Main results

* `SeibergWitten.TorsionSide.TorusGluing.HasSign.fieldSign_gluedField`: its defining property.
* `SeibergWitten.TorsionSide.TorusGluing.HasSign.unique`: a gluing has at most one sign.
* `SeibergWitten.TorsionSide.TorusGluing.exists_hasSign_iff`: it has one as soon as two closings
  compare the fields in one way.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace SeibergWitten.TorsionSide

namespace TorusGluing

variable {E₁ E₂ M : TorusManifold} (f : TorusGluing E₁ E₂ M)

/-- The chosen fields of the two factors, glued along the seams. -/
def gluedField (h₁ : ∃ Q : E₁.OutwardField, Q.bound ≤ -1)
    (h₂ : ∃ Q : E₂.OutwardField, Q.bound ≤ -1) : M.OutwardField :=
  f.seamField h₁.choose h₂.choose h₁.choose_spec h₂.choose_spec

/-- The gluing is linear, both factors have outward fields, and `σ` compares, in every closing of
the glued manifold, the sign against the glued field with the sign of the closing. -/
def HasSign (σ : ℤˣ) : Prop :=
  f.IsLinear ∧ ∃ (h₁ : ∃ Q : E₁.OutwardField, Q.bound ≤ -1)
    (h₂ : ∃ Q : E₂.OutwardField, Q.bound ≤ -1),
    ∀ κ : M.Closing, κ.fieldSign (f.gluedField h₁ h₂) = σ * κ.sign

variable {f}

/-- A gluing with a sign is linear. -/
theorem HasSign.isLinear {σ : ℤˣ} (h : f.HasSign σ) : f.IsLinear :=
  h.1

/-- **The defining property of the sign of a gluing.** -/
theorem HasSign.fieldSign_gluedField {σ : ℤˣ} (h : f.HasSign σ)
    (h₁ : ∃ Q : E₁.OutwardField, Q.bound ≤ -1) (h₂ : ∃ Q : E₂.OutwardField, Q.bound ≤ -1)
    (κ : M.Closing) : κ.fieldSign (f.gluedField h₁ h₂) = σ * κ.sign := by
  obtain ⟨-, _, _, hκ⟩ := h
  exact hκ κ

/-- The first factor of a gluing with a sign has an outward field. -/
theorem HasSign.exists_field₁ {σ : ℤˣ} (h : f.HasSign σ) :
    ∃ Q : E₁.OutwardField, Q.bound ≤ -1 :=
  h.2.choose

/-- The second factor of a gluing with a sign has an outward field. -/
theorem HasSign.exists_field₂ {σ : ℤˣ} (h : f.HasSign σ) :
    ∃ Q : E₂.OutwardField, Q.bound ≤ -1 :=
  h.2.choose_spec.choose

/-- The sign is read from any one closing. -/
theorem HasSign.eq_mul {σ : ℤˣ} (h : f.HasSign σ) (κ : M.Closing) :
    σ = κ.fieldSign (f.gluedField h.exists_field₁ h.exists_field₂) * κ.sign := by
  rw [h.fieldSign_gluedField, mul_assoc, Int.units_mul_self, mul_one]

/-- A gluing has at most one sign. -/
theorem HasSign.unique {σ σ' : ℤˣ} (h : f.HasSign σ) (h' : f.HasSign σ') : σ = σ' := by
  obtain ⟨κ⟩ := M.nonempty_closing
  exact mul_right_cancel ((h.fieldSign_gluedField h.exists_field₁ h.exists_field₂ κ).symm.trans
    (h'.fieldSign_gluedField h.exists_field₁ h.exists_field₂ κ))

variable (f) in
/-- **A linear gluing has a sign exactly when all closings compare the fields in one way.** -/
theorem exists_hasSign_iff (hf : f.IsLinear) (h₁ : ∃ Q : E₁.OutwardField, Q.bound ≤ -1)
    (h₂ : ∃ Q : E₂.OutwardField, Q.bound ≤ -1) :
    (∃ σ, f.HasSign σ) ↔ ∀ κ κ' : M.Closing,
      κ.fieldSign (f.gluedField h₁ h₂) * κ'.sign = κ'.fieldSign (f.gluedField h₁ h₂) * κ.sign := by
  constructor
  · rintro ⟨σ, h⟩ κ κ'
    rw [h.fieldSign_gluedField h₁ h₂, h.fieldSign_gluedField h₁ h₂, mul_assoc, mul_assoc,
      mul_comm κ.sign]
  · intro h
    obtain ⟨κ⟩ := M.nonempty_closing
    refine ⟨κ.fieldSign (f.gluedField h₁ h₂) * κ.sign, hf, h₁, h₂, fun κ' => ?_⟩
    rw [mul_assoc, mul_comm κ.sign, ← mul_assoc, h κ κ', mul_assoc, Int.units_mul_self, mul_one]

end TorusGluing

end SeibergWitten.TorsionSide

end
