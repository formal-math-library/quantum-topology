/-
Affine forms under substitutions of the variables.
-/
import Canon.Lemmas.QHolonomic.Proper

/-!
# Affine forms under substitutions of the variables

An affine form on a lattice `ι → ℤ`, composed with a substitution of the variables
`ι → ι'`, is an affine form on `ι' → ℤ`.  This complements the closure properties of
`Canon.Lemmas.QHolonomic.Proper` (affine substitution in `q`-proper functions, substitution of
variables and summation in multisums).

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

namespace QHolonomic

variable {ι : Type*} {ι' : Type*}

/-- An affine form composed with a substitution of the variables is an affine form. -/
theorem IsAff.comp_reindex {f : (ι → ℤ) → ℤ} (hf : IsAff f) (ρ : ι → ι') :
    IsAff (fun y : ι' → ℤ => f (y ∘ ρ)) := by
  obtain ⟨ℓ, t, h⟩ := hf
  exact ⟨ℓ.comp (LinearMap.funLeft ℤ ℤ ρ).toAddMonoidHom, t, fun y => by
    beta_reduce
    rw [h]
    rfl⟩

end QHolonomic

end
