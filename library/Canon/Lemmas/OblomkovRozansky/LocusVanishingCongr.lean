/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.LocusOperator
import Canon.Lemmas.OblomkovRozansky.Resolution

/-!
# Subsets with the same vanishing invariant functions

The forms on an invariant subset only depend on the invariant functions vanishing there: two
subsets with the same ones have the same forms, as modules with torus action and differential.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `MatrixFactorization.BorelSpace.locusCongr`: the equivalence of the forms.
* `MatrixFactorization.BorelSpace.isAcyclicMap_locusCongr`: it is an acyclic map of modules.
-/

noncomputable section

open OblomkovRozansky TensorProduct

namespace MatrixFactorization.BorelSpace

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {Z Z' : SubMulAction (EquivGroup G n ℓ) S.Point} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- If the invariant functions vanishing on `Z` vanish on `Z'`, so do the forms. -/
theorem vanishingForms_le_of_vanishing
    (h : ∀ a ∈ S.leftInvariants, (∀ z ∈ Z, a z = 0) → ∀ z ∈ Z', a z = 0) :
    S.vanishingForms Z V ≤ S.vanishingForms Z' V := fun _ hx =>
  vanishingForms_induction (fun _ _ => add_mem) (zero_mem _)
    (fun ω v hω => tmul_mem_vanishingForms
      (fun T => h _ (regularMaps_complex.1 (ω.coeff_mem T)) (hω T)) v) hx

variable (h : ∀ a ∈ S.leftInvariants, (∀ z ∈ Z, a z = 0) ↔ ∀ z ∈ Z', a z = 0)

variable (V) in
/-- The forms on two subsets with the same vanishing invariant functions. -/
def locusCongr : S.LocusForms Z V ≃ₗ[ℂ] S.LocusForms Z' V :=
  (Submodule.quotEquivOfEq _ _ (le_antisymm
    (vanishingForms_le_of_vanishing fun a ha => (h a ha).1)
    (vanishingForms_le_of_vanishing fun a ha => (h a ha).2))).restrictScalars ℂ

/-- The equivalence is an acyclic map of modules. -/
theorem isAcyclicMap_locusCongr (F : S.Point → ℂ)
    (ρ : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ V) :
    EquivariantFactorization.IsAcyclicMap F (S.locusAction Z ρ) (S.locusAction Z' ρ)
      (S.locusOperator Z 0) (S.locusOperator Z' 0) (locusCongr V h).toLinearMap := by
  refine .of_bijective ⟨fun ω y => ?_, fun y => ?_, fun s y => ?_⟩ (locusCongr V h).bijective
  all_goals obtain ⟨x, rfl⟩ := (S.vanishingForms Z V).mkQ_surjective y
  · rfl
  · rfl
  · simp only [MonoidHom.one_apply, Units.val_one, one_smul]
    rfl

end MatrixFactorization.BorelSpace
