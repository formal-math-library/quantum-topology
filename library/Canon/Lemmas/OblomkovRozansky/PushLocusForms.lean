/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.PushInvariantForms
import Canon.Lemmas.OblomkovRozansky.VanishingForms

/-!
# Forms on a locus fixed by the torus of a forgotten copy

Along a projection that forgets one copy of the Borel subgroup, the forms on an invariant subset
upstairs that the torus of that copy fixes are a module over the invariant forms downstairs, by
pulling these back, and so they are the invariant part of the forms on the subset in the same
sense as the free module of a pushed factorisation is that of the free module upstairs.

## Main definitions

* `MatrixFactorization.BorelSpace.Projection.locusInvariants`, `locusInvariantsAction`.

## Main results

* `MatrixFactorization.BorelSpace.Projection.isFixedPart_locusInvariants`.
-/

noncomputable section

open TensorProduct

namespace MatrixFactorization.BorelSpace.Projection

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
  {S' : BorelSpace G R₀ n (ℓ + 1)} {S : BorelSpace G R₀ n ℓ} (P : Projection S' S)
  (Z : SubMulAction (EquivGroup G n (ℓ + 1)) S'.Point) {V : Type*} [AddCommGroup V] [Module ℂ V]
  (ρ : ScaledTorus n (ℓ + 1) × ℤˣ →* Module.End ℂ V)

/-- The forms on `Z` that the torus of the forgotten copy fixes. -/
abbrev locusInvariants : Submodule ℂ (S'.LocusForms Z V) :=
  weightVectors ((S'.locusAction Z ρ).comp
    ((MonoidHom.inl (ScaledTorus n (ℓ + 1)) ℤˣ).comp (copyTorusHom n P.copy))) 1

/-- Pulled back invariant forms keep the fixed forms fixed. -/
theorem invariantComap_smul_mem_locusInvariants (ω : S.InvariantForms) {x : S'.LocusForms Z V}
    (hx : x ∈ P.locusInvariants Z ρ) :
    P.toMorphism.invariantComap ω • x ∈ P.locusInvariants Z ρ := fun c => by
  have h := hx c
  simp only [MonoidHom.one_apply, one_smul, MonoidHom.comp_apply] at h ⊢
  rw [locusAction_smul, h]
  exact congrArg (· • x) (P.invariantAction_copyTorusHom_invariantComap c ω)

instance : SMul S.InvariantForms (P.locusInvariants Z ρ) :=
  ⟨fun ω x => ⟨P.toMorphism.invariantComap ω • x.1,
    P.invariantComap_smul_mem_locusInvariants Z ρ ω x.2⟩⟩

/-- The scalars act through their pull back. -/
@[simp]
theorem coe_smul_locusInvariants (ω : S.InvariantForms) (x : P.locusInvariants Z ρ) :
    ((ω • x : P.locusInvariants Z ρ) : S'.LocusForms Z V) =
      P.toMorphism.invariantComap ω • (x : S'.LocusForms Z V) :=
  rfl

instance : Module S.InvariantForms (P.locusInvariants Z ρ) where
  one_smul x := Subtype.ext <| by simp
  mul_smul ω ω' x := Subtype.ext <| by simp [mul_smul]
  smul_zero ω := Subtype.ext <| by simp
  smul_add ω x y := Subtype.ext <| by simp
  add_smul ω ω' x := Subtype.ext <| by simp [add_smul]
  zero_smul x := Subtype.ext <| by simp

instance : IsScalarTower ℂ S.InvariantForms (P.locusInvariants Z ρ) :=
  ⟨fun c ω x => Subtype.ext <| by simp⟩

/-- The torus of the other copies and the parity on the fixed forms. -/
def locusInvariantsAction : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ (P.locusInvariants Z ρ) :=
  OblomkovRozansky.fixedAction (S'.locusAction Z ρ)
    ((extendTorus n P.copy).prodMap (MonoidHom.id ℤˣ))
    ((MonoidHom.inl (ScaledTorus n (ℓ + 1)) ℤˣ).comp (copyTorusHom n P.copy))
    fun _ _ => Commute.all _ _

/-- **The locus bridge.** The fixed forms on `Z` are the invariant part of the forms on `Z`. -/
theorem isFixedPart_locusInvariants :
    OblomkovRozansky.IsFixedPart P.toMorphism.invariantComap
      ((extendTorus n P.copy).prodMap (MonoidHom.id ℤˣ))
      ((MonoidHom.inl (ScaledTorus n (ℓ + 1)) ℤˣ).comp (copyTorusHom n P.copy))
      (P.locusInvariantsAction Z ρ) (S'.locusAction Z ρ) (P.locusInvariants Z ρ).subtype :=
  OblomkovRozansky.isFixedPart_subtype (P.coe_smul_locusInvariants Z ρ) _

end MatrixFactorization.BorelSpace.Projection

end
