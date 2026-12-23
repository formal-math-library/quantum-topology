import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.ExchangeRelations
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.Rebracketing

/-!
# Maps between tensor powers and the braid operators

A linear map between tensor powers that carries the actions at some places to the actions at
others, and the exchange to an exchange, carries chords and braid operators along.

## Main results

* `Canon.FiniteType.KZ.comp_assocBraidFrom`: braid operators are carried along.
-/

open scoped TensorProduct
open Function

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.FiniteType.KZ

universe u

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] {V : Type u} [AddCommGroup V] [Module ℂ V]
  [LieRingModule g V] [LieModule ℂ g V] {n : ℕ} {t : g ⊗[ℂ] g}

section Naturality

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [LieRingModule g W] [LieModule ℂ g W] {m : ℕ}
  {X : (⨂[ℂ] _ : Fin n, V) →ₗ[ℂ] ⨂[ℂ] _ : Fin m, W}

/-- A map that carries the actions at two places to those at two others carries the chord. -/
theorem comp_chord (t : g ⊗[ℂ] g) {a b : Fin n} {a' b' : Fin m}
    (ha : ∀ y, X ∘ₗ placeLie g V a y = placeLie g W a' y ∘ₗ X)
    (hb : ∀ y, X ∘ₗ placeLie g V b y = placeLie g W b' y ∘ₗ X) (h : a ≠ b) (h' : a' ≠ b') :
    X ∘ₗ chord V t a b = chord W t a' b' ∘ₗ X := by
  rw [chord, chord, if_neg h, if_neg h']
  induction t with
  | zero => simp
  | add s s' hs hs' =>
    simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hs, hs']
  | tmul y z =>
    simp only [EnvelopingPower.placeTwo_tmul, map_mul, placeAction, EnvelopingPower.lift_leg,
      Module.End.mul_eq_comp]
    rw [← LinearMap.comp_assoc, ha, LinearMap.comp_assoc, hb, LinearMap.comp_assoc]

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] {ℏ : ℂ} {i : Fin (n - 1)}
  {i' : Fin (m - 1)} {S : Finset (Fin n)} {S' : Finset (Fin m)}

/-- A map that carries the exchange, the chord and the block sum of a braid operator to those of
another carries the braid operator to the other. -/
theorem comp_assocBraidFrom (hℏ : ℏ ∈ braidDomain V n t) (hℏ' : ℏ ∈ braidDomain W m t)
    (hS : BraidGroup.left i ∉ S) (hS' : BraidGroup.left i' ∉ S')
    (hexch : X ∘ₗ exchange V i = exchange W i' ∘ₗ X)
    (hchord : X ∘ₗ chord V t (BraidGroup.left i) (BraidGroup.right i) =
      chord W t (BraidGroup.left i') (BraidGroup.right i') ∘ₗ X)
    (hblock : X ∘ₗ blockSum V t S {BraidGroup.left i} =
      blockSum W t S' {BraidGroup.left i'} ∘ₗ X) :
    X ∘ₗ assocBraidFrom V t S i ℏ = assocBraidFrom W t S' i' ℏ ∘ₗ X := by
  have h₁ := mem_endNonResonant_blockSum (t := t) hℏ (S := S) (T := {BraidGroup.left i})
    (Finset.disjoint_singleton_right.2 hS)
  have h₂ := mem_endNonResonant_chord (t := t) hℏ (left_ne_right i)
  have h₃ := mem_endNonResonant_blockSum (t := t) hℏ' (S := S') (T := {BraidGroup.left i'})
    (Finset.disjoint_singleton_right.2 hS')
  have h₄ := mem_endNonResonant_chord (t := t) hℏ' (left_ne_right i')
  have e₁ := LinearMap.congr_fun (endPhi_naturality X hchord hblock h₂ h₁ h₄ h₃)
  have e₂ := LinearMap.congr_fun hexch
  have e₃ := LinearMap.congr_fun (endExp_naturality X
    (A := (ℏ / 2) • chord V t (BraidGroup.left i) (BraidGroup.right i))
    (A' := (ℏ / 2) • chord W t (BraidGroup.left i') (BraidGroup.right i'))
    (by rw [LinearMap.comp_smul, LinearMap.smul_comp, hchord]))
  have e₄ := LinearMap.congr_fun (endPhi_naturality X hblock hchord h₁ h₂ h₃ h₄)
  refine LinearMap.ext fun w => ?_
  simp only [assocBraidFrom, LinearMap.comp_apply, Module.End.mul_apply] at e₁ e₂ e₃ e₄ ⊢
  rw [e₁, e₂, e₃, e₄]

end Naturality

end Canon.FiniteType.KZ
