/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.CopyMap
import Canon.Lemmas.OblomkovRozansky.FreeSlice

/-!
# The section of a free slice, and lifts of vectors from it

A map of spaces onto the points where both maps of a free slice are one, with the diagonal copy of
the Borel subgroup, carries every vector to the equivariant map through it.

## Main results

* `MatrixFactorization.BorelSpace.FreeSlice.IsSection.exists_lift`: vectors lift.
-/

noncomputable section

namespace MatrixFactorization.BorelSpace.FreeSlice

variable {n : ℕ} {G G' : Type} [Group G] [Group G'] {R₀ : Subalgebra ℂ (G → ℂ)}
  {R₀' : Subalgebra ℂ (G' → ℂ)} {S : BorelSpace G R₀ n 2} {S' : BorelSpace G' R₀' n 1}
  (γ : FreeSlice S) {W : Type*} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (EquivGroup G n 2) W}

/-- A map of spaces onto the points where both maps of the slice are one, with the diagonal copy
of the Borel subgroup and the restrictions of the regular functions. -/
structure IsSection (ψ : CopyMap S' S) : Prop where
  groupPart_eq : ∀ h, ψ.groupPart h = γ.right (h.2.1 0)
  injective : Function.Injective ψ.toFun
  range_eq : Set.range ψ.toFun = {z | γ.frame z = 1 ∧ γ.back z = 1}
  exists_extend : ∀ a ∈ S'.ring, ∃ b ∈ S.ring, ∀ z, b (ψ.toFun z) = a z

/-- The map through a vector of the section. -/
def transport (ρ : Representation ℂ (EquivGroup G n 2) W) (w : W) (z : S.Point) : W :=
  ρ (γ.move z)⁻¹ w

theorem transport_mem (hρ : IsRationalRep R₀ ρ) (w : W) :
    γ.transport ρ w ∈ regularMaps S.ring W :=
  comp_mem_regularMaps (fun z => (γ.move z)⁻¹) (fun _ ha => γ.comp_move_inv_mem ha) (hρ w)

theorem mapRep_transport (h : EquivGroup G n 2) (w : W) :
    S.mapRep ρ h (γ.transport ρ w) = γ.transport ρ (ρ (γ.proj h) w) := by
  funext z
  rw [mapRep_apply, transport, transport]
  have e : h * (γ.move (h⁻¹ • z))⁻¹ = (γ.move z)⁻¹ * γ.proj h := by
    have h1 := γ.move_smul h (h⁻¹ • z)
    rw [smul_inv_smul] at h1
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, h1, mul_inv_cancel_right]
  rw [← Module.End.mul_apply, ← map_mul, e, map_mul]
  rfl

variable {γ} {ψ : CopyMap S' S}

theorem IsSection.move_toFun (hψ : γ.IsSection ψ) (z : S'.Point) : γ.move (ψ.toFun z) = 1 := by
  have h : ψ.toFun z ∈ {p | γ.frame p = 1 ∧ γ.back p = 1} := hψ.range_eq ▸ Set.mem_range_self z
  exact γ.move_eq_one h.1 h.2

/-- Every vector lifts to a regular map fixed by the parts of the roots in the group. -/
theorem IsSection.exists_lift (hψ : γ.IsSection ψ) (hρ : IsRationalRep R₀ ρ) (w : W) :
    ∃ f ∈ regularMaps S.ring W, (∀ (r : Root n 1) t, S.mapRep ρ (ψ.rootPart r t) f = f) ∧
      ∀ z, f (ψ.toFun z) = w := by
  refine ⟨γ.transport ρ w, γ.transport_mem hρ w, fun r t => ?_, fun z => ?_⟩
  · rw [γ.mapRep_transport, γ.proj_left, map_one, Module.End.one_apply]
  · rw [transport, hψ.move_toFun, inv_one, map_one, Module.End.one_apply]

end MatrixFactorization.BorelSpace.FreeSlice
