/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.SurfaceRelator
import Mathlib.Algebra.Group.Equiv.Opposite
import Mathlib.GroupTheory.PresentedGroup

/-!
# The relator of a compact surface with boundary circles

The fundamental group of the compact orientable surface of genus `g` with `n` boundary circles
has the presentation `⟨aᵢ, bᵢ, cₖ | [a₀, b₀] ⋯ [a_{g-1}, b_{g-1}] c₀ ⋯ c_{n-1}⟩`.  This file
defines the relator and provides the two changes of generators needed to read it off the disc
with crossed bands and lone bands, where the boundary word is a product of
`bᵢ aᵢ⁻¹ bᵢ⁻¹ aᵢ` and of the generators of the lone bands.

## Main definitions

* `Surface.boundedRelator g n`: the relator.
* `Surface.freeGroupReversal α`: the isomorphism of a free group with its opposite group which
  fixes the generators; it reverses words.
* `Surface.crossedBandsBasis g n`: the change of generators from the bands to the standard ones.
-/

open MulOpposite

namespace Surface

/-- The relator `[a₀, b₀] ⋯ [a_{g-1}, b_{g-1}] c₀ ⋯ c_{n-1}` of the compact orientable surface
of genus `g` with `n` boundary circles, a word in the free group on the generators
`aᵢ = Sum.inl (Sum.inl i)`, `bᵢ = Sum.inl (Sum.inr i)` and `cₖ = Sum.inr k`. -/
def boundedRelator (g n : ℕ) : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin n) :=
  FreeGroup.map Sum.inl (surfaceRelator g) *
    (List.ofFn fun k : Fin n => FreeGroup.of (Sum.inr k)).prod

/-- The isomorphism of a free group with its opposite group that fixes the generators: it reads
words backwards. -/
def freeGroupReversal (α : Type*) : FreeGroup α ≃* (FreeGroup α)ᵐᵒᵖ :=
  have h : ∀ w : FreeGroup α, (FreeGroup.lift fun a => op (FreeGroup.of a))
      (unop ((FreeGroup.lift fun a => op (FreeGroup.of a)) w)) = op w := fun w => by
    induction w using FreeGroup.induction_on with
    | C1 => simp
    | of a => simp
    | inv_of a ih => simp
    | mul u v hu hv => simp [hu, hv]
  { toFun := FreeGroup.lift fun a => op (FreeGroup.of a)
    invFun := fun w => unop ((FreeGroup.lift fun a => op (FreeGroup.of a)) (unop w))
    left_inv := fun w => by simp [h]
    right_inv := fun w => by simp [h]
    map_mul' := map_mul _ }

/-- The reversal fixes the generators. -/
@[simp]
theorem freeGroupReversal_symm_op_of {α : Type*} (a : α) :
    (freeGroupReversal α).symm (op (FreeGroup.of a)) = FreeGroup.of a :=
  (freeGroupReversal α).symm_apply_eq.2 (by simp [freeGroupReversal])

/-- The change of generators of a free group from the bands of the disc with crossed bands and
lone bands to the standard generators: the band `V` of a handle goes to `bᵢ⁻¹`, its band `H` to
`aᵢ`, and a lone band to `cₖ`. -/
def crossedBandsBasis (g n : ℕ) :
    FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin n) ≃* FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin n) :=
  MonoidHom.toMulEquiv
    (FreeGroup.lift (Sum.elim (Sum.elim (fun j => (FreeGroup.of (Sum.inl (Sum.inr j)))⁻¹)
      fun j => FreeGroup.of (Sum.inl (Sum.inl j))) fun k => FreeGroup.of (Sum.inr k)))
    (FreeGroup.lift (Sum.elim (Sum.elim (fun j => FreeGroup.of (Sum.inl (Sum.inr j)))
      fun j => (FreeGroup.of (Sum.inl (Sum.inl j)))⁻¹) fun k => FreeGroup.of (Sum.inr k)))
    (by ext ((j | j) | k) <;> simp) (by ext ((j | j) | k) <;> simp)

/-- A lone band stays a generator. -/
@[simp]
theorem crossedBandsBasis_of_inr {g n : ℕ} (k : Fin n) :
    crossedBandsBasis g n (FreeGroup.of (Sum.inr k)) = FreeGroup.of (Sum.inr k) := by
  simp [crossedBandsBasis]

/-- The word of the large boundary circle of the disc with crossed bands and lone bands is the
relator in the standard generators. -/
theorem crossedBandsBasis_boundaryWord (g n : ℕ) :
    crossedBandsBasis g n
      (((List.finRange g).map fun j =>
          FreeGroup.of (Sum.inl (Sum.inr j)) * (FreeGroup.of (Sum.inl (Sum.inl j)))⁻¹ *
            (FreeGroup.of (Sum.inl (Sum.inr j)))⁻¹ * FreeGroup.of (Sum.inl (Sum.inl j))).prod *
        ((List.finRange n).map fun k => FreeGroup.of (Sum.inr k)).prod) =
      boundedRelator g n := by
  rw [boundedRelator, surfaceRelator, List.ofFn_eq_map, List.ofFn_eq_map, map_mul,
    map_list_prod, map_list_prod, map_list_prod]
  simp only [List.map_map]
  refine congr_arg₂ (· * ·) ?_ ?_
  · exact congrArg List.prod (List.map_congr_left fun j _ => by simp [crossedBandsBasis])
  · exact congrArg List.prod (List.map_congr_left fun k _ => by simp [crossedBandsBasis])

end Surface
