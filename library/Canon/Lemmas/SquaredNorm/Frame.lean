/-
Normalised frames: families of split objects with normalised two-sided duals.
-/
import Canon.Lemmas.SquaredNorm.Star

/-!
# Normalised frames

A normalised frame is a finite family `X i` of split, pairwise disjoint objects with split
two-sided duals `Y i`, in a linear monoidal category with split unit, such that the two traces
of `𝟙 (X i)` are the same nonzero scalar `d i`. This is the situation of representatives of
the simple objects of a fusion category over an algebraically closed field, once the second
pairings have been rescaled.

This file collects the consequences of the definition that do not involve decompositions:
the traces of identities of tensor products, the agreement of the two traces on tensor
products of members and duals, and the scalar form of
`SquaredNorm.leftTrace_tensorLeftHomEquiv`.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace SquaredNorm

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
variable {I : Type*}

/-- A normalised frame: split, pairwise disjoint objects `X i` with split two-sided duals
`Y i`, the unit being split, such that both traces of `𝟙 (X i)` are the nonzero scalar
`d i`. -/
structure IsNormalizedFrame (X Y : I → C) [∀ i, ExactPairing (X i) (Y i)]
    [∀ i, ExactPairing (Y i) (X i)] (d : I → k) : Prop where
  frame : IsFrame k X
  splitDual : ∀ i, IsSplit k (Y i)
  splitUnit : IsSplit k (𝟙_ C)
  rightTrace_id : ∀ i, Pivotal.rightTrace (X i) (Y i) (𝟙 (X i)) = d i • 𝟙 (𝟙_ C)
  leftTrace_id : ∀ i, Pivotal.leftTrace (X i) (Y i) (𝟙 (X i)) = d i • 𝟙 (𝟙_ C)
  ne_zero : ∀ i, d i ≠ 0

namespace IsNormalizedFrame

variable {X Y : I → C} [∀ i, ExactPairing (X i) (Y i)] [∀ i, ExactPairing (Y i) (X i)]
  {d : I → k} (h : IsNormalizedFrame X Y d)

include h

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The duals of a normalised frame are normalised. -/
theorem isNormalized (i : I) : IsNormalized (X i) (Y i) :=
  (h.rightTrace_id i).trans (h.leftTrace_id i).symm

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The trace of the identity of a member of a normalised frame is not zero. -/
theorem rightTrace_id_ne_zero (i : I) : Pivotal.rightTrace (X i) (Y i) (𝟙 (X i)) ≠ 0 := by
  rw [h.rightTrace_id i]
  intro h0
  exact h.ne_zero i (h.splitUnit.smul_id_injective (by rw [h0, zero_smul]))

/-- The left trace of an endomorphism of a member of a normalised frame. -/
theorem leftTrace_eq (i : I) (f : X i ⟶ X i) :
    Pivotal.leftTrace (X i) (Y i) f = (coeff k f * d i) • 𝟙 (𝟙_ C) := by
  conv_lhs => rw [(h.frame.split i).eq_smul f]
  rw [Pivotal.leftTrace_smul, h.leftTrace_id, smul_smul]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The right trace of the identity of the dual of a member of a normalised frame. -/
theorem rightTrace_id_dual (i : I) :
    Pivotal.rightTrace (Y i) (X i) (𝟙 (Y i)) = d i • 𝟙 (𝟙_ C) := by
  rw [← h.leftTrace_id i]
  simp [Pivotal.rightTrace, Pivotal.leftTrace]

/-- The two traces agree on the tensor product of two members of a normalised frame. -/
theorem rightTrace_eq_leftTrace_tensor (i j : I) (f : X i ⊗ X j ⟶ X i ⊗ X j) :
    Pivotal.rightTrace (X i ⊗ X j) (Y j ⊗ Y i) f = Pivotal.leftTrace (X i ⊗ X j) (Y j ⊗ Y i) f :=
  rightTrace_tensor_eq_leftTrace (h.frame.split i) (h.frame.split j) (h.isNormalized i)
    (h.isNormalized j) f

/-- The two traces agree on the tensor product of the dual of a member of a normalised frame
with a member. -/
theorem rightTrace_eq_leftTrace_dual_tensor (i l : I) (f : Y i ⊗ X l ⟶ Y i ⊗ X l) :
    Pivotal.rightTrace (Y i ⊗ X l) (Y l ⊗ X i) f = Pivotal.leftTrace (Y i ⊗ X l) (Y l ⊗ X i) f :=
  rightTrace_tensor_eq_leftTrace (h.splitDual i) (h.frame.split l)
    (IsNormalized.symm (X i) (Y i) (h.isNormalized i)) (h.isNormalized l) f

/-- The right trace of the identity of `A ⊗ X j`, for a member `X j` of a normalised frame,
is `d j` times the right trace of the identity of `A`. -/
theorem rightTrace_id_tensor (A A' : C) [ExactPairing A A'] [ExactPairing A' A] (j : I) :
    Pivotal.rightTrace (A ⊗ X j) (Y j ⊗ A') (𝟙 (A ⊗ X j)) =
      d j • Pivotal.rightTrace A A' (𝟙 A) := by
  have h1 : Pivotal.rightPartialTrace (X j) (Y j) (𝟙 (A ⊗ X j)) = d j • 𝟙 A := by
    rw [← id_tensorHom_id, Pivotal.rightPartialTrace_tensorHom, h.rightTrace_id]
    simp
  rw [Pivotal.rightTrace_tensor (X j) (Y j) (𝟙 (A ⊗ X j)), h1, Pivotal.rightTrace_smul]

end IsNormalizedFrame

end SquaredNorm
