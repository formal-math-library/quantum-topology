/-
Singular chains of a covering with coefficients in a ring over the group algebra.
-/
import Canon.Lemmas.TopManifold.EquivariantHomology.ModuleCochains

/-!
# Chains with coefficients in a ring over the group algebra

Let a space `V` carry a cocycle with values in a group `Γ`, and let `ι : ℂ[Γ] → S` be a map of
rings.  The chains of the covering with coefficients in `S` are the free left `S`-module on the
singular simplices of `V`, and their homology is `H_n(V; S)`.  They are evaluated on cochains with
values in left `S`-modules.

## Main definitions

* `TopManifold.EquivariantHomology.extendChain ι`: the coefficients of a chain read in `S`.
* `TopManifold.EquivariantHomology.extendBoundary ι a n`: the boundary over `S`.
-/

open CategoryTheory Simplicial AlgebraicTopology
open TopManifold.IsEquivariantL2Signature TopologicalFour

noncomputable section

namespace TopManifold.EquivariantHomology

variable {V : Type} [TopologicalSpace V] {Γ : Type} [Group Γ] {S : Type} [Ring S]
  (ι : MonoidAlgebra ℂ Γ →+* S) {n : ℕ}

/-- A chain of the covering, with its coefficients read in the ring `S`. -/
def extendChain : CoverChain ℂ V Γ n →+ ((TopCat.toSSet.obj (TopCat.of V)) _⦋n⦌ →₀ S) :=
  Finsupp.mapRange.addMonoidHom ι.toAddMonoidHom

/-- The value on one simplex. -/
@[simp] theorem extendChain_single (σ : (TopCat.toSSet.obj (TopCat.of V)) _⦋n⦌)
    (r : MonoidAlgebra ℂ Γ) :
    extendChain ι (Finsupp.single σ r) = Finsupp.single σ (ι r) :=
  Finsupp.mapRange_single (hf := map_zero _)

/-- Reading the coefficients in `S` is linear over the group algebra. -/
theorem extendChain_smul (r : MonoidAlgebra ℂ Γ) (c : CoverChain ℂ V Γ n) :
    extendChain ι (r • c) = ι r • extendChain ι c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' h h' => rw [smul_add, map_add, map_add, smul_add, h, h']
  | single σ s => simp

/-- The value of a cochain with values in the group algebra, read in `S`. -/
theorem linearCombination_extendChain (f : singularCochain V (MonoidAlgebra ℂ Γ) n)
    (c : CoverChain ℂ V Γ n) :
    Finsupp.linearCombination S (fun σ => ι (f σ)) (extendChain ι c) =
      ι (Finsupp.linearCombination (MonoidAlgebra ℂ Γ) f c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' h h' => rw [map_add, map_add, map_add, map_add, h, h']
  | single σ s => simp

/-- The value of a sum of cochains multiplied on the right. -/
theorem linearCombination_sum_mul {T : Type} [Fintype T] (f : T → singularCochain V S n) (u : T → S)
    (c : (TopCat.toSSet.obj (TopCat.of V)) _⦋n⦌ →₀ S) :
    Finsupp.linearCombination S (fun σ => ∑ t, f t σ * u t) c =
      ∑ t, Finsupp.linearCombination S (f t) c * u t := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' h h' => simp only [map_add, h, h', add_mul, Finset.sum_add_distrib]
  | single σ s => simp [Finset.mul_sum, mul_assoc]

/-- The boundary of the chains with coefficients in the ring `S`.  The homology of this complex is
`H_n(V; S)`. -/
def extendBoundary (a : singularCochain V Γ 1) (n : ℕ) :
    ((TopCat.toSSet.obj (TopCat.of V)) _⦋n + 1⦌ →₀ S) →ₗ[S]
      ((TopCat.toSSet.obj (TopCat.of V)) _⦋n⦌ →₀ S) :=
  Finsupp.linearCombination S fun σ => extendChain ι (simplexBoundary ℂ a σ)

/-- Reading the coefficients in `S` commutes with the boundary. -/
theorem extendBoundary_extendChain (a : singularCochain V Γ 1) (c : CoverChain ℂ V Γ (n + 1)) :
    extendBoundary ι a n (extendChain ι c) = extendChain ι (coverBoundary ℂ a n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' h h' => rw [map_add, map_add, map_add, map_add, h, h']
  | single σ s =>
    rw [extendChain_single, extendBoundary, coverBoundary, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, extendChain_smul]

/-- The boundary of a boundary is zero. -/
theorem extendBoundary_extendBoundary {a : singularCochain V Γ 1} (ha : IsGroupCocycle a)
    (c : (TopCat.toSSet.obj (TopCat.of V)) _⦋n + 2⦌ →₀ S) :
    extendBoundary ι a n (extendBoundary ι a (n + 1) c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' h h' => rw [map_add, map_add, h, h', add_zero]
  | single σ s =>
    have h1 : coverBoundary ℂ a (n + 1) (Finsupp.single σ 1) = simplexBoundary ℂ a σ := by
      rw [coverBoundary, Finsupp.linearCombination_single, one_smul]
    have h2 : extendBoundary ι a (n + 1) (Finsupp.single σ s) =
        s • extendChain ι (simplexBoundary ℂ a σ) := Finsupp.linearCombination_single _ _ _
    rw [h2, map_smul, extendBoundary_extendChain, ← h1, coverBoundary_coverBoundary ha, map_zero,
      smul_zero]

end TopManifold.EquivariantHomology

end
