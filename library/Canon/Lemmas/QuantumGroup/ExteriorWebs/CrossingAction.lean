/-
Rungs and crossings on the quantum exterior algebra commute with the lowering operators.
-/
import Canon.Lemmas.QuantumGroup.ExteriorWebs.LadderEntries

/-!
# Crossings and lowering operators

The generator `F` of a node acts on the tensor square of the quantum exterior algebra by
`F ⊗ 1 + K⁻¹ ⊗ F`.  Rungs and crossings commute with it.

* `QuantumGroup.ExteriorWebs.lowering`: the generator on the tensor square.
* `QuantumGroup.ExteriorWebs.crossing_lowering`: the crossings commute with it.
-/

open Finset TensorProduct

namespace QuantumGroup.ExteriorWebs

variable {I : Type*} [LinearOrder I] {R : Type*} [CommRing R] (v : Rˣ)

/-- The generator `F` on the tensor square: `F ⊗ 1 + K⁻¹ ⊗ F`. -/
noncomputable def lowering (a b : I) :
    (Finset I →₀ R) ⊗[R] (Finset I →₀ R) →ₗ[R] (Finset I →₀ R) ⊗[R] (Finset I →₀ R) :=
  TensorProduct.map (move b a) LinearMap.id + TensorProduct.map (torus v b a) (move b a)

/-- The generator `F` on a pair. -/
theorem lowering_tmul (a b : I) (x y : Finset I →₀ R) :
    lowering v a b (x ⊗ₜ y) = move b a x ⊗ₜ y + torus v b a x ⊗ₜ move b a y := by
  simp [lowering]

variable {a b : I} (h : a ⋖ b)

include h

/-- The merge of a pair commutes with `F`. -/
theorem move_mul (x y : Finset I →₀ R) :
    move b a (mul v (x ⊗ₜ y)) =
      mul v (move b a x ⊗ₜ y) + mul v (torus v b a x ⊗ₜ move b a y) := by
  have := LinearMap.congr_fun (mul_comp_comulF v h) (x ⊗ₜ y)
  simpa using this.symm

/-- The rungs from the second factor to the first commute with `F`. -/
theorem rungE_lowering (r : ℕ) (z : (Finset I →₀ R) ⊗[R] (Finset I →₀ R)) :
    rungE v r (lowering v a b z) = lowering v a b (rungE v r z) := by
  have key : ∀ (x : Finset I →₀ R) (w : (Finset I →₀ R) ⊗[R] (Finset I →₀ R)),
      (mul v).rTensor (Finset I →₀ R) ((TensorProduct.assoc R _ _ _).symm
        (move b a x ⊗ₜ w + torus v b a x ⊗ₜ lowering v a b w)) =
      lowering v a b ((mul v).rTensor (Finset I →₀ R)
        ((TensorProduct.assoc R _ _ _).symm (x ⊗ₜ w))) := by
    intro x w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add w w' hw hw' => simp only [tmul_add, map_add] at hw hw' ⊢; rw [← hw, ← hw']; abel
    | tmul y y' =>
      have ht := LinearMap.congr_fun (mul_comp_torus v b a) (x ⊗ₜ y)
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul] at ht
      simp only [lowering_tmul, tmul_add, map_add, TensorProduct.assoc_symm_tmul,
        LinearMap.rTensor_tmul, move_mul v h, add_tmul, ht]
      abel
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul x y =>
    have hs := LinearMap.congr_fun (comulF_comp_split v r h) y
    simp only [LinearMap.comp_apply] at hs
    rw [lowering_tmul, map_add]
    simp only [rungE, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe]
    rw [← hs, ← map_add, ← map_add, ← key x (split v r y)]
    rfl

/-- The split with a given second size commutes with `F`. -/
theorem splitTail_move (r : ℕ) (x : Finset I →₀ R) :
    splitTail v r (move b a x) = lowering v a b (splitTail v r x) := by
  suffices hs : splitTail v r ∘ₗ move b a = lowering v a b ∘ₗ splitTail (R := R) v r from
    LinearMap.congr_fun hs x
  refine hom_ext fun S => ?_
  have hsp (k : ℕ) := LinearMap.congr_fun (comulF_comp_split v k h) (bas S)
  simp only [LinearMap.comp_apply] at hsp ⊢
  have h0 : ∀ T : Finset I, T.card < r → splitTail v r (bas T : Finset I →₀ R) = 0 := fun T hT => by
    rw [splitTail, bas, Finsupp.linearCombination_single, if_neg hT.not_ge, smul_zero]
  have hm : splitTail v r (move b a (bas S)) =
      if r ≤ S.card then split v (S.card - r) (move b a (bas S)) else 0 := by
    rw [move_bas, moveBas]
    split_ifs with hS hr hr
    · rw [splitTail_bas v (by rwa [card_moved hS.1 hS.2]), card_moved hS.1 hS.2]
    · exact h0 _ (by rw [card_moved hS.1 hS.2]; omega)
    · rw [map_zero, map_zero]
    · rw [map_zero]
  rw [hm]
  split_ifs with hr
  · rw [splitTail_bas v hr, ← hsp]
    rfl
  · rw [h0 S (by omega), map_zero]

/-- The rungs from the first factor to the second commute with `F`. -/
theorem rungF_lowering (r : ℕ) (z : (Finset I →₀ R) ⊗[R] (Finset I →₀ R)) :
    rungF v r (lowering v a b z) = lowering v a b (rungF v r z) := by
  have key : ∀ (y : Finset I →₀ R) (w : (Finset I →₀ R) ⊗[R] (Finset I →₀ R)),
      (mul v).lTensor (Finset I →₀ R) (TensorProduct.assoc R _ _ _
        (lowering v a b w ⊗ₜ y +
          TensorProduct.map (torus v b a) (torus v b a) w ⊗ₜ move b a y)) =
      lowering v a b ((mul v).lTensor (Finset I →₀ R) (TensorProduct.assoc R _ _ _ (w ⊗ₜ y))) := by
    intro y w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add w w' hw hw' => simp only [add_tmul, map_add] at hw hw' ⊢; rw [← hw, ← hw']; abel
    | tmul x x' =>
      simp only [lowering_tmul, add_tmul, map_add, TensorProduct.assoc_tmul,
        LinearMap.lTensor_tmul, TensorProduct.map_tmul, move_mul v h, tmul_add]
      abel
  have ht : ∀ x, splitTail v r (torus v b a x) =
      TensorProduct.map (torus v b a) (torus v b a) (splitTail v r x) := by
    intro x
    suffices hs : splitTail v r ∘ₗ torus v b a =
        TensorProduct.map (torus v b a) (torus v b a) ∘ₗ splitTail (R := R) v r from
      LinearMap.congr_fun hs x
    refine hom_ext fun S => ?_
    have hsp (k : ℕ) := LinearMap.congr_fun (torus_comp_split v k b a) (bas S)
    simp only [LinearMap.comp_apply, torus_bas, map_smul] at hsp ⊢
    rcases le_or_gt r S.card with hr | hr
    · rw [splitTail_bas v hr, hsp]
    · rw [splitTail, bas, Finsupp.linearCombination_single, if_neg hr.not_ge, smul_zero, smul_zero,
        map_zero]
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul x y =>
    rw [lowering_tmul, map_add]
    simp only [rungF, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe]
    rw [splitTail_move v h, ht, ← map_add, ← map_add, ← key y (splitTail v r x)]

/-- The crossings commute with `F`. -/
theorem crossing_lowering (ε : ℤ) (k l : ℕ) (z : (Finset I →₀ R) ⊗[R] (Finset I →₀ R)) :
    crossing v ε k l (lowering v a b z) = lowering v a b (crossing v ε k l z) := by
  simp only [crossing, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_sum,
    map_smul, rungE_lowering v h, rungF_lowering v h]

end QuantumGroup.ExteriorWebs
