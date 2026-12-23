/-
Reduced products of the bimodules of crossed red strands with one black strand.
-/
import Canon.Lemmas.FurtherTheory.Webster.TwoGenerators
import Canon.Lemmas.FloerLinks.Webster.Moves.ReducedProduct
import Canon.Models.FurtherTheory.Webster.OneBlack.Triangle

/-!
# Reduced products with one black strand

The bimodule `B_s` of one crossing of red strands has two generators and one relation over the
algebra at the bottom: the black strand between the red strands at both ends passes the crossing
on either side. So its higher `Tor` with every `B_τ` vanishes, and if the inversions add up, the
product `B_s ⊗ B_τ → B_(τ s)` is bijective.

## Main results

* `FurtherTheory.Webster.isTwoGenerated_crossing`: the presentation of `B_s`.
* `FurtherTheory.Webster.isTorAcyclic_crossing`: its higher `Tor` with `B_τ` vanishes.
* `FurtherTheory.Webster.bijective_composeBraidingTensor_crossing`: the product is bijective.
-/

universe u v

noncomputable section

namespace FurtherTheory.Webster

open KLR KLR.WStendhalDiagram FoamCat.Webster
open FloerLinks.Webster (braidingMul IsTorAcyclic composeBraidingTensor)
open KLR.StendhalTriple (onePos)
open StendhalAlgebra (idemAt upAt downAt)
open MulOpposite (op)

variable {I : Type u} {k : Type v} [Field k] {Q : I → I → MvPolynomial (Fin 2) k} {l : ℕ}
  {lam : Fin l → I → ℕ} {i : I} (m : Fin (l - 1))

variable (Q lam i) in
/-- The two places beside the crossing. -/
abbrev besideIdem : Below Q lam i m := belowIdem Q lam i m m + belowIdem Q lam i m (m + 2)

variable (Q lam i) in
/-- The black strand leaves the red strands to the left or, with a sign, to the right. -/
abbrev leaveBetween : Below Q lam i m := belowUp Q lam i m m - belowDown Q lam i m (m + 1)

/-- Idempotents of places. -/
theorem belowIdem_mul {p q : ℕ} (hp : p ≤ l) (hq : q ≤ l) :
    belowIdem Q lam i m p * belowIdem Q lam i m q = if p = q then belowIdem Q lam i m p else 0 := by
  split_ifs with h
  · rw [h]
    exact idem_mul_self _
  · exact idem_mul_of_ne fun h' => h (StendhalTriple.onePos_injective hp hq h')

/-- The black strand leaves the red strands to the left. -/
theorem idem_mul_belowUp : belowIdem Q lam i m m * belowUp Q lam i m m = belowUp Q lam i m m ∧
    belowUp Q lam i m m * belowIdem Q lam i m (m + 1) = belowUp Q lam i m m :=
  ⟨(map_mul _ _ _).symm.trans (congrArg _ (StendhalAlgebra.idemAt_mul_upAt Q _ i m)),
    (map_mul _ _ _).symm.trans (congrArg _ (StendhalAlgebra.upAt_mul_idemAt Q _ i m))⟩

/-- The black strand leaves the red strands to the right. -/
theorem idem_mul_belowDown : belowIdem Q lam i m (m + 2) * belowDown Q lam i m (m + 1) =
      belowDown Q lam i m (m + 1) ∧
    belowDown Q lam i m (m + 1) * belowIdem Q lam i m (m + 1) = belowDown Q lam i m (m + 1) :=
  ⟨(map_mul _ _ _).symm.trans (congrArg _ (StendhalAlgebra.idemAt_mul_downAt Q _ i (m + 1))),
    (map_mul _ _ _).symm.trans (congrArg _ (StendhalAlgebra.downAt_mul_idemAt Q _ i (m + 1)))⟩

/-- The algebra acts freely on the straight strands. -/
theorem braidingOneVal_smul_unit {lam : Fin l → I → ℕ}
    (a : TensorProductAlgebra Q lam ({i} : Multiset I)) :
    braidingOneVal Q lam {i} (a • braidingOneUnit Q lam {i}) = a := by
  rw [braidingOneVal_smul, braidingOneVal_unit, mul_one]

/-- **The presentation of the bimodule of a crossing.** -/
theorem isTwoGenerated_crossing : IsTwoGenerated (A := Below Q lam i m) (crossingSum Q lam i m)
    (betweenSum Q lam i m) (belowIdem Q lam i m (m + 1)) (besideIdem Q lam i m)
    (leaveBetween Q lam i m) where
  idem := idem_mul_self _
  idem₀ := by
    have hm : (m : ℕ) + 2 ≤ l := by omega
    rw [besideIdem, add_mul, mul_add, mul_add, belowIdem_mul m (by omega) (by omega),
      belowIdem_mul m (by omega) hm, belowIdem_mul m hm (by omega), belowIdem_mul m hm hm]
    simp
  idem₀_mul := by
    have hm : (m : ℕ) + 2 ≤ l := by omega
    have h1 : belowIdem Q lam i m m * belowDown Q lam i m (m + 1) = 0 := by
      rw [← (idem_mul_belowDown m).1, ← mul_assoc, belowIdem_mul m (by omega) hm, if_neg (by omega),
        zero_mul]
    have h2 : belowIdem Q lam i m (m + 2) * belowUp Q lam i m m = 0 := by
      rw [← (idem_mul_belowUp m).1, ← mul_assoc, belowIdem_mul m hm (by omega), if_neg (by omega),
        zero_mul]
    rw [add_mul, mul_sub, mul_sub, h1, h2, (idem_mul_belowUp m).1, (idem_mul_belowDown m).1,
      sub_zero, zero_sub, ← sub_eq_add_neg]
  mul_idem := by rw [sub_mul, (idem_mul_belowUp m).2, (idem_mul_belowDown m).2]
  span := span_pair_eq_top m
  left := by rw [op_idem_smul_crossingSum m (by omega), bareCrossing_eq_zero]
  right := by
    rw [besideIdem, MulOpposite.op_add, add_smul, op_idem_smul_betweenSum_left,
      op_idem_smul_betweenSum_right, betweenSum]
  relation := by
    rw [MulOpposite.op_sub, sub_smul, ← (idem_mul_belowUp m).1, ← (idem_mul_belowDown m).1,
      MulOpposite.op_mul, MulOpposite.op_mul, mul_smul, mul_smul, op_idem_smul_betweenSum_left,
      op_idem_smul_betweenSum_right, op_belowUp_smul_fromLeft, sub_self]
  exists_eq u v h := by
    have h0 : inversions (1 : Equiv.Perm (Fin l)) = 0 :=
      (isReducedFor_one (lam := lam) (ν := {i}) (D := []) fun _ h => by simp at h).2.symm
    have hlen : inversions (crossingPerm m) =
        inversions (crossingPerm m) + inversions (1 : Equiv.Perm (Fin l)) := by rw [h0, add_zero]
    obtain ⟨h1, n', h2, h3⟩ := (hasBasis_one Q (lam ∘ ⇑(crossingPerm m)⁻¹) i).exists_eq_smul
      (n₁ := u • braidingOneUnit Q _ {i}) (n₂ := v • braidingOneUnit Q _ {i})
      (one_mul (crossingPerm m)) hlen fun p q j => by
        rw [← braidingMul_balanced, ← braidingMul_balanced, ← LinearMap.add_apply, ← map_add, h,
          map_zero, LinearMap.zero_apply, map_zero]
    obtain ⟨t, rfl⟩ := smul_braidingOneUnit_surjective n'
    simp only [← BraidingBimodule.top_mul_smul] at h1 h2 h3
    have h4 := congrArg (braidingOneVal Q _ _) h1
    have h5 := congrArg (braidingOneVal Q _ _) h2
    have h6 := congrArg (braidingOneVal Q _ _) h3
    rw [map_neg, braidingOneVal_smul_unit, braidingOneVal_smul_unit] at h6
    rw [braidingOneVal_smul_unit, braidingOneVal_smul_unit] at h4 h5
    exact ⟨h4.symm, t, by rw [add_mul, h5, h6, sub_mul, sub_eq_add_neg]⟩

/-- The black strand is determined after it has left the red strands. -/
theorem belowIdem_smul_eq_zero {τ : Equiv.Perm (Fin l)}
    {n : BraidingBimodule Q (lam ∘ ⇑(crossingPerm m)⁻¹) τ ({i} : Multiset I)}
    (h : leaveBetween Q lam i m • n = 0) : belowIdem Q lam i m (m + 1) • n = 0 := by
  refine (hasBasis Q _ τ i).eq_zero _ fun p q j => ?_
  rw [belowIdem, coefficient_idem (by omega)]
  refine ite_eq_right_iff.2 fun hp => ?_
  subst hp
  have h1 := congrArg (coefficient Q _ τ i (m + 2) q
    (j + (lam ∘ ⇑(crossingPerm m)⁻¹) ⟨m + 1, by omega⟩ i)) h
  rw [leaveBetween, sub_smul, map_sub, belowUp, belowDown, coefficient_upAt (by omega),
    coefficient_downAt (by omega), if_neg (by omega), if_pos ⟨rfl, Nat.le_add_left _ _⟩,
    Nat.add_sub_cancel, map_zero, zero_sub, neg_eq_zero] at h1
  exact h1

variable (Q lam i) in
/-- **The bimodule of a crossing has no higher `Tor`** with the bimodules of crossed strands. -/
theorem isTorAcyclic_crossing (τ : Equiv.Perm (Fin l)) :
    IsTorAcyclic (Below Q lam i m) (BraidingBimodule Q lam (crossingPerm m) ({i} : Multiset I))
      (BraidingBimodule Q (lam ∘ ⇑(crossingPerm m)⁻¹) τ ({i} : Multiset I)) := by
  refine (isTwoGenerated_crossing m).isTorAcyclic (fun a ha => ?_) fun n => belowIdem_smul_eq_zero m
  have h1 : leaveBetween Q lam i m • a • braidingOneUnit Q (lam ∘ ⇑(crossingPerm m)⁻¹) {i} = 0 := by
    rw [← BraidingBimodule.top_mul_smul, ha, zero_smul]
  have h2 := congrArg (braidingOneVal Q _ _) (belowIdem_smul_eq_zero m h1)
  rwa [← BraidingBimodule.top_mul_smul, braidingOneVal_smul_unit, map_zero] at h2

/-- The product of two diagrams. -/
theorem composeBraidingTensor_tmul {σ τ : Equiv.Perm (Fin l)}
    (hlen : inversions (τ * σ) = inversions σ + inversions τ)
    (x : BraidingBimodule Q lam σ ({i} : Multiset I))
    (y : BraidingBimodule Q (lam ∘ ⇑σ⁻¹) τ ({i} : Multiset I)) :
    composeBraidingTensor Q hlen (BalancedTensorProduct.tmulHom _ _ _ x y) =
      braidingMul Q rfl rfl hlen x y := rfl

/-- **The product with the bimodule of a crossing is bijective** along a reduced product. -/
theorem bijective_composeBraidingTensor_crossing {τ : Equiv.Perm (Fin l)}
    (hlen : inversions (τ * crossingPerm m) = inversions (crossingPerm m) + inversions τ) :
    Function.Bijective (composeBraidingTensor (lam := lam) (ν := {i}) Q hlen) := by
  have h1 := isTwoGenerated_crossing (Q := Q) (lam := lam) (i := i) m
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun x => ?_⟩
  · obtain ⟨n₁, n₂, rfl⟩ := h1.exists_eq_tmul z
    rw [map_add, composeBraidingTensor_tmul, composeBraidingTensor_tmul] at hz
    obtain ⟨h2, n', h3, h4⟩ := (hasBasis Q (lam ∘ ⇑(crossingPerm m)⁻¹) τ i).exists_eq_smul
      (n₁ := n₁) (n₂ := n₂) rfl hlen fun p q j => by rw [hz, map_zero]
    refine h1.tmul_add_tmul_eq_zero h2 (t := n') ?_
    rw [besideIdem, add_smul, h3, h4, leaveBetween, sub_smul, sub_eq_add_neg]
  · obtain ⟨n₁, n₂, rfl⟩ := exists_eq_add (Q := Q) (lam := lam) (i := i) rfl hlen
      ((mulRange_eq_top rfl hlen).ge (Submodule.mem_top (x := x)))
    refine ⟨BalancedTensorProduct.tmulHom _ _ _ (crossingSum Q lam i m) n₁ +
      BalancedTensorProduct.tmulHom _ _ _ (betweenSum Q lam i m) n₂, ?_⟩
    rw [map_add, composeBraidingTensor_tmul, composeBraidingTensor_tmul]

end FurtherTheory.Webster

end
