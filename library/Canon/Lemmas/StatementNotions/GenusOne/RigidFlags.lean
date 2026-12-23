/-
The highest line of a flag moves with the point if its eigenvalue is simple.
-/
import Canon.Lemmas.StatementNotions.GenusOne.FlaggedPoints

/-!
# Flags with a simple eigenvalue

Lemmas only.  Let a point `x` of a split reductive group keep the flag of `g`.  If the eigenvalue of
`x` on the highest line of a representation is different from the other eigenvalues of the torus
part there, then a derivation of the field that kills `x` keeps the line.

## Main results

* `StatementNotions.GenusOne.mul_derivation_eq`
-/

open HopfAlgebra Multiplicative Matrix

universe u

namespace StatementNotions.GenusOne

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {n : ℕ} (V : WeightRep D.torus n)
  {r : Y} {i₀ : Fin n} {J : Set (Fin n)}

/-- **The highest line of a flag with a simple eigenvalue** moves with the point only. -/
theorem mul_derivation_eq (hJ : ∀ i ∉ J, ∀ j ∈ J, V.c i j = 0) (h₀ : i₀ ∈ J)
    (hi₀ : ∀ i ∈ J, i ≠ i₀ → V.exps r i < V.exps r i₀) {E : Type u} [Field E] [Algebra k E]
    {x g : Points k H E} {t : Multiplicative X →* E} (h : V.IsFlagged r (g⁻¹ * x * g) t)
    (ht : ∀ i ∈ J, i ≠ i₀ → t (ofAdd (V.χ i)) ≠ t (ofAdd (V.χ i₀)))
    {d : Derivation k E E} (hd : ∀ f, d (x.toAlgHom f) = 0) (i j : Fin n) :
    V.mat g i i₀ * d (V.mat g j i₀) = V.mat g j i₀ * d (V.mat g i i₀) := by
  have hJ' (p : Points k H E) {i j : Fin n} (hi : i ∉ J) (hj : j ∈ J) : V.mat p i j = 0 := by
    rw [V.mat_apply, hJ i hi j hj, map_zero]
  let y := g⁻¹ * x * g
  let a := t (ofAdd (V.χ i₀))
  let v : Fin n → E := fun i => V.mat g i i₀
  let w : Fin n → E := V.mat g⁻¹ *ᵥ (d ∘ v)
  have hv : V.mat g *ᵥ Pi.single i₀ 1 = v := Matrix.mulVec_single_one _ _
  have hy : V.mat y *ᵥ Pi.single i₀ 1 = a • Pi.single i₀ 1 := by
    refine funext fun i => ?_
    rw [Matrix.mulVec_single_one, Pi.smul_apply]
    change V.mat y i i₀ = _
    obtain rfl | hi := eq_or_ne i i₀
    · rw [Pi.single_eq_same, smul_eq_mul, mul_one]
      exact h.2 i
    · rw [Pi.single_eq_of_ne hi, smul_zero]
      by_cases hiJ : i ∈ J
      exacts [h.1 i i₀ hi (hi₀ i hiJ hi).le, hJ' y hiJ h₀]
  have hxv : V.mat x *ᵥ v = a • v := by
    rw [← hv, Matrix.mulVec_mulVec, ← V.mat_mul, show x * g = g * y by simp [y, mul_assoc],
      V.mat_mul, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_smul]
  have hxd : V.mat x *ᵥ (d ∘ v) = d a • v + a • (d ∘ v) := by
    refine funext fun i => ?_
    have h1 := congrArg d (congrFun hxv i)
    rw [Pi.smul_apply, smul_eq_mul, d.leibniz, Matrix.mulVec, dotProduct, map_sum] at h1
    rw [Pi.add_apply, add_comm, Pi.smul_apply, Pi.smul_apply, smul_eq_mul (d a), mul_comm (d a)]
    refine Eq.trans ?_ h1
    change ∑ l, V.mat x i l * d (v l) = _
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [d.leibniz, V.mat_apply x, show d (x.val.ofConv (V.c i l)) = 0 from hd _, smul_zero,
      add_zero]
    rfl
  have hyw : V.mat y *ᵥ w = d a • Pi.single i₀ 1 + a • w := by
    have h1 : V.mat y * V.mat g⁻¹ = V.mat g⁻¹ * V.mat x := by
      rw [← V.mat_mul, ← V.mat_mul]
      simp [y, mul_assoc]
    rw [Matrix.mulVec_mulVec, h1, ← Matrix.mulVec_mulVec, hxd, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul]
    congr 2
    rw [← hv, Matrix.mulVec_mulVec, V.mat_inv_mul, Matrix.one_mulVec]
  have hw (i : Fin n) : i ≠ i₀ → w i = 0 := by
    have wf : WellFounded (InvImage (· < ·) (V.exps r)) :=
      Finite.wellFounded_of_trans_of_irrefl _
    induction i using wf.induction with
    | _ i ih =>
    intro hi
    by_cases hiJ : i ∈ J
    · have h1 := congrFun hyw i
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.single_eq_of_ne hi, smul_zero, zero_add,
        Matrix.mulVec, dotProduct, Finset.sum_eq_single i (fun l _ hl => ?_) (by simp), h.2] at h1
      · exact (mul_eq_mul_right_iff.1 h1).resolve_left (ht i hiJ hi)
      · obtain rfl | hl' := eq_or_ne l i₀
        · rw [h.1 i l hi (hi₀ i hiJ hi).le, zero_mul]
        · obtain h2 | h2 := le_or_gt (V.exps r i) (V.exps r l)
          · rw [h.1 i l hl.symm h2, zero_mul]
          · rw [ih l h2 hl', mul_zero]
    · change ∑ l, V.mat g⁻¹ i l * d (v l) = 0
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : l ∈ J
      · rw [hJ' _ hiJ hl, zero_mul]
      · rw [show v l = 0 from hJ' _ hl h₀, map_zero, mul_zero]
  have hdv (i : Fin n) : d (V.mat g i i₀) = V.mat g i i₀ * w i₀ := by
    have h1 : V.mat g *ᵥ w = d ∘ v := by
      rw [Matrix.mulVec_mulVec, V.mat_mul_inv, Matrix.one_mulVec]
    refine (congrFun h1 i).symm.trans ?_
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i₀ (fun l _ hl => ?_) (by simp)]
    rw [hw l hl, mul_zero]
  rw [hdv, hdv, mul_left_comm]

end StatementNotions.GenusOne
