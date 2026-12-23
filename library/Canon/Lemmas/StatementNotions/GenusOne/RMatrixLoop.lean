/-
The loop of the second factor of the moment map.
-/
import Canon.Lemmas.Hopf.Antipode
import Canon.Lemmas.StatementNotions.GenusOne.RMatrixLegs

/-!
# The loop of the second factor

Let the moment map `m = l * r` be a convolution product of two algebra maps that commute, and let
`C` be the inverse of a loop.  Then `l(L) C` carries the second factor to its coproduct with the
object, and conjugates the R-matrix of `l` to that of `r`.

## Main results

* `StatementNotions.GenusOne.IsRMatrixOn.mul_tmul_eq`
-/

open TensorProduct Coalgebra HopfAlgebra WithConv
open Algebra.TensorProduct (includeLeft includeRight)

noncomputable section

namespace StatementNotions.GenusOne

variable {k E H B : Type*} [CommRing k] [Ring E] [Algebra k E] [Ring H] [HopfAlgebra k H] [Ring B]
  [Algebra k B] {ρ : H →ₐ[k] E} {L L' : E ⊗[k] H}

/-- **The loop of the second factor**: `l(L) C` carries `1 ⊗ r(u)` to the coproduct of `u` with its
second leg mapped by `r`, and the R-matrix of `l` to the inverse of that of `r`, up to `t`. -/
theorem IsRMatrixOn.mul_tmul_eq (h : IsRMatrixOn ρ L L') {l r m : H →ₐ[k] B}
    (hm : toConv m.toLinearMap = toConv l.toLinearMap * toConv r.toLinearMap)
    (hlr : ∀ u v, Commute (l u) (r v)) {C : E ⊗[k] B}
    (hC : ∀ u, Commute C (secondLeg E m (firstLeg ρ u)))
    (hCl : ∀ u, secondLeg E l L * C * secondLeg E l (firstLeg ρ u) =
      1 ⊗ₜ l u * (secondLeg E l L * C))
    {t : E} (ht : Commute (t ⊗ₜ[k] (1 : H)) L')
    (hCm : secondLeg E m (L' * L) * C * secondLeg E l (L' * L) =
      t ⊗ₜ 1 * secondLeg E l (L' * L) * C) :
    (∀ u, secondLeg E l L * C * (1 ⊗ₜ r u) =
        secondLeg E r (firstLeg ρ u) * (secondLeg E l L * C)) ∧
      secondLeg E r (L' * L) * (secondLeg E l L * C) * secondLeg E l (L' * L) =
        t ⊗ₜ 1 * (secondLeg E l L * C) := by
  have h0 (x : E ⊗[k] H) (u : H) : Commute (secondLeg E l x) (1 ⊗ₜ r u) := by
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Commute.zero_left _
    | tmul a v => simp [Commute, SemiconjBy, (hlr v u).eq]
    | add x y hx hy => rw [map_add]; exact hx.add_left hy
  constructor
  · -- constants in the convolution algebra
    let c (x : E ⊗[k] B) : WithConv (H →ₗ[k] E ⊗[k] B) :=
      toConv (LinearMap.toSpanSingleton k _ x ∘ₗ counit)
    have hc (x) (f : WithConv (H →ₗ[k] E ⊗[k] B)) (u : H) : (c x * f) u = x * f u := by
      rw [(ℛ k u).convMul_apply]
      conv_rhs => rw [← sum_counit_smul (ℛ k u), map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp [c]
    have hc' (x) (f : WithConv (H →ₗ[k] E ⊗[k] B)) (u : H) : (f * c x) u = f u * x := by
      rw [(ℛ k u).convMul_apply]
      have e : ∑ i ∈ (ℛ k u).index, counit (R := k) ((ℛ k u).right i) • (ℛ k u).left i = u := by
        have e := congrArg (TensorProduct.rid k H) (sum_tmul_counit_eq (ℛ k u))
        simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using e
      conv_rhs => rw [← e, map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by simp [c]
    let leg (f : H →ₐ[k] B) : WithConv (H →ₗ[k] E ⊗[k] B) :=
      toConv (includeRight.comp f : H →ₐ[k] E ⊗[k] B).toLinearMap
    let ρ' : WithConv (H →ₗ[k] E ⊗[k] B) :=
      toConv (includeLeft.comp ρ : H →ₐ[k] E ⊗[k] B).toLinearMap
    have h1 (f : H →ₐ[k] B) (u : H) : (ρ' * leg f) u = secondLeg E f (firstLeg ρ u) := by
      rw [(ℛ k u).convMul_apply, firstLeg, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
        ← (ℛ k u).eq, map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ => by simp [ρ', leg]
    have h2 (f : H →ₐ[k] B) (u : H) : (leg f * ρ') u = secondLeg E f (firstLegOp ρ u) := by
      rw [(ℛ k u).convMul_apply, firstLegOp, AlgHom.comp_apply, AlgHom.comp_apply,
        Bialgebra.comulAlgHom_apply, ← (ℛ k u).eq, map_sum, map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ => by simp [ρ', leg]
    have h3 : leg m = leg l * leg r := by
      ext u
      have e := congrArg (fun f : WithConv (H →ₗ[k] B) => (1 : E) ⊗ₜ[k] f u) hm
      rw [(ℛ k u).convMul_apply, tmul_sum] at e
      rw [(ℛ k u).convMul_apply]
      exact e.trans (Finset.sum_congr rfl fun i _ => by simp [leg])
    have h4 : toConv ((includeRight.comp l : H →ₐ[k] E ⊗[k] B).toLinearMap ∘ₗ antipode k) * leg l =
        1 := Hopf.toConv_comp_antipode_mul _
    let T := secondLeg E l L * C
    have h5 : c T * (ρ' * leg l) = leg l * c T := by
      ext u
      rw [hc, hc', h1]
      exact hCl u
    have h6 : c C * (ρ' * leg m) = (ρ' * leg m) * c C := by
      ext u
      rw [hc, hc', h1]
      exact hC u
    have h7 : c (secondLeg E l L) * (ρ' * leg l) = (leg l * ρ') * c (secondLeg E l L) := by
      ext u
      rw [hc, hc', h1, h2, ← map_mul, h.lower_mul, map_mul]
    have h8 : c (secondLeg E l L) * leg r = leg r * c (secondLeg E l L) := by
      ext u
      rw [hc, hc']
      exact h0 L u
    have h9 : c T = c (secondLeg E l L) * c C := by
      ext u
      rw [hc]
      simp [c, T]
    have key : leg l * (c T * leg r) = leg l * ((ρ' * leg r) * c T) := by
      calc leg l * (c T * leg r) = c T * (ρ' * (leg l * leg r)) := by
            rw [← mul_assoc, ← h5, mul_assoc, mul_assoc]
        _ = c (secondLeg E l L) * (c C * (ρ' * leg m)) := by rw [← h3, h9, mul_assoc]
        _ = c (secondLeg E l L) * (ρ' * leg l) * (leg r * c C) := by
            rw [h6, h3]; simp only [mul_assoc]
        _ = leg l * (ρ' * (leg r * (c (secondLeg E l L) * c C))) := by
            rw [h7, ← mul_assoc (leg r), ← h8]; simp only [mul_assoc]
        _ = _ := by rw [← h9]; simp only [mul_assoc]
    have h10 : c T * leg r = (ρ' * leg r) * c T := by
      have e := congrArg (toConv ((includeRight.comp l : H →ₐ[k] E ⊗[k] B).toLinearMap ∘ₗ
        antipode k) * ·) key
      simp only [← mul_assoc, h4, one_mul] at e
      rw [e]
    intro u
    have e := congrArg (fun f : WithConv (H →ₗ[k] E ⊗[k] B) => f u) h10
    simp only [hc, hc', h1] at e
    exact e
  · let f := Algebra.TensorProduct.lift l r hlr
    have h1 : m = f.comp (Bialgebra.comulAlgHom k H) := by
      ext u
      have e := congrArg (fun f : WithConv (H →ₗ[k] B) => f u) hm
      refine e.trans ?_
      rw [(ℛ k u).convMul_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
      conv_rhs => rw [← (ℛ k u).eq, map_sum]
      exact Finset.sum_congr rfl fun i _ => by simp [f]
    have h2 (x : E ⊗[k] H) : secondLeg E m x =
        secondLeg E f (secondLeg E (Bialgebra.comulAlgHom k H) x) := by
      rw [h1, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id]
    have h3 (x : E ⊗[k] H) : secondLeg E f (secondLeg E includeLeft x) = secondLeg E l x := by
      rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id,
        Algebra.TensorProduct.lift_comp_includeLeft]
    have h4 (x : E ⊗[k] H) : secondLeg E f (secondLeg E includeRight x) = secondLeg E r x := by
      rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id,
        show f.comp includeRight = r from AlgHom.ext fun u => by simp [f]]
    have h5 : Commute (t ⊗ₜ[k] (1 : B)) (secondLeg E l L') := by
      simpa using ht.map (secondLeg E l)
    rw [map_mul, h2 L, h2 L', h.comul_lower, h.comul_upper, map_mul, map_mul, h3, h3, h4, h4,
      map_mul] at hCm
    refine (h.isUnit_upper.map (secondLeg E l)).mul_left_cancel ?_
    rw [← mul_assoc (secondLeg E l L') (t ⊗ₜ 1), ← h5.eq, ← mul_assoc, ← mul_assoc, map_mul,
      map_mul]
    simp only [mul_assoc] at hCm ⊢
    exact hCm

end StatementNotions.GenusOne
