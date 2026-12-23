/-
Two algebra maps of a Hopf algebra with the same inner action.
-/
import Canon.Lemmas.StatementNotions.AzumayaFibre.Basic

/-!
# Two algebra maps with the same inner action

Lemmas only: a Hopf algebra `H` acts on an algebra `B` through an algebra map `l : H → B`, by
`b ↦ ∑ l(u₁) b l(S u₂)`.

## Main results

* `StatementNotions.GenusOne.exists_algHom_commute`: if `m : H → B` acts on the values of `l` as `l`
  does, then `m(u) = ∑ l(u₁) r(u₂)` for **an algebra map `r` that commutes with `l`**.
-/

open Coalgebra TensorProduct WithConv

noncomputable section

namespace StatementNotions.GenusOne

variable {k H B : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [Ring B] [Algebra k B]

/-- Convolution of two linear maps on an element with a given coproduct. -/
private theorem convMul_apply_of_sum (f g : H →ₗ[k] B) {u : H} {ι : Type*} {s : Finset ι}
    {x y : ι → H} (hh : ∑ i ∈ s, x i ⊗ₜ[k] y i = comul u) :
    (toConv f * toConv g) u = ∑ i ∈ s, f (x i) * g (y i) := by
  rw [LinearMap.convMul_apply, ← hh]
  simp

/-- **Two algebra maps with the same inner action.** If `m` acts on the values of `l` as `l` does,
then `m` is the product of `l` and an algebra map whose values commute with those of `l`. -/
theorem exists_algHom_commute (l m : H →ₐ[k] B)
    (h : ∀ u v, innerAct m u (l v) = innerAct l u (l v)) :
    ∃ r : H →ₐ[k] B, toConv m.toLinearMap = toConv l.toLinearMap * toConv r.toLinearMap ∧
      ∀ u v, Commute (l u) (r v) := by
  let l' := toConv (l.toLinearMap ∘ₗ HopfAlgebra.antipode k)
  let r := l' * toConv m.toLinearMap
  have h1 (u v : H) : r u * l v = l v * r u := by
    let R (φ : H →ₐ[k] B) := toConv (LinearMap.mulRight k (l v) ∘ₗ φ.toLinearMap)
    let c : WithConv (H →ₗ[k] B) :=
      toConv (LinearMap.mulLeft k (l v) ∘ₗ Algebra.linearMap k B ∘ₗ counit)
    have e1 : R m = toConv ((innerAct m).flip (l v)) * toConv m.toLinearMap := by
      ext x
      rw [(ℛ k x).convMul_apply]
      exact map_mul_eq_sum m x (l v)
    have e2 : toConv ((innerAct m).flip (l v)) = R l * l' := by
      ext x
      rw [(ℛ k x).convMul_apply]
      exact (h x v).trans (innerAct_apply l (ℛ k x).eq (l v))
    have e3 : r u * l v = (l' * R m) u := by
      rw [convMul_apply_of_sum _ _ (ℛ k u).eq, convMul_apply_of_sum _ _ (ℛ k u).eq, Finset.sum_mul]
      simp [mul_assoc]
    have e4 : l' * R l = c := by
      ext x
      have e := congrArg (fun f : WithConv (H →ₗ[k] B) => f x * l v)
        (Hopf.toConv_comp_antipode_mul l)
      rw [convMul_apply_of_sum _ _ (ℛ k x).eq, Finset.sum_mul, LinearMap.convOne_apply,
        Algebra.commutes] at e
      rw [convMul_apply_of_sum _ _ (ℛ k x).eq]
      change _ = l v * algebraMap k B (counit x)
      simpa [mul_assoc] using e
    have e5 : c * r = toConv (LinearMap.mulLeft k (l v) ∘ₗ r.ofConv) := by
      ext x
      have e := congrArg (fun f : WithConv (H →ₗ[k] B) => l v * f x) (one_mul r)
      rw [LinearMap.convOne_def, ← toConv_ofConv r, convMul_apply_of_sum _ _ (ℛ k x).eq,
        Finset.mul_sum] at e
      rw [← toConv_ofConv r, convMul_apply_of_sum _ _ (ℛ k x).eq]
      simpa [mul_assoc] using e
    rw [e3, e1, e2, ← mul_assoc, ← mul_assoc, e4, mul_assoc]
    exact congrArg (fun f : WithConv (H →ₗ[k] B) => f u) e5
  have h2 (u v : H) : r (u * v) = r u * r v := by
    have e : ∑ p ∈ (ℛ k u).index ×ˢ (ℛ k v).index, ((ℛ k u).left p.1 * (ℛ k v).left p.2) ⊗ₜ[k]
        ((ℛ k u).right p.1 * (ℛ k v).right p.2) = comul (u * v) := by
      rw [Bialgebra.comul_mul, ← (ℛ k u).eq, ← (ℛ k v).eq, Finset.sum_mul_sum, Finset.sum_product]
      simp
    rw [convMul_apply_of_sum _ _ e, Finset.sum_product_right, convMul_apply_of_sum _ _ (ℛ k v).eq,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc]
    have e6 := h1 u (HopfAlgebra.antipode k ((ℛ k v).left j))
    rw [convMul_apply_of_sum _ _ (ℛ k u).eq] at e6
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, convMul_apply_of_sum _ _ (ℛ k u).eq, e6,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [HopfAlgebra.antipode_mul_antidistrib, mul_assoc]
  have h3 : r 1 = 1 := by
    rw [convMul_apply_of_sum (s := {()}) (x := fun _ => 1) (y := fun _ => 1) _ _ (by
      simp [Algebra.TensorProduct.one_def])]
    simp
  refine ⟨.ofLinearMap r.ofConv h3 h2, ?_, fun u v => (h1 v u).symm⟩
  have e := Hopf.toConv_mul_comp_antipode l
  calc toConv m.toLinearMap = toConv l.toLinearMap * l' * toConv m.toLinearMap := by rw [e, one_mul]
    _ = toConv l.toLinearMap * r := mul_assoc _ _ _

end StatementNotions.GenusOne
