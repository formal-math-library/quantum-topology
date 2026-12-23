/-
The small quantum group acts on the fibre of the moduli algebra through the moment map.
-/
import Canon.Lemmas.StatementNotions.AzumayaFibre.Basic
import Canon.Lemmas.StatementNotions.AzumayaFibre.FibreRep
import Canon.Lemmas.StatementNotions.AzumayaFibre.SmallAction

/-!
# The action through the moment map

* `StatementNotions.innerAct_mul`: inner actions respect products.
* `StatementNotions.lTensor_innerAct`: matrices that commute with a Hopf algebra move by the
  coadjoint action.
* `StatementNotions.AzumayaFibre.map_act`: the small quantum group acts on the image of the moduli
  algebra through the moment map.
-/

open Coalgebra TensorProduct QuantumGroup ChainFactorization WithConv

noncomputable section

namespace StatementNotions

section Generic

variable {k H B : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [Ring B] [Algebra k B]
  (φ : H →ₐ[k] B)

/-- **The action respects products.** -/
theorem innerAct_mul {h : H} {ι : Type*} {s : Finset ι} {x y : ι → H}
    (hh : ∑ i ∈ s, x i ⊗ₜ[k] y i = comul h) (b c : B) :
    innerAct φ h (b * c) = ∑ i ∈ s, innerAct φ (x i) b * innerAct φ (y i) c := by
  have e (b : B) : toConv ((innerAct φ).flip b) =
      toConv (LinearMap.mulRight k b ∘ₗ φ.toLinearMap) *
        toConv (φ.toLinearMap ∘ₗ HopfAlgebra.antipode k) := by
    ext x
    simp [innerAct_apply φ (ℛ k x).eq, (ℛ k x).convMul_apply]
  have h1 : toConv (LinearMap.mulRight k (b * c) ∘ₗ φ.toLinearMap) =
      toConv ((innerAct φ).flip b) * toConv (LinearMap.mulRight k c ∘ₗ φ.toLinearMap) := by
    ext x
    rw [(ℛ k x).convMul_apply]
    simp [← mul_assoc, ← Finset.sum_mul, map_mul_eq_sum φ x]
  have h2 : toConv ((innerAct φ).flip (b * c)) =
      toConv ((innerAct φ).flip b) * toConv ((innerAct φ).flip c) := by
    rw [e, h1, mul_assoc, ← e]
  refine (congrArg (fun f : WithConv (H →ₗ[k] B) => f h) h2).trans ?_
  rw [LinearMap.convMul_apply, ← hh]
  simp

/-- **A matrix that commutes with the Hopf algebra** moves by the coadjoint action. -/
theorem lTensor_innerAct {V : Type*} [AddCommGroup V] [Module k V] (ρ : H →ₐ[k] Module.End k V)
    {X : Module.End k V ⊗[k] B} (hX : ∀ h, Commute X (Algebra.TensorProduct.map ρ φ (comul h)))
    (h : H) : (innerAct φ h).lTensor _ X = (conjMap ρ h).rTensor B X := by
  let κ : H →ₐ[k] Module.End k V ⊗[k] B := Algebra.TensorProduct.includeLeft.comp ρ
  let ι : H →ₐ[k] Module.End k V ⊗[k] B := Algebra.TensorProduct.includeRight.comp φ
  have hc : toConv (LinearMap.mulLeft k X ∘ₗ κ.toLinearMap) * toConv ι.toLinearMap =
      toConv κ.toLinearMap * toConv (LinearMap.mulRight k X ∘ₗ ι.toLinearMap) := by
    ext x
    have h1 := (hX x).eq
    rw [← (ℛ k x).eq, map_sum, Finset.mul_sum, Finset.sum_mul] at h1
    rw [(ℛ k x).convMul_apply, (ℛ k x).convMul_apply]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans
      (h1.trans (Finset.sum_congr rfl fun i _ => ?_))
    · simp [κ, ι, mul_assoc]
    · simp [κ, ι, ← mul_assoc]
  have key : toConv (κ.toLinearMap ∘ₗ HopfAlgebra.antipode k) *
      toConv (LinearMap.mulLeft k X ∘ₗ κ.toLinearMap) =
        toConv (LinearMap.mulRight k X ∘ₗ ι.toLinearMap) *
          toConv (ι.toLinearMap ∘ₗ HopfAlgebra.antipode k) := by
    have h2 := congrArg (fun f => toConv (κ.toLinearMap ∘ₗ HopfAlgebra.antipode k) * f *
      toConv (ι.toLinearMap ∘ₗ HopfAlgebra.antipode k)) hc
    simp only [← mul_assoc, Hopf.toConv_comp_antipode_mul, one_mul] at h2
    rwa [mul_assoc, Hopf.toConv_mul_comp_antipode, mul_one] at h2
  have h1 := congrArg (fun f : WithConv (H →ₗ[k] Module.End k V ⊗[k] B) => f h) key
  simp only [(ℛ k h).convMul_apply] at h1
  have hl (t : Module.End k V ⊗[k] B) : (innerAct φ h).lTensor _ t = ∑ i ∈ (ℛ k h).index,
      ι ((ℛ k h).left i) * t * ι (HopfAlgebra.antipode k ((ℛ k h).right i)) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul e b => simp [ι, innerAct_apply φ (ℛ k h).eq, TensorProduct.tmul_sum]
    | add s t hs ht => simp [hs, ht, mul_add, add_mul, Finset.sum_add_distrib]
  have hr (t : Module.End k V ⊗[k] B) : (conjMap ρ h).rTensor B t = ∑ i ∈ (ℛ k h).index,
      κ (HopfAlgebra.antipode k ((ℛ k h).left i)) * (t * κ ((ℛ k h).right i)) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul e b => simp [κ, conjMap_apply ρ _ _ _ (ℛ k h).eq, TensorProduct.sum_tmul, mul_assoc]
    | add s t hs ht => simp [hs, ht, mul_add, add_mul, Finset.sum_add_distrib]
  rw [hl, hr]
  exact h1.symm

end Generic

namespace AzumayaFibre

open SmallHopf

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} [hq : Fact (G.IsFrobeniusOrder q)]
  {g : ℕ}

omit hq in
/-- **The small quantum group acts through the moment map.** -/
theorem map_act {B : Type*} [Ring B] [Algebra ℂ B] {π : moduliAlgebra D g →ₐ[ℂ] B}
    {φ : SmallHopf G q →ₐ[ℂ] B} (hφ : IsMomentMap π φ) (a : G.smallSubalgebra q)
    (x : moduliAlgebra D g) : π ((moduliAlgebra.action D g).act a x) =
      innerAct φ (Ideal.Quotient.mk (kernel G q) a) (π x) := by
  let S : Subalgebra ℂ (moduliAlgebra D g) :=
    { carrier := {x | ∀ a : G.smallSubalgebra q, π ((moduliAlgebra.action D g).act a x) =
        innerAct φ (Ideal.Quotient.mk (kernel G q) a) (π x)}
      mul_mem' := fun {x y} hx hy a => by
        rw [act_coe_mul, map_sum, map_mul, innerAct_mul φ (sum_mk_tmul_mk a)]
        exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hx, hy]
      add_mem' := fun {x y} hx hy a => by simp only [map_add, hx a, hy a]
      algebraMap_mem' := fun c a => by
        have h1 := (forall_innerAct_eq_iff φ).2 (fun h => Commute.one_right (φ h))
          (Ideal.Quotient.mk (kernel G q) a)
        rw [Algebra.algebraMap_eq_smul_one, map_smul, (moduliAlgebra.action D g).act_one, map_smul,
          map_smul, map_one, map_smul, map_smul, map_one, h1, counit_coe]
        rfl }
  have hS : S = ⊤ := FurtherNotions.ModuliAlgebra.eq_top_of_entriesOf_mem fun l V ξ a => by
    have e (f : B →ₗ[ℂ] B) (t : Module.End ℂ V.obj.V ⊗[ℂ] B) :
        entriesOf (f.lTensor _ t) ξ = f (entriesOf t ξ) := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul e b => simp [entriesOf_tmul]
      | add s t hs ht => simp [hs, ht]
    rw [act_entriesOf_loopMatrix, ← entriesOf_map, ← entriesOf_map, ← e,
      lTensor_innerAct φ (rep V) (hφ l V)]
    refine Eq.trans ?_ (entriesOf_map_left _ _ _).symm
    rw [← conjMap_coe]
    rfl
  exact (hS ▸ trivial : x ∈ S) a

end AzumayaFibre

end StatementNotions

end
