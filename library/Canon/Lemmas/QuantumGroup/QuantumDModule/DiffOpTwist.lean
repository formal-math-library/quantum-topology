/-
Jordan's algebra of differential operators in the smash product of the source.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.DiffOpSmashProduct
import Canon.Lemmas.QuantumGroup.QuantumDModule.RestrictedDual

/-!
# `D_U` in the smash product of the reflection equation algebra

Let the R-matrix `R` of a ribbon Hopf algebra `U` lie in `U ⊗ U`.  The restricted dual `F` of `U` is
a module algebra of `U^e`.  By the 2-cocycle `R₁₃ R₂₃` it becomes the reflection equation algebra
`A`, and `U^e` becomes `U^{[2]}`.  Jordan's algebra `D_U` is the part `A ⊗ U ⊗ 1` of the smash
product of `A` and `U^{[2]}`.

## Main definition

* `Hopf.RibbonCompletion.DiffOp.twistedRestrictedDual`: the algebra `A`, acted on by `U^{[2]}`.

## Main result

* `Hopf.RibbonCompletion.DiffOp.exists_algHom_twist`: the embedding of `D_U`.
-/

open TensorProduct Coalgebra Bialgebra WithConv

noncomputable section

namespace Bialgebra.ModuleAlgebra

variable {k H A : Type*} [CommRing k] [Ring H] [Bialgebra k H] [Ring A] [Algebra k A]

/-- The product `a ⊗ b ↦ μ (t ▷ (a ⊗ b))` on a subalgebra is that on the algebra. -/
theorem coe_restrict_mulBy (M : ModuleAlgebra k H A) (B : Subalgebra k A)
    (hB : ∀ h, ∀ a ∈ B, M.act h a ∈ B) (t : H ⊗[k] H) (a b : B) :
    ((M.restrict B hB).mulBy t (a ⊗ₜ[k] b) : A) = M.mulBy t ((a : A) ⊗ₜ[k] (b : A)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp [mulBy]
  | add s t hs ht =>
    simp only [mulBy, map_add, LinearMap.comp_add, LinearMap.add_apply, Subalgebra.coe_add]
      at hs ht ⊢
    rw [hs, ht]
  | tmul g h => rfl

end Bialgebra.ModuleAlgebra

namespace Hopf

variable {k U : Type*}

namespace Enveloping

variable [CommRing k] [Ring U] [HopfAlgebra k U]

/-- The algebra `U^e` is `U ⊗ U`. -/
def ofTensor : U ⊗[k] U ≃ₐ[k] Enveloping k U := (AlgEquiv.refl : U ⊗[k] U ≃ₐ[k] U ⊗[k] U)

/-- A pure tensor is the product of elements of the two factors. -/
theorem ofTensor_tmul (x y : U) : ofTensor (x ⊗ₜ[k] y) = fst k U x * snd k U y := by
  refine Eq.trans ?_ (Algebra.TensorProduct.tmul_mul_tmul (A := Cop k U) (B := U) x 1 1 y).symm
  exact congrArg₂ (fun a b : U => a ⊗ₜ[k] b) (mul_one x).symm (one_mul y).symm

/-- The coproduct of `U ⊗ U` at the four places of `U^e ⊗ U^e`. -/
theorem map_ofTensor_comul (x y : U) :
    TensorProduct.map ofTensor.toLinearMap ofTensor.toLinearMap
        (Coalgebra.comul (R := k) (x ⊗ₜ[k] y)) =
      placed (Algebra.TensorProduct.includeLeft.comp (fst k U))
          (Algebra.TensorProduct.includeRight.comp (fst k U)) (Coalgebra.comul (R := k) x) *
        placed (Algebra.TensorProduct.includeLeft.comp (snd k U))
          (Algebra.TensorProduct.includeRight.comp (snd k U)) (Coalgebra.comul (R := k) y) := by
  rw [TensorProduct.comul_tmul]
  generalize Coalgebra.comul (R := k) x = s
  generalize Coalgebra.comul (R := k) y = t
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s s' hs hs' => simp only [add_tmul, map_add, add_mul, hs, hs']
  | tmul a b =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s s' hs hs' => simp only [tmul_add, map_add, mul_add, hs, hs']
    | tmul c d => simp [ofTensor_tmul]

/-- The coproduct of the twist of `U^e` by `R₁₃ R₂₃`, on `U ⊗ U`. -/
theorem placed_mul_twistComul {R : U ⊗[k] U} (hR : IsUniversalRMatrix k R) (t : U ⊗[k] U) :
    placed (Algebra.TensorProduct.includeLeft.comp (snd k U))
        (Algebra.TensorProduct.includeRight.comp (fst k U)) R *
      twistComul (cocycle hR) (ofTensor t) =
    TensorProduct.map ofTensor.toLinearMap ofTensor.toLinearMap (Coalgebra.comul (R := k) t) *
      placed (Algebra.TensorProduct.includeLeft.comp (snd k U))
        (Algebra.TensorProduct.includeRight.comp (fst k U)) R := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, mul_add, add_mul, hs, ht]
  | tmul x y =>
    rw [ofTensor_tmul, twistComul_cocycle, map_ofTensor_comul, mul_assoc]
    exact Units.mul_inv_cancel_left (hR.placedUnit _) _

/-- The product of two linear forms after the action of elements of `U^e`. -/
theorem actDual_mul_actDual_apply (a b c : U) (φ ψ : WithConv (Module.Dual k U)) (u : U) :
    (actDual k U (fst k U a * snd k U b) φ * actDual k U (fst k U c) ψ) u =
      TensorProduct.dualDistrib k U U (φ.ofConv ⊗ₜ[k] ψ.ofConv)
        ((HopfAlgebra.antipode k a ⊗ₜ[k] HopfAlgebra.antipode k c) * Coalgebra.comul u *
          (b ⊗ₜ[k] 1)) := by
  refine (LinearMap.convMul_apply _ _ u).trans ?_
  generalize Coalgebra.comul (R := k) u = s
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, mul_add, add_mul, hs, ht]
  | tmul x y =>
    rw [map_mul]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    exact congrArg₂ (· * ·) ((actDual_fst a _ x).trans (actDual_snd b φ _)) (actDual_fst c ψ y)

end Enveloping

namespace RibbonCompletion.DiffOp

open OfRibbonElement

variable [Field k] [Ring U] [HopfAlgebra k U] {R : U ⊗[k] U} {ν : U} (hν : IsRibbonElement k R ν)
  [(ofRibbonElement hν).LOperators]

/-- The algebra `A` of the source, a module algebra of the twist `U^{[2]}` of `U^e`: the restricted
dual `F` of `U`, a module algebra of `U^e`, after the twist by the 2-cocycle `R₁₃ R₂₃`. -/
abbrev twistedRestrictedDual : ModuleAlgebra k (CocycleTwist (Enveloping.isTwoCocycle hν.1))
    (ModuleAlgebra.Twisted (A := (ofRibbonElement hν).restrictedDual)
      (ofRibbonElement hν).restrictedDualModuleAlgebra (Enveloping.isTwoCocycle hν.1)) :=
  ModuleAlgebra.twist _ _

/-- **The algebra `D_U` of the source.**  Let `R` be an R-matrix in `U ⊗ U`.  The algebra `A` is the
restricted dual `F` of `U`, a module algebra of `U^e`, after the twist by the 2-cocycle `R₁₃ R₂₃`.
It is a module algebra of the twist `U^{[2]}` of `U^e`, and `D_U` is the subalgebra `A ⊗ U ⊗ 1` of
the smash product of `A` and `U^{[2]}`. -/
theorem exists_algHom_twist :
    ∃ e : (ofRibbonElement hν).DiffOp →ₐ[k] SmashProduct (twistedRestrictedDual hν),
      Function.Injective e ∧
      LinearMap.range e.toLinearMap = Submodule.span k
        {z | ∃ b x, SmashProduct.mk (twistedRestrictedDual hν) b (Enveloping.fst k U x) = z} ∧
      (∀ f, e (ofA _ f) = SmashProduct.mk (twistedRestrictedDual hν)
        (⟨toConv f.1, f.2⟩ : (ofRibbonElement hν).restrictedDual) 1) ∧
      ∀ x, e (ofU _ x) = SmashProduct.mk (twistedRestrictedDual hν) 1 (Enveloping.fst k U x) := by
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset R
  let a : (ofRibbonElement hν).coefficientSpace ≃ₗ[k] ModuleAlgebra.Twisted
      (A := (ofRibbonElement hν).restrictedDual) (ofRibbonElement hν).restrictedDualModuleAlgebra
      (Enveloping.isTwoCocycle hν.1) :=
    { toFun f := (⟨toConv f.1, f.2⟩ : (ofRibbonElement hν).restrictedDual)
      invFun (f : (ofRibbonElement hν).restrictedDual) := ⟨f.1.ofConv, f.2⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv _ := rfl
      right_inv _ := rfl }
  let j : U ⊗[k] U ≃ₐ[k] CocycleTwist (Enveloping.isTwoCocycle hν.1) := Enveloping.ofTensor
  have hj : ∀ x, j (x ⊗ₜ 1) = Enveloping.fst k U x := fun x =>
    (Enveloping.ofTensor_tmul x 1).trans (by rw [map_one, mul_one])
  have hj' : ∀ x, j (1 ⊗ₜ x) = Enveloping.snd k U x := fun x =>
    (Enveloping.ofTensor_tmul 1 x).trans (by rw [map_one, one_mul])
  have e₁ : ∀ t, (∑ i ∈ s, j (1 ⊗ₜ i.1) ⊗ₜ[k] j (i.2 ⊗ₜ 1)) * Coalgebra.comul (R := k) (j t) =
      TensorProduct.map j.toLinearMap j.toLinearMap (Coalgebra.comul (R := k) t) *
        ∑ i ∈ s, j (1 ⊗ₜ i.1) ⊗ₜ[k] j (i.2 ⊗ₜ 1) := fun t => by
    have e : ∑ i ∈ s, j (1 ⊗ₜ i.1) ⊗ₜ[k] j (i.2 ⊗ₜ 1) =
        placed (Algebra.TensorProduct.includeLeft.comp (Enveloping.snd k U))
          (Algebra.TensorProduct.includeRight.comp (Enveloping.fst k U)) R := by
      conv_rhs => rw [hs]
      simp only [map_sum, placed_tmul, hj, hj', AlgHom.comp_apply,
        Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rfl
    rw [e]
    exact Enveloping.placed_mul_twistComul hν.1 t
  have e₂ : ∀ f g u, (a.symm (a f * a g) : Module.Dual k U) u = ∑ i ∈ s, ∑ j ∈ s,
        TensorProduct.dualDistrib k U U ((f : Module.Dual k U) ⊗ₜ[k] (g : Module.Dual k U))
          ((HopfAlgebra.antipode k i.1 ⊗ₜ[k] HopfAlgebra.antipode k (i.2 * j.2)) *
            Coalgebra.comul u * (j.1 ⊗ₜ[k] 1)) := fun f g u => by
    have hc : (Enveloping.cocycle hν.1).val = ∑ i ∈ s, ∑ j ∈ s,
        (Enveloping.fst k U i.1 * Enveloping.snd k U j.1) ⊗ₜ[k] Enveloping.fst k U (i.2 * j.2) := by
      change placed _ _ R * placed _ _ R = _
      conv_lhs => rw [hs]
      simp only [map_sum, placed_tmul, Finset.sum_mul_sum, AlgHom.comp_apply, map_mul]
      simp
    have h : (a.symm (a f * a g) : Module.Dual k U) = ((Enveloping.dualModuleAlgebra k U).mulBy
        (Enveloping.cocycle hν.1).val (toConv f.1 ⊗ₜ[k] toConv g.1)).ofConv :=
      congrArg WithConv.ofConv (ModuleAlgebra.coe_restrict_mulBy _ _ _ _ _ _)
    rw [h, hc]
    simp only [ModuleAlgebra.mulBy, map_sum, LinearMap.comp_apply, LinearMap.sum_apply,
      ModuleAlgebra.actPair_tmul, LinearMap.mul'_apply, WithConv.ofConv_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Enveloping.actDual_mul_actDual_apply _ _ _ _ _ _
  have e₃ : ∀ x y f u,
      (a.symm ((twistedRestrictedDual hν).act (j (x ⊗ₜ[k] y)) (a f)) : Module.Dual k U) u =
      (f : Module.Dual k U) (HopfAlgebra.antipode k x * u * y) := fun x y f u => by
    change Enveloping.actDual k U (Enveloping.ofTensor (x ⊗ₜ[k] y)) (toConv f.1) u = _
    rw [Enveloping.ofTensor_tmul, map_mul]
    exact (Enveloping.actDual_fst x _ u).trans (Enveloping.actDual_snd y _ _)
  obtain ⟨e, h₁, h₂, h₃, h₄⟩ :=
    exists_algHom_smashProduct hν hs (twistedRestrictedDual hν) j e₁ a e₂ e₃
  exact ⟨e, h₁, h₂.trans (by simp only [hj]), h₃, fun x => (h₄ x).trans (by rw [hj])⟩

end RibbonCompletion.DiffOp

end Hopf
