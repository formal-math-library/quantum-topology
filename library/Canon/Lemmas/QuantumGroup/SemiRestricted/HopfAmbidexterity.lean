/-
Ambidexterity of the modified dimension in the representations of a Hopf algebra with generators
of `U_q sl(2)` at a root of unity.
-/
import Canon.Lemmas.QuantumGroup.SemiRestricted.HopfGenerators
import Canon.Lemmas.QuantumGroup.SemiRestricted.Ambidexterity
import Canon.Lemmas.Hopf.FDRepPartialTraceLeft

/-!
# Ambidexterity in the category of representations

For representations `M ≅ V_α`, `N ≅ V_β` (`α`, `β` not integers) of a Hopf algebra with generators
of `U_q sl(2)` at `q = exp (π i / r)` and an endomorphism `f` of `M ⊗ N`, the two partial traces
for an isomorphism to the double dual that is `eval ∘ K ^ (1 - r)` at `M` and `N` satisfy
`d(α) ⟨tr_N f⟩ = d(β) ⟨tr'_M f⟩`.

## Main results

* `QuantumGroup.SemiRestricted.HopfGenerators.modifiedDim_mul_eq`: the ambidexterity.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace QuantumGroup

namespace SemiRestricted

namespace HopfGenerators

open UnrolledSl2 UnrolledSl2.WeightModuleB

variable {r : ℕ} {A : Type*} [Ring A] [HopfAlgebra ℂ A] {e f k k' : A}
  (h : HopfGenerators r e f k k')

include h

/-- Ambidexterity of the modified dimension in `Hopf.FDRep ℂ A`. -/
theorem modifiedDim_mul_eq [NeZero r] {α β : ℂ} (hα : ∀ n : ℤ, α ≠ n) (hβ : ∀ n : ℤ, β ≠ n)
    {M N : Hopf.FDRep ℂ A} (eM : (Fin r → ℂ) ≃ₗ[ℂ] M.V) (eN : (Fin r → ℂ) ≃ₗ[ℂ] N.V)
    (hM : ∀ x : Fin r → ℂ, M.ρ e (eM x) = eM ((typicalModule r α).obj.ρ E x) ∧
      M.ρ f (eM x) = eM ((typicalModule r α).obj.ρ F x) ∧
      M.ρ k (eM x) = eM ((typicalModule r α).obj.ρ K x) ∧
      M.ρ k' (eM x) = eM ((typicalModule r α).obj.ρ Kinv x))
    (hN : ∀ x : Fin r → ℂ, N.ρ e (eN x) = eN ((typicalModule r β).obj.ρ E x) ∧
      N.ρ f (eN x) = eN ((typicalModule r β).obj.ρ F x) ∧
      N.ρ k (eN x) = eN ((typicalModule r β).obj.ρ K x) ∧
      N.ρ k' (eN x) = eN ((typicalModule r β).obj.ρ Kinv x))
    (ψ : 𝟭 (Hopf.FDRep ℂ A) ≅ doubleDualFunctor (Hopf.FDRep ℂ A))
    (hψN : (ψ.hom.app N).1 = Module.Dual.eval ℂ N.V ∘ₗ N.ρ (k' ^ (r - 1)))
    (hψM : (ψ.hom.app M).1 = Module.Dual.eval ℂ M.V ∘ₗ M.ρ (k' ^ (r - 1)))
    (φ : M ⊗ N ⟶ M ⊗ N) {a c : ℂ} (ha : TensorCat.partialTracePlus ψ φ = a • 𝟙 M)
    (hc : TensorCat.partialTraceMinus ψ φ = c • 𝟙 N) :
    CGP.modifiedDim r α * a = CGP.modifiedDim r β * c := by
  classical
  have hcomm : Commute k k' := h.mul_inv.trans h.inv_mul.symm
  have hKK : k' ^ (r - 1) * k ^ (r - 1) = 1 := by
    rw [← hcomm.symm.mul_pow, h.inv_mul, one_pow]
  have hT : (ψ.inv.app M).1 ∘ₗ Module.Dual.eval ℂ M.V = M.ρ (k ^ (r - 1)) := by
    refine LinearMap.ext fun m => ?_
    have h1 := LinearMap.congr_fun (congrArg Subtype.val (ψ.hom_inv_id_app M))
      (M.ρ (k ^ (r - 1)) m)
    have h2 : (ψ.hom.app M).1 (M.ρ (k ^ (r - 1)) m) = Module.Dual.eval ℂ M.V m := by
      refine (LinearMap.congr_fun hψM _).trans (congrArg (Module.Dual.eval ℂ M.V) ?_)
      rw [← Module.End.mul_apply, ← map_mul, hKK, map_one]
      rfl
    exact (congrArg (ψ.inv.app M).1 h2.symm).trans h1
  let Φ := TensorProduct.congr eM eN
  let φ' : Module.End ℂ ((Fin r → ℂ) ⊗[ℂ] (Fin r → ℂ)) :=
    Φ.symm.toLinearMap ∘ₗ φ.1 ∘ₗ Φ.toLinearMap
  let X := (typicalModule r α).obj.ρ
  let Y := (typicalModule r β).obj.ρ
  have hφ : ∀ t, φ.1 (Φ t) = Φ (φ' t) := fun t => (Φ.apply_symm_apply _).symm
  have hmap : ∀ (x : A) (S T : Module.End ℂ ((Fin r → ℂ) ⊗[ℂ] (Fin r → ℂ))),
      S = T → (∀ t, (M ⊗ N).ρ x (Φ t) = Φ (T t)) → φ' * S = S * φ' := by
    intro x S T hST hT'
    subst hST
    refine LinearMap.ext fun t => Φ.injective ?_
    rw [Module.End.mul_apply, Module.End.mul_apply, ← hφ, ← hT', ← hT' (φ' t), ← hφ]
    exact LinearMap.congr_fun (φ.2 x) (Φ t)
  have hpow : ∀ {P : Type} [AddCommGroup P] [Module ℂ P] (T : Module.End ℂ P)
      (U : Module.End ℂ (Fin r → ℂ)) (u : (Fin r → ℂ) ≃ₗ[ℂ] P) (_ : ∀ x, T (u x) = u (U x))
      (n : ℕ) (x : Fin r → ℂ), (T ^ n) (u x) = u ((U ^ n) x) := by
    intro P _ _ T U u hu n
    induction n with
    | zero => simp
    | succ n ih => intro x; rw [pow_succ, pow_succ, Module.End.mul_apply, hu, ih,
        Module.End.mul_apply]
  have hE : φ' * Hopf.tensorRep X Y E = Hopf.tensorRep X Y E * φ' := by
    refine hmap e _ _ rfl fun t => ?_
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul x y =>
      change Hopf.tensorRep M.ρ N.ρ e (eM x ⊗ₜ[ℂ] eN y) = _
      rw [h.tensorRep_E]
      simp [X, Y, Φ, Hopf.tensorRep, Module.endTensorEndAlgHom_apply, (hM x).1, (hN y).1,
        (hN y).2.2.1]
  have hF : φ' * Hopf.tensorRep X Y F = Hopf.tensorRep X Y F * φ' := by
    refine hmap f _ _ rfl fun t => ?_
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul x y =>
      change Hopf.tensorRep M.ρ N.ρ f (eM x ⊗ₜ[ℂ] eN y) = _
      rw [h.tensorRep_F]
      simp [X, Y, Φ, Hopf.tensorRep, Module.endTensorEndAlgHom_apply, (hM x).2.1, (hN y).2.1,
        (hM x).2.2.2]
  have hK : φ' * Hopf.tensorRep X Y K = Hopf.tensorRep X Y K * φ' := by
    refine hmap k _ _ rfl fun t => ?_
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul x y =>
      change Hopf.tensorRep M.ρ N.ρ k (eM x ⊗ₜ[ℂ] eN y) = _
      rw [h.tensorRep_K]
      simp [X, Y, Φ, Hopf.tensorRep, Module.endTensorEndAlgHom_apply, (hM x).2.2.1,
        (hN y).2.2.1]
  let b := Pi.basisFun ℂ (Fin r)
  refine modifiedDim_mul_eq_of_commute hα hβ φ' hE hF hK a c (fun x => eM.injective ?_)
    fun y => eN.injective ?_
  · have h1 := LinearMap.congr_fun (congrArg Subtype.val ha) (eM x)
    rw [Hopf.FDRep.partialTracePlus_val_apply ψ _ hψN φ (b.map eN)] at h1
    rw [map_smul, map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h1
    rw [Module.Basis.map_apply,
      show eM x ⊗ₜ[ℂ] eN (b j) = Φ (x ⊗ₜ[ℂ] b j) from rfl, hφ]
    generalize φ' (x ⊗ₜ[ℂ] b j) = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul u v =>
      change eM (b.coord j ((Y Kinv ^ (r - 1)) v) • u) =
        (b.map eN).coord j (N.ρ (k' ^ (r - 1)) (eN v)) • eM u
      rw [map_smul, map_pow, hpow _ _ eN (fun z => (hN z).2.2.2), Module.Basis.coord_apply,
        Module.Basis.coord_apply, Module.Basis.map_repr]
      simp [Y]
  · have h1 := LinearMap.congr_fun (congrArg Subtype.val hc) (eN y)
    rw [Hopf.FDRep.partialTraceMinus_val_apply ψ _ hT φ (b.map eM)] at h1
    rw [map_smul, map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h1
    rw [Module.Basis.map_apply, map_pow, hpow _ _ eM (fun z => (hM z).2.2.1),
      show eM ((X K ^ (r - 1)) (b j)) ⊗ₜ[ℂ] eN y = Φ ((X K ^ (r - 1)) (b j) ⊗ₜ[ℂ] y) from rfl,
      hφ]
    generalize φ' ((X K ^ (r - 1)) (b j) ⊗ₜ[ℂ] y) = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul u v =>
      change eN (b.coord j u • v) = (b.map eM).coord j (eM u) • eN v
      rw [map_smul, Module.Basis.coord_apply, Module.Basis.coord_apply, Module.Basis.map_repr]
      simp

end HopfGenerators

end SemiRestricted

end QuantumGroup
